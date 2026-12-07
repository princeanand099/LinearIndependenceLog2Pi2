import LinearIndependenceLog2Pi2.HankelDefs
import LinearIndependenceLog2Pi2.DilogBasics
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 2 (Part A): Partial Fractions, Rational Continuation, and Trigonometric Bounds

This module formalizes Lemmas 2.1, 2.2, and 2.3 of
*The Linear Independence of `1`, `log 2`, and `π²`*:
* `partial_frac_RqC`, `hasDerivAt_mul_RqC`, `mul_RqC_double_zero` (Lemma 2.1)
* `TrR`, `hasSum_TrR`, `hasSum_shifted_log`, `hasSum_shifted_dilog`, `hasSum_Sw` (Lemma 2.2)
* `norm_sq_sin`, `norm_sq_cos`, `trig_bounds_gamma_plus_horiz`, `trig_bounds_gamma_minus`,
  `trig_bounds_vertical` (Lemma 2.3)
-/

set_option maxHeartbeats 800000

namespace LinearIndependenceLog2Pi2

open scoped BigOperators Topology
open Complex Polynomial Filter Set

/-! ### Section 2.1: Complex Rational Function `R_q(t)` and Lemma 2.1 -/

/-- Complex evaluation of a rational polynomial `P ∈ ℚ[X]`. -/
noncomputable def evalC (P : Polynomial ℚ) (t : ℂ) : ℂ :=
  P.eval₂ (algebraMap ℚ ℂ) t

@[simp] lemma evalC_X (t : ℂ) : evalC Polynomial.X t = t := by
  simp [evalC]

@[simp] lemma evalC_C (c : ℚ) (t : ℂ) : evalC (Polynomial.C c) t = (c : ℂ) := by
  simp [evalC]

@[simp] lemma evalC_add (P Q : Polynomial ℚ) (t : ℂ) :
    evalC (P + Q) t = evalC P t + evalC Q t := by
  simp [evalC, Polynomial.eval₂_add]

@[simp] lemma evalC_mul (P Q : Polynomial ℚ) (t : ℂ) :
    evalC (P * Q) t = evalC P t * evalC Q t := by
  simp [evalC, Polynomial.eval₂_mul]

@[simp] lemma evalC_pow (P : Polynomial ℚ) (n : ℕ) (t : ℂ) :
    evalC (P ^ n) t = (evalC P t) ^ n := by
  simp [evalC, Polynomial.eval₂_pow]

lemma evalC_rat (P : Polynomial ℚ) (r : ℚ) : evalC P (r : ℂ) = ((P.eval r : ℚ) : ℂ) := by
  unfold evalC
  have h := Polynomial.hom_eval₂ P (RingHom.id ℚ) (algebraMap ℚ ℂ) r
  simpa using h.symm

lemma evalC_eq_sum (P : Polynomial ℚ) (t : ℂ) :
    evalC P t = ∑ r ∈ Finset.range (P.natDegree + 1), (P.coeff r : ℂ) * t ^ r := by
  unfold evalC
  rw [Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => by simp

lemma evalC_derivative_eq_sum (P : Polynomial ℚ) (t : ℂ) :
    evalC P.derivative t =
      ∑ r ∈ Finset.Icc 1 P.natDegree, (r : ℂ) * (P.coeff r : ℂ) * t ^ (r - 1) := by
  unfold evalC
  by_cases h0 : P.natDegree = 0
  · have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    rw [hP, Polynomial.derivative_C, Polynomial.eval₂_zero, Polynomial.natDegree_C]
    simp
  · have hdeg : P.derivative.natDegree < P.natDegree := by
      have := Polynomial.natDegree_derivative_le P
      by_cases hd0 : P.derivative = 0
      · rw [hd0, Polynomial.natDegree_zero]; omega
      · exact Polynomial.natDegree_derivative_lt h0
    have h1 : P.derivative.eval₂ (algebraMap ℚ ℂ) t =
        ∑ i ∈ Finset.range P.natDegree, (P.derivative.coeff i : ℂ) * t ^ i := by
      rw [Polynomial.eval₂_eq_sum_range' (algebraMap ℚ ℂ) hdeg]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [h1]
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
    · intro i1 _ i2 _ h; omega
    · intro r hr
      simp only [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      rw [Polynomial.coeff_derivative]
      simp only [Nat.add_sub_cancel, Rat.cast_mul, Rat.cast_natCast, Rat.cast_add, Rat.cast_one]
      push_cast; ring

lemma hasDerivAt_evalC (P : Polynomial ℚ) (t : ℂ) :
    HasDerivAt (evalC P) (evalC P.derivative t) t := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : evalC (p + q) = fun z => evalC p z + evalC q z := by ext z; simp
    rw [hfun, Polynomial.derivative_add, evalC_add]
    exact hp.add hq
  | monomial n a =>
    have hfun : evalC (Polynomial.monomial n a) = fun z => (a : ℂ) * z ^ n := by
      ext z; simp [evalC, Polynomial.eval₂_monomial]
    rw [hfun, Polynomial.derivative_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, Polynomial.monomial_zero_right,
        evalC, Polynomial.eval₂_zero]
      exact hasDerivAt_const t (a : ℂ)
    | succ m =>
      have h1 : HasDerivAt (fun z : ℂ => (a : ℂ) * z ^ (m + 1))
          ((a : ℂ) * (((m + 1 : ℕ) : ℂ) * t ^ m)) t :=
        (hasDerivAt_pow (m + 1) t).const_mul (a : ℂ)
      convert h1 using 1
      simp [evalC, Polynomial.eval₂_monomial]
      ring

/-- The rational function `R_q(t) = (A! / B!^2) * (t - B)_B^2 / (t)_{A+1}` on `ℂ`. -/
noncomputable def RqC (q : ℕ) (t : ℂ) : ℂ :=
  (RqScale q : ℂ) * evalC (RqNumPoly q) t / evalC (RqDenPoly q) t

lemma evalC_pochPoly (a : ℚ) (n : ℕ) (t : ℂ) :
    evalC (pochPoly a n) t = ∏ j ∈ Finset.range n, (t + (a : ℂ) + (j : ℂ)) := by
  unfold pochPoly evalC
  rw [Polynomial.eval₂_finset_prod]
  refine Finset.prod_congr rfl fun j _ => by simp [add_assoc]

lemma evalC_RqDenPoly_ne_zero {q : ℕ} {t : ℂ}
    (ht : ∀ k ∈ Finset.range (paramA q + 1), t + (k : ℂ) ≠ 0) :
    evalC (RqDenPoly q) t ≠ 0 := by
  unfold RqDenPoly
  rw [evalC_pochPoly, Finset.prod_ne_zero_iff]
  intro k hk
  simpa using ht k hk

lemma evalC_RqDenPoly_ne_zero_of_re_pos {q : ℕ} {t : ℂ} (ht : 0 < t.re) :
    evalC (RqDenPoly q) t ≠ 0 := by
  apply evalC_RqDenPoly_ne_zero
  intro k _ h0
  have hre : (t + (k : ℂ)).re = 0 := by rw [h0]; simp
  simp only [add_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma RqDenPoly_monic (q : ℕ) : (RqDenPoly q).Monic := by
  unfold RqDenPoly pochPoly
  exact Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _

lemma eval_pochPoly_negB_at_neg (q k : ℕ) :
    (pochPoly (-(paramB q : ℚ)) (paramB q)).eval (-(k : ℚ)) =
      (-1 : ℚ) ^ (paramB q) * (((k + paramB q).factorial : ℚ) / (k.factorial : ℚ)) := by
  unfold pochPoly
  rw [Polynomial.eval_prod]
  have heval_each : ∏ j ∈ Finset.range (paramB q),
      (Polynomial.X + Polynomial.C (-(paramB q : ℚ) + (j : ℚ))).eval (-(k : ℚ)) =
      ∏ j ∈ Finset.range (paramB q), (-(k : ℚ) + (-(paramB q : ℚ) + (j : ℚ))) := by
    refine Finset.prod_congr rfl fun j _ => by simp
  rw [heval_each]
  have hprod : ∏ j ∈ Finset.range (paramB q), (-(k : ℚ) + (-(paramB q : ℚ) + (j : ℚ))) =
      (-1 : ℚ) ^ (paramB q) * ∏ j ∈ Finset.range (paramB q), ((k + 1 + j : ℕ) : ℚ) := by
    have h1 : ∏ j ∈ Finset.range (paramB q), (-(k : ℚ) + (-(paramB q : ℚ) + (j : ℚ))) =
        ∏ j ∈ Finset.range (paramB q), (-1 : ℚ) * ((k + (paramB q - j) : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjB : j ≤ paramB q := le_of_lt (Finset.mem_range.mp hj)
      rw [Nat.cast_add, Nat.cast_sub hjB]; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    refine Finset.prod_bij (fun j _ => paramB q - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro j1 hj1 j2 hj2 heq
      have h1' := Finset.mem_range.mp hj1; have h2' := Finset.mem_range.mp hj2; omega
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact ⟨paramB q - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have : k + (paramB q - j) = k + 1 + (paramB q - 1 - j) := by omega
      rw [this]
  rw [hprod]
  congr 1
  have hfac : ∀ m : ℕ, (∏ j ∈ Finset.range m, ((k + 1 + j : ℕ) : ℚ)) * (k.factorial : ℚ) =
      ((k + m).factorial : ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih]
      have hkm : k + (m + 1) = (k + m) + 1 := by omega
      rw [hkm, Nat.factorial_succ]; push_cast; ring
  have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk_ne]
  exact hfac (paramB q)

lemma prod_range_succ_eq_factorial (n : ℕ) :
    ∏ j ∈ Finset.range n, ((j + 1 : ℕ) : ℚ) = (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma prod_sub_ne_eq_factorial (A k : ℕ) (hk : k ≤ A) :
    ∏ j ∈ (Finset.range (A + 1)).erase k, (-(k : ℚ) + (j : ℚ)) =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * ((A - k).factorial : ℚ) := by
  have hsplit : (Finset.range (A + 1)).erase k = Finset.range k ∪ (Finset.Icc (k + 1) A) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Icc (k + 1) A) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hleft : ∏ j ∈ Finset.range k, (-(k : ℚ) + (j : ℚ)) =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
    have h1 : ∏ j ∈ Finset.range k, (-(k : ℚ) + (j : ℚ)) =
        ∏ j ∈ Finset.range k, (-1 : ℚ) * ((k - j : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hj))]; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hrev : ∏ j ∈ Finset.range k, ((k - j : ℕ) : ℚ) =
        ∏ j ∈ Finset.range k, ((j + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro j1 hj1 j2 hj2 heq
        have h1' := Finset.mem_range.mp hj1; have h2' := Finset.mem_range.mp hj2; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; have := Finset.mem_range.mp hj; have : k - j = (k - 1 - j) + 1 := by omega
        rw [this]
    rw [hrev, prod_range_succ_eq_factorial]
  have hright : ∏ j ∈ Finset.Icc (k + 1) A, (-(k : ℚ) + (j : ℚ)) = ((A - k).factorial : ℚ) := by
    have hbij : ∏ j ∈ Finset.Icc (k + 1) A, (-(k : ℚ) + (j : ℚ)) =
        ∏ m ∈ Finset.range (A - k), ((m + 1 : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun j _ => j - (k + 1)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
      · intro m hm; have hm' := Finset.mem_range.mp hm
        exact ⟨m + k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [Finset.mem_Icc] at hj
        have hkj : (j - (k + 1)) + 1 = j - k := by omega
        rw [hkj, Nat.cast_sub (by omega)]; ring
    rw [hbij, prod_range_succ_eq_factorial]
  rw [hleft, hright]

lemma partial_frac_poly (q : ℕ) (P : Polynomial ℚ) :
    Polynomial.C (RqScale q) * P * RqNumPoly q =
      quotPoly q P * RqDenPoly q +
        ∑ k ∈ Finset.range (paramA q + 1),
          Polynomial.C ((cCoeff q k : ℚ) * P.eval (-(k : ℚ))) *
            ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) := by
  set D := RqDenPoly q
  have hD_monic : D.Monic := RqDenPoly_monic q
  have hD_deg : D.natDegree = paramA q + 1 := by
    unfold D RqDenPoly pochPoly
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
    have h1 : ∀ j ∈ Finset.range (paramA q + 1), (Polynomial.X + Polynomial.C ((0 : ℚ) + (j : ℚ))).natDegree = 1 :=
      fun j _ => Polynomial.natDegree_X_add_C _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  set N := Polynomial.C (RqScale q) * P * RqNumPoly q
  set R_rhs := ∑ k ∈ Finset.range (paramA q + 1),
    Polynomial.C ((cCoeff q k : ℚ) * P.eval (-(k : ℚ))) *
      ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))
  have hdiv : N = (N /ₘ D) * D + (N %ₘ D) := by
    have := Polynomial.modByMonic_add_div N D
    rw [mul_comm D (N /ₘ D), add_comm] at this; exact this.symm
  have hquot : quotPoly q P = N /ₘ D := rfl
  rw [hquot]
  suffices hrem : N %ₘ D = R_rhs by rw [← hrem]; exact hdiv
  have hdeg_rem : (N %ₘ D).natDegree < paramA q + 1 := by
    by_cases h0 : N %ₘ D = 0
    · simp [h0]
    · rw [← hD_deg]
      have hD_ne1 : D ≠ 1 := fun h1 => by rw [h1, Polynomial.natDegree_one] at hD_deg; omega
      exact Polynomial.natDegree_modByMonic_lt N hD_monic hD_ne1
  have hdeg_rhs : R_rhs.natDegree < paramA q + 1 := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨Nat.succ_pos _, fun k hk => ?_⟩
    have hprod_deg : (∏ j ∈ (Finset.range (paramA q + 1)).erase k,
        (Polynomial.X + Polynomial.C (j : ℚ))).natDegree = paramA q := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _]
      have h1 : ∀ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)).natDegree = 1 :=
        fun j _ => Polynomial.natDegree_X_add_C _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hk, Finset.card_range]
      simp
    calc (Polynomial.C ((cCoeff q k : ℚ) * P.eval (-(k : ℚ))) *
            ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))).natDegree
        ≤ (Polynomial.C ((cCoeff q k : ℚ) * P.eval (-(k : ℚ)))).natDegree +
            (∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))).natDegree :=
          Polynomial.natDegree_mul_le
      _ = paramA q := by rw [Polynomial.natDegree_C, hprod_deg, zero_add]
      _ < paramA q + 1 := Nat.lt_succ_self _
  have heval : ∀ m ∈ Finset.range (paramA q + 1),
      (N %ₘ D).eval (-(m : ℚ)) = R_rhs.eval (-(m : ℚ)) := by
    intro m hm
    have hm_le : m ≤ paramA q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hDm : D.eval (-(m : ℚ)) = 0 := by
      unfold D RqDenPoly pochPoly; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hm (by simp)
    have hNm : (N %ₘ D).eval (-(m : ℚ)) = N.eval (-(m : ℚ)) := by
      have := congrArg (fun f : Polynomial ℚ => f.eval (-(m : ℚ))) hdiv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hDm, mul_zero, zero_add] at this
      exact this.symm
    rw [hNm]
    have hR_eval : R_rhs.eval (-(m : ℚ)) =
        (cCoeff q m : ℚ) * P.eval (-(m : ℚ)) *
          ((-1 : ℚ) ^ m * (m.factorial : ℚ) * ((paramA q - m).factorial : ℚ)) := by
      unfold R_rhs; rw [Polynomial.eval_finset_sum, Finset.sum_eq_single m]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        congr 1
        simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using
          prod_sub_ne_eq_factorial (paramA q) m hm_le
      · intro k _ hkm
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hmem : m ∈ (Finset.range (paramA q + 1)).erase k :=
          Finset.mem_erase.mpr ⟨Ne.symm hkm, hm⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
      · intro hnot; exact absurd hm hnot
    rw [hR_eval]
    unfold N RqNumPoly RqScale cCoeff
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      eval_pochPoly_negB_at_neg]
    push_cast
    have hch1 : ((paramA q).choose m : ℚ) * (m.factorial : ℚ) * ((paramA q - m).factorial : ℚ) =
        ((paramA q).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm_le
    have hch2 : (((m + paramB q).choose (paramB q) : ℚ)) * ((paramB q).factorial : ℚ) * (m.factorial : ℚ) =
        ((m + paramB q).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (paramB q) m)
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hB_ne : ((paramB q).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (paramB q))
    have hch2' : (((m + paramB q).choose (paramB q) : ℚ)) =
        ((m + paramB q).factorial : ℚ) / (((paramB q).factorial : ℚ) * (m.factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hB_ne hm_ne)]; linarith [hch2]
    have hsign : ((-1 : ℚ) ^ paramB q) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsign_m : ((-1 : ℚ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [mul_pow, hsign, one_mul, hch2']
    field_simp [hm_ne, hB_ne]
    rw [hsign_m, mul_one, ← hch1]
    ring
  by_contra hne
  have hdiff_ne : N %ₘ D - R_rhs ≠ 0 := sub_ne_zero.mpr hne
  have hdiff_deg : (N %ₘ D - R_rhs).natDegree < paramA q + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg_rem hdeg_rhs)
  set S_roots : Finset ℚ := (Finset.range (paramA q + 1)).image (fun m : ℕ => -(m : ℚ))
  have hcard : S_roots.card = paramA q + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab; exact_mod_cast neg_inj.mp hab
  have hsub : S_roots ⊆ (N %ₘ D - R_rhs).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def]
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rw [Polynomial.eval_sub, heval m hm, sub_self]
  have hle_card : S_roots.card ≤ (N %ₘ D - R_rhs).natDegree :=
    le_trans (Finset.card_le_card hsub) (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
  omega

/-- **Lemma 2.1 (Partial-fraction expansion on `ℂ`)**:
For any `P ∈ ℚ[X]` and `t ∈ ℂ` away from `{0, -1, ..., -A}`:
`P(t) R_q(t) = Q_P(t) + ∑_{k=0}^A c_k P(-k) / (t + k)`. -/
theorem partial_frac_RqC (q : ℕ) (P : Polynomial ℚ) {t : ℂ}
    (ht : ∀ k ∈ Finset.range (paramA q + 1), t + (k : ℂ) ≠ 0) :
    evalC P t * RqC q t =
      evalC (quotPoly q P) t +
        ∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ)) := by
  have hD_ne : evalC (RqDenPoly q) t ≠ 0 := evalC_RqDenPoly_ne_zero ht
  unfold RqC
  rw [← mul_div_assoc, mul_left_comm, div_eq_iff hD_ne]
  have hpoly := congrArg (fun f : Polynomial ℚ => evalC f t) (partial_frac_poly q P)
  simp only [evalC_mul, evalC_C, evalC_add] at hpoly
  rw [show (RqScale q : ℂ) * (evalC P t * evalC (RqNumPoly q) t) =
      (RqScale q : ℂ) * evalC P t * evalC (RqNumPoly q) t by ring, hpoly, add_mul]
  congr 1
  rw [Finset.sum_mul]
  unfold evalC
  rw [Polynomial.eval₂_finset_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_finset_prod]
  have hden : (RqDenPoly q).eval₂ (algebraMap ℚ ℂ) t =
      (t + (k : ℂ)) * ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (t + (j : ℂ)) := by
    change evalC (RqDenPoly q) t = _
    unfold RqDenPoly; rw [evalC_pochPoly]
    simpa [add_zero] using
      (Finset.mul_prod_erase (Finset.range (paramA q + 1)) (fun j => t + (j : ℂ)) hk).symm
  rw [hden, div_mul_eq_mul_div, mul_comm (t + (k : ℂ)), ← mul_assoc, mul_div_cancel_right₀ _ (ht k hk)]
  simp [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_natCast]

lemma hasDerivAt_mul_RqC (q : ℕ) (P : Polynomial ℚ) {t : ℂ}
    (ht : ∀ k ∈ Finset.range (paramA q + 1), t + (k : ℂ) ≠ 0) :
    HasDerivAt (fun z => evalC P z * RqC q z)
      (evalC (quotPoly q P).derivative t -
        ∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ)) ^ 2) t := by
  have hopen : IsOpen {z : ℂ | ∀ k ∈ Finset.range (paramA q + 1), z + (k : ℂ) ≠ 0} := by
    have : {z : ℂ | ∀ k ∈ Finset.range (paramA q + 1), z + (k : ℂ) ≠ 0} =
        ⋂ k ∈ Finset.range (paramA q + 1), {z : ℂ | z + (k : ℂ) ≠ 0} := by ext z; simp
    rw [this]
    exact isOpen_biInter_finset fun k _ => isOpen_ne.preimage (continuous_id.add continuous_const)
  have heq : (fun z => evalC P z * RqC q z) =ᶠ[𝓝 t]
      fun z => evalC (quotPoly q P) z +
        ∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (z + (k : ℂ)) := by
    filter_upwards [hopen.mem_nhds ht] with z hz
    exact partial_frac_RqC q P hz
  rw [heq.hasDerivAt_iff]
  have h1 := hasDerivAt_evalC (quotPoly q P) t
  have h2 : HasDerivAt (fun z => ∑ k ∈ Finset.range (paramA q + 1),
      (cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (z + (k : ℂ)))
      (∑ k ∈ Finset.range (paramA q + 1),
        -((cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ)) ^ 2)) t := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hd : HasDerivAt (fun z : ℂ => (z + (k : ℂ))⁻¹) (-1 / (t + (k : ℂ)) ^ 2) t :=
      ((hasDerivAt_id t).add_const (k : ℂ)).inv (ht k hk)
    convert hd.const_mul ((cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)) using 1
    · ext z; simp [div_eq_mul_inv]
    · ring
  convert h1.add h2 using 1
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Double zeros of `R_q(t)` at `t = 1, 2, ..., B`: both `P(k) R_q(k) = 0` and `(P R_q)'(k) = 0`. -/
lemma mul_RqC_double_zero {q k : ℕ} (P : Polynomial ℚ) (hk1 : 1 ≤ k) (hkB : k ≤ paramB q) :
    evalC P (k : ℂ) * RqC q (k : ℂ) = 0 ∧
      deriv (fun z => evalC P z * RqC q z) (k : ℂ) = 0 := by
  have hk_pos : (0 : ℝ) < ((k : ℂ)).re := by simp; positivity
  have hD_ne : evalC (RqDenPoly q) (k : ℂ) ≠ 0 := evalC_RqDenPoly_ne_zero_of_re_pos hk_pos
  have hpoch_zero : evalC (pochPoly (-(paramB q : ℚ)) (paramB q)) (k : ℂ) = 0 := by
    rw [evalC_pochPoly]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (show paramB q - k < paramB q by omega)) ?_
    have hsub : ((paramB q - k : ℕ) : ℂ) = (paramB q : ℂ) - (k : ℂ) := by rw [Nat.cast_sub hkB]
    rw [hsub]; push_cast; ring
  have hRq_zero : RqC q (k : ℂ) = 0 := by
    unfold RqC RqNumPoly
    rw [evalC_pow, hpoch_zero, zero_pow (by norm_num), mul_zero, zero_div]
  refine ⟨by rw [hRq_zero, mul_zero], ?_⟩
  set g : ℂ → ℂ := evalC (pochPoly (-(paramB q : ℚ)) (paramB q))
  set f : ℂ → ℂ := fun z => evalC P z * (RqScale q : ℂ) / evalC (RqDenPoly q) z
  have hfun : (fun z => evalC P z * RqC q z) = fun z => f z * (g z) ^ 2 := by
    ext z; unfold f g RqC RqNumPoly; rw [evalC_pow]; ring
  rw [hfun]
  have hf_diff : DifferentiableAt ℂ f (k : ℂ) :=
    (((hasDerivAt_evalC P (k : ℂ)).differentiableAt.mul_const _).div
      (hasDerivAt_evalC (RqDenPoly q) (k : ℂ)).differentiableAt hD_ne)
  have hg2 : HasDerivAt (fun z => (g z) ^ 2) 0 (k : ℂ) := by
    have h1 := (hasDerivAt_evalC (pochPoly (-(paramB q : ℚ)) (paramB q)) (k : ℂ)).pow 2
    change HasDerivAt (fun z => (g z) ^ 2) ((2 : ℕ) * g (k : ℂ) ^ (2 - 1) * _) (k : ℂ) at h1
    rw [hpoch_zero] at h1; simpa using h1
  have hprod : HasDerivAt (fun z => f z * (g z) ^ 2) (deriv f (k : ℂ) * (g (k : ℂ)) ^ 2 + f (k : ℂ) * 0) (k : ℂ) :=
    hf_diff.hasDerivAt.mul hg2
  rw [hpoch_zero] at hprod
  simpa using hprod.deriv

/-! ### Section 2.2: Rational Continuation of `T_r(w)` and Series Expansion `S_w(P)` (Lemma 2.2) -/

/-- Real-valued rational function `T_r(w)` defined by the same recurrence as `Tr`. -/
noncomputable def TrR : ℕ → ℝ → ℝ
  | 0, w => (w - 1)⁻¹
  | r + 1, w =>
      (1 + ∑ s : Fin (r + 1), ((r + 1).choose s.1 : ℝ) * TrR s.1 w) / (w - 1)
termination_by r _ => r

lemma TrR_eq_Tr_cast (r : ℕ) (w : ℚ) : TrR r (w : ℝ) = (Tr r w : ℝ) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp [TrR, Tr]
    | succ m =>
      rw [TrR, Tr]; push_cast
      congr 1; congr 1
      exact Finset.sum_congr rfl fun s _ => by rw [ih s.1 s.2]

lemma continuousAt_TrR (r : ℕ) {w : ℝ} (hw : w ≠ 1) : ContinuousAt (TrR r) w := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      have hfun : TrR 0 = fun x => (x - 1)⁻¹ := by ext x; simp [TrR]
      rw [hfun]
      exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hw)
    | succ m =>
      have hfun : TrR (m + 1) = fun x =>
          (1 + ∑ s : Fin (m + 1), ((m + 1).choose s.1 : ℝ) * TrR s.1 x) / (x - 1) := by
        ext x; rw [TrR]
      rw [hfun]
      refine ContinuousAt.div ?_ (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hw)
      refine continuousAt_const.add ?_
      exact tendsto_finset_sum _ fun s _ => (continuousAt_const.mul (ih s.1 s.2)).tendsto

noncomputable def harm1R (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, u ^ j / (j : ℝ)

noncomputable def harm2R (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, u ^ j / ((j : ℝ) ^ 2)

lemma harm1R_eq_cast (k : ℕ) (u : ℚ) : harm1R k (u : ℝ) = (harm1 k u : ℝ) := by
  unfold harm1R harm1; push_cast; rfl

lemma harm2R_eq_cast (k : ℕ) (u : ℚ) : harm2R k (u : ℝ) = (harm2 k u : ℝ) := by
  unfold harm2R harm2; push_cast; rfl

lemma continuous_harm1R (k : ℕ) : Continuous (harm1R k) := by
  unfold harm1R
  exact continuous_finset_sum _ fun j _ => (continuous_pow j).div_const _

lemma continuous_harm2R (k : ℕ) : Continuous (harm2R k) := by
  unfold harm2R
  exact continuous_finset_sum _ fun j _ => (continuous_pow j).div_const _

lemma summable_pow_mul_inv_pow (r : ℕ) {w : ℝ} (hw : 1 < |w|) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ r) * w ^ (-(n + 1 : ℤ))) := by
  have hw_pos : 0 < |w| := lt_trans zero_lt_one hw
  have hinv_lt : |w|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
  have hinv_pos : 0 < |w|⁻¹ := inv_pos.mpr hw_pos
  set ρ : ℝ := (1 + |w|⁻¹) / 2 with hρ_def
  have hρ_lt : ρ < 1 := by rw [hρ_def]; linarith
  have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith
  have hratio_lt : |w|⁻¹ / ρ < 1 := (div_lt_one hρ_pos).mpr (by rw [hρ_def]; linarith)
  have htend : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ r) * (|w|⁻¹ / ρ) ^ (n + 1)) atTop (nhds 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one r (show 0 ≤ |w|⁻¹ / ρ by positivity) hratio_lt
    have h2 := h1.comp (tendsto_add_atTop_nat 1)
    exact h2.congr fun n => by simp [Nat.cast_add, Nat.cast_one]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => ρ ^ (n + 1)) ?_ ?_
  · exact (summable_geometric_of_lt_one (le_of_lt hρ_pos) hρ_lt).comp_injective (add_left_injective 1)
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : ‖((n + 1 : ℝ) ^ r) * w ^ (-(n + 1 : ℤ))‖ = ((n + 1 : ℝ) ^ r) * (|w|⁻¹) ^ (n + 1) := by
      have hz : w ^ (-((n : ℤ) + 1)) = (w ^ ((n + 1 : ℕ)))⁻¹ := by
        rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
      rw [hz, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
        norm_inv, norm_pow, Real.norm_eq_abs, ← inv_pow]
    rw [h1]
    have hle := le_of_lt (hN n hn)
    have hrewrite : ((n + 1 : ℝ) ^ r) * (|w|⁻¹) ^ (n + 1) =
        (((n + 1 : ℝ) ^ r) * (|w|⁻¹ / ρ) ^ (n + 1)) * ρ ^ (n + 1) := by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt hρ_pos))]
    rw [hrewrite]
    exact mul_le_of_le_one_left (pow_nonneg (le_of_lt hρ_pos) _) hle

/-- **Lemma 2.2**: For `1 < |w|`, `∑_{n=0}^∞ (n + 1)^r w^{-(n+1)} = TrR r w`. -/
theorem hasSum_TrR (r : ℕ) {w : ℝ} (hw : 1 < |w|) :
    HasSum (fun n : ℕ => ((n + 1 : ℝ) ^ r) * w ^ (-(n + 1 : ℤ))) (TrR r w) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h, abs_zero] at hw; linarith
  have hw1_ne : w - 1 ≠ 0 := fun h => by
    have : w = 1 := sub_eq_zero.mp h; rw [this, abs_one] at hw; linarith
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero =>
      simp only [pow_zero, one_mul, TrR]
      have hgeom := hasSum_geometric_of_norm_lt_one (show ‖w⁻¹‖ < 1 by
        rw [norm_inv, Real.norm_eq_abs]; exact inv_lt_one_of_one_lt₀ hw)
      convert hgeom.mul_left w⁻¹ using 1
      · ext n
        have : w ^ (-((n : ℤ) + 1)) = (w ^ ((n + 1 : ℕ)))⁻¹ := by
          rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
        rw [this, ← inv_pow, pow_succ']
      · field_simp [hw_ne, hw1_ne]
    | succ m =>
      have hsum_m1 := summable_pow_mul_inv_pow (m + 1) hw
      set S := ∑' n : ℕ, ((n + 1 : ℝ) ^ (m + 1)) * w ^ (-(n + 1 : ℤ))
      have hS : HasSum (fun n : ℕ => ((n + 1 : ℝ) ^ (m + 1)) * w ^ (-(n + 1 : ℤ))) S := hsum_m1.hasSum
      have hwS := hS.mul_left w
      have hpeel : HasSum (fun n : ℕ => ((n + 2 : ℝ) ^ (m + 1)) * w ^ (-(n + 1 : ℤ))) (w * S - 1) := by
        have hshift := (hasSum_nat_add_iff' 1).mpr hwS
        have hterm0 : w * ((((0 : ℕ) : ℝ) + 1) ^ (m + 1) * w ^ (-(((0 : ℕ) : ℤ) + 1))) = 1 := by
          simp [hw_ne]
        rw [Finset.sum_range_one, hterm0] at hshift
        convert hshift using 1
        ext n
        have hexp : w * w ^ (-(((n + 1 : ℕ) : ℤ) + 1)) = w ^ (-((n : ℤ) + 1)) := by
          rw [show -(((n + 1 : ℕ) : ℤ) + 1) = -(1 : ℤ) + -((n : ℤ) + 1) by omega,
            zpow_add₀ hw_ne, ← mul_assoc, zpow_neg_one, mul_inv_cancel₀ hw_ne, one_mul]
        calc ((n + 2 : ℝ) ^ (m + 1)) * w ^ (-(n + 1 : ℤ))
            = (((n + 1 : ℕ) + 1 : ℝ) ^ (m + 1)) * (w * w ^ (-(((n + 1 : ℕ) : ℤ) + 1))) := by
              rw [hexp]; push_cast; ring
          _ = w * ((((n + 1 : ℕ) + 1 : ℝ) ^ (m + 1)) * w ^ (-(((n + 1 : ℕ) : ℤ) + 1))) := by ring
      have hbinom : HasSum (fun n : ℕ => ((n + 2 : ℝ) ^ (m + 1)) * w ^ (-(n + 1 : ℤ)))
          (S + ∑ s : Fin (m + 1), ((m + 1).choose s.1 : ℝ) * TrR s.1 w) := by
        have hsum_fin : HasSum (fun n : ℕ =>
            ∑ s ∈ Finset.range (m + 2),
              ((m + 1).choose s : ℝ) * (((n + 1 : ℝ) ^ s) * w ^ (-(n + 1 : ℤ))))
            (∑ s ∈ Finset.range (m + 2),
              ((m + 1).choose s : ℝ) * (if h : s < m + 1 then TrR s w else S)) := by
          refine hasSum_sum fun s hs => ?_
          have hs_le : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          by_cases hlt : s < m + 1
          · simp only [hlt, ↓reduceDIte]; exact (ih s hlt).mul_left _
          · have hseq : s = m + 1 := by omega
            subst hseq; simp only [lt_self_iff_false, ↓reduceDIte]; exact hS.mul_left _
        convert hsum_fin using 1
        · ext n
          rw [show (n + 2 : ℝ) = (n + 1 : ℝ) + 1 by ring, add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        · rw [Finset.sum_range_succ]
          simp only [lt_self_iff_false, ↓reduceDIte, Nat.choose_self, Nat.cast_one, one_mul]
          rw [add_comm]; congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun s _ => by simp [s.2]
      have heq := hpeel.unique hbinom
      have hS_eq : S = TrR (m + 1) w := by rw [TrR, eq_div_iff hw1_ne]; linarith
      rwa [hS_eq] at hS

/-- Shifted logarithmic series: `∑_{n=0}^∞ w^{-(n+1)} / (n + 1 + k) = w^k (-log(1 - w⁻¹) - harm1R k w⁻¹)`. -/
lemma hasSum_shifted_log {w : ℝ} (hw : 1 < |w|) (k : ℕ) :
    HasSum (fun n : ℕ => w ^ (-(n + 1 : ℤ)) / ((n + 1 + k : ℕ) : ℝ))
      (w ^ k * (-Real.log (1 - w⁻¹) - harm1R k w⁻¹)) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h, abs_zero] at hw; linarith
  have hinv_lt : |w⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hlog : HasSum (fun n : ℕ => (w⁻¹) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - w⁻¹)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hinv_lt
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hshift := (hasSum_nat_add_iff' k).mpr hlog
  have hsum_eq : ∑ j ∈ Finset.range k, (w⁻¹) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) = harm1R k w⁻¹ := by
    unfold harm1R
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hsum_eq] at hshift
  convert hshift.mul_left (w ^ k) using 1
  ext n
  have hexp : w ^ k * (w⁻¹) ^ (n + k + 1) = w ^ (-(n + 1 : ℤ)) := by
    rw [inv_pow, ← zpow_natCast w k, ← zpow_natCast w (n + k + 1), ← zpow_neg,
      ← zpow_add₀ hw_ne]
    congr 1; push_cast; ring
  rw [mul_div_assoc', hexp]
  congr 2; omega

/-- Shifted dilogarithmic series: `∑_{n=0}^∞ w^{-(n+1)} / (n + 1 + k)^2 = w^k (dilog(w⁻¹) - harm2R k w⁻¹)`. -/
lemma hasSum_shifted_dilog {w : ℝ} (hw : 1 < |w|) (k : ℕ) :
    HasSum (fun n : ℕ => w ^ (-(n + 1 : ℤ)) / (((n + 1 + k : ℕ) : ℝ) ^ 2))
      (w ^ k * (dilog (w⁻¹) - harm2R k w⁻¹)) := by
  have hw_ne : w ≠ 0 := fun h => by rw [h, abs_zero] at hw; linarith
  have hinv_lt : |w⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hw
  have hsumm : Summable (fun n : ℕ => (w⁻¹) ^ (n + 1) / (((n : ℝ) + 1) ^ 2)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => |w⁻¹| ^ (n + 1)) ?_ fun n => ?_
    · exact (summable_geometric_of_lt_one (abs_nonneg _) hinv_lt).comp_injective (add_left_injective 1)
    · rw [norm_div, norm_pow, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_self (pow_nonneg (abs_nonneg _) _) hn1
  have hdil : HasSum (fun n : ℕ => (w⁻¹) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ 2)) (dilog (w⁻¹)) := by
    simpa [dilog, Nat.cast_add, Nat.cast_one] using hsumm.hasSum
  have hshift := (hasSum_nat_add_iff' k).mpr hdil
  have hsum_eq : ∑ j ∈ Finset.range k, (w⁻¹) ^ (j + 1) / (((j + 1 : ℕ) : ℝ) ^ 2) = harm2R k w⁻¹ := by
    unfold harm2R
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [hsum_eq] at hshift
  convert hshift.mul_left (w ^ k) using 1
  ext n
  have hexp : w ^ k * (w⁻¹) ^ (n + k + 1) = w ^ (-(n + 1 : ℤ)) := by
    rw [inv_pow, ← zpow_natCast w k, ← zpow_natCast w (n + k + 1), ← zpow_neg,
      ← zpow_add₀ hw_ne]
    congr 1; push_cast; ring
  rw [mul_div_assoc', hexp]
  congr 2; push_cast; ring

/-- Continuity of `dilog` on `[-1, 1]` by dominated convergence against `1 / (n + 1)^2`. -/
lemma continuousOn_dilog_Icc : ContinuousOn dilog (Icc (-1 : ℝ) 1) := by
  intro x hx
  have hbound : Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have h2 := h.comp_injective (add_left_injective 1)
    exact h2.congr fun n => by simp [one_div, Nat.cast_add, Nat.cast_one]
  have hcont : ∀ n : ℕ, ContinuousOn (fun y : ℝ => y ^ (n + 1) / (((n : ℝ) + 1) ^ 2)) (Icc (-1) 1) :=
    fun n => ((continuous_pow (n + 1)).div_const _).continuousOn
  have hnorm : ∀ n : ℕ, ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖y ^ (n + 1) / (((n : ℝ) + 1) ^ 2)‖ ≤ 1 / (((n : ℝ) + 1) ^ 2) := by
    intro n y hy
    rw [norm_div, norm_pow, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hy1 : |y| ≤ 1 := abs_le.mpr hy
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hy1) (by positivity)
  exact (continuousOn_tsum hcont hbound hnorm) x hx

/-- The expanded algebraic expression for `S_w(P)` (eq. 2.10), valid for all real `w` with `w ≠ 0, 1`. -/
noncomputable def SwExpanded (q : ℕ) (b d : ℤ) (w : ℝ) (P : Polynomial ℚ) : ℝ :=
  (∑ k ∈ Finset.range (paramA q + 1),
      (cCoeff q k : ℝ) * ((P.eval (-(k : ℚ)) : ℚ) : ℝ) * w ^ k *
        ((b : ℝ) * Real.log (1 - w⁻¹) + (d : ℝ) * dilog (w⁻¹) +
          (b : ℝ) * harm1R k w⁻¹ - (d : ℝ) * harm2R k w⁻¹)) -
    (b : ℝ) * (∑ r ∈ Finset.range ((quotPoly q P).natDegree + 1),
      ((quotPoly q P).coeff r : ℝ) * TrR r w) -
    (d : ℝ) * (∑ r ∈ Finset.Icc 1 (quotPoly q P).natDegree,
      (r : ℝ) * ((quotPoly q P).coeff r : ℝ) * TrR (r - 1) w)

/-- When the linear relation `a + b log(1 - 1/z) + d dilog(1/z) = 0` holds, `SwExpanded = Lq`. -/
lemma SwExpanded_eq_Lq (q : ℕ) (z a b d : ℤ) (P : Polynomial ℚ)
    (hrel : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) + (d : ℝ) * dilog (1 / (z : ℝ)) = 0) :
    SwExpanded q b d (z : ℝ) P = (Lq q z a b d P : ℝ) := by
  have hsub : (b : ℝ) * Real.log (1 - (z : ℝ)⁻¹) + (d : ℝ) * dilog ((z : ℝ)⁻¹) = -(a : ℝ) := by
    rw [one_div] at hrel; linarith
  unfold SwExpanded Lq LqPole LqPoly
  push_cast
  have h1 : ∑ k ∈ Finset.range (paramA q + 1),
      (cCoeff q k : ℝ) * ((P.eval (-(k : ℚ)) : ℚ) : ℝ) * (z : ℝ) ^ k *
        ((b : ℝ) * Real.log (1 - (z : ℝ)⁻¹) + (d : ℝ) * dilog ((z : ℝ)⁻¹) +
          (b : ℝ) * harm1R k (z : ℝ)⁻¹ - (d : ℝ) * harm2R k (z : ℝ)⁻¹) =
      ∑ k ∈ Finset.range (paramA q + 1),
        (cCoeff q k : ℝ) * ((P.eval (-(k : ℚ)) : ℚ) : ℝ) * (z : ℝ) ^ k *
          (-(a : ℝ) + (b : ℝ) * (harm1 k (z : ℚ)⁻¹ : ℝ) - (d : ℝ) * (harm2 k (z : ℚ)⁻¹ : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hsub, ← harm1R_eq_cast, ← harm2R_eq_cast]
    simp
  have h2 : ∑ r ∈ Finset.range ((quotPoly q P).natDegree + 1),
      ((quotPoly q P).coeff r : ℝ) * TrR r (z : ℝ) =
      ∑ r ∈ Finset.range ((quotPoly q P).natDegree + 1),
        ((quotPoly q P).coeff r : ℝ) * (Tr r (z : ℚ) : ℝ) := by
    refine Finset.sum_congr rfl fun r _ => by rw [show (z : ℝ) = ((z : ℚ) : ℝ) by simp, TrR_eq_Tr_cast]
  have h3 : ∑ r ∈ Finset.Icc 1 (quotPoly q P).natDegree,
      (r : ℝ) * ((quotPoly q P).coeff r : ℝ) * TrR (r - 1) (z : ℝ) =
      ∑ r ∈ Finset.Icc 1 (quotPoly q P).natDegree,
        (r : ℝ) * ((quotPoly q P).coeff r : ℝ) * (Tr (r - 1) (z : ℚ) : ℝ) := by
    refine Finset.sum_congr rfl fun r _ => by rw [show (z : ℝ) = ((z : ℚ) : ℝ) by simp, TrR_eq_Tr_cast]
  rw [h1, h2, h3]
  ring

/-- `SwExpanded q b d (-x) P → SwExpanded q b d (-1) P` as `x → 1⁺`. -/
lemma tendsto_SwExpanded_neg_one (q : ℕ) (b d : ℤ) (P : Polynomial ℚ) :
    Tendsto (fun x : ℝ => SwExpanded q b d (-x) P) (𝓝[>] 1) (nhds (SwExpanded q b d (-1) P)) := by
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] 1) (𝓝 (-1 : ℝ)) :=
    (continuous_neg.tendsto 1).mono_left nhdsWithin_le_nhds
  have hinv_tend : Tendsto (fun x : ℝ => (-x)⁻¹) (𝓝[>] 1) (𝓝 ((-1 : ℝ)⁻¹)) :=
    (continuousAt_inv₀ (by norm_num : (-1 : ℝ) ≠ 0)).tendsto.comp hneg
  have hinv_tend' : Tendsto (fun x : ℝ => (-x)⁻¹) (𝓝[>] 1) (𝓝 (-1 : ℝ)) := by
    simpa using hinv_tend
  have hinv_mem : ∀ᶠ x in 𝓝[>] (1 : ℝ), (-x)⁻¹ ∈ Icc (-1 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have h1 : -1 ≤ (-x)⁻¹ := by
      rw [inv_neg, neg_le_neg_iff]
      exact inv_le_one_of_one_le₀ (le_of_lt hx1)
    have h2 : (-x)⁻¹ ≤ 1 := by
      have : (-x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      linarith
    exact ⟨h1, h2⟩
  have hdil_tend : Tendsto (fun x : ℝ => dilog ((-x)⁻¹)) (𝓝[>] 1) (𝓝 (dilog ((-1 : ℝ)⁻¹))) := by
    have hc := continuousOn_dilog_Icc (-1) ⟨le_refl _, by norm_num⟩
    have h : Tendsto (fun x : ℝ => dilog ((-x)⁻¹)) (𝓝[>] 1) (𝓝 (dilog (-1))) :=
      hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tend' hinv_mem)
    simpa using h
  have hlog_tend : Tendsto (fun x : ℝ => Real.log (1 - (-x)⁻¹)) (𝓝[>] 1) (𝓝 (Real.log (1 - (-1 : ℝ)⁻¹))) := by
    have hsub : Tendsto (fun x : ℝ => 1 - (-x)⁻¹) (𝓝[>] 1) (𝓝 (1 - (-1 : ℝ)⁻¹)) :=
      tendsto_const_nhds.sub hinv_tend
    exact (Real.continuousAt_log (by norm_num)).tendsto.comp hsub
  unfold SwExpanded
  refine Tendsto.sub (Tendsto.sub ?_ ?_) ?_
  · refine tendsto_finset_sum _ fun k _ => ?_
    refine Tendsto.mul (Tendsto.mul tendsto_const_nhds (hneg.pow k)) ?_
    have hh1 : Tendsto (fun x : ℝ => harm1R k (-x)⁻¹) (𝓝[>] 1) (𝓝 (harm1R k (-1 : ℝ)⁻¹)) :=
      (continuous_harm1R k).continuousAt.tendsto.comp hinv_tend
    have hh2 : Tendsto (fun x : ℝ => harm2R k (-x)⁻¹) (𝓝[>] 1) (𝓝 (harm2R k (-1 : ℝ)⁻¹)) :=
      (continuous_harm2R k).continuousAt.tendsto.comp hinv_tend
    exact (((tendsto_const_nhds.mul hlog_tend).add (tendsto_const_nhds.mul hdil_tend)).add
      (tendsto_const_nhds.mul hh1)).sub (tendsto_const_nhds.mul hh2)
  · refine tendsto_const_nhds.mul (tendsto_finset_sum _ fun r _ => ?_)
    exact tendsto_const_nhds.mul ((continuousAt_TrR r (by norm_num)).tendsto.comp hneg)
  · refine tendsto_const_nhds.mul (tendsto_finset_sum _ fun r _ => ?_)
    exact tendsto_const_nhds.mul ((continuousAt_TrR (r - 1) (by norm_num)).tendsto.comp hneg)

/-- Series identity (eq. 2.10): for `1 < |w|`, the series
`∑_{n=0}^∞ (-b (P R_q)(n+1) - d (P R_q)'(n+1)) w^{-(n+1)}` converges to `(SwExpanded q b d w P : ℂ)`. -/
theorem hasSum_Sw (q : ℕ) (b d : ℤ) {w : ℝ} (hw : 1 < |w|) (P : Polynomial ℚ) :
    HasSum
      (fun n : ℕ =>
        (-(b : ℂ) * (evalC P ((n + 1 : ℕ) : ℂ) * RqC q ((n + 1 : ℕ) : ℂ)) -
          (d : ℂ) * deriv (fun z => evalC P z * RqC q z) ((n + 1 : ℕ) : ℂ)) *
          (w : ℂ) ^ (-(n + 1 : ℤ)))
      (SwExpanded q b d w P : ℂ) := by
  have hterm : ∀ n : ℕ,
      (-(b : ℂ) * (evalC P ((n + 1 : ℕ) : ℂ) * RqC q ((n + 1 : ℕ) : ℂ)) -
        (d : ℂ) * deriv (fun z => evalC P z * RqC q z) ((n + 1 : ℕ) : ℂ)) *
        (w : ℂ) ^ (-(n + 1 : ℤ)) =
      (((∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℝ) * ((P.eval (-(k : ℚ)) : ℚ) : ℝ) *
            (-(b : ℝ) * (w ^ (-(n + 1 : ℤ)) / ((n + 1 + k : ℕ) : ℝ)) +
              (d : ℝ) * (w ^ (-(n + 1 : ℤ)) / (((n + 1 + k : ℕ) : ℝ) ^ 2)))) -
        (b : ℝ) * (∑ r ∈ Finset.range ((quotPoly q P).natDegree + 1),
          ((quotPoly q P).coeff r : ℝ) * (((n + 1 : ℝ) ^ r) * w ^ (-(n + 1 : ℤ)))) -
        (d : ℝ) * (∑ r ∈ Finset.Icc 1 (quotPoly q P).natDegree,
          (r : ℝ) * ((quotPoly q P).coeff r : ℝ) * (((n + 1 : ℝ) ^ (r - 1)) * w ^ (-(n + 1 : ℤ))))) : ℝ) := by
    intro n
    have ht : ∀ k ∈ Finset.range (paramA q + 1), ((n + 1 : ℕ) : ℂ) + (k : ℂ) ≠ 0 := by
      intro k _ h0
      have hre : (((n + 1 : ℕ) : ℂ) + (k : ℂ)).re = 0 := by rw [h0]; simp
      simp only [add_re, natCast_re, one_re, Nat.cast_add, Nat.cast_one] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
    rw [partial_frac_RqC q P ht, (hasDerivAt_mul_RqC q P ht).deriv,
      evalC_eq_sum (quotPoly q P), evalC_derivative_eq_sum (quotPoly q P)]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, sub_mul, add_mul,
      mul_sub, mul_add]
    have hs1 : ∑ x ∈ Finset.range (paramA q + 1),
        (cCoeff q x : ℂ) * ((P.eval (-(x : ℚ)) : ℚ) : ℂ) *
          (-(b : ℂ) * ((w : ℂ) ^ (-(n + 1 : ℤ)) / ((n : ℂ) + 1 + (x : ℂ)))) =
        ∑ x ∈ Finset.range (paramA q + 1),
          -(b : ℂ) * ((cCoeff q x : ℂ) * ((P.eval (-(x : ℚ)) : ℚ) : ℂ) / ((n : ℂ) + 1 + (x : ℂ))) *
            (w : ℂ) ^ (-(n + 1 : ℤ)) :=
      Finset.sum_congr rfl fun x _ => by ring
    have hs2 : ∑ x ∈ Finset.range (paramA q + 1),
        (cCoeff q x : ℂ) * ((P.eval (-(x : ℚ)) : ℚ) : ℂ) *
          ((d : ℂ) * ((w : ℂ) ^ (-(n + 1 : ℤ)) / ((n : ℂ) + 1 + (x : ℂ)) ^ 2)) =
        ∑ x ∈ Finset.range (paramA q + 1),
          (d : ℂ) * ((cCoeff q x : ℂ) * ((P.eval (-(x : ℚ)) : ℚ) : ℂ) / ((n : ℂ) + 1 + (x : ℂ)) ^ 2) *
            (w : ℂ) ^ (-(n + 1 : ℤ)) :=
      Finset.sum_congr rfl fun x _ => by ring
    have hs3 : ∑ x ∈ Finset.range ((quotPoly q P).natDegree + 1),
        (b : ℂ) * (((quotPoly q P).coeff x : ℂ) * (((n : ℂ) + 1) ^ x * (w : ℂ) ^ (-(n + 1 : ℤ)))) =
        ∑ x ∈ Finset.range ((quotPoly q P).natDegree + 1),
          (b : ℂ) * (((quotPoly q P).coeff x : ℂ) * ((n : ℂ) + 1) ^ x) * (w : ℂ) ^ (-(n + 1 : ℤ)) :=
      Finset.sum_congr rfl fun x _ => by ring
    have hs4 : ∑ x ∈ Finset.Icc 1 (quotPoly q P).natDegree,
        (d : ℂ) * ((x : ℂ) * ((quotPoly q P).coeff x : ℂ) * (((n : ℂ) + 1) ^ (x - 1) * (w : ℂ) ^ (-(n + 1 : ℤ)))) =
        ∑ x ∈ Finset.Icc 1 (quotPoly q P).natDegree,
          (d : ℂ) * ((x : ℂ) * ((quotPoly q P).coeff x : ℂ) * ((n : ℂ) + 1) ^ (x - 1)) * (w : ℂ) ^ (-(n + 1 : ℤ)) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hs1, hs2, hs3, hs4]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  suffices hR : HasSum (fun n : ℕ =>
      (∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℝ) * ((P.eval (-(k : ℚ)) : ℚ) : ℝ) *
            (-(b : ℝ) * (w ^ (-(n + 1 : ℤ)) / ((n + 1 + k : ℕ) : ℝ)) +
              (d : ℝ) * (w ^ (-(n + 1 : ℤ)) / (((n + 1 + k : ℕ) : ℝ) ^ 2)))) -
        (b : ℝ) * (∑ r ∈ Finset.range ((quotPoly q P).natDegree + 1),
          ((quotPoly q P).coeff r : ℝ) * (((n + 1 : ℝ) ^ r) * w ^ (-(n + 1 : ℤ)))) -
        (d : ℝ) * (∑ r ∈ Finset.Icc 1 (quotPoly q P).natDegree,
          (r : ℝ) * ((quotPoly q P).coeff r : ℝ) * (((n + 1 : ℝ) ^ (r - 1)) * w ^ (-(n + 1 : ℤ)))))
      (SwExpanded q b d w P) by
    have hC := hR.map Complex.ofRealCLM Complex.continuous_ofReal
    exact hC.congr_fun fun n => hterm n
  unfold SwExpanded
  refine HasSum.sub (HasSum.sub ?_ ?_) ?_
  · refine hasSum_sum fun k _ => ?_
    have h1 := (hasSum_shifted_log hw k).mul_left (-(b : ℝ))
    have h2 := (hasSum_shifted_dilog hw k).mul_left (d : ℝ)
    have h12 := (h1.add h2).mul_left ((cCoeff q k : ℝ) * ((P.eval (-(k : ℚ)) : ℚ) : ℝ))
    convert h12 using 1
    ring
  · refine (hasSum_sum fun r _ => (hasSum_TrR r hw).mul_left _).mul_left (b : ℝ)
  · refine (hasSum_sum fun r _ => (hasSum_TrR (r - 1) hw).mul_left _).mul_left (d : ℝ)

/-! ### Section 2.3: Uniform Trigonometric Bounds (Lemma 2.3) -/

/-- Exact identity `‖sin(z)‖² = sin(Re z)² + sinh(Im z)²`. -/
lemma norm_sq_sin (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have h := Complex.sin_add_mul_I z.re z.im
  rw [Complex.re_add_im] at h
  rw [h, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul,
    add_im, mul_im, mul_one, zero_add, add_zero]
  have hch : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq z.im; linarith
  have hcs : Real.cos z.re ^ 2 = 1 - Real.sin z.re ^ 2 := by
    have := Real.sin_sq_add_cos_sq z.re; linarith
  nlinarith [hch, hcs]

/-- Exact identity `‖cos(z)‖² = cos(Re z)² + sinh(Im z)²`. -/
lemma norm_sq_cos (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have h := Complex.cos_add_mul_I z.re z.im
  rw [Complex.re_add_im] at h
  rw [h, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Complex.normSq_apply]
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im, zero_mul,
    sub_im, mul_im, mul_one, zero_add, add_zero]
  have hch : Real.cosh z.im ^ 2 = 1 + Real.sinh z.im ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq z.im; linarith
  have hcs : Real.sin z.re ^ 2 = 1 - Real.cos z.re ^ 2 := by
    have := Real.sin_sq_add_cos_sq z.re; linarith
  nlinarith [hch, hcs]

lemma norm_sin_pi_ge_abs_sinh (t : ℂ) :
    |Real.sinh (Real.pi * t.im)| ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 =
      Real.sin (Real.pi * t.re) ^ 2 + Real.sinh (Real.pi * t.im) ^ 2 := by
    have := norm_sq_sin ((Real.pi : ℂ) * t)
    simpa [mul_re, mul_im] using this
  have h2 : |Real.sinh (Real.pi * t.im)| ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 := by
    rw [sq_abs, h1]; linarith [sq_nonneg (Real.sin (Real.pi * t.re))]
  nlinarith [abs_nonneg (Real.sinh (Real.pi * t.im)), norm_nonneg (Complex.sin ((Real.pi : ℂ) * t))]

lemma norm_sin_pi_ge_abs_sin (t : ℂ) :
    |Real.sin (Real.pi * t.re)| ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 =
      Real.sin (Real.pi * t.re) ^ 2 + Real.sinh (Real.pi * t.im) ^ 2 := by
    have := norm_sq_sin ((Real.pi : ℂ) * t)
    simpa [mul_re, mul_im] using this
  have h2 : |Real.sin (Real.pi * t.re)| ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 := by
    rw [sq_abs, h1]; linarith [sq_nonneg (Real.sinh (Real.pi * t.im))]
  nlinarith [abs_nonneg (Real.sin (Real.pi * t.re)), norm_nonneg (Complex.sin ((Real.pi : ℂ) * t))]

lemma norm_cos_pi_le_cosh (t : ℂ) :
    ‖Complex.cos ((Real.pi : ℂ) * t)‖ ≤ Real.cosh (Real.pi * t.im) := by
  have h1 : ‖Complex.cos ((Real.pi : ℂ) * t)‖ ^ 2 =
      Real.cos (Real.pi * t.re) ^ 2 + Real.sinh (Real.pi * t.im) ^ 2 := by
    have := norm_sq_cos ((Real.pi : ℂ) * t)
    simpa [mul_re, mul_im] using this
  have hch : Real.cosh (Real.pi * t.im) ^ 2 = 1 + Real.sinh (Real.pi * t.im) ^ 2 := by
    have := Real.cosh_sq_sub_sinh_sq (Real.pi * t.im); linarith
  have hcos : Real.cos (Real.pi * t.re) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have h2 : ‖Complex.cos ((Real.pi : ℂ) * t)‖ ^ 2 ≤ Real.cosh (Real.pi * t.im) ^ 2 := by linarith
  nlinarith [norm_nonneg (Complex.cos ((Real.pi : ℂ) * t)), Real.cosh_pos (Real.pi * t.im)]

private lemma abs_sinh_eq_sinh_abs (x : ℝ) : |Real.sinh x| = Real.sinh |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg]
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [abs_of_nonpos hx, Real.sinh_neg, abs_of_nonpos]
    rw [Real.sinh_eq]
    have : Real.exp x ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- **Lemma 2.3(3)**: Along every vertical line `Re(t) = N + 1/2` (`N : ℤ`),
`‖sin(π t)‖ = cosh(π Im t) ≥ (1/2) exp(π |Im t|)` and `‖cot(π t)‖ ≤ 1`. -/
lemma trig_bounds_vertical (N : ℤ) (y : ℝ) :
    let t : ℂ := ((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I
    ‖Complex.sin ((Real.pi : ℂ) * t)‖ = Real.cosh (Real.pi * y) ∧
    (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ∧
    ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 1 := by
  intro t
  have hre : t.re = (N : ℝ) + 1 / 2 := by simp [t]
  have him : t.im = y := by simp [t]
  have hsin_re : Real.sin (Real.pi * ((N : ℝ) + 1 / 2)) ^ 2 = 1 := by
    have h1 : Real.pi * ((N : ℝ) + 1 / 2) = Real.pi / 2 + (N : ℝ) * Real.pi := by ring
    rw [h1, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one, ← zpow_natCast,
      ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  have hnorm_sq : ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 = Real.cosh (Real.pi * y) ^ 2 := by
    have h := norm_sq_sin ((Real.pi : ℂ) * t)
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im, zero_add, add_zero, hre, him] at h
    rw [h, hsin_re]
    have := Real.cosh_sq_sub_sinh_sq (Real.pi * y); linarith
  have hnorm : ‖Complex.sin ((Real.pi : ℂ) * t)‖ = Real.cosh (Real.pi * y) := by
    have hch_pos := Real.cosh_pos (Real.pi * y)
    have hsn_nn := norm_nonneg (Complex.sin ((Real.pi : ℂ) * t))
    nlinarith
  refine ⟨hnorm, ?_, ?_⟩
  · rw [hnorm]
    have h1 : Real.cosh (Real.pi * y) = Real.cosh (Real.pi * |y|) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, Real.cosh_neg]
    rw [h1, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |y|))]
  · rw [norm_div, hnorm]
    have hcos := norm_cos_pi_le_cosh t
    rw [him] at hcos
    exact (div_le_one (Real.cosh_pos (Real.pi * y))).mpr hcos

/-- **Lemma 2.3(1)**: Uniform bounds on `‖sin(π t)‖ ≥ 1` and `‖cot(π t)‖ ≤ 2` along `γ_+`. -/
lemma trig_bounds_gamma_plus_horiz {x y : ℝ} (hy : |y| = 1 / 2) :
    let t : ℂ := (x : ℂ) + (y : ℂ) * I
    1 ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ∧
    ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 2 := by
  intro t
  have him : t.im = y := by simp [t]
  have hsinh : 1 ≤ |Real.sinh (Real.pi * y)| := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpy : 3 / 2 ≤ Real.pi * |y| := by rw [hy]; linarith
    have habs : |Real.sinh (Real.pi * y)| = Real.sinh (Real.pi * |y|) := by
      rw [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos Real.pi_pos]
    rw [habs, Real.sinh_eq]
    have hexp : (3 : ℝ) ≤ Real.exp (Real.pi * |y|) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ Real.pi * |y| by linarith) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    have hexp_neg : Real.exp (-(Real.pi * |y|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hsin : 1 ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
    have := norm_sin_pi_ge_abs_sinh t
    rw [him] at this; linarith
  refine ⟨hsin, ?_⟩
  rw [norm_div]
  have hcos := norm_cos_pi_le_cosh t
  rw [him] at hcos
  have hch_le : Real.cosh (Real.pi * y) ≤ 2 * |Real.sinh (Real.pi * y)| := by
    have hch2 : Real.cosh (Real.pi * y) ^ 2 = 1 + |Real.sinh (Real.pi * y)| ^ 2 := by
      rw [sq_abs]; have := Real.cosh_sq_sub_sinh_sq (Real.pi * y); linarith
    nlinarith [Real.cosh_pos (Real.pi * y)]
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by linarith
  rw [div_le_iff₀ hsin_pos]
  have hge := norm_sin_pi_ge_abs_sinh t
  rw [him] at hge
  linarith

/-- **Lemma 2.3(2)**: Uniform exponential decay along `γ_-`:
for `κ > 0`, there exists `K₀ > 0` (independent of `N : ℤ`) such that for all `y : ℝ` and `N : ℤ`,
at `t = (N + 1/2 + κ|y|) + y * I`:
`‖π / sin(π t)‖ ≤ K₀ * exp(-π |y|)` and `‖cot(π t)‖ ≤ K₀`. -/
theorem trig_bounds_gamma_minus {κ : ℝ} (hκ0 : 0 < κ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (N : ℤ) (y : ℝ),
      let t : ℂ := ((N : ℝ) + 1 / 2 + κ * |y| : ℝ) + (y : ℂ) * I
      ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ K₀ * Real.exp (-(Real.pi * |y|)) ∧
      ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ K₀ := by
  set c₁ : ℝ := (1 / 2) * Real.exp (-(Real.pi / (4 * κ))) with hc₁_def
  set c₂ : ℝ := (1 / 2) * (1 - Real.exp (-(Real.pi / (2 * κ)))) with hc₂_def
  have hc₁ : 0 < c₁ := by rw [hc₁_def]; positivity
  have hc₂ : 0 < c₂ := by
    have hpos : 0 < Real.pi / (2 * κ) := by have := Real.pi_pos; positivity
    have h1 : Real.exp (-(Real.pi / (2 * κ))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [hc₂_def]; linarith
  set c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨max (Real.pi / c) (2 / c), by positivity, fun N y => ?_⟩
  intro t
  have hre : t.re = (N : ℝ) + 1 / 2 + κ * |y| := by simp [t]
  have him : t.im = y := by simp [t]
  have hsin_lb : c * Real.exp (Real.pi * |y|) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
    by_cases hy : |y| ≤ 1 / (4 * κ)
    · have harg0 : 0 ≤ Real.pi * (κ * |y|) := by positivity
      have harg_le : Real.pi * (κ * |y|) ≤ Real.pi / 4 := by
        have h1 : κ * |y| ≤ 1 / 4 := by
          have := mul_le_mul_of_nonneg_left hy (le_of_lt hκ0)
          have heq : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp [ne_of_gt hκ0]
          linarith
        nlinarith [Real.pi_pos]
      have hsin_eq : |Real.sin (Real.pi * t.re)| = |Real.cos (Real.pi * (κ * |y|))| := by
        rw [hre]
        have hrew : Real.pi * ((N : ℝ) + 1 / 2 + κ * |y|) =
            (Real.pi / 2 + Real.pi * (κ * |y|)) + (N : ℝ) * Real.pi := by ring
        rw [hrew, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
          one_mul, add_comm (Real.pi / 2), Real.sin_add_pi_div_two]
      have hcos_ge : (1 / 2 : ℝ) ≤ |Real.cos (Real.pi * (κ * |y|))| := by
        have h1 : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi * (κ * |y|)) :=
          Real.strictAntiOn_cos.antitoneOn ⟨harg0, by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
        rw [Real.cos_pi_div_three] at h1
        exact le_trans h1 (le_abs_self _)
      have hexp_le : Real.exp (Real.pi * |y|) ≤ Real.exp (Real.pi / (4 * κ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_left hy (le_of_lt Real.pi_pos)
        calc Real.pi * |y| ≤ Real.pi * (1 / (4 * κ)) := h1
          _ = Real.pi / (4 * κ) := by ring
      have hprod_le : c₁ * Real.exp (Real.pi * |y|) ≤ 1 / 2 := by
        calc c₁ * Real.exp (Real.pi * |y|)
            ≤ (1 / 2) * Real.exp (-(Real.pi / (4 * κ))) * Real.exp (Real.pi / (4 * κ)) := by
              rw [hc₁_def]; gcongr
          _ = 1 / 2 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      have hge := norm_sin_pi_ge_abs_sin t
      rw [hsin_eq] at hge
      calc c * Real.exp (Real.pi * |y|) ≤ c₁ * Real.exp (Real.pi * |y|) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt (Real.exp_pos _))
        _ ≤ 1 / 2 := hprod_le
        _ ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := le_trans hcos_ge hge
    · push Not at hy
      have h2py : Real.pi / (2 * κ) ≤ 2 * (Real.pi * |y|) := by
        have := mul_lt_mul_of_pos_left hy (show 0 < 2 * Real.pi by positivity)
        have heq : 2 * Real.pi * (1 / (4 * κ)) = Real.pi / (2 * κ) := by field_simp [ne_of_gt hκ0]; ring
        linarith
      have hexp_neg : Real.exp (-(2 * (Real.pi * |y|))) ≤ Real.exp (-(Real.pi / (2 * κ))) :=
        Real.exp_le_exp.mpr (by linarith)
      have habs : |Real.sinh (Real.pi * y)| = Real.sinh (Real.pi * |y|) := by
        rw [abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos Real.pi_pos]
      have hsinh_lb : c₂ * Real.exp (Real.pi * |y|) ≤ |Real.sinh (Real.pi * y)| := by
        rw [habs, Real.sinh_eq]
        have hrew : Real.exp (-(Real.pi * |y|)) =
            Real.exp (-(2 * (Real.pi * |y|))) * Real.exp (Real.pi * |y|) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hrew, hc₂_def]
        have hexp_pos := Real.exp_pos (Real.pi * |y|)
        nlinarith
      have hge := norm_sin_pi_ge_abs_sinh t
      rw [him] at hge
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt (Real.exp_pos _)))
        (le_trans hsinh_lb hge)
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * t)‖ :=
    lt_of_lt_of_le (by positivity) hsin_lb
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * t)‖
        ≤ Real.pi / (c * Real.exp (Real.pi * |y|)) :=
          div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hsin_lb
      _ = (Real.pi / c) * Real.exp (-(Real.pi * |y|)) := by
          rw [Real.exp_neg]; field_simp [ne_of_gt hc, ne_of_gt (Real.exp_pos _)]
      _ ≤ max (Real.pi / c) (2 / c) * Real.exp (-(Real.pi * |y|)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
  · rw [norm_div]
    have hcos := norm_cos_pi_le_cosh t
    rw [him] at hcos
    have hch_le : Real.cosh (Real.pi * y) ≤ Real.exp (Real.pi * |y|) := by
      have h1 : Real.cosh (Real.pi * y) = Real.cosh (Real.pi * |y|) := by
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
        · rw [abs_of_nonpos hy0, mul_neg, Real.cosh_neg]
      rw [h1, Real.cosh_eq]
      have hpiy : 0 ≤ Real.pi * |y| := by positivity
      have hle : Real.exp (-(Real.pi * |y|)) ≤ Real.exp (Real.pi * |y|) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    calc ‖Complex.cos ((Real.pi : ℂ) * t)‖ / ‖Complex.sin ((Real.pi : ℂ) * t)‖
        ≤ Real.exp (Real.pi * |y|) / (c * Real.exp (Real.pi * |y|)) :=
          div_le_div₀ (le_of_lt (Real.exp_pos _)) (le_trans hcos hch_le) (by positivity) hsin_lb
      _ = 1 / c := by field_simp [ne_of_gt hc, ne_of_gt (Real.exp_pos _)]
      _ ≤ 2 / c := by apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hc)
      _ ≤ max (Real.pi / c) (2 / c) := le_max_right _ _

end LinearIndependenceLog2Pi2
