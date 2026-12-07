import LinearIndependenceLog2Pi2.HankelDefs
import LinearIndependenceLog2Pi2.ExactOddIntegral
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Local `p`-adic Estimates for `J_q` (Section 4)

This file formalizes Section 4 of the manuscript:
- Binomial-basis transformation `E_q = U H_q Uᵀ` with `det E_q = J_q`,
- Lemma 4.1: Integer-valuedness of `d_{2C-2} Q_{i,j}(t)` and `d_{2C-2}^2 Q'_{i,j}(t)`,
- Lemma 4.2: Entrywise `p`-adic lower bounds on `E_pole` and `E_poly`,
- Proposition 4.3: `(z - 1)`-adic, small-prime, and large-prime (`p > A`) bounds on `v_p(J_q)`,
- Proposition 4.4: Kummer + Schur–Cauchy–Binet `p`-adic bound on `v_p(J_q)` for `√(2C) < p ≤ A`
  and its direct comparison with `ExactOddIntegral.phiOdd (p / A)`.
-/

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Polynomial Matrix

/-! ## Section 1: `p`-adic Valuation Lower-Bound API (`PadicValGe`) -/

/-- `PadicValGe p x k` means `v_p(x) ≥ k` in `ℤ ∪ {∞}` (automatically satisfied when `x = 0`). -/
def PadicValGe (p : ℕ) (x : ℚ) (k : ℤ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

lemma PadicValGe.zero (p : ℕ) (k : ℤ) : PadicValGe p 0 k :=
  Or.inl rfl

lemma PadicValGe.of_le {p : ℕ} {x : ℚ} {k₁ k₂ : ℤ}
    (h : PadicValGe p x k₂) (hle : k₁ ≤ k₂) : PadicValGe p x k₁ :=
  h.imp_right (le_trans hle)

lemma PadicValGe.le_padicValRat {p : ℕ} {x : ℚ} {k : ℤ}
    (h : PadicValGe p x k) (hx : x ≠ 0) : k ≤ padicValRat p x :=
  h.resolve_left hx

lemma PadicValGe.of_intCast (p : ℕ) [Fact p.Prime] (m : ℤ) : PadicValGe p (m : ℚ) 0 := by
  by_cases hm : m = 0
  · subst hm; exact PadicValGe.zero p 0
  · right
    rw [padicValRat.of_int]
    exact Nat.cast_nonneg _

lemma PadicValGe.of_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) : PadicValGe p (n : ℚ) 0 := by
  simpa using PadicValGe.of_intCast p (n : ℤ)

lemma PadicValGe.of_intCast_exact (p : ℕ) [Fact p.Prime] (m : ℤ) :
    PadicValGe p (m : ℚ) (padicValInt p m : ℤ) := by
  by_cases hm : m = 0
  · subst hm; exact PadicValGe.zero p _
  · right
    rw [padicValRat.of_int]

lemma PadicValGe.of_natCast_exact (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PadicValGe p (n : ℚ) (padicValNat p n : ℤ) := by
  by_cases hn : n = 0
  · subst hn; exact PadicValGe.zero p _
  · right
    rw [padicValRat.of_nat]

lemma PadicValGe.neg {p : ℕ} {x : ℚ} {k : ℤ} (h : PadicValGe p x k) :
    PadicValGe p (-x) k := by
  rcases h with rfl | hle
  · simp [PadicValGe.zero]
  · right
    simpa [padicValRat.neg] using hle

lemma PadicValGe.add {p : ℕ} [Fact p.Prime] {x y : ℚ} {k : ℤ}
    (hx : PadicValGe p x k) (hy : PadicValGe p y k) :
    PadicValGe p (x + y) k := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · right; simpa using hx
      · right
        exact le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy)

lemma PadicValGe.sub {p : ℕ} [Fact p.Prime] {x y : ℚ} {k : ℤ}
    (hx : PadicValGe p x k) (hy : PadicValGe p y k) :
    PadicValGe p (x - y) k := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma PadicValGe.mul {p : ℕ} [Fact p.Prime] {x y : ℚ} {k₁ k₂ : ℤ}
    (hx : PadicValGe p x k₁) (hy : PadicValGe p y k₂) :
    PadicValGe p (x * y) (k₁ + k₂) := by
  rcases hx with rfl | hx
  · simp [PadicValGe.zero]
  · rcases hy with rfl | hy
    · simp [PadicValGe.zero]
    · by_cases hx0 : x = 0
      · subst hx0; simp [PadicValGe.zero]
      · by_cases hy0 : y = 0
        · subst hy0; simp [PadicValGe.zero]
        · right
          rw [padicValRat.mul hx0 hy0]
          exact add_le_add hx hy

lemma PadicValGe.div_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {n : ℕ}
    (hx : PadicValGe p x k) (hn : n ≠ 0) :
    PadicValGe p (x / (n : ℚ)) (k - (padicValNat p n : ℤ)) := by
  rcases hx with rfl | hx
  · simp [PadicValGe.zero]
  · by_cases hx0 : x = 0
    · subst hx0; simp [PadicValGe.zero]
    · right
      have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [padicValRat.div hx0 hn', padicValRat.of_nat]
      linarith

lemma PadicValGe.div_int {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℤ}
    (hx : PadicValGe p x k) (hm : m ≠ 0) :
    PadicValGe p (x / (m : ℚ)) (k - (padicValInt p m : ℤ)) := by
  rcases hx with rfl | hx
  · simp [PadicValGe.zero]
  · by_cases hx0 : x = 0
    · subst hx0; simp [PadicValGe.zero]
    · right
      have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [padicValRat.div hx0 hm', padicValRat.of_int]
      linarith

lemma PadicValGe.inv_int {p : ℕ} [Fact p.Prime] {m : ℤ} (_hm : m ≠ 0) :
    PadicValGe p ((m : ℚ)⁻¹) (-(padicValInt p m : ℤ)) := by
  right
  rw [padicValRat.inv, padicValRat.of_int]

lemma PadicValGe.pow {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ}
    (hx : PadicValGe p x k) (n : ℕ) :
    PadicValGe p (x ^ n) ((n : ℤ) * k) := by
  induction n with
  | zero =>
    simpa using PadicValGe.of_intCast p 1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

lemma PadicValGe.sum {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (k : ℤ) (hf : ∀ i ∈ s, PadicValGe p (f i) k) :
    PadicValGe p (∑ i ∈ s, f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PadicValGe.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PadicValGe.prod {ι : Type*} {p : ℕ} [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (k : ι → ℤ) (hf : ∀ i ∈ s, PadicValGe p (f i) (k i)) :
    PadicValGe p (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PadicValGe.of_intCast p 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma PadicValGe.det {n : ℕ} {p : ℕ} [Fact p.Prime] (M : Matrix (Fin n) (Fin n) ℚ) (k : ℤ)
    (h : ∀ σ : Equiv.Perm (Fin n), PadicValGe p (∏ i : Fin n, M (σ i) i) k) :
    PadicValGe p M.det k := by
  rw [Matrix.det_apply]
  refine PadicValGe.sum Finset.univ _ k fun σ _ => ?_
  have hsign : PadicValGe p ((Equiv.Perm.sign σ : ℤ) : ℚ) 0 := PadicValGe.of_intCast p _
  simpa [Units.smul_def, zsmul_eq_mul] using hsign.mul (h σ)

lemma padicValNat_le_log {p n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0) :
    padicValNat p n ≤ Nat.log p n := by
  have hdvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  have hle : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  exact (Nat.le_log_iff_pow_le hp.out.one_lt hn).mpr hle

lemma padicValNat_le_of_dvd {p a b : ℕ} [hp : Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  rcases h with ⟨c, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [padicValNat.mul ha hc]
  exact Nat.le_add_right _ _

lemma padicValNat_lcm_le {p a b k : ℕ} [hp : Fact p.Prime]
    (ha : a ≠ 0) (hb : b ≠ 0) (hka : padicValNat p a ≤ k) (hkb : padicValNat p b ≤ k) :
    padicValNat p (Nat.lcm a b) ≤ k := by
  set va := padicValNat p a
  set vb := padicValNat p b
  have ha_dvd : p ^ va ∣ a := pow_padicValNat_dvd
  have hb_dvd : p ^ vb ∣ b := pow_padicValNat_dvd
  rcases ha_dvd with ⟨a', ha'⟩
  rcases hb_dvd with ⟨b', hb'⟩
  have ha'0 : a' ≠ 0 := by intro h; subst h; simp at ha'; exact ha ha'
  have hb'0 : b' ≠ 0 := by intro h; subst h; simp at hb'; exact hb hb'
  have hva' : padicValNat p a' = 0 := by
    have := congrArg (padicValNat p) ha'
    rw [padicValNat.mul (pow_ne_zero va hp.out.ne_zero) ha'0, padicValNat.prime_pow] at this
    omega
  have hvb' : padicValNat p b' = 0 := by
    have := congrArg (padicValNat p) hb'
    rw [padicValNat.mul (pow_ne_zero vb hp.out.ne_zero) hb'0, padicValNat.prime_pow] at this
    omega
  have hM0 : p ^ k * (a' * b') ≠ 0 :=
    mul_ne_zero (pow_ne_zero k hp.out.ne_zero) (mul_ne_zero ha'0 hb'0)
  have haM : a ∣ p ^ k * (a' * b') := by
    rw [ha']
    exact ⟨p ^ (k - va) * b', by
      have : p ^ va * p ^ (k - va) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hka]
      calc p ^ k * (a' * b') = (p ^ va * p ^ (k - va)) * (a' * b') := by rw [this]
        _ = p ^ va * a' * (p ^ (k - va) * b') := by ring⟩
  have hbM : b ∣ p ^ k * (a' * b') := by
    rw [hb']
    exact ⟨p ^ (k - vb) * a', by
      have : p ^ vb * p ^ (k - vb) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hkb]
      calc p ^ k * (a' * b') = (p ^ vb * p ^ (k - vb)) * (a' * b') := by rw [this]
        _ = p ^ vb * b' * (p ^ (k - vb) * a') := by ring⟩
  have hlcmM : Nat.lcm a b ∣ p ^ k * (a' * b') := Nat.lcm_dvd haM hbM
  have hle := @padicValNat_le_of_dvd p _ _ hp hM0 hlcmM
  rw [padicValNat.mul (pow_ne_zero k hp.out.ne_zero) (mul_ne_zero ha'0 hb'0),
    padicValNat.prime_pow, padicValNat.mul ha'0 hb'0, hva', hvb'] at hle
  omega

/-- `d_N = lcm(1, 2, ..., N)`. -/
def lcmUpTo (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).lcm id

lemma lcmUpTo_ne_zero (N : ℕ) : lcmUpTo N ≠ 0 := by
  unfold lcmUpTo
  rw [Finset.lcm_ne_zero_iff]
  intro x hx h0
  rw [Finset.mem_Icc] at hx
  simp only [id_eq] at h0
  omega

lemma dvd_lcmUpTo {m N : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) : m ∣ lcmUpTo N := by
  unfold lcmUpTo
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)

lemma padicValNat_lcmUpTo_le (p N : ℕ) [hp : Fact p.Prime] :
    padicValNat p (lcmUpTo N) ≤ Nat.log p N := by
  unfold lcmUpTo
  have haux : ∀ s : Finset ℕ, (∀ m ∈ s, m ≠ 0 ∧ padicValNat p m ≤ Nat.log p N) →
      s.lcm id ≠ 0 ∧ padicValNat p (s.lcm id) ≤ Nat.log p N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.lcm_empty]
      exact ⟨Nat.one_ne_zero, by rw [padicValNat.eq_zero_of_not_dvd hp.out.not_dvd_one]; exact Nat.zero_le _⟩
    | @insert a s ha ih =>
      intro hs
      have ha' := hs a (Finset.mem_insert_self a s)
      have hs' := ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))
      rw [Finset.lcm_insert]
      exact ⟨Nat.lcm_ne_zero ha'.1 hs'.1, padicValNat_lcm_le ha'.1 hs'.1 ha'.2 hs'.2⟩
  refine (haux (Finset.Icc 1 N) fun m hm => ?_).2
  rw [Finset.mem_Icc] at hm
  have hm0 : m ≠ 0 := by omega
  exact ⟨hm0, le_trans (@padicValNat_le_log p m hp hm0) (Nat.log_mono_right hm.2)⟩

/-! ## Section 2: Binomial Polynomials and Integer-Valued Polynomials -/

/-- The binomial polynomial `binomPoly n = X(X-1)⋯(X-n+1) / n!` in `ℚ[X]`. -/
noncomputable def binomPoly (n : ℕ) : Polynomial ℚ :=
  Polynomial.C ((n.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ))

@[simp] lemma binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

lemma binomPoly_succ (n : ℕ) :
    binomPoly (n + 1) =
      Polynomial.C (((n + 1 : ℕ) : ℚ)⁻¹) * binomPoly n * (Polynomial.X - Polynomial.C (n : ℚ)) := by
  unfold binomPoly
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  rw [mul_inv, map_mul]
  ring

lemma binomPoly_natDegree (n : ℕ) : (binomPoly n).natDegree = n := by
  unfold binomPoly
  have hc : ((n.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [Polynomial.natDegree_C_mul hc]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
  have h1 : ∀ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)).natDegree = 1 :=
    fun j _ => Polynomial.natDegree_X_sub_C (j : ℚ)
  rw [Finset.sum_congr rfl h1]
  simp

lemma binomPoly_leadingCoeff (n : ℕ) :
    (binomPoly n).coeff n = ((n.factorial : ℚ)⁻¹) := by
  unfold binomPoly
  set P : Polynomial ℚ := ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ))
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C _)]
    have h1 : ∀ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)).natDegree = 1 :=
      fun j _ => Polynomial.natDegree_X_sub_C (j : ℚ)
    rw [Finset.sum_congr rfl h1]
    simp
  rw [Polynomial.coeff_C_mul, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, mul_one]

lemma binomPoly_comp_add_one_sub (n : ℕ) :
    (binomPoly (n + 1)).comp (Polynomial.X + 1) - binomPoly (n + 1) = binomPoly n := by
  unfold binomPoly
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
    Polynomial.sub_comp, Polynomial.X_comp]
  have hprod1 : ∏ j ∈ Finset.range (n + 1), (Polynomial.X + 1 - Polynomial.C (j : ℚ)) =
      (Polynomial.X + 1) * ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.cast_succ, map_add, map_one]; ring
  have hprod2 : ∏ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C (j : ℚ)) =
      (Polynomial.X - Polynomial.C (n : ℚ)) *
        ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)) := by
    rw [Finset.prod_range_succ, mul_comm]
  rw [hprod1, hprod2, Nat.factorial_succ]
  push_cast
  have hdiff : (Polynomial.X + 1 : Polynomial ℚ) - (Polynomial.X - Polynomial.C (n : ℚ)) =
      Polynomial.C ((n : ℚ) + 1) := by
    rw [map_add, map_one]; ring
  have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
  calc Polynomial.C (((n : ℚ) + 1) * (n.factorial : ℚ))⁻¹ *
        ((Polynomial.X + 1) * ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ))) -
      Polynomial.C (((n : ℚ) + 1) * (n.factorial : ℚ))⁻¹ *
        ((Polynomial.X - Polynomial.C (n : ℚ)) *
          ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)))
      = Polynomial.C (((n : ℚ) + 1) * (n.factorial : ℚ))⁻¹ *
          ((Polynomial.X + 1) - (Polynomial.X - Polynomial.C (n : ℚ))) *
          ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)) := by ring
    _ = Polynomial.C ((((n : ℚ) + 1) * (n.factorial : ℚ))⁻¹ * ((n : ℚ) + 1)) *
          ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)) := by
          rw [hdiff, map_mul]
    _ = Polynomial.C (n.factorial : ℚ)⁻¹ *
          ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ)) := by
          congr 2; field_simp [hne]

lemma binomPoly_eval_nat (n k : ℕ) :
    (binomPoly n).eval (k : ℚ) = (k.choose n : ℚ) := by
  induction n generalizing k with
  | zero => simp [binomPoly]
  | succ n ih =>
    induction k with
    | zero =>
      unfold binomPoly
      rw [Nat.cast_zero, Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      have hprod0 : ∏ j ∈ Finset.range (n + 1),
          Polynomial.eval (0 : ℚ) (Polynomial.X - Polynomial.C (j : ℚ)) = 0 :=
        Finset.prod_eq_zero h0 (by simp)
      rw [hprod0, mul_zero]
      simp
    | succ k ihk =>
      have hstep := congrArg (Polynomial.eval (k : ℚ)) (binomPoly_comp_add_one_sub n)
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] at hstep
      have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
      rw [hcast, show (binomPoly (n + 1)).eval ((k : ℚ) + 1) =
          (binomPoly (n + 1)).eval (k : ℚ) + (binomPoly n).eval (k : ℚ) by linarith]
      rw [ihk, ih k, Nat.choose_succ_succ]
      push_cast
      ring

lemma binomPoly_eval_int_isInt (n : ℕ) (z : ℤ) :
    ∃ m : ℤ, (binomPoly n).eval (z : ℚ) = (m : ℚ) := by
  induction n generalizing z with
  | zero => exact ⟨1, by simp [binomPoly]⟩
  | succ n ih =>
    induction z using Int.induction_on with
    | zero =>
      exact ⟨0, by simpa using binomPoly_eval_nat (n + 1) 0⟩
    | succ k ihk =>
      rcases ihk with ⟨m1, hm1⟩
      rcases ih (k : ℤ) with ⟨m2, hm2⟩
      have hstep := congrArg (Polynomial.eval ((k : ℤ) : ℚ)) (binomPoly_comp_add_one_sub n)
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] at hstep
      refine ⟨m1 + m2, ?_⟩
      push_cast at hm1 hm2 hstep ⊢
      linarith
    | pred k ihk =>
      rcases ihk with ⟨m1, hm1⟩
      rcases ih (-(k : ℤ) - 1) with ⟨m2, hm2⟩
      have hstep := congrArg (Polynomial.eval ((-(k : ℤ) - 1 : ℤ) : ℚ)) (binomPoly_comp_add_one_sub n)
      simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] at hstep
      refine ⟨m1 - m2, ?_⟩
      push_cast at hm1 hm2 hstep ⊢
      have hsimp : (-(k : ℚ) - 1 + 1) = -(k : ℚ) := by ring
      rw [hsimp] at hstep
      linarith

/-- A polynomial `P ∈ ℚ[X]` is integer-valued if `P(z) ∈ ℤ` for all `z ∈ ℤ`. -/
def IsIntValued (P : Polynomial ℚ) : Prop :=
  ∀ z : ℤ, ∃ m : ℤ, P.eval (z : ℚ) = (m : ℚ)

lemma IsIntValued.zero : IsIntValued 0 := fun _ => ⟨0, by simp⟩

lemma IsIntValued.add {P Q : Polynomial ℚ} (hP : IsIntValued P) (hQ : IsIntValued Q) :
    IsIntValued (P + Q) := fun z => by
  rcases hP z with ⟨a, ha⟩
  rcases hQ z with ⟨b, hb⟩
  exact ⟨a + b, by simp [ha, hb]⟩

lemma IsIntValued.sub {P Q : Polynomial ℚ} (hP : IsIntValued P) (hQ : IsIntValued Q) :
    IsIntValued (P - Q) := fun z => by
  rcases hP z with ⟨a, ha⟩
  rcases hQ z with ⟨b, hb⟩
  exact ⟨a - b, by simp [ha, hb]⟩

lemma IsIntValued.mul {P Q : Polynomial ℚ} (hP : IsIntValued P) (hQ : IsIntValued Q) :
    IsIntValued (P * Q) := fun z => by
  rcases hP z with ⟨a, ha⟩
  rcases hQ z with ⟨b, hb⟩
  exact ⟨a * b, by simp [ha, hb]⟩

lemma IsIntValued.int_mul {P : Polynomial ℚ} (c : ℤ) (hP : IsIntValued P) :
    IsIntValued (Polynomial.C (c : ℚ) * P) := fun z => by
  rcases hP z with ⟨a, ha⟩
  exact ⟨c * a, by simp [ha]⟩

lemma IsIntValued.sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, IsIntValued (f i)) : IsIntValued (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsIntValued.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma IsIntValued.binomPoly_shift (n : ℕ) (c : ℤ) :
    IsIntValued ((binomPoly n).comp (Polynomial.X + Polynomial.C (c : ℚ))) := fun z => by
  rcases binomPoly_eval_int_isInt n (z + c) with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  simpa using hm

lemma binomPoly_shift_natDegree (m : ℕ) (c : ℚ) :
    ((binomPoly m).comp (Polynomial.X + Polynomial.C c)).natDegree = m := by
  rw [Polynomial.natDegree_comp, binomPoly_natDegree, Polynomial.natDegree_X_add_C, mul_one]

lemma binomPoly_shift_leadingCoeff (m : ℕ) (c : ℚ) :
    ((binomPoly m).comp (Polynomial.X + Polynomial.C c)).coeff m = ((m.factorial : ℚ)⁻¹) := by
  have hdeg : ((binomPoly m).comp (Polynomial.X + Polynomial.C c)).natDegree = m :=
    binomPoly_shift_natDegree m c
  conv_lhs => arg 2; rw [← hdeg]
  rw [Polynomial.coeff_natDegree]
  rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega)]
  rw [Polynomial.leadingCoeff_X_add_C, one_pow, mul_one, ← Polynomial.coeff_natDegree,
    binomPoly_natDegree, binomPoly_leadingCoeff]

/-- Every polynomial of degree `≤ N` is a `ℚ`-linear combination of `binomPoly m (X + c)`. -/
lemma poly_eq_sum_binomPoly_shift (c : ℚ) :
    ∀ (N : ℕ) (P : Polynomial ℚ), P.natDegree ≤ N →
      ∃ a : ℕ → ℚ, P = ∑ m ∈ Finset.range (N + 1),
        Polynomial.C (a m) * (binomPoly m).comp (Polynomial.X + Polynomial.C c) := by
  intro N
  induction N with
  | zero =>
    intro P hdeg
    refine ⟨fun _ => P.coeff 0, ?_⟩
    rw [Finset.sum_range_one, binomPoly_zero, Polynomial.one_comp, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
  | succ N ih =>
    intro P hdeg
    set aTop : ℚ := P.coeff (N + 1) * ((N + 1).factorial : ℚ)
    set Q : Polynomial ℚ := P - Polynomial.C aTop * (binomPoly (N + 1)).comp (Polynomial.X + Polynomial.C c)
    have hQdeg : Q.natDegree ≤ N := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkeq : k = N + 1
      · subst hkeq
        rw [binomPoly_shift_leadingCoeff]
        have hfac : ((N + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp only [aTop]
        field_simp [hfac]
        ring
      · have hkgt : N + 1 < k := by omega
        have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hkgt)
        have hB0 : ((binomPoly (N + 1)).comp (Polynomial.X + Polynomial.C c)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_shift_natDegree]; exact hkgt)
        simp [hP0, hB0]
    rcases ih Q hQdeg with ⟨a, hQ⟩
    refine ⟨fun m => if m = N + 1 then aTop else a m, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ m ∈ Finset.range (N + 1),
        Polynomial.C (if m = N + 1 then aTop else a m) *
          (binomPoly m).comp (Polynomial.X + Polynomial.C c) = Q := by
      rw [hQ]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ N + 1 := ne_of_lt (Finset.mem_range.mp hm)
      simp [hne]
    rw [hsum]
    simp [Q]

/-- Every integer-valued polynomial of degree `≤ N` is a `ℤ`-linear combination of
`binomPoly m (X + c)` for `0 ≤ m ≤ N`. -/
lemma isIntValued_eq_sum_binomPoly_shift (c : ℤ) (N : ℕ) (P : Polynomial ℚ)
    (hP : IsIntValued P) (hdeg : P.natDegree ≤ N) :
    ∃ a : ℕ → ℤ, P = ∑ m ∈ Finset.range (N + 1),
      Polynomial.C (a m : ℚ) * (binomPoly m).comp (Polynomial.X + Polynomial.C (c : ℚ)) := by
  rcases poly_eq_sum_binomPoly_shift (c : ℚ) N P hdeg with ⟨a, hPa⟩
  have hint : ∀ n : ℕ, n ≤ N → ∃ k : ℤ, a n = (k : ℚ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have heval := congrArg (Polynomial.eval (((n : ℤ) - c : ℤ) : ℚ)) hPa
      rw [Polynomial.eval_finsetSum] at heval
      have hterm : ∀ m ∈ Finset.range (N + 1),
          (Polynomial.C (a m) * (binomPoly m).comp (Polynomial.X + Polynomial.C (c : ℚ))).eval
            (((n : ℤ) - c : ℤ) : ℚ) = a m * (n.choose m : ℚ) := by
        intro m _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Int.cast_sub, Int.cast_natCast]
        have : ((n : ℚ) - (c : ℚ) + (c : ℚ)) = (n : ℚ) := by ring
        rw [this, binomPoly_eval_nat]
      rw [Finset.sum_congr rfl hterm] at heval
      have hsplit : ∑ m ∈ Finset.range (N + 1), a m * (n.choose m : ℚ) =
          a n + ∑ m ∈ Finset.range n, a m * (n.choose m : ℚ) := by
        have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) :=
          Finset.range_mono (Nat.succ_le_succ hn)
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, add_comm]
        · intro m _ hm
          rw [Finset.mem_range] at hm
          have hlt : n < m := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      rw [hsplit] at heval
      rcases hP ((n : ℤ) - c) with ⟨pVal, hpVal⟩
      have hprev : ∃ s : ℤ, ∑ m ∈ Finset.range n, a m * (n.choose m : ℚ) = (s : ℚ) := by
        choose f hf using fun (m : {m // m < n}) => ih m.1 m.2 (le_trans (le_of_lt m.2) hn)
        refine ⟨∑ m ∈ Finset.range n, (if h : m < n then f ⟨m, h⟩ else 0) * (n.choose m : ℤ), ?_⟩
        push_cast
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < n := Finset.mem_range.mp hm
        simp only [hmlt, ↓reduceDIte, ← hf ⟨m, hmlt⟩]
      rcases hprev with ⟨s, hs⟩
      refine ⟨pVal - s, ?_⟩
      push_cast
      linarith
  choose f hf using fun (m : {m // m ≤ N}) => hint m.1 m.2
  refine ⟨fun m => if h : m ≤ N then f ⟨m, h⟩ else 0, ?_⟩
  rw [hPa]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [hle, ↓reduceDIte, ← hf ⟨m, hle⟩]

/-- `binomPoly (m + 1) (X + k) = (X + k) * (1 / (m + 1)) * binomPoly m (X + k - 1)`. -/
lemma binomPoly_succ_shift_factor (m : ℕ) (k : ℚ) :
    (binomPoly (m + 1)).comp (Polynomial.X + Polynomial.C k) =
      (Polynomial.X + Polynomial.C k) *
        (Polynomial.C (((m + 1 : ℕ) : ℚ)⁻¹) *
          (binomPoly m).comp (Polynomial.X + Polynomial.C (k - 1))) := by
  unfold binomPoly
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp,
    Polynomial.sub_comp, Polynomial.X_comp]
  rw [Finset.prod_range_succ', Nat.factorial_succ]
  push_cast
  have hprod : ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C k - Polynomial.C ((j : ℚ) + 1)) =
      ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (k - 1) - Polynomial.C (j : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [map_add, map_sub, map_one]
    ring
  rw [hprod, map_zero, sub_zero, mul_inv, map_mul]
  ring

/-- A polynomial `H ∈ ℚ[X]` satisfying `H(X + 1) = H(X)` is constant. -/
lemma poly_eq_C_of_comp_add_one_eq (H : Polynomial ℚ)
    (h : H.comp (Polynomial.X + 1) = H) : H = Polynomial.C (H.eval 0) := by
  have heval : ∀ n : ℕ, H.eval (n : ℚ) = H.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := congrArg (Polynomial.eval (n : ℚ)) h
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h1
      rw [Nat.cast_succ, h1, ih]
  set G : Polynomial ℚ := H - Polynomial.C (H.eval 0)
  have hG : G = 0 := by
    by_contra hne
    have hroots : ∀ n : ℕ, G.IsRoot (n : ℚ) := fun n => by
      simp [G, Polynomial.IsRoot, heval n]
    have hcard : (Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (G.natDegree + 1))).card ≤
        G.roots.card := by
      have hsub : Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (G.natDegree + 1)) ⊆
          G.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hroots n
      exact le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
    have hcard_img : (Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (G.natDegree + 1))).card =
        G.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hle := Polynomial.card_roots' G
    omega
  exact sub_eq_zero.mp hG

private lemma prod_neg_succ_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, (-((j + 1 : ℕ) : ℚ)) = (-1 : ℚ) ^ m * (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast; ring

/-- Derivative of `binomPoly s` in the binomial basis:
`(binomPoly s)' = ∑_{u=0}^{s-1} ((-1)^{s-1-u} / (s - u)) * binomPoly u`. -/
lemma binomPoly_derivative (s : ℕ) :
    Polynomial.derivative (binomPoly s) =
      ∑ u ∈ Finset.range s,
        Polynomial.C ((-1 : ℚ) ^ (s - 1 - u) / ((s - u : ℕ) : ℚ)) * binomPoly u := by
  induction s with
  | zero => simp [binomPoly]
  | succ s ih =>
    set LHS := Polynomial.derivative (binomPoly (s + 1))
    set RHS := ∑ u ∈ Finset.range (s + 1),
      Polynomial.C ((-1 : ℚ) ^ (s - u) / ((s + 1 - u : ℕ) : ℚ)) * binomPoly u
    have hdiff : (LHS - RHS).comp (Polynomial.X + 1) = LHS - RHS := by
      rw [Polynomial.sub_comp]
      have hLHS : LHS.comp (Polynomial.X + 1) - LHS = Polynomial.derivative (binomPoly s) := by
        have hcomp : LHS.comp (Polynomial.X + 1) =
            Polynomial.derivative ((binomPoly (s + 1)).comp (Polynomial.X + 1)) := by
          rw [Polynomial.derivative_comp]
          simp [LHS]
        rw [hcomp, ← map_sub, binomPoly_comp_add_one_sub]
      have hRHS : RHS.comp (Polynomial.X + 1) - RHS =
          ∑ u ∈ Finset.range s,
            Polynomial.C ((-1 : ℚ) ^ (s - 1 - u) / ((s - u : ℕ) : ℚ)) * binomPoly u := by
        simp only [RHS, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_range_succ']
        simp only [binomPoly_zero, Polynomial.one_comp, sub_self, add_zero]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_range] at hu
        rw [← mul_sub, binomPoly_comp_add_one_sub]
        have h1 : s - (u + 1) = s - 1 - u := by omega
        have h2 : s + 1 - (u + 1) = s - u := by omega
        rw [h1, h2]
      have : LHS.comp (Polynomial.X + 1) - LHS = RHS.comp (Polynomial.X + 1) - RHS := by
        rw [hLHS, hRHS, ih]
      exact sub_eq_iff_eq_add.mpr (by linear_combination this)
    have hconst := poly_eq_C_of_comp_add_one_eq (LHS - RHS) hdiff
    have heval0 : (LHS - RHS).eval 0 = 0 := by
      rw [Polynomial.eval_sub]
      have hRHS0 : RHS.eval 0 = (-1 : ℚ) ^ s / ((s + 1 : ℕ) : ℚ) := by
        simp only [RHS, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_range_succ']
        have hrest : ∑ k ∈ Finset.range s,
            (-1 : ℚ) ^ (s - (k + 1)) / ((s + 1 - (k + 1) : ℕ) : ℚ) *
              (binomPoly (k + 1)).eval 0 = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have h0 : (binomPoly (k + 1)).eval 0 = 0 := by
            simpa using binomPoly_eval_nat (k + 1) 0
          rw [h0, mul_zero]
        rw [hrest, zero_add, binomPoly_zero, Polynomial.eval_one, mul_one, Nat.sub_zero, Nat.sub_zero]
      have hLHS0 : LHS.eval 0 = (-1 : ℚ) ^ s / ((s + 1 : ℕ) : ℚ) := by
        have hfac : binomPoly (s + 1) =
            Polynomial.X * (Polynomial.C (((s + 1).factorial : ℚ)⁻¹) *
              ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (((j + 1 : ℕ) : ℚ)))) := by
          unfold binomPoly
          rw [Finset.prod_range_succ']
          simp only [Nat.cast_zero, map_zero, sub_zero]
          ring
        simp only [LHS, hfac, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero,
          Polynomial.eval_C, Polynomial.eval_prod]
        have hprod : ∏ j ∈ Finset.range s,
            Polynomial.eval (0 : ℚ) (Polynomial.X - Polynomial.C (((j + 1 : ℕ) : ℚ))) =
            (-1 : ℚ) ^ s * (s.factorial : ℚ) := by
          simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using
            prod_neg_succ_eq_factorial s
        rw [hprod, Nat.factorial_succ]
        have hs0 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        have hs1 : ((s + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        push_cast at hs1 ⊢
        field_simp [hs0, hs1]
      rw [hLHS0, hRHS0, sub_self]
    rw [heval0, map_zero] at hconst
    have hEq : LHS = RHS := sub_eq_zero.mp hconst
    simpa [LHS, RHS] using hEq

lemma binomPoly_shift_derivative (s : ℕ) (c : ℚ) :
    Polynomial.derivative ((binomPoly s).comp (Polynomial.X + Polynomial.C c)) =
      ∑ u ∈ Finset.range s,
        Polynomial.C ((-1 : ℚ) ^ (s - 1 - u) / ((s - u : ℕ) : ℚ)) *
          (binomPoly u).comp (Polynomial.X + Polynomial.C c) := by
  rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul, binomPoly_derivative]
  simp [Polynomial.sum_comp, Polynomial.mul_comp]

/-! ## Section 3: Partial-Fraction Formula for `quotPoly` and `evalTr` -/

lemma C_mul_divByMonic_eq {c : ℚ} {P D : Polynomial ℚ} (hD : D.Monic) :
    (Polynomial.C c * P) /ₘ D = Polynomial.C c * (P /ₘ D) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hdm := Polynomial.modByMonic_add_div P D
    have hEq : Polynomial.C c * (P %ₘ D) + D * (Polynomial.C c * (P /ₘ D)) = Polynomial.C c * P := by
      calc Polynomial.C c * (P %ₘ D) + D * (Polynomial.C c * (P /ₘ D))
          = Polynomial.C c * (P %ₘ D + D * (P /ₘ D)) := by ring
        _ = Polynomial.C c * P := by rw [hdm]
    have hdeg : (Polynomial.C c * (P %ₘ D)).degree < D.degree := by
      rw [Polynomial.degree_C_mul hc]
      exact Polynomial.degree_modByMonic_lt P hD
    rw [← hEq, Polynomial.add_divByMonic,
      (Polynomial.divByMonic_eq_zero_iff hD).mpr hdeg, zero_add,
      Polynomial.mul_divByMonic_cancel_left _ hD]

lemma pochPoly_monic (a : ℚ) (n : ℕ) : (pochPoly a n).Monic := by
  unfold pochPoly
  exact Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _

lemma pochPoly_natDegree (a : ℚ) (n : ℕ) : (pochPoly a n).natDegree = n := by
  unfold pochPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _]
  have h1 : ∀ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (a + (j : ℚ))).natDegree = 1 :=
    fun j _ => Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl h1]
  simp

lemma RqDenPoly_monic (q : ℕ) : (RqDenPoly q).Monic :=
  pochPoly_monic 0 (paramA q + 1)

lemma RqDenPoly_natDegree (q : ℕ) : (RqDenPoly q).natDegree = paramA q + 1 :=
  pochPoly_natDegree 0 (paramA q + 1)

lemma RqNumPoly_natDegree (q : ℕ) : (RqNumPoly q).natDegree = 2 * paramB q := by
  unfold RqNumPoly
  rw [Polynomial.natDegree_pow, pochPoly_natDegree]

private lemma prod_add_one_eq_factorial_div (k B : ℕ) :
    ∏ j ∈ Finset.range B, ((k + 1 + j : ℕ) : ℚ) =
      ((k + B).factorial : ℚ) / (k.factorial : ℚ) := by
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff hk0]
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_comm (((k + 1 + B : ℕ) : ℚ)), ← mul_assoc, ih]
    rw [show k + (B + 1) = (k + B) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

lemma pochPoly_eval_neg_nat (k B : ℕ) :
    (pochPoly (-(B : ℚ)) B).eval (-(k : ℚ)) =
      (-1 : ℚ) ^ B * (((k + B).factorial : ℚ) / (k.factorial : ℚ)) := by
  unfold pochPoly
  rw [Polynomial.eval_prod]
  have hprod : ∏ j ∈ Finset.range B, (-(k : ℚ) + (-(B : ℚ) + (j : ℚ))) =
      (-1 : ℚ) ^ B * ∏ j ∈ Finset.range B, ((k + 1 + j : ℕ) : ℚ) := by
    have hrev : ∏ j ∈ Finset.range B, ((k + 1 + j : ℕ) : ℚ) =
        ∏ j ∈ Finset.range B, ((k + B - j : ℕ) : ℚ) := by
      rw [← Finset.prod_range_reflect (fun j => ((k + 1 + j : ℕ) : ℚ)) B]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      congr 1
      omega
    have hpow : (-1 : ℚ) ^ B = ∏ _j ∈ Finset.range B, (-1 : ℚ) := by simp
    rw [hrev, hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hcast : ((k + B - j : ℕ) : ℚ) = (k : ℚ) + (B : ℚ) - (j : ℚ) := by
      have : j ≤ k + B := by omega
      rw [Nat.cast_sub this, Nat.cast_add]
    rw [hcast]
    ring
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  rw [hprod, prod_add_one_eq_factorial_div]

lemma prod_erase_X_add_eval_neg (A k : ℕ) (hk : k ≤ A) :
    (∏ j ∈ (Finset.range (A + 1)).erase k,
      (Polynomial.X + Polynomial.C (j : ℚ))).eval (-(k : ℚ)) =
      (-1 : ℚ) ^ k * (k.factorial : ℚ) * ((A - k).factorial : ℚ) := by
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hsplit : (Finset.range (A + 1)).erase k =
      Finset.range k ∪ (Finset.range (A - k)).image (fun i => k + 1 + i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hne, hj⟩
      by_cases hlt : j < k
      · exact Or.inl hlt
      · right
        exact ⟨j - (k + 1), by omega, by omega⟩
    · rintro (hlt | ⟨i, hi, rfl⟩)
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.range k) ((Finset.range (A - k)).image (fun i => k + 1 + i)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rcases Finset.mem_image.mp hj2 with ⟨i, _, rfl⟩
    omega
  rw [hsplit, Finset.prod_union hdisj,
    Finset.prod_image (fun a _ b _ h => by omega)]
  have h1 : ∏ j ∈ Finset.range k, (-(k : ℚ) + (j : ℚ)) = (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
    have hrev : ∏ j ∈ Finset.range k, (-(k : ℚ) + (j : ℚ)) =
        ∏ j ∈ Finset.range k, (-((j + 1 : ℕ) : ℚ)) := by
      rw [← Finset.prod_range_reflect (fun j => -((j + 1 : ℕ) : ℚ)) k]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hcast : ((k - 1 - j + 1 : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := by
        have h1 : k - 1 - j + 1 = k - j := by omega
        rw [h1, Nat.cast_sub (by omega)]
      rw [hcast]; ring
    rw [hrev, prod_neg_succ_eq_factorial]
  have h2 : ∏ i ∈ Finset.range (A - k), (-(k : ℚ) + ((k + 1 + i : ℕ) : ℚ)) =
      ((A - k).factorial : ℚ) := by
    have : ∀ m : ℕ, ∏ i ∈ Finset.range m, (-(k : ℚ) + ((k + 1 + i : ℕ) : ℚ)) = (m.factorial : ℚ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, ihm, Nat.factorial_succ]
        push_cast; ring
    exact this (A - k)
  rw [h1, h2]

/-- Partial-fraction identity for `RqNumPoly q` (Lemma 2.1(1)):
`RqScale q * RqNumPoly q = ∑_{k=0}^A c_k * ∏_{j ≠ k} (X + j)`. -/
lemma RqNumPoly_partial_frac (q : ℕ) (hq : 1 ≤ q) :
    Polynomial.C (RqScale q) * RqNumPoly q =
      ∑ k ∈ Finset.range (paramA q + 1),
        Polynomial.C (cCoeff q k : ℚ) *
          ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) := by
  set G : Polynomial ℚ :=
    Polynomial.C (RqScale q) * RqNumPoly q -
      ∑ k ∈ Finset.range (paramA q + 1),
        Polynomial.C (cCoeff q k : ℚ) *
          ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))
  have hG_deg : G.natDegree ≤ paramA q := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [RqNumPoly_natDegree]
      unfold paramA paramB
      omega
    · refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
      dsimp only [Function.comp_apply]
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
      have h1 : ∀ j ∈ (Finset.range (paramA q + 1)).erase k,
          (Polynomial.X + Polynomial.C (j : ℚ)).natDegree = 1 :=
        fun j _ => Polynomial.natDegree_X_add_C _
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hk, Finset.card_range]
      omega
  have hG_root : ∀ k ∈ Finset.range (paramA q + 1), G.eval (-(k : ℚ)) = 0 := by
    intro k hk
    have hkle : k ≤ paramA q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [G, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum]
    have hsum : ∑ m ∈ Finset.range (paramA q + 1),
        (cCoeff q m : ℚ) *
          (∏ j ∈ (Finset.range (paramA q + 1)).erase m,
            (Polynomial.X + Polynomial.C (j : ℚ))).eval (-(k : ℚ)) =
        (cCoeff q k : ℚ) *
          (∏ j ∈ (Finset.range (paramA q + 1)).erase k,
            (Polynomial.X + Polynomial.C (j : ℚ))).eval (-(k : ℚ)) := by
      refine Finset.sum_eq_single k (fun m hm hmk => ?_) (fun h => absurd hk h)
      rw [Polynomial.eval_prod]
      have hk_in : k ∈ (Finset.range (paramA q + 1)).erase m :=
        Finset.mem_erase.mpr ⟨Ne.symm hmk, hk⟩
      have h0 : ∏ j ∈ (Finset.range (paramA q + 1)).erase m,
          Polynomial.eval (-(k : ℚ)) (Polynomial.X + Polynomial.C (j : ℚ)) = 0 :=
        Finset.prod_eq_zero hk_in (by simp)
      rw [h0, mul_zero]
    rw [hsum, prod_erase_X_add_eval_neg (paramA q) k hkle]
    unfold RqNumPoly RqScale cCoeff
    rw [Polynomial.eval_pow, pochPoly_eval_neg_nat k (paramB q)]
    have hch1 : ((paramA q).choose k : ℚ) * (k.factorial : ℚ) * ((paramA q - k).factorial : ℚ) =
        ((paramA q).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
    have hch2 : (((k + paramB q).choose (paramB q) : ℚ)) * ((paramB q).factorial : ℚ) *
        (k.factorial : ℚ) = ((k + paramB q).factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (paramB q) k)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hB0 : ((paramB q).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hAk0 : ((paramA q - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow2 : ((-1 : ℚ) ^ paramB q) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hpowk : ((-1 : ℚ) ^ k) * ((-1 : ℚ) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hch1' : ((paramA q).choose k : ℚ) =
        ((paramA q).factorial : ℚ) / ((k.factorial : ℚ) * ((paramA q - k).factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hk0 hAk0)]; linarith
    have hch2' : (((k + paramB q).choose (paramB q) : ℚ)) =
        ((k + paramB q).factorial : ℚ) / (((paramB q).factorial : ℚ) * (k.factorial : ℚ)) := by
      rw [eq_div_iff (mul_ne_zero hB0 hk0)]; linarith
    push_cast
    rw [hch1', hch2']
    have hsimp : ((-1 : ℚ) ^ paramB q * (((k + paramB q).factorial : ℚ) / (k.factorial : ℚ))) ^ 2 =
        (((k + paramB q).factorial : ℚ) / (k.factorial : ℚ)) ^ 2 := by
      rw [mul_pow, hpow2, one_mul]
    rw [hsimp]
    field_simp [hk0, hB0, hAk0]
    linear_combination -((paramA q).factorial : ℚ) * ((k + paramB q).factorial : ℚ) ^ 2 * hpowk
  have hG0 : G = 0 := by
    by_contra hne
    have hsub : (Finset.range (paramA q + 1)).image (fun k : ℕ => -(k : ℚ)) ⊆ G.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hG_root k hk
    have hcard_img : ((Finset.range (paramA q + 1)).image (fun k : ℕ => -(k : ℚ))).card =
        paramA q + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => Nat.cast_injective (neg_inj.mp h)),
        Finset.card_range]
    have hcard := le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
    have hroots := Polynomial.card_roots' G
    omega
  exact sub_eq_zero.mp hG0

/-- Lemma 2.1(2): Partial-fraction quotient formula for `quotPoly q P`. -/
lemma quotPoly_eq_sum (q : ℕ) (hq : 1 ≤ q) (P : Polynomial ℚ) :
    quotPoly q P =
      ∑ k ∈ Finset.range (paramA q + 1),
        Polynomial.C (cCoeff q k : ℚ) *
          ((P - Polynomial.C (P.eval (-(k : ℚ)))) /ₘ (Polynomial.X + Polynomial.C (k : ℚ))) := by
  set Q := ∑ k ∈ Finset.range (paramA q + 1),
    Polynomial.C (cCoeff q k : ℚ) *
      ((P - Polynomial.C (P.eval (-(k : ℚ)))) /ₘ (Polynomial.X + Polynomial.C (k : ℚ)))
  set R := ∑ k ∈ Finset.range (paramA q + 1),
    Polynomial.C (cCoeff q k : ℚ) * Polynomial.C (P.eval (-(k : ℚ))) *
      ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))
  have hdiv_exact : ∀ k : ℕ,
      (Polynomial.X + Polynomial.C (k : ℚ)) *
        ((P - Polynomial.C (P.eval (-(k : ℚ)))) /ₘ (Polynomial.X + Polynomial.C (k : ℚ))) =
      P - Polynomial.C (P.eval (-(k : ℚ))) := by
    intro k
    have hmod : (P - Polynomial.C (P.eval (-(k : ℚ)))) %ₘ (Polynomial.X + Polynomial.C (k : ℚ)) = 0 := by
      have hsub : Polynomial.X + Polynomial.C (k : ℚ) = Polynomial.X - Polynomial.C (-(k : ℚ)) := by
        simp [sub_neg_eq_add]
      rw [hsub, Polynomial.modByMonic_X_sub_C_eq_C_eval]
      simp
    have hdm := Polynomial.modByMonic_add_div (P - Polynomial.C (P.eval (-(k : ℚ))))
      (Polynomial.X + Polynomial.C (k : ℚ))
    rw [hmod, zero_add] at hdm
    exact hdm
  have hDen_split : ∀ k ∈ Finset.range (paramA q + 1),
      RqDenPoly q = (Polynomial.X + Polynomial.C (k : ℚ)) *
        ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) := by
    intro k hk
    unfold RqDenPoly pochPoly
    simp only [zero_add]
    rw [← Finset.mul_prod_erase _ _ hk]
  have hEQ : R + RqDenPoly q * Q = Polynomial.C (RqScale q) * P * RqNumPoly q := by
    have hmul : RqDenPoly q * Q =
        ∑ k ∈ Finset.range (paramA q + 1),
          Polynomial.C (cCoeff q k : ℚ) * (P - Polynomial.C (P.eval (-(k : ℚ)))) *
            ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hDen_split k hk]
      have h1 := hdiv_exact k
      calc ((Polynomial.X + Polynomial.C (k : ℚ)) *
            ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))) *
            (Polynomial.C (cCoeff q k : ℚ) *
              ((P - Polynomial.C (P.eval (-(k : ℚ)))) /ₘ (Polynomial.X + Polynomial.C (k : ℚ))))
          = Polynomial.C (cCoeff q k : ℚ) *
              ((Polynomial.X + Polynomial.C (k : ℚ)) *
                ((P - Polynomial.C (P.eval (-(k : ℚ)))) /ₘ (Polynomial.X + Polynomial.C (k : ℚ)))) *
              ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) := by ring
        _ = Polynomial.C (cCoeff q k : ℚ) * (P - Polynomial.C (P.eval (-(k : ℚ)))) *
              ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) := by rw [h1]
    rw [hmul, ← Finset.sum_add_distrib]
    have hcomb : ∑ k ∈ Finset.range (paramA q + 1),
        (Polynomial.C (cCoeff q k : ℚ) * Polynomial.C (P.eval (-(k : ℚ))) *
            ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ)) +
          Polynomial.C (cCoeff q k : ℚ) * (P - Polynomial.C (P.eval (-(k : ℚ)))) *
            ∏ j ∈ (Finset.range (paramA q + 1)).erase k, (Polynomial.X + Polynomial.C (j : ℚ))) =
        P * (Polynomial.C (RqScale q) * RqNumPoly q) := by
      rw [RqNumPoly_partial_frac q hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hcomb]
    ring
  have hRdeg : R.degree < (RqDenPoly q).degree := by
    rw [Polynomial.degree_eq_natDegree (RqDenPoly_monic q).ne_zero, RqDenPoly_natDegree]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hR0]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le <| by
        refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun k hk => ?_)
        dsimp only [Function.comp_apply]
        rw [← map_mul]
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
        have h1 : ∀ j ∈ (Finset.range (paramA q + 1)).erase k,
            (Polynomial.X + Polynomial.C (j : ℚ)).natDegree = 1 :=
          fun j _ => Polynomial.natDegree_X_add_C _
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hk, Finset.card_range]
        omega)
  unfold quotPoly
  rw [← hEQ, Polynomial.add_divByMonic,
    (Polynomial.divByMonic_eq_zero_iff (RqDenPoly_monic q)).mpr hRdeg, zero_add,
    Polynomial.mul_divByMonic_cancel_left Q (RqDenPoly_monic q)]

/-- Degree bound for `quotPoly q P`. -/
lemma quotPoly_eq_zero_of_natDegree_le (q : ℕ) (hq : Odd q) (P : Polynomial ℚ)
    (hdeg : P.natDegree ≤ 3 * q + 1) : quotPoly q P = 0 := by
  unfold quotPoly
  rw [Polynomial.divByMonic_eq_zero_iff (RqDenPoly_monic q)]
  rw [Polynomial.degree_eq_natDegree (RqDenPoly_monic q).ne_zero, RqDenPoly_natDegree]
  by_cases h0 : Polynomial.C (RqScale q) * P * RqNumPoly q = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree h0]
    have hle1 : (Polynomial.C (RqScale q) * P * RqNumPoly q).natDegree ≤
        (Polynomial.C (RqScale q) * P).natDegree + (RqNumPoly q).natDegree :=
      Polynomial.natDegree_mul_le
    have hle2 : (Polynomial.C (RqScale q) * P).natDegree ≤ P.natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    rw [RqNumPoly_natDegree] at hle1
    have h2B := two_mul_paramB hq
    have hq1 : 1 ≤ q := hq.pos
    have hA : paramA q = 4 * q := rfl
    have hlt : (Polynomial.C (RqScale q) * P * RqNumPoly q).natDegree < paramA q + 1 := by omega
    exact_mod_cast hlt

lemma quotPoly_natDegree_le (q : ℕ) (hq : Odd q) (P : Polynomial ℚ) :
    (quotPoly q P).natDegree ≤ P.natDegree - (3 * q + 2) := by
  by_cases h0 : quotPoly q P = 0
  · simp [h0]
  · have hdeg_eq := Polynomial.natDegree_divByMonic (Polynomial.C (RqScale q) * P * RqNumPoly q)
      (RqDenPoly_monic q)
    have hle1 : (Polynomial.C (RqScale q) * P * RqNumPoly q).natDegree ≤
        P.natDegree + 2 * paramB q := by
      calc (Polynomial.C (RqScale q) * P * RqNumPoly q).natDegree
          ≤ (Polynomial.C (RqScale q) * P).natDegree + (RqNumPoly q).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ P.natDegree + 2 * paramB q := by
            rw [RqNumPoly_natDegree]; exact Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
    have hden := RqDenPoly_natDegree q
    have h2B := two_mul_paramB hq
    have hq1 : 1 ≤ q := hq.pos
    have hA : paramA q = 4 * q := rfl
    have hsub : (Polynomial.C (RqScale q) * P * RqNumPoly q).natDegree - (RqDenPoly q).natDegree ≤
        P.natDegree - (3 * q + 2) := by omega
    simpa [quotPoly, hdeg_eq] using hsub

/-- Integer-coefficient version of `quotPoly q (X^m)`:
`quotPoly q (X^m) = C (RqScale q) * Q_int.map Int.cast`. -/
lemma quotPoly_monomial_int_div (q m : ℕ) :
    ∃ Q_int : Polynomial ℤ,
      quotPoly q (Polynomial.X ^ m) =
        Polynomial.C (RqScale q) * Q_int.map (Int.castRingHom ℚ) := by
  let pochInt (a : ℤ) (n : ℕ) : Polynomial ℤ :=
    ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (a + (j : ℤ)))
  let numInt : Polynomial ℤ := (pochInt (-(paramB q : ℤ)) (paramB q)) ^ 2
  let denInt : Polynomial ℤ := pochInt 0 (paramA q + 1)
  have hdenMon : denInt.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _
  have hmap_poch : ∀ (a : ℤ) (n : ℕ),
      (pochInt a n).map (Int.castRingHom ℚ) = pochPoly (a : ℚ) n := by
    intro a n
    simp [pochInt, pochPoly, Polynomial.map_prod]
  have hmap_num : numInt.map (Int.castRingHom ℚ) = RqNumPoly q := by
    simp [numInt, RqNumPoly, hmap_poch]
  have hmap_den : denInt.map (Int.castRingHom ℚ) = RqDenPoly q := by
    simpa [denInt, RqDenPoly] using hmap_poch 0 (paramA q + 1)
  refine ⟨(Polynomial.X ^ m * numInt) /ₘ denInt, ?_⟩
  unfold quotPoly
  rw [mul_assoc, C_mul_divByMonic_eq (RqDenPoly_monic q)]
  congr 1
  rw [← hmap_den, ← hmap_num]
  have hXm : (Polynomial.X ^ m : Polynomial ℚ) = (Polynomial.X ^ m : Polynomial ℤ).map (Int.castRingHom ℚ) := by
    simp
  rw [hXm, ← Polynomial.map_mul, ← Polynomial.map_divByMonic (Int.castRingHom ℚ) hdenMon]

/-- The rational linear functional `evalTr z P = ∑ r, P.coeff r * Tr r z`. -/
def evalTr (z : ℚ) (P : Polynomial ℚ) : ℚ :=
  ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * Tr r z

lemma evalTr_eq_sum_of_natDegree_le (z : ℚ) (P : Polynomial ℚ) (N : ℕ) (hN : P.natDegree ≤ N) :
    evalTr z P = ∑ r ∈ Finset.range (N + 1), P.coeff r * Tr r z := by
  unfold evalTr
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun r _ hr => ?_
  rw [Finset.mem_range] at hr
  have hlt : P.natDegree < r := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]

@[simp] lemma evalTr_zero (z : ℚ) : evalTr z 0 = 0 := by
  simp [evalTr]

lemma evalTr_add (z : ℚ) (P Q : Polynomial ℚ) :
    evalTr z (P + Q) = evalTr z P + evalTr z Q := by
  set N := max P.natDegree Q.natDegree
  rw [evalTr_eq_sum_of_natDegree_le z (P + Q) N (le_trans (Polynomial.natDegree_add_le P Q) (le_refl N)),
    evalTr_eq_sum_of_natDegree_le z P N (le_max_left _ _),
    evalTr_eq_sum_of_natDegree_le z Q N (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeff_add, add_mul]

lemma evalTr_sub (z : ℚ) (P Q : Polynomial ℚ) :
    evalTr z (P - Q) = evalTr z P - evalTr z Q := by
  set N := max P.natDegree Q.natDegree
  rw [evalTr_eq_sum_of_natDegree_le z (P - Q) N (le_trans (Polynomial.natDegree_sub_le P Q) (le_refl N)),
    evalTr_eq_sum_of_natDegree_le z P N (le_max_left _ _),
    evalTr_eq_sum_of_natDegree_le z Q N (le_max_right _ _),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeff_sub, sub_mul]

lemma evalTr_C_mul (z c : ℚ) (P : Polynomial ℚ) :
    evalTr z (Polynomial.C c * P) = c * evalTr z P := by
  rw [evalTr_eq_sum_of_natDegree_le z (Polynomial.C c * P) P.natDegree (Polynomial.natDegree_C_mul_le c P)]
  unfold evalTr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Polynomial.coeff_C_mul, mul_assoc]

lemma evalTr_sum {ι : Type*} (z : ℚ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    evalTr z (∑ i ∈ s, f i) = ∑ i ∈ s, evalTr z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalTr_add, ih]

lemma evalTr_X_pow (z : ℚ) (n : ℕ) : evalTr z (Polynomial.X ^ n) = Tr n z := by
  unfold evalTr
  rw [Polynomial.natDegree_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro r _ hr
    simp [Polynomial.coeff_X_pow, hr]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- Key shift-recurrence for `evalTr`: `(z - 1) * evalTr z P = P.eval 1 + evalTr z (P(X + 1) - P)`. -/
lemma evalTr_shift_rec (z : ℚ) (hz : z ≠ 1) (P : Polynomial ℚ) :
    (z - 1) * evalTr z P = P.eval 1 + evalTr z (P.comp (Polynomial.X + 1) - P) := by
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [evalTr_add, mul_add, ihP, ihQ, Polynomial.eval_add, Polynomial.add_comp]
    have hsub : P.comp (Polynomial.X + 1) + Q.comp (Polynomial.X + 1) - (P + Q) =
        (P.comp (Polynomial.X + 1) - P) + (Q.comp (Polynomial.X + 1) - Q) := by ring
    rw [hsub, evalTr_add]
    ring
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, evalTr_C_mul, evalTr_X_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
      Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, evalTr_C_mul]
    suffices h : (z - 1) * Tr n z = 1 + evalTr z ((Polynomial.X ^ n).comp (Polynomial.X + 1) - Polynomial.X ^ n) by
      linear_combination a * h
    cases n with
    | zero =>
      simp only [pow_zero, Polynomial.one_comp, sub_self, evalTr_zero, add_zero, Tr_zero]
      exact mul_inv_cancel₀ hz'
    | succ n =>
      rw [Tr_succ, mul_div_cancel₀ _ hz']
      congr 1
      have hbin : (Polynomial.X ^ (n + 1)).comp (Polynomial.X + 1) - Polynomial.X ^ (n + 1) =
          ∑ s ∈ Finset.range (n + 1), Polynomial.C (((n + 1).choose s : ℚ)) * Polynomial.X ^ s := by
        rw [Polynomial.pow_comp, Polynomial.X_comp, add_pow, Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun s _ => by
          rw [mul_comm, Polynomial.C_eq_natCast]
      rw [hbin, evalTr_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [evalTr_C_mul, evalTr_X_pow]

/-- Exact evaluation of `evalTr` on the shifted binomial basis:
`evalTr z (binomPoly r (X - 1)) = (z - 1)⁻¹ ^ (r + 1)`. -/
lemma evalTr_binomPoly_sub_one (z : ℚ) (hz : z ≠ 1) (r : ℕ) :
    evalTr z ((binomPoly r).comp (Polynomial.X - 1)) = (z - 1)⁻¹ ^ (r + 1) := by
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  induction r with
  | zero =>
    rw [binomPoly_zero, Polynomial.one_comp, zero_add, pow_one]
    simpa [pow_zero] using evalTr_X_pow z 0
  | succ r ih =>
    have hrec := evalTr_shift_rec z hz ((binomPoly (r + 1)).comp (Polynomial.X - 1))
    have hev1 : ((binomPoly (r + 1)).comp (Polynomial.X - 1)).eval 1 = 0 := by
      simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self]
      simpa using binomPoly_eval_nat (r + 1) 0
    have hcomp : ((binomPoly (r + 1)).comp (Polynomial.X - 1)).comp (Polynomial.X + 1) -
        (binomPoly (r + 1)).comp (Polynomial.X - 1) =
        (binomPoly r).comp (Polynomial.X - 1) := by
      have h1 := congrArg (fun P => P.comp (Polynomial.X - 1)) (binomPoly_comp_add_one_sub r)
      simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X] at h1
      have h2 : ((binomPoly (r + 1)).comp (Polynomial.X - 1)).comp (Polynomial.X + 1) =
          binomPoly (r + 1) := by
        rw [Polynomial.comp_assoc]
        simp
      rw [h2]
      exact h1
    rw [hev1, zero_add, hcomp, ih] at hrec
    have hval : evalTr z ((binomPoly (r + 1)).comp (Polynomial.X - 1)) =
        (z - 1)⁻¹ * ((z - 1)⁻¹ ^ (r + 1)) := by
      rw [← hrec, ← mul_assoc, inv_mul_cancel₀ hz', one_mul]
    rw [hval, ← pow_succ']

/-- `LqPoly` expressed in terms of `evalTr`. -/
lemma LqPoly_eq_evalTr (q : ℕ) (z b d : ℤ) (P : Polynomial ℚ) :
    LqPoly q z b d P =
      -(b : ℚ) * evalTr (z : ℚ) (quotPoly q P) -
        (d : ℚ) * evalTr (z : ℚ) (Polynomial.derivative (quotPoly q P)) := by
  unfold LqPoly evalTr
  dsimp only
  set Q := quotPoly q P
  congr 2
  by_cases hdeg : Q.natDegree = 0
  · have hQ : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hQd : Polynomial.derivative Q = 0 := by rw [hQ, Polynomial.derivative_C]
    simp [hdeg, hQd]
  · have hIcc : ∑ r ∈ Finset.Icc 1 Q.natDegree, (r : ℚ) * Q.coeff r * Tr (r - 1) (z : ℚ) =
        ∑ s ∈ Finset.range Q.natDegree, ((s + 1 : ℕ) : ℚ) * Q.coeff (s + 1) * Tr s (z : ℚ) := by
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
      · intro r1 hr1 r2 hr2 h; rw [Finset.mem_Icc] at hr1 hr2; omega
      · intro s hs; rw [Finset.mem_range] at hs
        exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Icc] at hr
        have : r - 1 + 1 = r := by omega
        rw [this]
    rw [hIcc]
    have hle : (Polynomial.derivative Q).natDegree ≤ Q.natDegree - 1 :=
      Polynomial.natDegree_derivative_le Q
    have hsum_eq := evalTr_eq_sum_of_natDegree_le (z : ℚ) (Polynomial.derivative Q) (Q.natDegree - 1) hle
    unfold evalTr at hsum_eq
    rw [show Q.natDegree - 1 + 1 = Q.natDegree by omega] at hsum_eq
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.coeff_derivative]
    push_cast
    ring

/-! ## Section 4: Binomial-Basis Matrix `E_q` and Lemmas 4.1 & 4.2 -/

/-- Lower-triangular change-of-basis matrix `U` from `{1, t, ..., t^{C-1}}` to
`{binomPoly 0, ..., binomPoly (C-1)}`. -/
noncomputable def binomMatrix (C : ℕ) : Matrix (Fin C) (Fin C) ℚ :=
  fun i k => (binomPoly (i : ℕ)).coeff (k : ℕ)

lemma det_binomMatrix (C : ℕ) :
    (binomMatrix C).det = ∏ i ∈ Finset.range C, ((i.factorial : ℚ)⁻¹) := by
  have htri : (binomMatrix C).BlockTriangular (OrderDual.toDual : Fin C → (Fin C)ᵒᵈ) := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hlt)
  rw [Matrix.det_of_isLowerTriangular (binomMatrix C) htri]
  change (∏ i : Fin C, (binomPoly (i : ℕ)).coeff (i : ℕ)) = _
  rw [Fin.prod_univ_eq_prod_range (fun i => (binomPoly i).coeff i)]
  refine Finset.prod_congr rfl fun i _ => binomPoly_leadingCoeff i

lemma binomPoly_eq_sum_coeffs (C : ℕ) (i : Fin C) :
    binomPoly (i : ℕ) = ∑ k : Fin C, Polynomial.C (binomMatrix C i k) * Polynomial.X ^ (k : ℕ) := by
  rw [Polynomial.as_sum_range_C_mul_X_pow (binomPoly (i : ℕ)), binomPoly_natDegree]
  change _ = ∑ k : Fin C, Polynomial.C ((binomPoly (i : ℕ)).coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ)
  rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((binomPoly (i : ℕ)).coeff k) * Polynomial.X ^ k)]
  refine Finset.sum_subset (Finset.range_mono i.isLt) fun k hk1 hk2 => ?_
  rw [Finset.mem_range] at hk1 hk2
  have hlt : (binomPoly (i : ℕ)).natDegree < k := by rw [binomPoly_natDegree]; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]

lemma LqPole_add (q : ℕ) (z a b d : ℤ) (P Q : Polynomial ℚ) :
    LqPole q z a b d (P + Q) = LqPole q z a b d P + LqPole q z a b d Q := by
  unfold LqPole
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_add]
  ring

lemma LqPole_C_mul (q : ℕ) (z a b d : ℤ) (c : ℚ) (P : Polynomial ℚ) :
    LqPole q z a b d (Polynomial.C c * P) = c * LqPole q z a b d P := by
  unfold LqPole
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  ring

lemma LqPole_sum {ι : Type*} (q : ℕ) (z a b d : ℤ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    LqPole q z a b d (∑ i ∈ s, f i) = ∑ i ∈ s, LqPole q z a b d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LqPole]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, LqPole_add, ih]

lemma quotPoly_add (q : ℕ) (P Q : Polynomial ℚ) :
    quotPoly q (P + Q) = quotPoly q P + quotPoly q Q := by
  unfold quotPoly
  rw [mul_add, add_mul, Polynomial.add_divByMonic]

lemma quotPoly_C_mul (q : ℕ) (c : ℚ) (P : Polynomial ℚ) :
    quotPoly q (Polynomial.C c * P) = Polynomial.C c * quotPoly q P := by
  unfold quotPoly
  have : Polynomial.C (RqScale q) * (Polynomial.C c * P) * RqNumPoly q =
      Polynomial.C c * (Polynomial.C (RqScale q) * P * RqNumPoly q) := by ring
  rw [this, C_mul_divByMonic_eq (RqDenPoly_monic q)]

lemma LqPoly_add (q : ℕ) (z b d : ℤ) (P Q : Polynomial ℚ) :
    LqPoly q z b d (P + Q) = LqPoly q z b d P + LqPoly q z b d Q := by
  rw [LqPoly_eq_evalTr, LqPoly_eq_evalTr, LqPoly_eq_evalTr, quotPoly_add,
    evalTr_add, map_add, evalTr_add]
  ring

lemma LqPoly_C_mul (q : ℕ) (z b d : ℤ) (c : ℚ) (P : Polynomial ℚ) :
    LqPoly q z b d (Polynomial.C c * P) = c * LqPoly q z b d P := by
  rw [LqPoly_eq_evalTr, LqPoly_eq_evalTr, quotPoly_C_mul, evalTr_C_mul,
    Polynomial.derivative_C_mul, evalTr_C_mul]
  ring

lemma LqPoly_sum {ι : Type*} (q : ℕ) (z b d : ℤ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    LqPoly q z b d (∑ i ∈ s, f i) = ∑ i ∈ s, LqPoly q z b d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LqPoly_eq_evalTr, quotPoly]
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, LqPoly_add, ih]

lemma Lq_add (q : ℕ) (z a b d : ℤ) (P Q : Polynomial ℚ) :
    Lq q z a b d (P + Q) = Lq q z a b d P + Lq q z a b d Q := by
  unfold Lq; rw [LqPole_add, LqPoly_add]; ring

lemma Lq_C_mul (q : ℕ) (z a b d : ℤ) (c : ℚ) (P : Polynomial ℚ) :
    Lq q z a b d (Polynomial.C c * P) = c * Lq q z a b d P := by
  unfold Lq; rw [LqPole_C_mul, LqPoly_C_mul]; ring

lemma Lq_sum {ι : Type*} (q : ℕ) (z a b d : ℤ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    Lq q z a b d (∑ i ∈ s, f i) = ∑ i ∈ s, Lq q z a b d (f i) := by
  unfold Lq; rw [LqPole_sum, LqPoly_sum, Finset.sum_add_distrib]

/-- The `C × C` binomial-basis pole matrix `E_pole`. -/
noncomputable def Epole (q : ℕ) (z a b d : ℤ) : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
  fun i j => LqPole q z a b d (binomPoly (i : ℕ) * binomPoly (j : ℕ))

/-- The `C × C` binomial-basis polynomial-tail matrix `E_poly`. -/
noncomputable def Epoly (q : ℕ) (z b d : ℤ) : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
  fun i j => LqPoly q z b d (binomPoly (i : ℕ) * binomPoly (j : ℕ))

/-- The `C × C` binomial-basis matrix `E_q = E_pole + E_poly = U H_q Uᵀ`. -/
noncomputable def EqMat (q : ℕ) (z a b d : ℤ) : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
  Epole q z a b d + Epoly q z b d

lemma EqMat_eq_conj (q : ℕ) (z a b d : ℤ) :
    EqMat q z a b d = binomMatrix (paramC q) * Hq q z a b d * (binomMatrix (paramC q))ᵀ := by
  ext i j
  change Lq q z a b d (binomPoly (i : ℕ) * binomPoly (j : ℕ)) = _
  rw [binomPoly_eq_sum_coeffs (paramC q) i, binomPoly_eq_sum_coeffs (paramC q) j,
    Finset.sum_mul, Lq_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Hq, Matrix.add_apply, Hpole, Hpoly]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Lq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hpoly : Polynomial.C (binomMatrix (paramC q) i k) * Polynomial.X ^ (k : ℕ) *
      (Polynomial.C (binomMatrix (paramC q) j l) * Polynomial.X ^ (l : ℕ)) =
      Polynomial.C (binomMatrix (paramC q) i k * binomMatrix (paramC q) j l) *
        Polynomial.X ^ ((k : ℕ) + (l : ℕ)) := by
    rw [map_mul, pow_add]; ring
  rw [hpoly, Lq_C_mul]
  unfold Lq
  ring

lemma det_EqMat (q : ℕ) (z a b d : ℤ) :
    (EqMat q z a b d).det = Jq q z a b d := by
  rw [EqMat_eq_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_binomMatrix]
  unfold Jq hankelNormProd
  rw [show (∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ)⁻¹)) * (Hq q z a b d).det *
      (∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ)⁻¹)) =
      (Hq q z a b d).det *
        ((∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ)⁻¹)) *
          (∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ)⁻¹))) by ring]
  rw [← Finset.prod_mul_distrib]
  have hprod : ∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ)⁻¹ * (i.factorial : ℚ)⁻¹) =
      (∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ) ^ 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [hprod, div_eq_mul_inv]

/-- Lemma 4.1 (`lem:binom-quot`): For `0 ≤ i, j < C`, `d_{2C-2} * Q_{i,j}` and
`d_{2C-2}^2 * Q'_{i,j}` are `ℤ`-linear combinations of `binomPoly s (X - 1)` with
`0 ≤ s ≤ max(0, i + j - 3q - 2)`. -/
theorem lem_binom_quot (q : ℕ) (hq : Odd q) (hq5 : 5 ≤ q) (i j : Fin (paramC q)) :
    (∃ α : ℕ → ℤ,
      Polynomial.C (lcmUpTo (2 * paramC q - 2) : ℚ) *
        quotPoly q (binomPoly (i : ℕ) * binomPoly (j : ℕ)) =
      ∑ s ∈ Finset.range (((i : ℕ) + (j : ℕ) - (3 * q + 2)) + 1),
        Polynomial.C (α s : ℚ) * (binomPoly s).comp (Polynomial.X - 1)) ∧
    (∃ α' : ℕ → ℤ,
      Polynomial.C (((lcmUpTo (2 * paramC q - 2) : ℚ) ^ 2)) *
        Polynomial.derivative (quotPoly q (binomPoly (i : ℕ) * binomPoly (j : ℕ))) =
      ∑ s ∈ Finset.range (((i : ℕ) + (j : ℕ) - (3 * q + 2)) + 1),
        Polynomial.C (α' s : ℚ) * (binomPoly s).comp (Polynomial.X - 1)) := by
  set Q := quotPoly q (binomPoly (i : ℕ) * binomPoly (j : ℕ))
  set D := (i : ℕ) + (j : ℕ) - (3 * q + 2)
  have hq1 : 1 ≤ q := by omega
  set F : Polynomial ℚ := binomPoly (i : ℕ) * binomPoly (j : ℕ)
  set dN : ℕ := lcmUpTo (2 * paramC q - 2)
  have hF_int : IsIntValued F :=
    IsIntValued.mul (by simpa using IsIntValued.binomPoly_shift (i : ℕ) 0)
      (by simpa using IsIntValued.binomPoly_shift (j : ℕ) 0)
  have hF_deg : F.natDegree ≤ (i : ℕ) + (j : ℕ) := by
    calc F.natDegree ≤ (binomPoly (i : ℕ)).natDegree + (binomPoly (j : ℕ)).natDegree :=
          Polynomial.natDegree_mul_le
      _ = (i : ℕ) + (j : ℕ) := by rw [binomPoly_natDegree, binomPoly_natDegree]
  have hQ_deg : Q.natDegree ≤ D := le_trans (quotPoly_natDegree_le q hq F) (Nat.sub_le_sub_right hF_deg _)
  have h_dQ_int : IsIntValued (Polynomial.C (dN : ℚ) * Q) := by
    simp only [Q]
    rw [quotPoly_eq_sum q hq1 F, Finset.mul_sum]
    refine IsIntValued.sum _ _ fun k _ => ?_
    rcases isIntValued_eq_sum_binomPoly_shift (k : ℤ) ((i : ℕ) + (j : ℕ)) F hF_int hF_deg with ⟨β, hβ⟩
    have hβ' : F = ∑ m ∈ Finset.range ((i : ℕ) + (j : ℕ) + 1),
        Polynomial.C (β m : ℚ) * (binomPoly m).comp (Polynomial.X + Polynomial.C (k : ℚ)) := by
      simpa [Int.cast_natCast] using hβ
    have hβ0 : (β 0 : ℚ) = F.eval (-(k : ℚ)) := by
      have h1 := congrArg (Polynomial.eval (-(k : ℚ))) hβ'
      rw [Polynomial.eval_finsetSum] at h1
      have hterm : ∀ m ∈ Finset.range ((i : ℕ) + (j : ℕ) + 1),
          (Polynomial.C (β m : ℚ) * (binomPoly m).comp (Polynomial.X + Polynomial.C (k : ℚ))).eval (-(k : ℚ)) =
          (β m : ℚ) * (binomPoly m).eval 0 := by
        intro m _
        simp [Polynomial.eval_comp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ'] at h1
      have hrest : ∑ m ∈ Finset.range ((i : ℕ) + (j : ℕ)),
          (β (m + 1) : ℚ) * (binomPoly (m + 1)).eval 0 = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        have : (binomPoly (m + 1)).eval 0 = 0 := by simpa using binomPoly_eval_nat (m + 1) 0
        rw [this, mul_zero]
      rw [hrest, zero_add, binomPoly_zero, Polynomial.eval_one, mul_one] at h1
      exact h1.symm
    have hsub : F - Polynomial.C (F.eval (-(k : ℚ))) =
        (Polynomial.X + Polynomial.C (k : ℚ)) *
          ∑ m ∈ Finset.range ((i : ℕ) + (j : ℕ)),
            Polynomial.C ((β (m + 1) : ℚ) * (((m + 1 : ℕ) : ℚ)⁻¹)) *
              (binomPoly m).comp (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) := by
      conv_lhs => arg 1; rw [hβ', Finset.sum_range_succ']
      rw [binomPoly_zero, Polynomial.one_comp, mul_one, hβ0, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [binomPoly_succ_shift_factor m (k : ℚ), map_mul]
      ring
    have hdiv : (F - Polynomial.C (F.eval (-(k : ℚ)))) /ₘ (Polynomial.X + Polynomial.C (k : ℚ)) =
        ∑ m ∈ Finset.range ((i : ℕ) + (j : ℕ)),
          Polynomial.C ((β (m + 1) : ℚ) * (((m + 1 : ℕ) : ℚ)⁻¹)) *
            (binomPoly m).comp (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) := by
      rw [hsub, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _)]
    rw [hdiv]
    have hrearr : Polynomial.C (dN : ℚ) * (Polynomial.C (cCoeff q k : ℚ) *
        ∑ m ∈ Finset.range ((i : ℕ) + (j : ℕ)),
          Polynomial.C ((β (m + 1) : ℚ) * (((m + 1 : ℕ) : ℚ)⁻¹)) *
            (binomPoly m).comp (Polynomial.X + Polynomial.C ((k : ℚ) - 1))) =
        Polynomial.C (cCoeff q k : ℚ) *
          ∑ m ∈ Finset.range ((i : ℕ) + (j : ℕ)),
            Polynomial.C ((dN : ℚ) * (((m + 1 : ℕ) : ℚ)⁻¹) * (β (m + 1) : ℚ)) *
              (binomPoly m).comp (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) := by
      rw [← mul_assoc, mul_comm (Polynomial.C (dN : ℚ)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by rw [← mul_assoc, ← map_mul]; congr 2; ring
    rw [hrearr]
    refine IsIntValued.int_mul (cCoeff q k) (IsIntValued.sum _ _ fun m hm => ?_)
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hmN : m + 1 ≤ 2 * paramC q - 2 := by
      rw [Finset.mem_range] at hm
      have hi := i.isLt
      have hj := j.isLt
      omega
    rcases dvd_lcmUpTo hm1 hmN with ⟨t, ht⟩
    have hrat : (dN : ℚ) * (((m + 1 : ℕ) : ℚ)⁻¹) * (β (m + 1) : ℚ) = ((t : ℤ) * β (m + 1) : ℤ) := by
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hcast : (dN : ℚ) = ((m + 1 : ℕ) : ℚ) * (t : ℚ) := by exact_mod_cast ht
      rw [hcast]
      push_cast
      field_simp [hne]
    rw [hrat]
    have hshift : (binomPoly m).comp (Polynomial.X + Polynomial.C ((k : ℚ) - 1)) =
        (binomPoly m).comp (Polynomial.X + Polynomial.C (((k : ℤ) - 1 : ℤ) : ℚ)) := by
      push_cast; rfl
    rw [hshift]
    exact IsIntValued.int_mul _ (IsIntValued.binomPoly_shift m ((k : ℤ) - 1))
  have h_dQ_deg : (Polynomial.C (dN : ℚ) * Q).natDegree ≤ D :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) hQ_deg
  rcases isIntValued_eq_sum_binomPoly_shift (-1 : ℤ) D (Polynomial.C (dN : ℚ) * Q) h_dQ_int h_dQ_deg with ⟨α, hα⟩
  have hsub1 : Polynomial.X + Polynomial.C ((-1 : ℤ) : ℚ) = Polynomial.X - 1 := by
    simp [sub_eq_add_neg]
  rw [hsub1] at hα
  refine ⟨⟨α, hα⟩, ?_⟩
  have h_d2Q' : Polynomial.C ((dN : ℚ) ^ 2) * Polynomial.derivative Q =
      Polynomial.C (dN : ℚ) * Polynomial.derivative (Polynomial.C (dN : ℚ) * Q) := by
    rw [Polynomial.derivative_C_mul, ← mul_assoc, ← map_mul, sq]
  rw [h_d2Q', hα, map_sum, Finset.mul_sum]
  have hDle : D ≤ 2 * paramC q - 2 := by
    have hi := i.isLt; have hj := j.isLt; omega
  have h_d2Q'_int : IsIntValued (∑ s ∈ Finset.range (D + 1),
      Polynomial.C (dN : ℚ) * Polynomial.derivative (Polynomial.C (α s : ℚ) * (binomPoly s).comp (Polynomial.X - 1))) := by
    refine IsIntValued.sum _ _ fun s hs => ?_
    rw [Polynomial.derivative_C_mul]
    have hsub1' : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C (-1 : ℚ) := by
      simp [sub_eq_add_neg]
    rw [hsub1', binomPoly_shift_derivative, Finset.mul_sum, Finset.mul_sum]
    refine IsIntValued.sum _ _ fun u hu => ?_
    have hus : u < s := Finset.mem_range.mp hu
    have hsD : s ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsu1 : 1 ≤ s - u := by omega
    have hsuN : s - u ≤ 2 * paramC q - 2 := by omega
    rcases dvd_lcmUpTo hsu1 hsuN with ⟨t, ht⟩
    have hcoeff : (dN : ℚ) * (α s : ℚ) * ((-1 : ℚ) ^ (s - 1 - u) / ((s - u : ℕ) : ℚ)) =
        (((t : ℤ) * α s * (-1 : ℤ) ^ (s - 1 - u) : ℤ) : ℚ) := by
      have hne : ((s - u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : (dN : ℚ) = ((s - u : ℕ) : ℚ) * (t : ℚ) := by exact_mod_cast ht
      rw [hcast]
      push_cast
      field_simp [hne]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hcoeff]
    have hshift : (binomPoly u).comp (Polynomial.X + Polynomial.C (-1 : ℚ)) =
        (binomPoly u).comp (Polynomial.X + Polynomial.C ((-1 : ℤ) : ℚ)) := by simp
    rw [hshift]
    exact IsIntValued.int_mul _ (IsIntValued.binomPoly_shift u (-1 : ℤ))
  have h_d2Q'_deg : (∑ s ∈ Finset.range (D + 1),
      Polynomial.C (dN : ℚ) * Polynomial.derivative (Polynomial.C (α s : ℚ) * (binomPoly s).comp (Polynomial.X - 1))).natDegree ≤ D := by
    rw [← Finset.mul_sum, ← map_sum, ← hα, ← h_d2Q']
    exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (Polynomial.natDegree_derivative_le Q) (le_trans (Nat.sub_le _ _) hQ_deg))
  rcases isIntValued_eq_sum_binomPoly_shift (-1 : ℤ) D _ h_d2Q'_int h_d2Q'_deg with ⟨α', hα'⟩
  rw [hsub1] at hα'
  exact ⟨α', hα'⟩

/-! ### Lemma 4.2: Entrywise `p`-adic Lower Bounds on `E_pole` and `E_poly` -/

lemma padicValGe_z_pow_mul_harm1 (p k : ℕ) [hp : Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    PadicValGe p ((z : ℚ) ^ k * harm1 k ((z : ℚ)⁻¹)) (-(Nat.log p k : ℤ)) := by
  unfold harm1
  rw [Finset.mul_sum]
  refine PadicValGe.sum _ _ _ fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hr0 : r ≠ 0 := by omega
  have hz' : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow : (z : ℚ) ^ k * ((z : ℚ)⁻¹ ^ r / (r : ℚ)) = ((z ^ (k - r) : ℤ) : ℚ) / (r : ℚ) := by
    rw [Int.cast_pow, inv_pow, mul_div_assoc', ← div_eq_mul_inv]
    have hsplit : (z : ℚ) ^ k = (z : ℚ) ^ (k - r) * (z : ℚ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr.2]
    rw [hsplit]
    have hzr : (z : ℚ) ^ r ≠ 0 := pow_ne_zero r hz'
    field_simp [hzr]
  rw [hpow]
  refine ((PadicValGe.of_intCast p (z ^ (k - r))).div_nat hr0).of_le ?_
  have hle : padicValNat p r ≤ Nat.log p k :=
    le_trans (@padicValNat_le_log p r hp hr0) (Nat.log_mono_right hr.2)
  omega

lemma padicValGe_z_pow_mul_harm2 (p k : ℕ) [hp : Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    PadicValGe p ((z : ℚ) ^ k * harm2 k ((z : ℚ)⁻¹)) (-(2 * (Nat.log p k : ℤ))) := by
  unfold harm2
  rw [Finset.mul_sum]
  refine PadicValGe.sum _ _ _ fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hr0 : r ≠ 0 := by omega
  have hz' : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hpow : (z : ℚ) ^ k * ((z : ℚ)⁻¹ ^ r / ((r : ℚ) ^ 2)) =
      ((z ^ (k - r) : ℤ) : ℚ) / (((r * r : ℕ) : ℚ)) := by
    rw [Int.cast_pow, Nat.cast_mul, ← sq, inv_pow, mul_div_assoc', ← div_eq_mul_inv]
    have hsplit : (z : ℚ) ^ k = (z : ℚ) ^ (k - r) * (z : ℚ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr.2]
    rw [hsplit]
    have hzr : (z : ℚ) ^ r ≠ 0 := pow_ne_zero r hz'
    field_simp [hzr]
  rw [hpow]
  refine ((PadicValGe.of_intCast p (z ^ (k - r))).div_nat (mul_ne_zero hr0 hr0)).of_le ?_
  rw [padicValNat.mul hr0 hr0]
  have hle : padicValNat p r ≤ Nat.log p k :=
    le_trans (@padicValNat_le_log p r hp hr0) (Nat.log_mono_right hr.2)
  omega

/-- Lemma 4.2 (part 1): Entrywise `p`-adic lower bound on `E_pole`. -/
theorem lem_entry_vp_Epole (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (z a b d : ℤ) (hz : z ≠ 0)
    (i j : Fin (paramC q)) :
    PadicValGe p (Epole q z a b d i j) (-(2 * (Nat.log p (2 * paramC q) : ℤ))) := by
  unfold Epole LqPole
  refine PadicValGe.sum _ _ _ fun k hk => ?_
  have hkle : k ≤ paramA q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk2C : k ≤ 2 * paramC q := by
    have h2C := two_mul_paramC hq
    unfold paramA at hkle
    omega
  rcases binomPoly_eval_int_isInt (i : ℕ) (-(k : ℤ)) with ⟨mi, hmi⟩
  rcases binomPoly_eval_int_isInt (j : ℕ) (-(k : ℤ)) with ⟨mj, hmj⟩
  have hprod_int : (cCoeff q k : ℚ) * (binomPoly (i : ℕ) * binomPoly (j : ℕ)).eval (-(k : ℚ)) =
      ((cCoeff q k * mi * mj : ℤ) : ℚ) := by
    rw [Polynomial.eval_mul]
    have hcast : (-(k : ℚ)) = ((-(k : ℤ) : ℤ) : ℚ) := by simp
    rw [hcast, hmi, hmj]
    push_cast
    ring
  rw [hprod_int, mul_assoc]
  have hfirst : PadicValGe p ((cCoeff q k * mi * mj : ℤ) : ℚ) 0 := PadicValGe.of_intCast p _
  have hsecond : PadicValGe p ((z : ℚ) ^ k *
      (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹)))
      (-(2 * (Nat.log p (2 * paramC q) : ℤ))) := by
    have hexp : (z : ℚ) ^ k *
        (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹)) =
        ((-(a * z ^ k) : ℤ) : ℚ) + (b : ℚ) * ((z : ℚ) ^ k * harm1 k ((z : ℚ)⁻¹)) -
          (d : ℚ) * ((z : ℚ) ^ k * harm2 k ((z : ℚ)⁻¹)) := by
      push_cast; ring
    rw [hexp]
    have hlog : Nat.log p k ≤ Nat.log p (2 * paramC q) := Nat.log_mono_right hk2C
    have h1 : PadicValGe p ((-(a * z ^ k) : ℤ) : ℚ) (-(2 * (Nat.log p (2 * paramC q) : ℤ))) :=
      (PadicValGe.of_intCast p _).of_le (by omega)
    have h2 : PadicValGe p ((b : ℚ) * ((z : ℚ) ^ k * harm1 k ((z : ℚ)⁻¹)))
        (-(2 * (Nat.log p (2 * paramC q) : ℤ))) := by
      have hb := (PadicValGe.of_intCast p b).mul (padicValGe_z_pow_mul_harm1 p k z hz)
      exact hb.of_le (by omega)
    have h3 : PadicValGe p ((d : ℚ) * ((z : ℚ) ^ k * harm2 k ((z : ℚ)⁻¹)))
        (-(2 * (Nat.log p (2 * paramC q) : ℤ))) := by
      have hd := (PadicValGe.of_intCast p d).mul (padicValGe_z_pow_mul_harm2 p k z hz)
      exact hd.of_le (by omega)
    exact (h1.add h2).sub h3
  simpa using hfirst.mul hsecond

/-- Lemma 4.2 (part 2): Entrywise `p`-adic lower bound on `E_poly`. -/
theorem lem_entry_vp_Epoly (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z b d : ℤ) (hz1 : z ≠ 1) (i j : Fin (paramC q)) :
    PadicValGe p (Epoly q z b d i j)
      (-(max 0 ((i : ℤ) + (j : ℤ) - (3 * (q : ℤ) + 1)) * (padicValInt p (z - 1) : ℤ)) -
        2 * (Nat.log p (2 * paramC q) : ℤ)) := by
  unfold Epoly
  by_cases hle : (i : ℕ) + (j : ℕ) ≤ 3 * q + 1
  · have hF_deg : (binomPoly (i : ℕ) * binomPoly (j : ℕ)).natDegree ≤ 3 * q + 1 := by
      calc (binomPoly (i : ℕ) * binomPoly (j : ℕ)).natDegree
          ≤ (binomPoly (i : ℕ)).natDegree + (binomPoly (j : ℕ)).natDegree := Polynomial.natDegree_mul_le
        _ = (i : ℕ) + (j : ℕ) := by rw [binomPoly_natDegree, binomPoly_natDegree]
        _ ≤ 3 * q + 1 := hle
    have hQ0 : quotPoly q (binomPoly (i : ℕ) * binomPoly (j : ℕ)) = 0 :=
      quotPoly_eq_zero_of_natDegree_le q hq _ hF_deg
    rw [LqPoly_eq_evalTr, hQ0]
    simp [PadicValGe.zero]
  · have hz1' : (z : ℚ) ≠ 1 := by exact_mod_cast hz1
    have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [LqPoly_eq_evalTr]
    rcases lem_binom_quot q hq hq5 i j with ⟨⟨α, hα⟩, ⟨α', hα'⟩⟩
    set Q := quotPoly q (binomPoly (i : ℕ) * binomPoly (j : ℕ))
    set D := (i : ℕ) + (j : ℕ) - (3 * q + 2)
    set dN := lcmUpTo (2 * paramC q - 2)
    have hdN0 : dN ≠ 0 := lcmUpTo_ne_zero _
    have hdN_q : (dN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdN0
    have hD1 : (D + 1 : ℤ) = max 0 ((i : ℤ) + (j : ℤ) - (3 * (q : ℤ) + 1)) := by
      have : (i : ℕ) + (j : ℕ) ≥ 3 * q + 2 := by omega
      have hmax : max (0 : ℤ) ((i : ℤ) + (j : ℤ) - (3 * (q : ℤ) + 1)) =
          (i : ℤ) + (j : ℤ) - (3 * (q : ℤ) + 1) := max_eq_right (by omega)
      rw [hmax]
      simp only [D]
      omega
    have hlog_dN : padicValNat p dN ≤ Nat.log p (2 * paramC q) :=
      le_trans (padicValNat_lcmUpTo_le p (2 * paramC q - 2)) (Nat.log_mono_right (Nat.sub_le _ _))
    have hterm_val : ∀ (c : ℕ → ℤ),
        PadicValGe p (evalTr (z : ℚ) (∑ s ∈ Finset.range (D + 1),
          Polynomial.C (c s : ℚ) * (binomPoly s).comp (Polynomial.X - 1)))
          (-((D + 1 : ℤ) * (padicValInt p (z - 1) : ℤ))) := by
      intro c
      rw [evalTr_sum]
      refine PadicValGe.sum _ _ _ fun s hs => ?_
      have hsle : s ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [evalTr_C_mul, evalTr_binomPoly_sub_one (z : ℚ) hz1' s]
      have hcast : ((z : ℚ) - 1) = ((z - 1 : ℤ) : ℚ) := by push_cast; ring
      rw [hcast]
      have h1 := (PadicValGe.of_intCast p (c s)).mul ((PadicValGe.inv_int (p := p) hzsub).pow (s + 1))
      refine h1.of_le ?_
      have hnn : (0 : ℤ) ≤ (padicValInt p (z - 1) : ℤ) := Nat.cast_nonneg _
      have hs1 : ((s + 1 : ℕ) : ℤ) ≤ (D + 1 : ℤ) := by omega
      nlinarith
    have hQ_eval : evalTr (z : ℚ) Q =
        (evalTr (z : ℚ) (∑ s ∈ Finset.range (D + 1),
          Polynomial.C (α s : ℚ) * (binomPoly s).comp (Polynomial.X - 1))) / (dN : ℚ) := by
      rw [← hα, evalTr_C_mul, mul_div_cancel_left₀ _ hdN_q]
    have hQd_eval : evalTr (z : ℚ) (Polynomial.derivative Q) =
        (evalTr (z : ℚ) (∑ s ∈ Finset.range (D + 1),
          Polynomial.C (α' s : ℚ) * (binomPoly s).comp (Polynomial.X - 1))) / ((dN * dN : ℕ) : ℚ) := by
      rw [← hα', evalTr_C_mul, Nat.cast_mul, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hdN_q)]
    have h1 : PadicValGe p (-(b : ℚ) * evalTr (z : ℚ) Q)
        (-(max 0 ((i : ℤ) + (j : ℤ) - (3 * (q : ℤ) + 1)) * (padicValInt p (z - 1) : ℤ)) -
          2 * (Nat.log p (2 * paramC q) : ℤ)) := by
      rw [hQ_eval]
      have h := (PadicValGe.of_intCast p (-b)).mul ((hterm_val α).div_nat hdN0)
      rw [Int.cast_neg] at h
      refine h.of_le ?_
      rw [← hD1]
      omega
    have h2 : PadicValGe p ((d : ℚ) * evalTr (z : ℚ) (Polynomial.derivative Q))
        (-(max 0 ((i : ℤ) + (j : ℤ) - (3 * (q : ℤ) + 1)) * (padicValInt p (z - 1) : ℤ)) -
          2 * (Nat.log p (2 * paramC q) : ℤ)) := by
      rw [hQd_eval]
      have h := (PadicValGe.of_intCast p d).mul ((hterm_val α').div_nat (mul_ne_zero hdN0 hdN0))
      rw [padicValNat.mul hdN0 hdN0] at h
      refine h.of_le ?_
      rw [← hD1]
      omega
    exact h1.sub h2

/-! ## Section 5: Proposition 4.3 (`(z - 1)`-adic, Small-Prime, and Large-Prime Bounds) -/

private lemma sum_max_zero_sub_half (q : ℕ) (hq : Odd q) :
    2 * (∑ i : Fin (paramC q), max (0 : ℤ) ((i : ℤ) - (((3 * q + 1) / 2 : ℕ) : ℤ))) =
      (q : ℤ) * ((q : ℤ) - 1) := by
  rcases hq with ⟨m, rfl⟩
  have hC : paramC (2 * m + 1) = 5 * m + 3 := by unfold paramC; omega
  have hH : (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 := by omega
  rw [Fin.sum_univ_eq_sum_range (fun i => max (0 : ℤ) ((i : ℤ) - (((3 * (2 * m + 1) + 1) / 2 : ℕ) : ℤ)))]
  rw [hC, hH]
  have hsplit : ∑ i ∈ Finset.range (5 * m + 3), max (0 : ℤ) ((i : ℤ) - ((3 * m + 2 : ℕ) : ℤ)) =
      ∑ k ∈ Finset.range (2 * m + 1), (k : ℤ) := by
    have hrange : 5 * m + 3 = (3 * m + 2) + (2 * m + 1) := by omega
    rw [hrange, Finset.sum_range_add]
    have hzero : ∑ i ∈ Finset.range (3 * m + 2), max (0 : ℤ) ((i : ℤ) - ((3 * m + 2 : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact max_eq_left (by omega)
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ((3 * m + 2 + k : ℕ) : ℤ) - ((3 * m + 2 : ℕ) : ℤ) = (k : ℤ) := by push_cast; ring
    rw [this]
    exact max_eq_right (Nat.cast_nonneg k)
  rw [hsplit]
  have hgauss : 2 * ∑ k ∈ Finset.range (2 * m + 1), k = (2 * m + 1) * (2 * m) := by
    have h := Finset.sum_range_id_mul_two (2 * m + 1)
    rw [Nat.mul_comm] at h
    simpa using h
  have hgaussZ : 2 * ∑ k ∈ Finset.range (2 * m + 1), (k : ℤ) = ((2 * m + 1 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_mul]
    exact_mod_cast hgauss
  rw [hgaussZ]
  push_cast
  ring

/-- Proposition 4.3 (unified bound for all primes `p`):
`v_p(J_q) ≥ -q(q-1) v_p(z - 1) - 2C ⌊log_p(2C)⌋`.
Note `q(q - 1) = A^2 / 16 - A / 4`. -/
theorem prop_small_primes_all (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    PadicValGe p (Jq q z a b d)
      (-((q : ℤ) * ((q : ℤ) - 1) * (padicValInt p (z - 1) : ℤ)) -
        2 * (paramC q : ℤ) * (Nat.log p (2 * paramC q) : ℤ)) := by
  rw [← det_EqMat]
  refine PadicValGe.det (EqMat q z a b d) _ fun σ => ?_
  let dWt : Fin (paramC q) → ℤ := fun i => max (0 : ℤ) ((i : ℤ) - (((3 * q + 1) / 2 : ℕ) : ℤ))
  have hhalf : 2 * (((3 * q + 1) / 2 : ℕ) : ℤ) = 3 * (q : ℤ) + 1 := by
    rcases hq with ⟨m, rfl⟩; omega
  have hentry : ∀ i : Fin (paramC q),
      PadicValGe p (EqMat q z a b d (σ i) i)
        (-((dWt (σ i) + dWt i) * (padicValInt p (z - 1) : ℤ)) -
          2 * (Nat.log p (2 * paramC q) : ℤ)) := by
    intro i
    change PadicValGe p (Epole q z a b d (σ i) i + Epoly q z b d (σ i) i) _
    have hnn_d : 0 ≤ dWt (σ i) + dWt i := add_nonneg (le_max_left _ _) (le_max_left _ _)
    have hnn_v : (0 : ℤ) ≤ (padicValInt p (z - 1) : ℤ) := Nat.cast_nonneg _
    have h1 : PadicValGe p (Epole q z a b d (σ i) i)
        (-((dWt (σ i) + dWt i) * (padicValInt p (z - 1) : ℤ)) -
          2 * (Nat.log p (2 * paramC q) : ℤ)) :=
      (lem_entry_vp_Epole p q hq z a b d hz0 (σ i) i).of_le (by nlinarith)
    have hmax_le : max (0 : ℤ) (((σ i : ℕ) : ℤ) + ((i : ℕ) : ℤ) - (3 * (q : ℤ) + 1)) ≤
        dWt (σ i) + dWt i := by
      refine max_le hnn_d ?_
      have ha : ((σ i : ℕ) : ℤ) - (((3 * q + 1) / 2 : ℕ) : ℤ) ≤ dWt (σ i) := le_max_right _ _
      have hb : ((i : ℕ) : ℤ) - (((3 * q + 1) / 2 : ℕ) : ℤ) ≤ dWt i := le_max_right _ _
      linarith
    have h2 : PadicValGe p (Epoly q z b d (σ i) i)
        (-((dWt (σ i) + dWt i) * (padicValInt p (z - 1) : ℤ)) -
          2 * (Nat.log p (2 * paramC q) : ℤ)) :=
      (lem_entry_vp_Epoly p q hq hq5 z b d hz1 (σ i) i).of_le (by nlinarith)
    exact h1.add h2
  have hprod := PadicValGe.prod Finset.univ (fun i => EqMat q z a b d (σ i) i)
    (fun i => -((dWt (σ i) + dWt i) * (padicValInt p (z - 1) : ℤ)) - 2 * (Nat.log p (2 * paramC q) : ℤ))
    (fun i _ => hentry i)
  refine hprod.of_le ?_
  have hsum : ∑ i : Fin (paramC q),
      (-((dWt (σ i) + dWt i) * (padicValInt p (z - 1) : ℤ)) - 2 * (Nat.log p (2 * paramC q) : ℤ)) =
      -((2 * ∑ i : Fin (paramC q), dWt i) * (padicValInt p (z - 1) : ℤ)) -
        2 * (paramC q : ℤ) * (Nat.log p (2 * paramC q) : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Equiv.sum_comp σ dWt]
    ring
  rw [hsum, sum_max_zero_sub_half q hq]

/-- Proposition 4.3 (part 2a): For `p ∤ (z - 1)`, `v_p(J_q) ≥ -2C ⌊log_p(2C)⌋`. -/
theorem prop_small_primes_not_dvd (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hpz1 : ¬((p : ℤ) ∣ (z - 1))) :
    PadicValGe p (Jq q z a b d) (-(2 * (paramC q : ℤ) * (Nat.log p (2 * paramC q) : ℤ))) := by
  have hv : padicValInt p (z - 1) = 0 := by
    unfold padicValInt
    refine padicValNat.eq_zero_of_not_dvd ?_
    intro hdvd
    apply hpz1
    exact Int.natCast_dvd.mpr hdvd
  simpa [hv] using prop_small_primes_all p q hq hq5 z a b d hz0 hz1

/-- Proposition 4.3 (part 2b): For `√(2C) < p ≤ 2C` with `p ∤ (z - 1)`, `v_p(J_q) ≥ -2C`. -/
theorem prop_medium_primes_uniform (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hpz1 : ¬((p : ℤ) ∣ (z - 1)))
    (hp2 : 2 * paramC q < p ^ 2) :
    PadicValGe p (Jq q z a b d) (-(2 * (paramC q : ℤ))) := by
  have hlog : Nat.log p (2 * paramC q) ≤ 1 := by
    have hlt : Nat.log p (2 * paramC q) < 2 :=
      (Nat.log_lt_iff_lt_pow hp.out.one_lt (by unfold paramC; omega)).mpr hp2
    omega
  refine (prop_small_primes_not_dvd p q hq hq5 z a b d hz0 hz1 hpz1).of_le ?_
  have hle : (Nat.log p (2 * paramC q) : ℤ) ≤ 1 := by exact_mod_cast hlog
  nlinarith

/-- Helper: For `p ∤ (z - 1)`, `v_p(Tr r z) ≥ 0` for every `r : ℕ`. -/
lemma padicValGe_Tr_zero (p r : ℕ) [hp : Fact p.Prime] (z : ℤ) (hz1 : z ≠ 1)
    (hpz1 : ¬((p : ℤ) ∣ (z - 1))) :
    PadicValGe p (Tr r (z : ℚ)) 0 := by
  rw [Tr_eq_TrNum_div r z hz1]
  have hcast : ((z : ℚ) - 1) ^ (r + 1) = (((z - 1) ^ (r + 1) : ℤ) : ℚ) := by push_cast; ring
  rw [hcast]
  have hzpow : (z - 1) ^ (r + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz1)
  have hv : padicValInt p ((z - 1) ^ (r + 1)) = 0 := by
    unfold padicValInt
    rw [Int.natAbs_pow]
    refine padicValNat.eq_zero_of_not_dvd ?_
    intro hdvd
    apply hpz1
    exact Int.natCast_dvd.mpr (hp.out.dvd_of_dvd_pow hdvd)
  simpa [hv] using (PadicValGe.of_intCast p (TrNum r z)).div_int hzpow

private lemma p_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬(p ∣ n.factorial) := by
  induction n with
  | zero => simpa using hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle := Nat.le_of_dvd (Nat.succ_pos n) h1
      omega
    · exact ih (by omega) h2

/-- Proposition 4.3 (part 2c): For `p > A` with `p ∤ (z - 1)`, `v_p(J_q) ≥ 0`. -/
theorem prop_large_primes_integral (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hpz1 : ¬((p : ℤ) ∣ (z - 1)))
    (hpA : paramA q < p) :
    PadicValGe p (Jq q z a b d) 0 := by
  have hHpole : ∀ i j : Fin (paramC q), PadicValGe p (Hpole q z a b d i j) 0 := by
    intro i j
    unfold Hpole LqPole
    refine PadicValGe.sum _ _ 0 fun k hk => ?_
    have hkle : k ≤ paramA q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hlogk : Nat.log p k = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (lt_of_le_of_lt hkle hpA))
    have h1 := PadicValGe.of_intCast p (cCoeff q k * (-(k : ℤ)) ^ ((i : ℕ) + (j : ℕ)))
    have h2 : PadicValGe p ((z : ℚ) ^ k *
        (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹))) 0 := by
      have hexp : (z : ℚ) ^ k *
          (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹)) =
          ((-(a * z ^ k) : ℤ) : ℚ) + (b : ℚ) * ((z : ℚ) ^ k * harm1 k ((z : ℚ)⁻¹)) -
            (d : ℚ) * ((z : ℚ) ^ k * harm2 k ((z : ℚ)⁻¹)) := by
        push_cast; ring
      rw [hexp]
      have ha' := PadicValGe.of_intCast p (-(a * z ^ k))
      have hb' := (PadicValGe.of_intCast p b).mul (padicValGe_z_pow_mul_harm1 p k z hz0)
      have hd' := (PadicValGe.of_intCast p d).mul (padicValGe_z_pow_mul_harm2 p k z hz0)
      rw [hlogk] at hb' hd'
      exact (ha'.add (by simpa using hb')).sub (by simpa using hd')
    have hprod := h1.mul h2
    simpa [Polynomial.eval_pow, Polynomial.eval_X, mul_assoc] using hprod
  have hHpoly : ∀ i j : Fin (paramC q), PadicValGe p (Hpoly q z b d i j) 0 := by
    intro i j
    unfold Hpoly
    rw [LqPoly_eq_evalTr]
    rcases quotPoly_monomial_int_div q ((i : ℕ) + (j : ℕ)) with ⟨Q_int, hQ⟩
    have hscale : PadicValGe p (RqScale q) 0 := by
      unfold RqScale
      have hBp : paramB q < p := by unfold paramA paramB at *; omega
      have hvB : padicValNat p ((paramB q).factorial * (paramB q).factorial) = 0 := by
        refine padicValNat.eq_zero_of_not_dvd ?_
        intro hdvd
        have h1 : p ∣ (paramB q).factorial := by
          rcases hp.out.dvd_mul.mp hdvd with h | h <;> exact h
        exact p_not_dvd_factorial_of_lt hp.out hBp h1
      have hcast : (((paramB q).factorial : ℚ) ^ 2) = (((paramB q).factorial * (paramB q).factorial : ℕ) : ℚ) := by
        push_cast; ring
      rw [hcast]
      have h := (PadicValGe.of_natCast p (paramA q).factorial).div_nat
        (mul_ne_zero (Nat.factorial_ne_zero (paramB q)) (Nat.factorial_ne_zero (paramB q)))
      rw [hvB] at h
      simpa using h
    have heval_int : ∀ R : Polynomial ℤ, PadicValGe p (evalTr (z : ℚ) (R.map (Int.castRingHom ℚ))) 0 := by
      intro R
      unfold evalTr
      refine PadicValGe.sum _ _ 0 fun r _ => ?_
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
      simpa using (PadicValGe.of_intCast p (R.coeff r)).mul (padicValGe_Tr_zero p r z hz1 hpz1)
    rw [hQ, evalTr_C_mul, Polynomial.derivative_C_mul, evalTr_C_mul, Polynomial.derivative_map]
    have h1 := ((PadicValGe.of_intCast p (-b)).mul hscale).mul (heval_int Q_int)
    have h2 := ((PadicValGe.of_intCast p d).mul hscale).mul (heval_int (Polynomial.derivative Q_int))
    simpa [mul_assoc] using h1.sub h2
  have hHq_det : PadicValGe p (Hq q z a b d).det 0 := by
    refine PadicValGe.det (Hq q z a b d) 0 fun σ => ?_
    simpa using PadicValGe.prod Finset.univ (fun i => Hq q z a b d (σ i) i) (fun _ => 0)
      fun i _ => (hHpole (σ i) i).add (hHpoly (σ i) i)
  unfold Jq
  have hnorm_nat : hankelNormProd q =
      ((∏ i ∈ Finset.range (paramC q), (i.factorial * i.factorial) : ℕ) : ℚ) := by
    unfold hankelNormProd
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hnorm_ne : (∏ i ∈ Finset.range (paramC q), (i.factorial * i.factorial)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero i)
  have hv_norm : padicValNat p (∏ i ∈ Finset.range (paramC q), (i.factorial * i.factorial)) = 0 := by
    refine padicValNat.eq_zero_of_not_dvd ?_
    intro hdvd
    rcases (Prime.dvd_finsetProd_iff hp.out.prime _).mp hdvd with ⟨i, hi, hidvd⟩
    rw [Finset.mem_range] at hi
    have h1 : p ∣ i.factorial := by rcases hp.out.dvd_mul.mp hidvd with h | h <;> exact h
    have hCA : paramC q ≤ paramA q := by
      have h2C := two_mul_paramC hq
      unfold paramA
      omega
    exact p_not_dvd_factorial_of_lt hp.out (by omega) h1
  rw [hnorm_nat]
  have h := hHq_det.div_nat hnorm_ne
  rw [hv_norm] at h
  simpa using h



/-! ## Section 6: Divided-Difference Determinant Bound and Laplace–Cauchy–Binet Expansion -/

/-- Vandermonde product `∏_{i < j} (x j - x i)` in `ℤ`. -/
def vandermondeProd {s : ℕ} (x : Fin s → ℤ) : ℤ :=
  ∏ i : Fin s, ∏ j : Fin s, if i < j then x j - x i else 1

lemma vandermondeProd_zero (x : Fin 0 → ℤ) : vandermondeProd x = 1 := by
  simp [vandermondeProd]

lemma vandermondeProd_succ {s : ℕ} (x : Fin (s + 1) → ℤ) :
    vandermondeProd x =
      (∏ r : Fin s, (x r.succ - x 0)) * vandermondeProd (fun r : Fin s => x r.succ) := by
  unfold vandermondeProd
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [Fin.succ_pos r]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_succ]
    have h0 : ¬(i.succ < (0 : Fin (s + 1))) := not_lt_of_ge (Fin.zero_le _)
    simp [h0, Fin.succ_lt_succ_iff]

lemma vandermondeProd_ne_zero {s : ℕ} {x : Fin s → ℤ} (hx : Function.Injective x) :
    vandermondeProd x ≠ 0 := by
  unfold vandermondeProd
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs with h
  · exact sub_ne_zero.mpr (fun heq => ne_of_gt h (hx heq))
  · exact one_ne_zero

/-- Row operation: subtracting row `k0` from each row `i ∈ S` (where `k0 ∉ S`) and dividing row `i`
by `c i ≠ 0` divides `det M` by `∏ i ∈ S, c i`. -/
lemma det_row_sub_div {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k0 : Fin n)
    (S : Finset (Fin n)) (hk0 : k0 ∉ S) (c : Fin n → ℚ) (hc : ∀ i ∈ S, c i ≠ 0) :
    M.det = (∏ i ∈ S, c i) *
      (Matrix.of fun i j => if i ∈ S then (c i)⁻¹ * (M i j - M k0 j) else M i j).det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, ↓reduceIte]
    rfl
  | @insert a s ha ih =>
    have hk0_ne : k0 ≠ a := fun h => hk0 (h ▸ Finset.mem_insert_self a s)
    have hk0_s : k0 ∉ s := fun h => hk0 (Finset.mem_insert_of_mem h)
    have hcs : ∀ i ∈ s, c i ≠ 0 := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hca : c a ≠ 0 := hc a (Finset.mem_insert_self a s)
    let Ms : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ s then (c i)⁻¹ * (M i j - M k0 j) else M i j
    let Mins : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ insert a s then (c i)⁻¹ * (M i j - M k0 j) else M i j
    have hEq : Mins = Ms.updateRow a ((c a)⁻¹ • (Ms a - Ms k0)) := by
      ext i j
      by_cases hia : i = a
      · subst hia
        simp [Mins, Ms, ha, hk0_s, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
      · simp [Mins, Ms, hia]
    have hdet_ins : Mins.det = (c a)⁻¹ * Ms.det := by
      rw [hEq, Matrix.det_updateRow_smul, sub_eq_add_neg, Matrix.det_updateRow_add,
        Matrix.updateRow_eq_self]
      have hzero : (Ms.updateRow a (-Ms k0)).det = 0 := by
        have hneg : Ms.updateRow a (-Ms k0) = Ms.updateRow a ((-1 : ℚ) • Ms k0) := by
          ext i j; by_cases hia : i = a <;> simp [hia]
        rw [hneg, Matrix.det_updateRow_smul]
        have hdup : (Ms.updateRow a (Ms k0)).det = 0 :=
          Matrix.det_zero_of_row_eq (Ne.symm hk0_ne) (by simp [Matrix.updateRow_self, Matrix.updateRow_ne hk0_ne])
        rw [hdup, mul_zero]
      rw [hzero, add_zero]
    rw [Finset.prod_insert ha, mul_assoc]
    change M.det = c a * ((∏ i ∈ s, c i) * Mins.det)
    rw [hdet_ins, ih hk0_s hcs]
    change (∏ i ∈ s, c i) * Ms.det = c a * ((∏ i ∈ s, c i) * ((c a)⁻¹ * Ms.det))
    field_simp [hca]

/-- Divided-difference `p`-adic determinant lower bound (simultaneously proving Schur polynomial
integrality and the `H_poly` row-valuation bound). -/
lemma det_divided_diff_padicValGe {p n : ℕ} [hp : Fact p.Prime] (g : ℤ) :
    ∀ (s k : ℕ) (hks : k + s ≤ n) (x : Fin s → ℤ) (_hx : Function.Injective x)
      (P : Fin n → Polynomial ℤ) (M : Matrix (Fin n) (Fin n) ℚ),
      (∀ i : Fin n, (i : ℕ) < k → ∀ j : Fin n, PadicValGe p (M i j) 0) →
      (∀ r : Fin s, ∀ j : Fin n, M ⟨k + (r : ℕ), by omega⟩ j = (((P j).eval (x r) : ℤ) : ℚ)) →
      (∀ i : Fin n, k + s ≤ (i : ℕ) → ∀ j : Fin n, PadicValGe p (M i j) g) →
      PadicValGe p M.det ((padicValInt p (vandermondeProd x) : ℤ) + ((n - (k + s) : ℕ) : ℤ) * g) := by
  intro s
  induction s with
  | zero =>
    intro k hks x _ P M htop _ hbot
    rw [vandermondeProd_zero, show padicValInt p 1 = 0 from by
      unfold padicValInt; simp [padicValNat.eq_zero_of_not_dvd (p := p) hp.out.not_dvd_one]]
    simp only [Nat.add_zero, Nat.cast_zero, zero_add]
    refine PadicValGe.det M _ fun σ => ?_
    have hprod := PadicValGe.prod Finset.univ (fun i : Fin n => M (σ i) i)
      (fun i : Fin n => if (σ i : ℕ) < k then 0 else g) fun i _ => by
        split_ifs with h
        · exact htop (σ i) h i
        · exact hbot (σ i) (by omega) i
    refine hprod.of_le ?_
    have hsum : ∑ i : Fin n, (if (σ i : ℕ) < k then (0 : ℤ) else g) = ((n - k : ℕ) : ℤ) * g := by
      rw [Equiv.sum_comp σ (fun i : Fin n => if (i : ℕ) < k then (0 : ℤ) else g)]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun i : Fin n => ¬((i : ℕ) < k))).card = n - k := by
        have hbij : Finset.univ.filter (fun i : Fin n => ¬((i : ℕ) < k)) =
            (Finset.univ : Finset (Fin (n - k))).image (fun r : Fin (n - k) => ⟨k + (r : ℕ), by omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨(i : ℕ) - k, by omega⟩, by ext; simp; omega⟩
          · rintro ⟨r, rfl⟩; simp
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
          have hv := congrArg Fin.val h; ext; simp at hv; omega), Finset.card_univ, Fintype.card_fin]
      rw [hcard]
    rw [hsum]
  | succ s ih =>
    intro k hks x hx P M htop hmid hbot
    let k0 : Fin n := ⟨k, by omega⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < k + s + 1)
    have hk0_not : k0 ∉ S := by simp [S, k0]
    let c : Fin n → ℚ := fun i =>
      if h : (i : ℕ) - k < s + 1 then ((x ⟨(i : ℕ) - k, h⟩ - x 0 : ℤ) : ℚ) else 1
    have hc : ∀ i ∈ S, c i ≠ 0 := by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt : (i : ℕ) - k < s + 1 := by omega
      simp only [c, hlt, ↓reduceDIte]
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (fun heq => by
        have := hx heq
        have hval := congrArg Fin.val this
        simp at hval
        omega))
    let M' : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ S then (c i)⁻¹ * (M i j - M k0 j) else M i j
    have hdet_eq := det_row_sub_div M k0 S hk0_not c hc
    -- Define divided-difference polynomials Q j ∈ ℤ[X]
    let Q : Fin n → Polynomial ℤ := fun j =>
      (P j - Polynomial.C ((P j).eval (x 0))) /ₘ (Polynomial.X - Polynomial.C (x 0))
    have hQ_eval : ∀ (j : Fin n) (y : ℤ),
        (y - x 0) * (Q j).eval y = (P j).eval y - (P j).eval (x 0) := by
      intro j y
      have hmod : (P j - Polynomial.C ((P j).eval (x 0))) %ₘ (Polynomial.X - Polynomial.C (x 0)) = 0 := by
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval]
        simp
      have hdm := Polynomial.modByMonic_add_div (P j - Polynomial.C ((P j).eval (x 0)))
        (Polynomial.X - Polynomial.C (x 0))
      rw [hmod, zero_add] at hdm
      have hev := congrArg (Polynomial.eval y) hdm
      simpa [Q] using hev
    let x' : Fin s → ℤ := fun r => x r.succ
    have hx' : Function.Injective x' := fun a b h => Fin.succ_injective _ (hx h)
    have htop' : ∀ i : Fin n, (i : ℕ) < k + 1 → ∀ j : Fin n, PadicValGe p (M' i j) 0 := by
      intro i hi j
      have hiS : i ∉ S := by simp [S]; omega
      simp only [M', Matrix.of_apply, hiS, ↓reduceIte]
      by_cases hik : (i : ℕ) < k
      · exact htop i hik j
      · have hieq : i = ⟨k + (0 : Fin (s + 1)), by omega⟩ := by ext; simp; omega
        rw [hieq, hmid 0 j]
        exact PadicValGe.of_intCast p _
    have hmid' : ∀ r : Fin s, ∀ j : Fin n,
        M' ⟨(k + 1) + (r : ℕ), by omega⟩ j = (((Q j).eval (x' r) : ℤ) : ℚ) := by
      intro r j
      set idx : Fin n := ⟨(k + 1) + (r : ℕ), by omega⟩
      have hidxS : idx ∈ S := by simp [S, idx]; omega
      have hidx_eq : idx = ⟨k + (r.succ : ℕ), by omega⟩ := by ext; simp [idx]; omega
      have hk0_eq : k0 = ⟨k + ((0 : Fin (s + 1)) : ℕ), by omega⟩ := by ext; simp [k0]
      have hsub_lt : (idx : ℕ) - k < s + 1 := by simp [idx]; omega
      have hsub_fin : (⟨(idx : ℕ) - k, hsub_lt⟩ : Fin (s + 1)) = r.succ := by
        ext; simp [idx]; omega
      have hc_idx : c idx = ((x r.succ - x 0 : ℤ) : ℚ) := by
        simp only [c, hsub_lt, ↓reduceDIte, hsub_fin]
      have hc_ne : ((x r.succ - x 0 : ℤ) : ℚ) ≠ 0 := by rw [← hc_idx]; exact hc idx hidxS
      simp only [M', Matrix.of_apply, hidxS, ↓reduceIte, hc_idx]
      rw [hidx_eq, hmid r.succ j, hk0_eq, hmid 0 j]
      have hq_rat : ((x r.succ - x 0 : ℤ) : ℚ) * (((Q j).eval (x r.succ) : ℤ) : ℚ) =
          (((P j).eval (x r.succ) : ℤ) : ℚ) - (((P j).eval (x 0) : ℤ) : ℚ) := by
        exact_mod_cast hQ_eval j (x r.succ)
      rw [← hq_rat, inv_mul_cancel_left₀ hc_ne]
    have hbot' : ∀ i : Fin n, (k + 1) + s ≤ (i : ℕ) → ∀ j : Fin n, PadicValGe p (M' i j) g := by
      intro i hi j
      have hiS : i ∉ S := by simp [S]; omega
      simp only [M', Matrix.of_apply, hiS, ↓reduceIte]
      exact hbot i (by omega) j
    have hIH := ih (k + 1) (by omega) x' hx' Q M' htop' hmid' hbot'
    have hprod_c : (∏ i ∈ S, c i) = (((∏ r : Fin s, (x r.succ - x 0)) : ℤ) : ℚ) := by
      rw [Int.cast_prod]
      refine Finset.prod_bij (fun i hi => ⟨(i : ℕ) - k - 1, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 hi1 i2 hi2 h
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        have hv := congrArg Fin.val h
        ext; simp at hv; omega
      · intro r _
        refine ⟨⟨k + 1 + (r : ℕ), by omega⟩, by simp [S]; omega, ?_⟩
        ext; simp; omega
      · intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt : (i : ℕ) - k < s + 1 := by omega
        simp only [c, hlt, ↓reduceDIte]
        have hfin : (⟨(i : ℕ) - k, hlt⟩ : Fin (s + 1)) =
            (⟨(i : ℕ) - k - 1, by omega⟩ : Fin s).succ := by ext; simp; omega
        rw [hfin]
    rw [hdet_eq, hprod_c]
    have hmul := (PadicValGe.of_intCast_exact p (∏ r : Fin s, (x r.succ - x 0))).mul hIH
    refine hmul.of_le ?_
    have hne1 : (∏ r : Fin s, (x r.succ - x 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => sub_ne_zero.mpr (fun heq => Fin.succ_ne_zero r (hx heq))
    have hne2 : vandermondeProd x' ≠ 0 := vandermondeProd_ne_zero hx'
    have hvp_mul : padicValInt p (vandermondeProd x) =
        padicValInt p (∏ r : Fin s, (x r.succ - x 0)) + padicValInt p (vandermondeProd x') := by
      rw [vandermondeProd_succ x]
      unfold padicValInt
      rw [Int.natAbs_mul, padicValNat.mul (Int.natAbs_ne_zero.mpr hne1) (Int.natAbs_ne_zero.mpr hne2)]
    rw [hvp_mul]
    have hsub_eq : n - (k + (s + 1)) = n - (k + 1 + s) := by omega
    rw [hsub_eq]
    push_cast
    omega

/-- Multilinear row expansion of `det(A + B)` over subsets `I ⊆ Fin n`. -/
lemma det_add_eq_sum_subsets {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A + B).det =
      ∑ I : Finset (Fin n),
        (Matrix.of fun i j => if i ∈ I then A i j else B i j).det := by
  classical
  have haux : ∀ (S : Finset (Fin n)) (B' : Matrix (Fin n) (Fin n) ℚ),
      (Matrix.of fun i j => if i ∈ S then A i j + B' i j else B' i j).det =
        ∑ I ∈ S.powerset, (Matrix.of fun i j => if i ∈ I then A i j else B' i j).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro B'
      simp
    | @insert a s ha ih =>
      intro B'
      let Mbase : Matrix (Fin n) (Fin n) ℚ :=
        Matrix.of fun i j => if i ∈ s then A i j + B' i j else B' i j
      have hLHS : (Matrix.of fun i j => if i ∈ insert a s then A i j + B' i j else B' i j) =
          Mbase.updateRow a (A a + B' a) := by
        ext i j; by_cases hia : i = a <;> simp [Mbase, hia, Matrix.updateRow_self, Matrix.updateRow_ne]
      rw [hLHS, Matrix.det_updateRow_add]
      have hB : Mbase.updateRow a (B' a) = Mbase := by
        ext i j; by_cases hia : i = a <;> simp [Mbase, hia, ha, Matrix.updateRow_self, Matrix.updateRow_ne]
      have hA : Mbase.updateRow a (A a) =
          Matrix.of fun i j => if i ∈ s then A i j + (B'.updateRow a (A a)) i j else (B'.updateRow a (A a)) i j := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [Mbase, ha, Matrix.updateRow_self]
        · simp [Mbase, hia]
      rw [hB, hA, ih B', ih (B'.updateRow a (A a)), Finset.powerset_insert, Finset.sum_union]
      · rw [add_comm]
        congr 1
        rw [Finset.sum_image (fun I1 hI1 I2 hI2 h => by
          have ha1 : a ∉ I1 := fun hm => ha (Finset.mem_powerset.mp hI1 hm)
          have ha2 : a ∉ I2 := fun hm => ha (Finset.mem_powerset.mp hI2 hm)
          ext x
          by_cases hxa : x = a
          · subst hxa; simp [ha1, ha2]
          · have := Finset.ext_iff.mp h x; simpa [hxa] using this)]
        refine Finset.sum_congr rfl fun I hI => ?_
        have haI : a ∉ I := fun hm => ha (Finset.mem_powerset.mp hI hm)
        congr 1
        ext i j
        by_cases hia : i = a
        · subst hia; simp [haI, Matrix.updateRow_self]
        · simp [hia]
      · rw [Finset.disjoint_left]
        intro I hI1 hI2
        rcases Finset.mem_image.mp hI2 with ⟨J, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hI1 (Finset.mem_insert_self a J))
  have hAB : (Matrix.of fun i j => A i j + B i j) = A + B := rfl
  simpa [hAB] using haux Finset.univ B

lemma det_updateRow_finset_sum {n : ℕ} {α : Type*} (M : Matrix (Fin n) (Fin n) ℚ)
    (a : Fin n) (s : Finset α) (v : α → (Fin n → ℚ)) :
    (M.updateRow a (∑ k ∈ s, v k)).det = ∑ k ∈ s, (M.updateRow a (v k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : M.updateRow a 0 = M.updateRow a ((0 : ℚ) • M a) := by
      ext i j; by_cases h : i = a <;> simp [h]
    rw [h0, Matrix.det_updateRow_smul, zero_mul]
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.det_updateRow_add, ih]

/-- Multilinear row expansion when rows `i ∈ T` are sums `∑ k : Fin m, v i k`. -/
lemma det_row_sum_expansion {n m : ℕ} (v : Fin n → Fin m → (Fin n → ℚ))
    (B : Matrix (Fin n) (Fin n) ℚ) (T : Finset (Fin n)) :
    (Matrix.of fun i j => if i ∈ T then ∑ k : Fin m, v i k j else B i j).det =
      ∑ f : T → Fin m,
        (Matrix.of fun i j => if h : i ∈ T then v i (f ⟨i, h⟩) j else B i j).det := by
  classical
  induction T using Finset.induction_on generalizing B with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, ↓reduceDIte]
    have huniv : (Finset.univ : Finset ((∅ : Finset (Fin n)) → Fin m)) = {fun x => absurd x.2 (Finset.notMem_empty x.1)} := by
      ext f; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
  | @insert a s ha ih =>
    let Mbase : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ s then ∑ k : Fin m, v i k j else B i j
    have hLHS : (Matrix.of fun i j => if i ∈ insert a s then ∑ k : Fin m, v i k j else B i j) =
        Mbase.updateRow a (∑ k : Fin m, v a k) := by
      ext i j
      by_cases hia : i = a
      · subst hia; simp [Mbase, Matrix.updateRow_self, Finset.sum_apply]
      · simp [Mbase, hia]
    rw [hLHS, det_updateRow_finset_sum]
    have hstep : ∀ k : Fin m,
        (Mbase.updateRow a (v a k)).det =
          ∑ g : s → Fin m,
            (Matrix.of fun i j =>
              if h : i ∈ s then v i (g ⟨i, h⟩) j else (B.updateRow a (v a k)) i j).det := by
      intro k
      have hEq : Mbase.updateRow a (v a k) =
          Matrix.of fun i j => if i ∈ s then ∑ l : Fin m, v i l j else (B.updateRow a (v a k)) i j := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [Mbase, ha, Matrix.updateRow_self]
        · simp [Mbase, hia]
      rw [hEq, ih (B.updateRow a (v a k))]
    simp_rw [hstep]
    rw [← Finset.sum_product']
    refine Finset.sum_bij
      (fun (p : Fin m × (s → Fin m)) _ =>
        fun (x : {i // i ∈ insert a s}) =>
          if hx : x.1 = a then p.1 else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨k1, g1⟩ _ ⟨k2, g2⟩ _ heq
      have hk : k1 = k2 := by
        have := congrFun heq ⟨a, Finset.mem_insert_self a s⟩
        simpa using this
      have hg : g1 = g2 := by
        funext ⟨i, hi⟩
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        have := congrFun heq ⟨i, Finset.mem_insert_of_mem hi⟩
        simpa [hia] using this
      rw [hk, hg]
    · intro f _
      refine ⟨(f ⟨a, Finset.mem_insert_self a s⟩, fun ⟨i, hi⟩ => f ⟨i, Finset.mem_insert_of_mem hi⟩),
        Finset.mem_univ _, ?_⟩
      funext ⟨i, hi⟩
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia]
    · intro ⟨k, g⟩ _
      congr 1
      ext i j
      by_cases hia : i = a
      · subst hia; simp [ha, Matrix.updateRow_self]
      · by_cases his : i ∈ s
        · simp [hia, his]
        · simp [hia, his]



/-- Scaling each row `i ∈ T` of a matrix `M` by `c i` scales `det M` by `∏ i ∈ T, c i`. -/
lemma det_scale_rows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (T : Finset (Fin n)) (c : Fin n → ℚ) :
    (Matrix.of fun i j => if i ∈ T then c i * M i j else M i j).det =
      (∏ i ∈ T, c i) * M.det := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, one_mul]
    rfl
  | @insert a s ha ih =>
    let Ms : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ s then c i * M i j else M i j
    have hEq : (Matrix.of fun i j => if i ∈ insert a s then c i * M i j else M i j) =
        Ms.updateRow a (c a • Ms a) := by
      ext i j
      by_cases hia : i = a
      · subst hia; simp [Ms, ha, Matrix.updateRow_self]
      · simp [Ms, hia]
    rw [hEq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Finset.prod_insert ha, mul_assoc]
    change c a * Ms.det = c a * ((∏ x ∈ s, c x) * M.det)
    rw [ih]

/-- Extending a permutation `σ : Equiv.Perm (Fin s)` along an embedding `eI : Fin s ≃ I` to
`Equiv.Perm (Fin n)` (fixing `Iᶜ`) preserves the sign. -/
private lemma sign_extend_perm_finset {n s : ℕ} (I : Finset (Fin n))
    (eI : Fin s ≃ I) (σ : Equiv.Perm (Fin s)) :
    let τ : Equiv.Perm (Fin n) :=
      Equiv.Perm.ofSubtype (eI.symm.trans (σ.trans eI))
    Equiv.Perm.sign τ = Equiv.Perm.sign σ := by
  intro τ
  dsimp only [τ]
  rw [Equiv.Perm.sign_ofSubtype]
  have hconj : eI.symm.trans (σ.trans eI) = Equiv.permCongr eI σ := rfl
  rw [hconj, Equiv.Perm.sign_permCongr]

/-- Laplace–Cauchy–Binet `p`-adic lower bound for `det H_q`:
if `v_p(poleWeight k) ≥ ω k` for `0 ≤ k ≤ A`, `v_p(Hpoly i j) ≥ g`, and for every `S ⊆ Fin (A+1)`
with `|S| ≤ C` we have `(∑ k ∈ S, ω k) + 2 v_p(Δ(S)) + (C - |S|) g ≥ L`,
then `PadicValGe p (Hq q z a b d).det L`. -/
lemma padicValGe_det_Hq_of_lcb {p q : ℕ} [hp : Fact p.Prime] {z a b d : ℤ}
    (ω : ℕ → ℤ) (g L : ℤ)
    (hω : ∀ k ≤ paramA q, PadicValGe p (poleWeight q z a b d k) (ω k))
    (hg : ∀ i j : Fin (paramC q), PadicValGe p (Hpoly q z b d i j) g)
    (hL : ∀ (S : Finset (Fin (paramA q + 1))), S.card ≤ paramC q →
      L ≤ (∑ k ∈ S, ω k.1) +
        2 * (padicValInt p (vandermondeProd (fun r : Fin S.card =>
          -(((S.orderIsoOfFin rfl r).1 : ℕ) : ℤ))) : ℤ) +
        ((paramC q - S.card : ℕ) : ℤ) * g) :
    PadicValGe p (Hq q z a b d).det L := by
  classical
  unfold Hq
  rw [det_add_eq_sum_subsets]
  refine PadicValGe.sum Finset.univ _ L fun I _ => ?_
  -- Express Hpole i j as ∑ k : Fin (paramA q + 1), v i k j
  let v : Fin (paramC q) → Fin (paramA q + 1) → (Fin (paramC q) → ℚ) :=
    fun i k j => poleWeight q z a b d k.1 * (-(k.1 : ℚ)) ^ (i : ℕ) * (-(k.1 : ℚ)) ^ (j : ℕ)
  have hHpole_eq : ∀ i j : Fin (paramC q),
      Hpole q z a b d i j = ∑ k : Fin (paramA q + 1), v i k j := by
    intro i j
    unfold Hpole LqPole
    dsimp only [v]
    unfold poleWeight
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (cCoeff q k : ℚ) * (z : ℚ) ^ k *
        (-(a : ℚ) + (b : ℚ) * harm1 k (z : ℚ)⁻¹ - (d : ℚ) * harm2 k (z : ℚ)⁻¹) *
        (-(k : ℚ)) ^ (i : ℕ) * (-(k : ℚ)) ^ (j : ℕ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_add]
    ring
  have hMI_eq : (Matrix.of fun i j => if i ∈ I then Hpole q z a b d i j else Hpoly q z b d i j) =
      (Matrix.of fun i j => if i ∈ I then ∑ k : Fin (paramA q + 1), v i k j else Hpoly q z b d i j) := by
    ext i j; simp [hHpole_eq]
  rw [hMI_eq, det_row_sum_expansion]
  -- Drop non-injective f : I → Fin (paramA q + 1)
  have hnoninj : ∀ f : I → Fin (paramA q + 1), ¬Function.Injective f →
      (Matrix.of fun i j => if h : i ∈ I then v i (f ⟨i, h⟩) j else Hpoly q z b d i j).det = 0 := by
    intro f hni
    unfold Function.Injective at hni
    push Not at hni
    rcases hni with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, hfeq, hne⟩
    have hi12 : i₁ ≠ i₂ := fun h => hne (Subtype.ext h)
    let Mf : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
      Matrix.of fun i j => if h : i ∈ I then v i (f ⟨i, h⟩) j else Hpoly q z b d i j
    set c1 : ℚ := poleWeight q z a b d (f ⟨i₁, hi₁⟩).1 * (-((f ⟨i₁, hi₁⟩).1 : ℚ)) ^ (i₁ : ℕ)
    set c2 : ℚ := poleWeight q z a b d (f ⟨i₂, hi₂⟩).1 * (-((f ⟨i₂, hi₂⟩).1 : ℚ)) ^ (i₂ : ℕ)
    let u : Fin (paramC q) → ℚ := fun j => (-((f ⟨i₁, hi₁⟩).1 : ℚ)) ^ (j : ℕ)
    let M0 : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ := (Mf.updateRow i₁ u).updateRow i₂ u
    have hMf_eq : Mf = (M0.updateRow i₁ (c1 • M0 i₁)).updateRow i₂ (c2 • (M0.updateRow i₁ (c1 • M0 i₁)) i₂) := by
      ext i j
      by_cases h2 : i = i₂
      · subst h2
        simp [Mf, M0, u, c2, v, hi₂, hi12.symm, hfeq, Matrix.updateRow_self, Matrix.updateRow_ne]
      · by_cases h1 : i = i₁
        · subst h1
          simp [Mf, M0, u, c1, v, hi₁, h2, Matrix.updateRow_self, Matrix.updateRow_ne]
        · simp [Mf, M0, h1, h2, Matrix.updateRow_ne]
    change Mf.det = 0
    rw [hMf_eq, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
      Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hM0_det : M0.det = 0 :=
      Matrix.det_zero_of_row_eq hi12 (by simp [M0, Matrix.updateRow_self, Matrix.updateRow_ne hi12])
    rw [hM0_det, mul_zero, mul_zero]
  have hsum_inj : ∑ f : I → Fin (paramA q + 1),
      (Matrix.of fun i j => if h : i ∈ I then v i (f ⟨i, h⟩) j else Hpoly q z b d i j).det =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (I → Fin (paramA q + 1)) → Prop),
        (Matrix.of fun i j => if h : i ∈ I then v i (f ⟨i, h⟩) j else Hpoly q z b d i j).det := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · rfl
    · exact hnoninj f hf
  rw [hsum_inj]
  -- Group injective f by image S ∈ powersetCard I.card univ
  have hmaps : ∀ f ∈ Finset.univ.filter (Function.Injective : (I → Fin (paramA q + 1)) → Prop),
      Finset.univ.image f ∈ (Finset.univ : Finset (Fin (paramA q + 1))).powersetCard I.card := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hf.2, Finset.card_univ, Fintype.card_coe]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine PadicValGe.sum _ _ L fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  have hScard : S.card = I.card := hS.2
  have hSleC : S.card ≤ paramC q := by
    rw [hScard]; exact le_trans (Finset.card_le_univ I) (by simp)
  -- Biject fiber of S with Equiv.Perm (Fin S.card)
  let eI : Fin S.card ≃ I := (I.orderIsoOfFin hScard.symm).toEquiv
  let eS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let mkF : Equiv.Perm (Fin S.card) → (I → Fin (paramA q + 1)) :=
    fun σ x => (eS (σ (eI.symm x))).1
  have hfiber_sum : ∑ f ∈ (Finset.univ.filter (Function.Injective : (I → Fin (paramA q + 1)) → Prop)).filter
        (fun f => Finset.univ.image f = S),
      (Matrix.of fun i j => if h : i ∈ I then v i (f ⟨i, h⟩) j else Hpoly q z b d i j).det =
      ∑ σ : Equiv.Perm (Fin S.card),
        (Matrix.of fun i j => if h : i ∈ I then v i (mkF σ ⟨i, h⟩) j else Hpoly q z b d i j).det := by
    refine (Finset.sum_bij (fun σ _ => mkF σ) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro σ _
      rw [Finset.mem_filter, Finset.mem_filter]
      have hinj : Function.Injective (mkF σ) := fun x y h =>
        eI.symm.injective (σ.injective (eS.injective (Subtype.ext h)))
      refine ⟨⟨Finset.mem_univ _, hinj⟩, ?_⟩
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mkF]
      constructor
      · rintro ⟨x, rfl⟩; exact (eS (σ (eI.symm x))).2
      · intro hk
        exact ⟨eI (σ.symm (eS.symm ⟨k, hk⟩)), by simp⟩
    · intro σ1 _ σ2 _ heq
      ext r
      have h1 := congrFun heq (eI r)
      simp only [mkF, Equiv.symm_apply_apply] at h1
      exact congrArg Fin.val (eS.injective (Subtype.ext h1))
    · intro f hf
      rw [Finset.mem_filter, Finset.mem_filter] at hf
      have hf_mem : ∀ x : I, f x ∈ S := fun x => by
        rw [← hf.2]; exact Finset.mem_image_of_mem f (Finset.mem_univ x)
      let g : Fin S.card → Fin S.card := fun r => eS.symm ⟨f (eI r), hf_mem (eI r)⟩
      have hginj : Function.Injective g := fun r1 r2 h => by
        have h1 : (⟨f (eI r1), hf_mem (eI r1)⟩ : S) = ⟨f (eI r2), hf_mem (eI r2)⟩ := eS.symm.injective h
        exact eI.injective (hf.1.2 (congrArg Subtype.val h1))
      let σ : Equiv.Perm (Fin S.card) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
      refine ⟨σ, Finset.mem_univ _, ?_⟩
      funext x
      simp [mkF, σ, g]
  rw [hfiber_sum]
  -- Factor each term as (∏ k ∈ S, w_k) * (∏ r, (-x_{σ r})^{eI r}) * sign(σ) * det(P_0)
  let P0 : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
    Matrix.of fun i j =>
      if h : i ∈ I then (-((eS (eI.symm ⟨i, h⟩)).1.1 : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j
  have hterm : ∀ σ : Equiv.Perm (Fin S.card),
      (Matrix.of fun i j => if h : i ∈ I then v i (mkF σ ⟨i, h⟩) j else Hpoly q z b d i j).det =
        (∏ k ∈ S, poleWeight q z a b d k.1) *
        (((Equiv.Perm.sign σ : ℤ) : ℚ) *
          ∏ r : Fin S.card, (-((eS (σ r)).1.1 : ℚ)) ^ ((eI r).1 : ℕ)) *
        P0.det := by
    intro σ
    let Pσ : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
      Matrix.of fun i j =>
        if h : i ∈ I then (-((mkF σ ⟨i, h⟩).1 : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j
    let cRow : Fin (paramC q) → ℚ := fun i =>
      if h : i ∈ I then poleWeight q z a b d (mkF σ ⟨i, h⟩).1 * (-((mkF σ ⟨i, h⟩).1 : ℚ)) ^ (i : ℕ) else 1
    have hscale : (Matrix.of fun i j => if h : i ∈ I then v i (mkF σ ⟨i, h⟩) j else Hpoly q z b d i j) =
        Matrix.of fun i j => if i ∈ I then cRow i * Pσ i j else Pσ i j := by
      ext i j
      by_cases hi : i ∈ I
      · simp [cRow, Pσ, v, hi, mul_assoc]
      · simp [Pσ, hi]
    rw [hscale, det_scale_rows]
    have hprod_c : (∏ i ∈ I, cRow i) =
        (∏ k ∈ S, poleWeight q z a b d k.1) *
          ∏ r : Fin S.card, (-((eS (σ r)).1.1 : ℚ)) ^ ((eI r).1 : ℕ) := by
      have h1 : ∏ i ∈ I, cRow i =
          ∏ x : I, (poleWeight q z a b d (mkF σ x).1 * (-((mkF σ x).1 : ℚ)) ^ (x.1 : ℕ)) := by
        rw [← Finset.prod_coe_sort I cRow]
        refine Finset.prod_congr rfl fun x _ => by simp [cRow, x.2]
      rw [h1, Finset.prod_mul_distrib]
      congr 1
      · rw [← Finset.prod_coe_sort S (fun k => poleWeight q z a b d k.1)]
        refine Finset.prod_bij (fun x _ => eS (σ (eI.symm x)))
          (fun _ _ => Finset.mem_univ _)
          (fun x y _ _ h => eI.symm.injective (σ.injective (eS.injective h)))
          (fun y _ => ⟨eI (σ.symm (eS.symm y)), Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      · rw [← Equiv.prod_comp eI (fun x : I => (-((mkF σ x).1 : ℚ)) ^ (x.1 : ℕ))]
        refine Finset.prod_congr rfl fun r _ => by simp [mkF]
    -- Relate Pσ.det to P0.det via permutation τ
    let τ : Equiv.Perm (Fin (paramC q)) := Equiv.Perm.ofSubtype (eI.symm.trans (σ.trans eI))
    have hPσ_eq : Pσ = P0.submatrix τ id := by
      ext i j
      by_cases hi : i ∈ I
      · have hτi : τ i = (eI (σ (eI.symm ⟨i, hi⟩))).1 :=
          Equiv.Perm.ofSubtype_apply_of_mem _ hi
        have hτmem : τ i ∈ I := by rw [hτi]; exact (eI _).2
        simp only [Pσ, P0, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hi, hτmem, ↓reduceDIte]
        have hsub : (⟨τ i, hτmem⟩ : I) = eI (σ (eI.symm ⟨i, hi⟩)) := Subtype.ext hτi
        rw [hsub, Equiv.symm_apply_apply]
      · have hτi : τ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
        simp [Pσ, P0, hi, hτi]
    have hPσ_det : Pσ.det = ((Equiv.Perm.sign σ : ℤ) : ℚ) * P0.det := by
      rw [hPσ_eq, Matrix.det_permute, sign_extend_perm_finset I eI σ]
    rw [hprod_c, hPσ_det]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- Recognize the Vandermonde submatrix V_{I, S}
  let V : Matrix (Fin S.card) (Fin S.card) ℚ :=
    Matrix.of fun a b => (-((eS a).1.1 : ℚ)) ^ ((eI b).1 : ℕ)
  have hV_eq : ∑ σ : Equiv.Perm (Fin S.card),
      (((Equiv.Perm.sign σ : ℤ) : ℚ) *
        ∏ r : Fin S.card, (-((eS (σ r)).1.1 : ℚ)) ^ ((eI r).1 : ℕ)) = V.det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [V, Units.smul_def, zsmul_eq_mul]
  rw [hV_eq]
  -- Now bound each of the three factors!
  let xS : Fin S.card → ℤ := fun r => -(((eS r).1 : ℕ) : ℤ)
  have hxS_inj : Function.Injective xS := fun r1 r2 h => by
    have h0 : -(((eS r1).1 : ℕ) : ℤ) = -(((eS r2).1 : ℕ) : ℤ) := h
    have h1 : ((eS r1).1 : ℕ) = ((eS r2).1 : ℕ) := by omega
    exact eS.injective (Subtype.ext (Fin.ext h1))
  -- Factor 1: ∏ k ∈ S, poleWeight k
  have hF1 : PadicValGe p (∏ k ∈ S, poleWeight q z a b d k.1) (∑ k ∈ S, ω k.1) :=
    PadicValGe.prod S (fun k => poleWeight q z a b d k.1) (fun k => ω k.1)
      fun k _ => hω k.1 (Nat.lt_succ_iff.mp k.isLt)
  -- Factor 2: V.det via det_divided_diff_padicValGe
  have hF2 : PadicValGe p V.det (padicValInt p (vandermondeProd xS) : ℤ) := by
    have h := det_divided_diff_padicValGe (p := p) (n := S.card) 0 S.card 0 (by omega)
      xS hxS_inj (fun b => Polynomial.X ^ ((eI b).1 : ℕ)) V
      (fun i hi => by omega)
      (fun r j => by
        simp only [V, Matrix.of_apply, Polynomial.eval_pow, Polynomial.eval_X, xS, Nat.zero_add, Fin.eta]
        push_cast; rfl)
      (fun i hi => by omega)
    simpa using h
  -- Factor 3: P0.det via det_divided_diff_padicValGe after permuting rows so I comes first
  have hF3 : PadicValGe p P0.det
      ((padicValInt p (vandermondeProd xS) : ℤ) + ((paramC q - S.card : ℕ) : ℤ) * g) := by
    have hIc_card : Iᶜ.card = paramC q - S.card := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]
    let Ic : Finset (Fin (paramC q)) := Iᶜ
    let eIc : Fin (paramC q - S.card) ≃ Ic := (Ic.orderIsoOfFin hIc_card).toEquiv
    -- Build bijection π : Fin (paramC q) ≃ Fin (paramC q) mapping < S.card to I via eI, ≥ S.card to Ic via eIc
    let πfun : Fin (paramC q) → Fin (paramC q) := fun i =>
      if h : (i : ℕ) < S.card then (eI ⟨(i : ℕ), h⟩).1 else (eIc ⟨(i : ℕ) - S.card, by omega⟩).1
    have hπ_inj : Function.Injective πfun := by
      intro i1 i2 h
      by_cases h1 : (i1 : ℕ) < S.card <;> by_cases h2 : (i2 : ℕ) < S.card
      · simp only [πfun, h1, h2, ↓reduceDIte] at h
        have heq := eI.injective (Subtype.ext h)
        have hv := congrArg Fin.val heq
        simp at hv; exact Fin.ext hv
      · simp only [πfun, h1, h2, ↓reduceDIte] at h
        have hm1 : (eI ⟨(i1 : ℕ), h1⟩).1 ∈ I := (eI _).2
        have hm2 : (eIc ⟨(i2 : ℕ) - S.card, by omega⟩).1 ∉ I := Finset.mem_compl.mp (eIc _).2
        exact absurd (h ▸ hm1) hm2
      · simp only [πfun, h1, h2, ↓reduceDIte] at h
        have hm2 : (eI ⟨(i2 : ℕ), h2⟩).1 ∈ I := (eI _).2
        have hm1 : (eIc ⟨(i1 : ℕ) - S.card, by omega⟩).1 ∉ I := Finset.mem_compl.mp (eIc _).2
        exact absurd (h.symm ▸ hm2) hm1
      · simp only [πfun, h1, h2, ↓reduceDIte] at h
        have heq := eIc.injective (Subtype.ext h)
        have hv := congrArg Fin.val heq
        simp at hv; exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin (paramC q)) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπ_inj)
    let P1 : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ := P0.submatrix π id
    have hP1_bound : PadicValGe p P1.det
        ((padicValInt p (vandermondeProd xS) : ℤ) + ((paramC q - S.card : ℕ) : ℤ) * g) := by
      have h := det_divided_diff_padicValGe (p := p) (n := paramC q) g S.card 0 (by omega)
        xS hxS_inj (fun j => Polynomial.X ^ (j : ℕ)) P1
        (fun i hi => by omega)
        (fun r j => by
          have hr : (r : ℕ) < S.card := r.isLt
          have hπr : π ⟨0 + (r : ℕ), by omega⟩ = (eI r).1 := by
            simp [π, πfun, hr]
          have hmem : (eI r).1 ∈ I := (eI r).2
          simp only [P1, P0, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hπr, hmem, ↓reduceDIte,
            Polynomial.eval_pow, Polynomial.eval_X, xS]
          have hsub : (⟨(eI r).1, hmem⟩ : I) = eI r := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
          push_cast; rfl)
        (fun i hi j => by
          have hnot : ¬((i : ℕ) < S.card) := by omega
          have hπi : π i = (eIc ⟨(i : ℕ) - S.card, by omega⟩).1 := by
            simp only [π, Equiv.ofBijective_apply, πfun, hnot, ↓reduceDIte]
          have hnotI : (eIc ⟨(i : ℕ) - S.card, by omega⟩).1 ∉ I := Finset.mem_compl.mp (eIc _).2
          simp only [P1, P0, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hπi, hnotI, ↓reduceDIte]
          exact hg _ j)
      simpa using h
    have hdet_eq : P0.det = ((Equiv.Perm.sign π : ℤ) : ℚ) * P1.det := by
      have h1 : P1.det = ((Equiv.Perm.sign π : ℤ) : ℚ) * P0.det := Matrix.det_permute π P0
      rw [h1, ← mul_assoc]
      have hsq : ((Equiv.Perm.sign π : ℤ) : ℚ) * ((Equiv.Perm.sign π : ℤ) : ℚ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
      rw [hsq, one_mul]
    rw [hdet_eq]
    simpa using (PadicValGe.of_intCast p (Equiv.Perm.sign π : ℤ)).mul hP1_bound
  have hcomb := (hF1.mul hF2).mul hF3
  refine hcomb.of_le ?_
  have hbound := hL S hSleC
  have hxS_eq : (fun r : Fin S.card => -(((S.orderIsoOfFin rfl r).1 : ℕ) : ℤ)) = xS := rfl
  rw [hxS_eq] at hbound
  omega



/-! ## Section 7: Proposition 4.4 (Kummer + Schur–Cauchy–Binet Bound and Bridge to `phiOdd`) -/

/-- For a prime `p` and `n < p^2`, `v_p(n!) = ⌊n / p⌋`. -/
lemma padicValNat_factorial_of_lt_sq {p n : ℕ} [hp : Fact p.Prime] (hn : n < p ^ 2) :
    padicValNat p n.factorial = n / p := by
  induction n with
  | zero =>
    simp [padicValNat.eq_zero_of_not_dvd (p := p) hp.out.not_dvd_one]
  | succ n ih =>
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      ih (by omega)]
    have hvp : padicValNat p (n + 1) = if p ∣ (n + 1) then 1 else 0 := by
      split_ifs with hdvd
      · have hge1 : 1 ≤ padicValNat p (n + 1) :=
          one_le_padicValNat_of_dvd (Nat.succ_ne_zero n) hdvd
        have hlt2 : padicValNat p (n + 1) < 2 := by
          by_contra hge2
          push Not at hge2
          have hdvd2 : p ^ 2 ∣ n + 1 :=
            dvd_trans (Nat.pow_dvd_pow p hge2) pow_padicValNat_dvd
          have hle := Nat.le_of_dvd (Nat.succ_pos n) hdvd2
          omega
        omega
      · exact padicValNat.eq_zero_of_not_dvd hdvd
    rw [hvp]
    have hp0 : 0 < p := hp.out.pos
    have hdiv : (n + 1) / p = (if p ∣ (n + 1) then 1 else 0) + n / p := by
      split_ifs with hdvd
      · rcases hdvd with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        have hn_eq : n = p * (k - 1) + (p - 1) := by
          have : p * k = p * (k - 1) + p := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right p hkpos)]
          omega
        rw [hk, Nat.mul_div_right _ hp0, hn_eq, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega)]
        omega
      · have hmod : (n + 1) % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have hlt : n % p + 1 < p := by
          have h1 := Nat.mod_lt n hp0
          by_contra hge
          have heq : n % p + 1 = p := by omega
          apply hmod
          rw [Nat.add_mod, Nat.mod_eq_of_lt hp.out.one_lt, heq, Nat.mod_self]
        have hn_eq : n + 1 = p * (n / p) + (n % p + 1) := by
          have := Nat.div_add_mod n p; omega
        rw [hn_eq, Nat.mul_add_div hp0, Nat.div_eq_of_lt hlt]
        omega
    omega

/-- Kummer's theorem for `k ≤ n < p^2`: `v_p(choose(n, k)) = 1` iff `k % p > n % p`. -/
lemma padicValNat_choose_of_lt_sq {p n k : ℕ} [hp : Fact p.Prime] (hkn : k ≤ n) (hn : n < p ^ 2) :
    padicValNat p (n.choose k) = if n % p < k % p then 1 else 0 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hne1 : n.choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkn)
  have hne2 : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hne3 : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero (n - k)
  have hv := congrArg (padicValNat p) hfac
  rw [padicValNat.mul (mul_ne_zero hne1 hne2) hne3, padicValNat.mul hne1 hne2,
    padicValNat_factorial_of_lt_sq hn,
    padicValNat_factorial_of_lt_sq (lt_of_le_of_lt hkn hn),
    padicValNat_factorial_of_lt_sq (lt_of_le_of_lt (Nat.sub_le n k) hn)] at hv
  have hp0 : 0 < p := hp.out.pos
  have hdn := Nat.div_add_mod n p
  have hdk := Nat.div_add_mod k p
  have hdnk := Nat.div_add_mod (n - k) p
  have hmn := Nat.mod_lt n hp0
  have hmk := Nat.mod_lt k hp0
  have hmnk := Nat.mod_lt (n - k) hp0
  have heq : p * (n / p) + n % p = p * (k / p + (n - k) / p) + (k % p + (n - k) % p) := by
    have : k + (n - k) = n := Nat.add_sub_of_le hkn
    linarith
  split_ifs with hlt
  · have hq : n / p = k / p + (n - k) / p + 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : p * (n / p) ≤ p * (k / p + (n - k) / p) := Nat.mul_le_mul_left p (by omega)
        omega
      · have hle : p * (k / p + (n - k) / p + 2) ≤ p * (n / p) := Nat.mul_le_mul_left p (by omega)
        rw [mul_add] at hle
        omega
    omega
  · have hq : n / p = k / p + (n - k) / p := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hle : p * (n / p + 1) ≤ p * (k / p + (n - k) / p) := Nat.mul_le_mul_left p (by omega)
        rw [mul_add] at hle
        omega
      · have hle : p * (k / p + (n - k) / p + 1) ≤ p * (n / p) := Nat.mul_le_mul_left p (by omega)
        rw [mul_add] at hle
        omega
    omega

/-- Kummer's theorem for `k + B < p^2`: `v_p(choose(k + B, B)) = 1` iff `k % p + B % p ≥ p`. -/
lemma padicValNat_choose_add_of_lt_sq {p k B : ℕ} [hp : Fact p.Prime] (hkB : k + B < p ^ 2) :
    padicValNat p ((k + B).choose B) = if p ≤ k % p + B % p then 1 else 0 := by
  rw [padicValNat_choose_of_lt_sq (Nat.le_add_left B k) hkB]
  have hp0 : 0 < p := hp.out.pos
  have hmk := Nat.mod_lt k hp0
  have hmB := Nat.mod_lt B hp0
  have hadd : (k + B) % p = if p ≤ k % p + B % p then k % p + B % p - p else k % p + B % p := by
    rw [Nat.add_mod]
    split_ifs with hge
    · have hsub : k % p + B % p = p + (k % p + B % p - p) := by omega
      conv_lhs => rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hadd]
  split_ifs <;> omega

/-- `g_p = ⌊A / p⌋ - 2 ⌊B / p⌋` from Proposition 4.4. -/
def gP (q p : ℕ) : ℤ :=
  (paramA q / p : ℤ) - 2 * (paramB q / p : ℤ)

/-- `ω_p(k)` from eq. (4.3) of Proposition 4.4. -/
def omegaP (q p k : ℕ) : ℤ :=
  (if paramA q % p < k % p then 1 else 0) +
  (if p ≤ k % p + paramB q % p then 2 else 0) -
  (if p ≤ k then 2 else 0)

/-- Entrywise `p`-adic lower bound on `poleWeight` for `√(2C) < p`, `p ∤ z`. -/
lemma padicValGe_poleWeight (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (_hpz : ¬((p : ℤ) ∣ z)) (hp2 : 2 * paramC q < p ^ 2)
    {k : ℕ} (hk : k ≤ paramA q) :
    PadicValGe p (poleWeight q z a b d k) (omegaP q p k) := by
  have hAB : paramA q + paramB q < p ^ 2 := by
    have h2B := two_mul_paramB hq
    have h2C := two_mul_paramC hq
    unfold paramA at *; omega
  have hAp2 : paramA q < p ^ 2 := by omega
  have hkB2 : k + paramB q < p ^ 2 := by omega
  have hkp2 : k < p ^ 2 := by omega
  unfold poleWeight
  -- Factor 1: cCoeff q k
  have hc_val : PadicValGe p (cCoeff q k : ℚ)
      ((if paramA q % p < k % p then 1 else 0) + (if p ≤ k % p + paramB q % p then 2 else 0)) := by
    unfold cCoeff
    push_cast
    have h1 : PadicValGe p ((-1 : ℚ) ^ k) 0 := by
      have : ((-1 : ℚ) ^ k) = (((-1 : ℤ) ^ k : ℤ) : ℚ) := by push_cast; rfl
      rw [this]; exact PadicValGe.of_intCast p _
    have h2 : PadicValGe p (((paramA q).choose k : ℕ) : ℚ) (if paramA q % p < k % p then 1 else 0) := by
      have h := PadicValGe.of_natCast_exact p ((paramA q).choose k)
      rw [padicValNat_choose_of_lt_sq hk hAp2] at h
      simpa using h
    have h3 : PadicValGe p ((((k + paramB q).choose (paramB q) : ℕ) : ℚ) ^ 2)
        (if p ≤ k % p + paramB q % p then 2 else 0) := by
      have h := (PadicValGe.of_natCast_exact p ((k + paramB q).choose (paramB q))).pow 2
      rw [padicValNat_choose_add_of_lt_sq hkB2] at h
      refine h.of_le ?_
      split_ifs <;> omega
    simpa using (h1.mul h2).mul h3
  -- Factor 2: z^k * (-a + b * harm1 - d * harm2)
  have hharm_val : PadicValGe p ((z : ℚ) ^ k *
      (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹)))
      (-(if p ≤ k then 2 else 0)) := by
    have hexp : (z : ℚ) ^ k *
        (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹)) =
        ((-(a * z ^ k) : ℤ) : ℚ) + (b : ℚ) * ((z : ℚ) ^ k * harm1 k ((z : ℚ)⁻¹)) -
          (d : ℚ) * ((z : ℚ) ^ k * harm2 k ((z : ℚ)⁻¹)) := by
      push_cast; ring
    rw [hexp]
    have hp0 : 0 < p := hp.out.pos
    have hlog : Nat.log p k ≤ if p ≤ k then 1 else 0 := by
      split_ifs with hpk
      · have hlt : Nat.log p k < 2 := (Nat.log_lt_iff_lt_pow hp.out.one_lt (by omega)).mpr hkp2
        omega
      · rw [Nat.le_zero, Nat.log_eq_zero_iff]; exact Or.inl (by omega)
    have h1 : PadicValGe p ((-(a * z ^ k) : ℤ) : ℚ) (-(if p ≤ k then 2 else 0)) :=
      (PadicValGe.of_intCast p _).of_le (by split_ifs <;> omega)
    have h2 : PadicValGe p ((b : ℚ) * ((z : ℚ) ^ k * harm1 k ((z : ℚ)⁻¹)))
        (-(if p ≤ k then 2 else 0)) := by
      refine ((PadicValGe.of_intCast p b).mul (padicValGe_z_pow_mul_harm1 p k z hz0)).of_le ?_
      split_ifs at hlog ⊢ <;> omega
    have h3 : PadicValGe p ((d : ℚ) * ((z : ℚ) ^ k * harm2 k ((z : ℚ)⁻¹)))
        (-(if p ≤ k then 2 else 0)) := by
      refine ((PadicValGe.of_intCast p d).mul (padicValGe_z_pow_mul_harm2 p k z hz0)).of_le ?_
      split_ifs at hlog ⊢ <;> omega
    exact (h1.add h2).sub h3
  rw [mul_assoc]
  have hcomb := hc_val.mul hharm_val
  refine hcomb.of_le ?_
  unfold omegaP
  omega

/-- Entrywise `p`-adic lower bound on `Hpoly` for `√(2C) < p`, `p ∤ (z - 1)`. -/
lemma padicValGe_Hpoly_gP (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z b d : ℤ) (hz1 : z ≠ 1) (hpz1 : ¬((p : ℤ) ∣ (z - 1))) (hp2 : 2 * paramC q < p ^ 2)
    (i j : Fin (paramC q)) :
    PadicValGe p (Hpoly q z b d i j) (gP q p) := by
  have hAp2 : paramA q < p ^ 2 := by
    have h2C := two_mul_paramC hq; unfold paramA; omega
  have hBp2 : paramB q < p ^ 2 := by
    have h2B := two_mul_paramB hq; have h2C := two_mul_paramC hq; omega
  unfold Hpoly
  rw [LqPoly_eq_evalTr]
  rcases quotPoly_monomial_int_div q ((i : ℕ) + (j : ℕ)) with ⟨Q_int, hQ⟩
  have hscale : PadicValGe p (RqScale q) (gP q p) := by
    unfold RqScale gP
    have hcast : (((paramB q).factorial : ℚ) ^ 2) =
        (((paramB q).factorial * (paramB q).factorial : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    have h := (PadicValGe.of_natCast_exact p (paramA q).factorial).div_nat
      (mul_ne_zero (Nat.factorial_ne_zero (paramB q)) (Nat.factorial_ne_zero (paramB q)))
    rw [padicValNat.mul (Nat.factorial_ne_zero (paramB q)) (Nat.factorial_ne_zero (paramB q)),
      padicValNat_factorial_of_lt_sq hAp2, padicValNat_factorial_of_lt_sq hBp2] at h
    refine h.of_le ?_
    omega
  have heval_int : ∀ R : Polynomial ℤ, PadicValGe p (evalTr (z : ℚ) (R.map (Int.castRingHom ℚ))) 0 := by
    intro R
    unfold evalTr
    refine PadicValGe.sum _ _ 0 fun r _ => ?_
    rw [Polynomial.coeff_map, Int.coe_castRingHom]
    simpa using (PadicValGe.of_intCast p (R.coeff r)).mul (padicValGe_Tr_zero p r z hz1 hpz1)
  rw [hQ, evalTr_C_mul, Polynomial.derivative_C_mul, evalTr_C_mul, Polynomial.derivative_map]
  have h1 := ((PadicValGe.of_intCast p (-b)).mul hscale).mul (heval_int Q_int)
  have h2 := ((PadicValGe.of_intCast p d).mul hscale).mul (heval_int (Polynomial.derivative Q_int))
  simpa [mul_assoc] using h1.sub h2

private lemma padicValInt_finset_prod {α : Type*} {p : ℕ} [hp : Fact p.Prime]
    (t : Finset α) (f : α → ℤ) (hf : ∀ a ∈ t, f a ≠ 0) :
    padicValInt p (∏ a ∈ t, f a) = ∑ a ∈ t, padicValInt p (f a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold padicValInt
    simp [padicValNat.eq_zero_of_not_dvd (p := p) hp.out.not_dvd_one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : ∏ b ∈ t, f b ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hmul : padicValInt p (f a * ∏ b ∈ t, f b) = padicValInt p (f a) + padicValInt p (∏ b ∈ t, f b) := by
      unfold padicValInt
      rw [Int.natAbs_mul, padicValNat.mul (Int.natAbs_ne_zero.mpr ha0) (Int.natAbs_ne_zero.mpr ht0)]
    rw [hmul, ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

/-- Residue-class Vandermonde `p`-adic lower bound:
`2 v_p(Δ(S)) ≥ ∑_{r=0}^{p-1} m_r (m_r - 1)`. -/
lemma vandermondeProd_padicValInt_ge {p s : ℕ} [hp : Fact p.Prime]
    (k : Fin s → ℕ) (hk : Function.Injective k) :
    ∑ r ∈ Finset.range p,
      ((Finset.univ.filter (fun i : Fin s => k i % p = r)).card : ℤ) *
        (((Finset.univ.filter (fun i : Fin s => k i % p = r)).card : ℤ) - 1) ≤
      2 * (padicValInt p (vandermondeProd (fun r : Fin s => -(k r : ℤ))) : ℤ) := by
  let x : Fin s → ℤ := fun r => -(k r : ℤ)
  have hx : Function.Injective x := fun a b h => by
    have h0 : -(k a : ℤ) = -(k b : ℤ) := h
    exact hk (by omega)
  have hvp_eq : padicValInt p (vandermondeProd x) =
      ∑ i : Fin s, ∑ j : Fin s, if i < j then padicValInt p (x j - x i) else 0 := by
    unfold vandermondeProd
    rw [padicValInt_finset_prod Finset.univ (fun i : Fin s => ∏ j : Fin s, if i < j then x j - x i else 1)
      (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => by
        split_ifs with h
        · exact sub_ne_zero.mpr (fun heq => ne_of_gt h (hx heq))
        · exact one_ne_zero)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicValInt_finset_prod Finset.univ (fun j : Fin s => if i < j then x j - x i else 1)
      (fun j _ => by
        split_ifs with h
        · exact sub_ne_zero.mpr (fun heq => ne_of_gt h (hx heq))
        · exact one_ne_zero)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · unfold padicValInt
      simp [padicValNat.eq_zero_of_not_dvd (p := p) hp.out.not_dvd_one]
  have hvp_ge : ∑ i : Fin s, ∑ j : Fin s, (if i < j ∧ k i % p = k j % p then (1 : ℕ) else 0) ≤
      padicValInt p (vandermondeProd x) := by
    rw [hvp_eq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hlt : i < j
    · by_cases hmod : k i % p = k j % p
      · simp only [hlt, hmod, and_self, ↓reduceIte]
        have hne : x j - x i ≠ 0 := sub_ne_zero.mpr (fun heq => ne_of_gt hlt (hx heq))
        have hdvd : (p : ℤ) ∣ (x j - x i) := by
          have h1 : x j - x i = (k i : ℤ) - (k j : ℤ) := by simp [x]; ring
          rw [h1]
          have hdi := Nat.div_add_mod (k i) p
          have hdj := Nat.div_add_mod (k j) p
          refine ⟨((k i / p : ℕ) : ℤ) - ((k j / p : ℕ) : ℤ), ?_⟩
          have hci : (k i : ℤ) = (p : ℤ) * ((k i / p : ℕ) : ℤ) + ((k i % p : ℕ) : ℤ) := by
            have := congrArg (Nat.cast : ℕ → ℤ) hdi
            simpa [Nat.cast_add, Nat.cast_mul] using this.symm
          have hcj : (k j : ℤ) = (p : ℤ) * ((k j / p : ℕ) : ℤ) + ((k j % p : ℕ) : ℤ) := by
            have := congrArg (Nat.cast : ℕ → ℤ) hdj
            simpa [Nat.cast_add, Nat.cast_mul] using this.symm
          rw [hci, hcj, hmod]; ring
        unfold padicValInt
        exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hne) (Int.natCast_dvd.mp hdvd)
      · simp [hlt, hmod]
    · simp [hlt]
  -- Count ordered pairs (i ≠ j) with same mod p
  have hsym : 2 * ∑ i : Fin s, ∑ j : Fin s, (if i < j ∧ k i % p = k j % p then (1 : ℕ) else 0) =
      ∑ i : Fin s, ∑ j : Fin s, (if i ≠ j ∧ k i % p = k j % p then (1 : ℕ) else 0) := by
    have hgt : ∑ i : Fin s, ∑ j : Fin s, (if j < i ∧ k i % p = k j % p then (1 : ℕ) else 0) =
        ∑ i : Fin s, ∑ j : Fin s, (if i < j ∧ k i % p = k j % p then (1 : ℕ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : k i % p = k j % p <;> simp [h1, h2, eq_comm]
    conv_lhs => rw [two_mul]; arg 2; rw [← hgt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hnot : ¬(j < i) := not_lt_of_gt hij
      by_cases hm : k i % p = k j % p <;> simp [hij, hne, hnot, hm]
    · simp
    · have hne : i ≠ j := ne_of_gt hji
      have hnot : ¬(i < j) := not_lt_of_gt hji
      by_cases hm : k i % p = k j % p <;> simp [hji, hne, hnot, hm]
  have hpart : ∑ r ∈ Finset.range p,
      ((Finset.univ.filter (fun i : Fin s => k i % p = r)).card) *
        ((Finset.univ.filter (fun i : Fin s => k i % p = r)).card - 1) =
      ∑ i : Fin s, ∑ j : Fin s, (if i ≠ j ∧ k i % p = k j % p then (1 : ℕ) else 0) := by
    have hper : ∀ r ∈ Finset.range p,
        (Finset.univ.filter (fun i : Fin s => k i % p = r)).card *
          ((Finset.univ.filter (fun i : Fin s => k i % p = r)).card - 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => k i % p = r),
          ∑ j : Fin s, (if i ≠ j ∧ k i % p = k j % p then (1 : ℕ) else 0) := by
      intro r _
      set Fr := Finset.univ.filter (fun i : Fin s => k i % p = r)
      have hinner : ∀ i ∈ Fr,
          ∑ j : Fin s, (if i ≠ j ∧ k i % p = k j % p then (1 : ℕ) else 0) = Fr.card - 1 := by
        intro i hi
        have hmod_i : k i % p = r := (Finset.mem_filter.mp hi).2
        have hfilt : Finset.univ.filter (fun j : Fin s => i ≠ j ∧ k i % p = k j % p) = Fr.erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fr, hmod_i]
          tauto
        rw [← Finset.card_filter, hfilt, Finset.card_erase_of_mem hi]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hper]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin s => k i % p)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt (k i) hp.out.pos))]
  have hnat : ∑ r ∈ Finset.range p,
      ((Finset.univ.filter (fun i : Fin s => k i % p = r)).card) *
        ((Finset.univ.filter (fun i : Fin s => k i % p = r)).card - 1) ≤
      2 * padicValInt p (vandermondeProd x) := by
    rw [hpart, ← hsym]
    exact Nat.mul_le_mul_left 2 hvp_ge
  have hcast : ∀ m : ℕ, ((m : ℤ) * ((m : ℤ) - 1)) = ((m * (m - 1) : ℕ) : ℤ) := by
    intro m
    cases m with
    | zero => simp
    | succ m => push_cast; ring
  simp_rw [hcast]
  rw [← Nat.cast_sum]
  exact_mod_cast hnat

/-! ### Discrete Marginal Weights and Greedy Lower Bound -/

def n1 (q p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun r => r ≤ paramA q % p ∧ r + paramB q % p < p)).card

def n2 (q p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun r => paramA q % p < r ∧ r + paramB q % p < p)).card

def n3 (q p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun r => r ≤ paramA q % p ∧ p ≤ r + paramB q % p)).card

def n4 (q p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun r => paramA q % p < r ∧ p ≤ r + paramB q % p)).card

/-- Discrete marginal weight assigned to integer value `v` for prime `p`. -/
noncomputable def discMarginalWeight (q p : ℕ) (v : ℤ) : ℝ :=
  (if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) else 0) +
  (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) else 0) +
  (if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) else 0) +
  (if inFam4 (paramA q / p : ℤ) v then (n4 q p : ℝ) else 0) +
  (if v == gP q p then (paramC q : ℝ) else 0)

/-- Sorted list of `(value, discrete weight)` pairs for `v ∈ [-2, 2 ⌊A/p⌋ + 2]`. -/
noncomputable def discMarginalList (q p : ℕ) : List (ℤ × ℝ) :=
  (List.range (2 * (paramA q / p) + 5)).map fun (k : ℕ) =>
    ((k : ℤ) - 2, discMarginalWeight q p ((k : ℤ) - 2))

/-- Discrete greedy sum `Σ_p` of the `C` smallest elements of `ℳ_p`. -/
noncomputable def SigmaP (q p : ℕ) : ℝ :=
  greedyFold (paramC q : ℝ) (discMarginalList q p)

private lemma list_map_mul_sum (c : ℝ) (L : List (ℤ × ℝ)) (f : ℤ × ℝ → ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Greedy optimality: for any sorted list `items` with nonnegative weights and any selection
`t : ℤ → ℝ` with `0 ≤ t v ≤ w` and `∑ t v = rem`, `greedyFold rem items ≤ ∑ v * t v`. -/
lemma greedyFold_le_sum :
    ∀ (items : List (ℤ × ℝ)) (rem : ℝ) (t : ℤ → ℝ),
      items.Pairwise (fun a b => a.1 ≤ b.1) →
      (∀ x ∈ items, 0 ≤ t x.1 ∧ t x.1 ≤ x.2) →
      (items.map (fun x => t x.1)).sum = rem →
      greedyFold rem items ≤ (items.map (fun x => (x.1 : ℝ) * t x.1)).sum
  | [], rem, t, _, _, hsum => by
    simp only [List.map_nil, List.sum_nil, greedyFold] at hsum ⊢
    exact le_refl 0
  | (v, w) :: rest, rem, t, hpair, hbounds, hsum => by
    rw [List.pairwise_cons] at hpair
    have hv_b := hbounds (v, w) (by simp)
    have hrest_b : ∀ x ∈ rest, 0 ≤ t x.1 ∧ t x.1 ≤ x.2 := fun x hx => hbounds x (by simp [hx])
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    set S : ℝ := (rest.map (fun x => t x.1)).sum
    have hS_nn : 0 ≤ S := List.sum_nonneg (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact (hrest_b x hx).1)
    set take : ℝ := min rem w
    have htv_le_take : t v ≤ take := le_min (by linarith) hv_b.2
    set Δ : ℝ := take - t v
    have hΔ_nn : 0 ≤ Δ := by linarith
    have hΔ_le_S : Δ ≤ S := by
      have : take ≤ rem := min_le_left _ _
      linarith
    simp only [greedyFold]
    by_cases hS0 : S = 0
    · have hΔ0 : Δ = 0 := by linarith
      have htake_eq : min rem w = t v := by dsimp only [take] at *; linarith
      have hrem_eq : rem - min rem w = S := by dsimp only [take] at *; linarith
      have hIH := greedyFold_le_sum rest (rem - min rem w) t hpair.2 hrest_b hrem_eq.symm
      rw [htake_eq] at hIH ⊢
      linarith
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      set c : ℝ := 1 - Δ / S
      have hc0 : 0 ≤ c := by
        have : Δ / S ≤ 1 := (div_le_one hS_pos).mpr hΔ_le_S
        linarith
      have hc1 : c ≤ 1 := by
        have : 0 ≤ Δ / S := div_nonneg hΔ_nn (le_of_lt hS_pos)
        linarith
      let t' : ℤ → ℝ := fun u => c * t u
      have ht'_b : ∀ x ∈ rest, 0 ≤ t' x.1 ∧ t' x.1 ≤ x.2 := fun x hx => by
        have hxb := hrest_b x hx
        refine ⟨mul_nonneg hc0 hxb.1, ?_⟩
        calc c * t x.1 ≤ 1 * t x.1 := mul_le_mul_of_nonneg_right hc1 hxb.1
          _ = t x.1 := one_mul _
          _ ≤ x.2 := hxb.2
      have ht'_sum : (rest.map (fun x => t' x.1)).sum = rem - take := by
        have hmul : (rest.map (fun x => c * t x.1)).sum = c * S :=
          list_map_mul_sum c rest (fun x => t x.1)
        rw [show (rest.map (fun x => t' x.1)).sum = (rest.map (fun x => c * t x.1)).sum from rfl, hmul]
        simp only [c]
        field_simp [ne_of_gt hS_pos]
        linarith
      have hIH := greedyFold_le_sum rest (rem - take) t' hpair.2 ht'_b ht'_sum
      have hlin : (rest.map (fun x => (x.1 : ℝ) * t' x.1)).sum =
          c * (rest.map (fun x => (x.1 : ℝ) * t x.1)).sum := by
        have h1 : rest.map (fun x => (x.1 : ℝ) * t' x.1) = rest.map (fun x => c * ((x.1 : ℝ) * t x.1)) := by
          refine List.map_congr_left fun x _ => by dsimp only [t']; ring
        rw [h1, list_map_mul_sum]
      have hv_le_rest : (v : ℝ) * S ≤ (rest.map (fun x => (x.1 : ℝ) * t x.1)).sum := by
        have haux : ∀ (L : List (ℤ × ℝ)),
            (∀ x ∈ L, v ≤ x.1) → (∀ x ∈ L, 0 ≤ t x.1) →
            (v : ℝ) * (L.map (fun x => t x.1)).sum ≤ (L.map (fun x => (x.1 : ℝ) * t x.1)).sum := by
          intro L
          induction L with
          | nil => intro _ _; simp
          | cons a rs ihr =>
            intro hvL htL
            simp only [List.map_cons, List.sum_cons, mul_add]
            have hva : (v : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hvL a (by simp)
            have hta : 0 ≤ t a.1 := htL a (by simp)
            have h1 : (v : ℝ) * t a.1 ≤ (a.1 : ℝ) * t a.1 := mul_le_mul_of_nonneg_right hva hta
            have h2 := ihr (fun x hx => hvL x (by simp [hx])) (fun x hx => htL x (by simp [hx]))
            linarith
        exact haux rest (fun x hx => hpair.1 x hx) (fun x hx => (hrest_b x hx).1)
      have hdiff : (v : ℝ) * Δ ≤ (1 - c) * (rest.map (fun x => (x.1 : ℝ) * t x.1)).sum := by
        have h1c : 1 - c = Δ / S := by simp [c]
        rw [h1c]
        have hnn : 0 ≤ Δ / S := div_nonneg hΔ_nn (le_of_lt hS_pos)
        calc (v : ℝ) * Δ = (Δ / S) * ((v : ℝ) * S) := by field_simp [ne_of_gt hS_pos]
          _ ≤ (Δ / S) * (rest.map (fun x => (x.1 : ℝ) * t x.1)).sum :=
              mul_le_mul_of_nonneg_left hv_le_rest hnn
      rw [hlin] at hIH
      have htake_split : (v : ℝ) * take = (v : ℝ) * t v + (v : ℝ) * Δ := by simp [Δ]; ring
      linarith

/-- Single residue-class marginal bound: for a class `r < p` with `m_r` selected elements
in `S ⊆ {0, ..., A}`, the sum of `omegaP` plus `m_r (m_r - 1)` is bounded below by the sum
of the `m_r` smallest marginals of that class's family. -/
private lemma class_marginal_sum_bound (q p r : ℕ) (hp : p.Prime) (hpA : p ≤ paramA q)
    (hr : r < p) (Sr : Finset ℕ)
    (hSr : ∀ k ∈ Sr, k ≤ paramA q ∧ k % p = r) :
    let qA_n := paramA q / p
    let c0 : ℤ := (if paramA q % p < r then 1 else 0) + (if p ≤ r + paramB q % p then 2 else 0) - 2
    let N : ℕ := if r ≤ paramA q % p then qA_n + 1 else qA_n
    Sr.card ≤ N ∧
    (∑ j ∈ Finset.range Sr.card, (if j < N - 1 then c0 + 2 * (j : ℤ) else c0 + 2 + 2 * (j : ℤ))) ≤
      (∑ k ∈ Sr, omegaP q p k) + (Sr.card : ℤ) * ((Sr.card : ℤ) - 1) := by
  intro qA_n c0 N
  have hp0 : 0 < p := hp.pos
  have hqA_pos : 1 ≤ qA_n := Nat.div_pos hpA hp0
  have hN_pos : 1 ≤ N := by dsimp only [N]; split_ifs <;> omega
  -- All elements of Sr are of the form m * p + r with m < N
  have hsub : Sr ⊆ (Finset.range N).image (fun m => m * p + r) := by
    intro k hk
    rcases hSr k hk with ⟨hkA, hkr⟩
    rw [Finset.mem_image]
    refine ⟨k / p, Finset.mem_range.mpr ?_, ?_⟩
    · have hdk := Nat.div_add_mod k p
      have hdA := Nat.div_add_mod (paramA q) p
      have hmA := Nat.mod_lt (paramA q) hp0
      dsimp only [N, qA_n]
      split_ifs with hle
      · by_contra hge
        have : paramA q / p + 1 ≤ k / p := by omega
        nlinarith
      · by_contra hge
        have : paramA q / p ≤ k / p := by omega
        nlinarith
    · have := Nat.div_add_mod k p
      rw [Nat.mul_comm]
      omega
  have hcard_le : Sr.card ≤ N := by
    have h1 := Finset.card_le_card hsub
    have h2 : ((Finset.range N).image (fun m => m * p + r)).card ≤ N :=
      le_trans Finset.card_image_le (by simp)
    omega
  refine ⟨hcard_le, ?_⟩
  -- Compute omegaP q p k for each k ∈ Sr
  have homega : ∀ k ∈ Sr, omegaP q p k = if k = r then c0 + 2 else c0 := by
    intro k hk
    rcases hSr k hk with ⟨_, hkr⟩
    unfold omegaP
    rw [hkr]
    by_cases hkr_eq : k = r
    · subst hkr_eq
      have hlt : ¬(p ≤ k) := by omega
      simp [c0, hlt]
    · have hge : p ≤ k := by
        have hdk := Nat.div_add_mod k p
        by_contra hlt
        have hq0 : k / p = 0 := Nat.div_eq_of_lt (by omega)
        rw [hq0, mul_zero, zero_add] at hdk
        omega
      simp [c0, hge, hkr_eq]
  -- Sum of 2 * j for j ∈ range m is m * (m - 1)
  have h2j : ∑ j ∈ Finset.range Sr.card, (2 * (j : ℤ)) = (Sr.card : ℤ) * ((Sr.card : ℤ) - 1) := by
    have h := Finset.sum_range_id_mul_two Sr.card
    have hZ : (∑ j ∈ Finset.range Sr.card, (j : ℤ)) * 2 =
        (Sr.card : ℤ) * ((Sr.card : ℤ) - 1) := by
      cases hc : Sr.card with
      | zero => simp
      | succ m =>
        rw [hc] at h
        have h' : (∑ j ∈ Finset.range (m + 1), (j : ℤ)) * 2 = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
          rw [← Nat.cast_sum, ← Nat.cast_mul]; exact_mod_cast h
        push_cast at h' ⊢; linarith
    calc ∑ j ∈ Finset.range Sr.card, (2 * (j : ℤ))
        = 2 * ∑ j ∈ Finset.range Sr.card, (j : ℤ) := by rw [Finset.mul_sum]
      _ = (Sr.card : ℤ) * ((Sr.card : ℤ) - 1) := by linarith
  -- Evaluate RHS
  have hRHS : ∑ k ∈ Sr, omegaP q p k = (Sr.card : ℤ) * c0 + (if r ∈ Sr then 2 else 0) := by
    rw [Finset.sum_congr rfl homega]
    by_cases hr_in : r ∈ Sr
    · simp only [hr_in, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hr_in]
      simp only [↓reduceIte]
      have hrest : ∑ k ∈ Sr.erase r, (if k = r then c0 + 2 else c0) = ((Sr.card - 1 : ℕ) : ℤ) * c0 := by
        have h1 : ∀ k ∈ Sr.erase r, (if k = r then c0 + 2 else c0) = c0 := fun k hk => by
          simp [(Finset.mem_erase.mp hk).1]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hr_in, nsmul_eq_mul]
      rw [hrest]
      have hpos : 1 ≤ Sr.card := Finset.card_pos.mpr ⟨r, hr_in⟩
      have hcast : ((Sr.card - 1 : ℕ) : ℤ) = (Sr.card : ℤ) - 1 := by omega
      rw [hcast]; ring
    · simp only [hr_in, ↓reduceIte, add_zero]
      have h1 : ∀ k ∈ Sr, (if k = r then c0 + 2 else c0) = c0 := fun k hk => by
        have hne : k ≠ r := fun h => hr_in (h ▸ hk)
        simp [hne]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hRHS]
  -- Evaluate LHS
  by_cases hfull : Sr.card = N
  · -- When Sr.card = N, Sr = image (range N), so r = 0 * p + r ∈ Sr!
    have hr_in : r ∈ Sr := by
      have heq : Sr = (Finset.range N).image (fun m => m * p + r) := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        have hcard_img : ((Finset.range N).image (fun m => m * p + r)).card = N := by
          rw [Finset.card_image_of_injective _ (fun a b h => by nlinarith), Finset.card_range]
        omega
      rw [heq]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN_pos, by simp⟩
    simp only [hr_in, ↓reduceIte]
    have hLHS : ∑ j ∈ Finset.range Sr.card, (if j < N - 1 then c0 + 2 * (j : ℤ) else c0 + 2 + 2 * (j : ℤ)) =
        (Sr.card : ℤ) * c0 + 2 + ∑ j ∈ Finset.range Sr.card, (2 * (j : ℤ)) := by
      rw [hfull]
      have hNsplit : N = (N - 1) + 1 := by omega
      have hsum1 : ∑ j ∈ Finset.range N, (if j < N - 1 then c0 + 2 * (j : ℤ) else c0 + 2 + 2 * (j : ℤ)) =
          (∑ j ∈ Finset.range (N - 1), (c0 + 2 * (j : ℤ))) + (c0 + 2 + 2 * ((N - 1 : ℕ) : ℤ)) := by
        conv_lhs => arg 1; rw [hNsplit]
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
      have hsum2 : ∑ j ∈ Finset.range N, (2 * (j : ℤ)) =
          (∑ j ∈ Finset.range (N - 1), (2 * (j : ℤ))) + 2 * ((N - 1 : ℕ) : ℤ) := by
        conv_lhs => arg 1; rw [hNsplit]
        rw [Finset.sum_range_succ]
      rw [hsum1, hsum2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hNcast : ((N - 1 : ℕ) : ℤ) + 1 = (N : ℤ) := by omega
      linear_combination c0 * hNcast
    rw [hLHS, h2j]
  · -- When Sr.card < N, every j < Sr.card satisfies j < N - 1!
    have hLHS : ∑ j ∈ Finset.range Sr.card, (if j < N - 1 then c0 + 2 * (j : ℤ) else c0 + 2 + 2 * (j : ℤ)) =
        (Sr.card : ℤ) * c0 + ∑ j ∈ Finset.range Sr.card, (2 * (j : ℤ)) := by
      have h1 : ∀ j ∈ Finset.range Sr.card,
          (if j < N - 1 then c0 + 2 * (j : ℤ) else c0 + 2 + 2 * (j : ℤ)) = c0 + 2 * (j : ℤ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        simp [show j < N - 1 by omega]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hLHS, h2j]
    split_ifs <;> linarith

/-- Every subset `S ⊆ Fin (A + 1)` with `|S| ≤ C` has marginal valuation sum `≥ SigmaP q p`. -/
lemma sum_omegaP_add_vand_ge_SigmaP (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (hpA : p ≤ paramA q) (S : Finset (Fin (paramA q + 1))) (hSC : S.card ≤ paramC q) :
    SigmaP q p ≤
      ((∑ k ∈ S, omegaP q p k.1) +
        2 * (padicValInt p (vandermondeProd (fun r : Fin S.card =>
          -(((S.orderIsoOfFin rfl r).1 : ℕ) : ℤ))) : ℤ) +
        ((paramC q - S.card : ℕ) : ℤ) * gP q p : ℝ) := by
  classical
  set qA_n := paramA q / p
  have hp0 : 0 < p := hp.out.pos
  have hqA_pos : 1 ≤ qA_n := Nat.div_pos hpA hp0
  -- For each r < p, define Sr = {k ∈ S.image Fin.val | k % p = r} and its marginal family
  let S_nat : Finset ℕ := S.image Fin.val
  have hSnat_card : S_nat.card = S.card :=
    Finset.card_image_of_injective S Fin.val_injective
  let Sr : ℕ → Finset ℕ := fun r => S_nat.filter (fun k => k % p = r)
  let c0 : ℕ → ℤ := fun r =>
    (if paramA q % p < r then 1 else 0) + (if p ≤ r + paramB q % p then 2 else 0) - 2
  let Nr : ℕ → ℕ := fun r => if r ≤ paramA q % p then qA_n + 1 else qA_n
  let famVal : ℕ → ℕ → ℤ := fun r j =>
    if j < Nr r - 1 then c0 r + 2 * (j : ℤ) else c0 r + 2 + 2 * (j : ℤ)
  -- Define selection count t : ℤ → ℝ
  let t : ℤ → ℝ := fun v =>
    (∑ r ∈ Finset.range p, (((Finset.range (Sr r).card).filter (fun j => famVal r j = v)).card : ℝ)) +
    (if v = gP q p then ((paramC q - S.card : ℕ) : ℝ) else 0)
  -- Helper: check famVal r j ∈ [-2, 2*qA_n + 2] and matches inFam1..4
  have hfam_mem : ∀ r < p, ∀ j < Nr r,
      -2 ≤ famVal r j ∧ famVal r j ≤ 2 * (qA_n : ℤ) + 2 ∧
      ((r ≤ paramA q % p ∧ r + paramB q % p < p → inFam1 (qA_n : ℤ) (famVal r j) = true) ∧
       (paramA q % p < r ∧ r + paramB q % p < p → inFam2 (qA_n : ℤ) (famVal r j) = true) ∧
       (r ≤ paramA q % p ∧ p ≤ r + paramB q % p → inFam3 (qA_n : ℤ) (famVal r j) = true) ∧
       (paramA q % p < r ∧ p ≤ r + paramB q % p → inFam4 (qA_n : ℤ) (famVal r j) = true)) := by
    intro r hr j hj
    dsimp only [famVal, c0, Nr] at hj ⊢
    by_cases hA : r ≤ paramA q % p <;> by_cases hB : r + paramB q % p < p
    · have h1 : ¬(paramA q % p < r) := by omega
      have h2 : ¬(p ≤ r + paramB q % p) := by omega
      simp only [hA, hB, h1, h2, ↓reduceIte, Nat.add_sub_cancel,
        and_false, IsEmpty.forall_iff, and_true] at hj ⊢
      split_ifs with hlt
      · refine ⟨by omega, by omega, ?_⟩
        unfold inFam1; simp; left; omega
      · have hjeq : j = qA_n := by omega
        subst hjeq
        refine ⟨by omega, by omega, ?_⟩
        unfold inFam1; simp
    · have h1 : ¬(paramA q % p < r) := by omega
      have h2 : p ≤ r + paramB q % p := by omega
      simp only [hA, hB, h1, h2, ↓reduceIte, Nat.add_sub_cancel,
        and_false, IsEmpty.forall_iff, and_true] at hj ⊢
      split_ifs with hlt
      · refine ⟨by omega, by omega, ?_⟩
        unfold inFam3; simp; left; omega
      · have hjeq : j = qA_n := by omega
        subst hjeq
        refine ⟨by omega, by omega, ?_⟩
        unfold inFam3; simp; right; omega
    · have h1 : paramA q % p < r := by omega
      have h2 : ¬(p ≤ r + paramB q % p) := by omega
      simp only [hA, hB, h1, h2, ↓reduceIte,
        and_false, IsEmpty.forall_iff, and_true, true_and] at hj ⊢
      split_ifs with hlt
      · refine ⟨by omega, by omega, ?_⟩
        unfold inFam2; simp; left; omega
      · have hjeq : j = qA_n - 1 := by omega
        subst hjeq
        refine ⟨by omega, by omega, ?_⟩
        unfold inFam2; simp; right; omega
    · have h1 : paramA q % p < r := by omega
      have h2 : p ≤ r + paramB q % p := by omega
      simp only [hA, hB, h1, h2, ↓reduceIte,
        and_false, IsEmpty.forall_iff, and_true, true_and] at hj ⊢
      split_ifs with hlt
      · refine ⟨by omega, by omega, ?_⟩
        unfold inFam4; simp; left; omega
      · have hjeq : j = qA_n - 1 := by omega
        subst hjeq
        refine ⟨by omega, by omega, ?_⟩
        unfold inFam4; simp; right; omega
  -- Helper: famVal r is strictly increasing in j, hence injective!
  have hfam_inj : ∀ r < p, Function.Injective (famVal r) := by
    intro r _ a b h
    dsimp only [famVal] at h
    split_ifs at h <;> omega
  -- Bounds for gP q p: -2 ≤ gP q p ≤ 2 * qA_n + 2
  have hgP_range : -2 ≤ gP q p ∧ gP q p ≤ 2 * (qA_n : ℤ) + 2 := by
    unfold gP
    have h2B : 2 * paramB q ≤ paramA q := by
      have := two_mul_paramB hq; unfold paramA; omega
    have hdiv : 2 * (paramB q / p) ≤ paramA q / p := by
      have h1 := Nat.div_add_mod (paramB q) p
      have h2 := Nat.div_add_mod (paramA q) p
      have h3 := Nat.mod_lt (paramA q) hp0
      have hlt1 : p * (2 * (paramB q / p)) ≤ 2 * paramB q := by
        rw [show p * (2 * (paramB q / p)) = 2 * (p * (paramB q / p)) by ring]; omega
      have hlt2 : paramA q < p * (paramA q / p + 1) := by rw [mul_add, mul_one]; omega
      have hlt : p * (2 * (paramB q / p)) < p * (paramA q / p + 1) := by omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left hlt)
    omega
  -- Per-class bound via class_marginal_sum_bound
  have hclass : ∀ r ∈ Finset.range p,
      (Sr r).card ≤ Nr r ∧
      (∑ j ∈ Finset.range (Sr r).card, famVal r j) ≤
        (∑ k ∈ Sr r, omegaP q p k) + ((Sr r).card : ℤ) * (((Sr r).card : ℤ) - 1) := by
    intro r hr
    refine class_marginal_sum_bound q p r hp.out hpA (Finset.mem_range.mp hr) (Sr r) ?_
    intro k hk
    rw [Finset.mem_filter] at hk
    rcases Finset.mem_image.mp hk.1 with ⟨kf, _, rfl⟩
    exact ⟨Nat.lt_succ_iff.mp kf.isLt, hk.2⟩
  -- Check t v ≤ discMarginalWeight q p v
  have ht_bounds : ∀ x ∈ discMarginalList q p, 0 ≤ t x.1 ∧ t x.1 ≤ x.2 := by
    intro x hx
    unfold discMarginalList at hx
    rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
    set v : ℤ := (idx : ℤ) - 2
    constructor
    · dsimp only [t]
      have h1 : 0 ≤ ∑ r ∈ Finset.range p, (((Finset.range (Sr r).card).filter (fun j => famVal r j = v)).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h2 : 0 ≤ (if v = gP q p then ((paramC q - S.card : ℕ) : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
    · dsimp only [t, discMarginalWeight]
      -- Bound each r's indicator by 1 if v is in that r's family, else 0
      have hr_le : ∀ r ∈ Finset.range p,
          (((Finset.range (Sr r).card).filter (fun j => famVal r j = v)).card : ℝ) ≤
          (if r ≤ paramA q % p ∧ r + paramB q % p < p then (if inFam1 (qA_n : ℤ) v then 1 else 0) else 0) +
          (if paramA q % p < r ∧ r + paramB q % p < p then (if inFam2 (qA_n : ℤ) v then 1 else 0) else 0) +
          (if r ≤ paramA q % p ∧ p ≤ r + paramB q % p then (if inFam3 (qA_n : ℤ) v then 1 else 0) else 0) +
          (if paramA q % p < r ∧ p ≤ r + paramB q % p then (if inFam4 (qA_n : ℤ) v then 1 else 0) else 0) := by
        intro r hr
        have hcard1 : ((Finset.range (Sr r).card).filter (fun j => famVal r j = v)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          rw [Finset.mem_filter] at ha hb
          exact hfam_inj r (Finset.mem_range.mp hr) (ha.2.trans hb.2.symm)
        by_cases hempty : ((Finset.range (Sr r).card).filter (fun j => famVal r j = v)).card = 0
        · rw [hempty, Nat.cast_zero]
          have hnn1 : (0 : ℝ) ≤ if r ≤ paramA q % p ∧ r + paramB q % p < p then (if inFam1 (qA_n : ℤ) v then 1 else 0) else 0 := by split_ifs <;> norm_num
          have hnn2 : (0 : ℝ) ≤ if paramA q % p < r ∧ r + paramB q % p < p then (if inFam2 (qA_n : ℤ) v then 1 else 0) else 0 := by split_ifs <;> norm_num
          have hnn3 : (0 : ℝ) ≤ if r ≤ paramA q % p ∧ p ≤ r + paramB q % p then (if inFam3 (qA_n : ℤ) v then 1 else 0) else 0 := by split_ifs <;> norm_num
          have hnn4 : (0 : ℝ) ≤ if paramA q % p < r ∧ p ≤ r + paramB q % p then (if inFam4 (qA_n : ℤ) v then 1 else 0) else 0 := by split_ifs <;> norm_num
          linarith
        · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hempty) with ⟨j, hj⟩
          rw [Finset.mem_filter, Finset.mem_range] at hj
          have hjN : j < Nr r := lt_of_lt_of_le hj.1 (hclass r hr).1
          have hmem := (hfam_mem r (Finset.mem_range.mp hr) j hjN).2.2
          rw [hj.2] at hmem
          have hle1 : (((Finset.range (Sr r).card).filter (fun j => famVal r j = v)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard1
          by_cases hA : r ≤ paramA q % p <;> by_cases hB : r + paramB q % p < p
          · have h1 : inFam1 (qA_n : ℤ) v = true := hmem.1 ⟨hA, hB⟩
            have hnot1 : ¬(paramA q % p < r) := by omega
            have hnot2 : ¬(p ≤ r + paramB q % p) := by omega
            simp [hA, hB, h1, hnot1, hnot2]; linarith
          · have h3 : inFam3 (qA_n : ℤ) v = true := hmem.2.2.1 ⟨hA, by omega⟩
            have hnot1 : ¬(paramA q % p < r) := by omega
            have hge2 : p ≤ r + paramB q % p := by omega
            simp [hA, hB, h3, hnot1, hge2]; linarith
          · have h2 : inFam2 (qA_n : ℤ) v = true := hmem.2.1 ⟨by omega, hB⟩
            have hgt1 : paramA q % p < r := by omega
            have hnot2 : ¬(p ≤ r + paramB q % p) := by omega
            simp [hA, hB, h2, hgt1, hnot2]; linarith
          · have h4 : inFam4 (qA_n : ℤ) v = true := hmem.2.2.2 ⟨by omega, by omega⟩
            have hgt1 : paramA q % p < r := by omega
            have hge2 : p ≤ r + paramB q % p := by omega
            simp [hA, hB, h4, hgt1, hge2]; linarith
      have hsum_r := Finset.sum_le_sum hr_le
      simp only [Finset.sum_add_distrib] at hsum_r
      have hs1 : ∑ r ∈ Finset.range p, (if r ≤ paramA q % p ∧ r + paramB q % p < p then
          (if inFam1 (qA_n : ℤ) v then (1 : ℝ) else 0) else 0) =
          if inFam1 (qA_n : ℤ) v then (n1 q p : ℝ) else 0 := by
        unfold n1; split_ifs <;> simp [Finset.sum_boole]
      have hs2 : ∑ r ∈ Finset.range p, (if paramA q % p < r ∧ r + paramB q % p < p then
          (if inFam2 (qA_n : ℤ) v then (1 : ℝ) else 0) else 0) =
          if inFam2 (qA_n : ℤ) v then (n2 q p : ℝ) else 0 := by
        unfold n2; split_ifs <;> simp [Finset.sum_boole]
      have hs3 : ∑ r ∈ Finset.range p, (if r ≤ paramA q % p ∧ p ≤ r + paramB q % p then
          (if inFam3 (qA_n : ℤ) v then (1 : ℝ) else 0) else 0) =
          if inFam3 (qA_n : ℤ) v then (n3 q p : ℝ) else 0 := by
        unfold n3; split_ifs <;> simp [Finset.sum_boole]
      have hs4 : ∑ r ∈ Finset.range p, (if paramA q % p < r ∧ p ≤ r + paramB q % p then
          (if inFam4 (qA_n : ℤ) v then (1 : ℝ) else 0) else 0) =
          if inFam4 (qA_n : ℤ) v then (n4 q p : ℝ) else 0 := by
        unfold n4; split_ifs <;> simp [Finset.sum_boole]
      have hgp : (if v = gP q p then ((paramC q - S.card : ℕ) : ℝ) else 0) ≤
          if v == gP q p then (paramC q : ℝ) else 0 := by
        by_cases hvg : v = gP q p
        · rw [hvg]; simp only [↓reduceIte, beq_self_eq_true]; exact_mod_cast Nat.sub_le (paramC q) S.card
        · simp [hvg]
      rw [hs1, hs2, hs3, hs4] at hsum_r
      dsimp only [qA_n] at hsum_r
      have hcast_qA : ((paramA q / p : ℕ) : ℤ) = (paramA q : ℤ) / (p : ℤ) := by
        exact_mod_cast Int.natCast_ediv (paramA q) p |>.symm
      rw [hcast_qA] at hsum_r
      linarith
  -- Compute ∑_{v ∈ list} t v = paramC q and ∑_{v ∈ list} v * t v
  have hlist_sum_fn : ∀ (F : ℤ → ℝ),
      ((discMarginalList q p).map (fun x => F x.1)).sum =
        ∑ idx ∈ Finset.range (2 * qA_n + 5), F ((idx : ℤ) - 2) := by
    intro F
    unfold discMarginalList
    rw [List.map_map]
    have haux : ∀ n : ℕ, ((List.range n).map (fun (k : ℕ) => F ((k : ℤ) - 2))).sum =
        ∑ idx ∈ Finset.range n, F ((idx : ℤ) - 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
    exact haux (2 * qA_n + 5)
  have hSr_sum_card : ∑ r ∈ Finset.range p, (Sr r).card = S.card := by
    rw [← hSnat_card]
    exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
      rw [Finset.filter_true_of_mem (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hp0))])
  have ht_sum : ((discMarginalList q p).map (fun x => t x.1)).sum = (paramC q : ℝ) := by
    rw [hlist_sum_fn t]
    simp only [t, Finset.sum_add_distrib]
    have h1 : ∑ idx ∈ Finset.range (2 * qA_n + 5), ∑ r ∈ Finset.range p,
        (((Finset.range (Sr r).card).filter (fun j => famVal r j = (idx : ℤ) - 2)).card : ℝ) =
        (S.card : ℝ) := by
      rw [Finset.sum_comm]
      have hper : ∀ r ∈ Finset.range p,
          ∑ idx ∈ Finset.range (2 * qA_n + 5),
            (((Finset.range (Sr r).card).filter (fun j => famVal r j = (idx : ℤ) - 2)).card : ℝ) =
          ((Sr r).card : ℝ) := by
        intro r hr
        rw [← Nat.cast_sum]
        congr 1
        have hfib := Finset.sum_card_fiberwise_eq_card_filter
          (Finset.range (Sr r).card) (Finset.range (2 * qA_n + 5))
          (fun j => (famVal r j + 2).toNat)
        have hEq : ∑ idx ∈ Finset.range (2 * qA_n + 5),
            ((Finset.range (Sr r).card).filter (fun j => famVal r j = (idx : ℤ) - 2)).card =
            ∑ idx ∈ Finset.range (2 * qA_n + 5),
            ((Finset.range (Sr r).card).filter (fun j => (famVal r j + 2).toNat = idx)).card := by
          refine Finset.sum_congr rfl fun idx _ => congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
          have hmem := hfam_mem r (Finset.mem_range.mp hr) j (lt_of_lt_of_le (Finset.mem_range.mp hj) (hclass r hr).1)
          omega
        rw [hEq, hfib]
        have hall : (Finset.range (Sr r).card).filter (fun j => (famVal r j + 2).toNat ∈ Finset.range (2 * qA_n + 5)) =
            Finset.range (Sr r).card := by
          refine Finset.filter_true_of_mem fun j hj => Finset.mem_range.mpr ?_
          have hmem := hfam_mem r (Finset.mem_range.mp hr) j (lt_of_lt_of_le (Finset.mem_range.mp hj) (hclass r hr).1)
          omega
        rw [hall, Finset.card_range]
      rw [Finset.sum_congr rfl hper, ← Nat.cast_sum, hSr_sum_card]
    have h2 : ∑ idx ∈ Finset.range (2 * qA_n + 5),
        (if (idx : ℤ) - 2 = gP q p then ((paramC q - S.card : ℕ) : ℝ) else 0) =
        ((paramC q - S.card : ℕ) : ℝ) := by
      have hg_idx : (gP q p + 2).toNat ∈ Finset.range (2 * qA_n + 5) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (gP q p + 2).toNat]
      · have hto : ((gP q p + 2).toNat : ℤ) = gP q p + 2 := Int.toNat_of_nonneg (by omega)
        rw [hto]; simp
      · intro idx _ hne; simp [show (idx : ℤ) - 2 ≠ gP q p by omega]
      · intro h; exact absurd hg_idx h
    rw [h1, h2]
    have : (S.card : ℝ) + ((paramC q - S.card : ℕ) : ℝ) = (paramC q : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hSC
    exact this
  -- Apply greedyFold_le_sum!
  have hpair : (discMarginalList q p).Pairwise (fun a b => a.1 ≤ b.1) := by
    unfold discMarginalList
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
  have hgreedy := greedyFold_le_sum (discMarginalList q p) (paramC q : ℝ) t hpair ht_bounds ht_sum
  -- Compute ∑_{v ∈ list} v * t v
  have hweighted : ((discMarginalList q p).map (fun x => (x.1 : ℝ) * t x.1)).sum =
      ((∑ r ∈ Finset.range p, ∑ j ∈ Finset.range (Sr r).card, famVal r j) +
        ((paramC q - S.card : ℕ) : ℤ) * gP q p : ℝ) := by
    rw [hlist_sum_fn (fun v => (v : ℝ) * t v)]
    simp only [t, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      push_cast
      refine Finset.sum_congr rfl fun r hr => ?_
      have hper : ∑ idx ∈ Finset.range (2 * qA_n + 5),
          (((idx : ℤ) - 2 : ℤ) : ℝ) *
            (((Finset.range (Sr r).card).filter (fun j => famVal r j = (idx : ℤ) - 2)).card : ℝ) =
          ∑ j ∈ Finset.range (Sr r).card, (famVal r j : ℝ) := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.range (Sr r).card) (t := Finset.range (2 * qA_n + 5))
          (g := fun j => (famVal r j + 2).toNat)
          (f := fun j => (famVal r j : ℝ))
          (fun j hj => Finset.mem_range.mpr (by
            have hmem := hfam_mem r (Finset.mem_range.mp hr) j (lt_of_lt_of_le (Finset.mem_range.mp hj) (hclass r hr).1)
            omega))
        rw [← hfib]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hfeq : (Finset.range (Sr r).card).filter (fun j => (famVal r j + 2).toNat = idx) =
            (Finset.range (Sr r).card).filter (fun j => famVal r j = (idx : ℤ) - 2) := by
          refine Finset.filter_congr fun j hj => ?_
          have hmem := hfam_mem r (Finset.mem_range.mp hr) j (lt_of_lt_of_le (Finset.mem_range.mp hj) (hclass r hr).1)
          omega
        rw [hfeq]
        have hconst : ∀ j ∈ (Finset.range (Sr r).card).filter (fun j => famVal r j = (idx : ℤ) - 2),
            (famVal r j : ℝ) = (((idx : ℤ) - 2 : ℤ) : ℝ) := fun j hj => by
          rw [(Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      simpa using hper
    · have hg_idx : (gP q p + 2).toNat ∈ Finset.range (2 * qA_n + 5) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (gP q p + 2).toNat]
      · have hto : ((gP q p + 2).toNat : ℤ) = gP q p + 2 := Int.toNat_of_nonneg (by omega)
        rw [hto]; simp; ring
      · intro idx _ hne; simp [show (idx : ℤ) - 2 ≠ gP q p by omega]
      · intro h; exact absurd hg_idx h
  -- Combine with per-class bounds and Vandermonde bound!
  have hsum_class : ∑ r ∈ Finset.range p, ∑ j ∈ Finset.range (Sr r).card, famVal r j ≤
      (∑ k ∈ S, omegaP q p k.1) +
        ∑ r ∈ Finset.range p, ((Sr r).card : ℤ) * (((Sr r).card : ℤ) - 1) := by
    have h1 := Finset.sum_le_sum (fun r hr => (hclass r hr).2)
    rw [Finset.sum_add_distrib] at h1
    have hsum_omega : ∑ r ∈ Finset.range p, ∑ k ∈ Sr r, omegaP q p k = ∑ k ∈ S, omegaP q p k.1 := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := S_nat) (t := Finset.range p) (g := fun k => k % p) (f := omegaP q p)
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hp0))
      rw [hfib, Finset.sum_image (fun a _ b _ h => Fin.ext h)]
    rwa [hsum_omega] at h1
  -- Match (Sr r).card with the Fin S.card filter in vandermondeProd_padicValInt_ge
  let kS : Fin S.card → ℕ := fun i => ((S.orderIsoOfFin rfl i).1 : ℕ)
  have hkS_inj : Function.Injective kS := fun a b h =>
    (S.orderIsoOfFin rfl).injective (Subtype.ext (Fin.ext h))
  have hvand := vandermondeProd_padicValInt_ge (p := p) kS hkS_inj
  have hcard_match : ∀ r ∈ Finset.range p,
      (Sr r).card = (Finset.univ.filter (fun i : Fin S.card => kS i % p = r)).card := by
    intro r _
    refine Finset.card_bij (fun k hk => (S.orderIsoOfFin rfl).symm ⟨⟨k, by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨kf, _, rfl⟩; exact kf.isLt⟩, by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hk).1 with ⟨kf, hkf, rfl⟩; exact hkf⟩)
      ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [kS, OrderIso.apply_symm_apply]
      exact hk.2
    · intro k1 hk1 k2 hk2 h
      have h1 := (S.orderIsoOfFin rfl).symm.injective h
      exact congrArg (fun x : S => (x.1 : ℕ)) h1
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨kS i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(S.orderIsoOfFin rfl i).1,
        (S.orderIsoOfFin rfl i).2, rfl⟩, hi.2⟩, ?_⟩
      apply (S.orderIsoOfFin rfl).injective
      rw [OrderIso.apply_symm_apply]
  have hSr_le_vand : ∑ r ∈ Finset.range p, ((Sr r).card : ℤ) * (((Sr r).card : ℤ) - 1) ≤
      2 * (padicValInt p (vandermondeProd (fun r : Fin S.card => -(kS r : ℤ))) : ℤ) := by
    rw [Finset.sum_congr rfl fun r hr => by rw [hcard_match r hr]]
    exact hvand
  have htotZ : (∑ r ∈ Finset.range p, ∑ j ∈ Finset.range (Sr r).card, famVal r j) +
      ((paramC q - S.card : ℕ) : ℤ) * gP q p ≤
      (∑ k ∈ S, omegaP q p k.1) +
        2 * (padicValInt p (vandermondeProd (fun r : Fin S.card => -(kS r : ℤ))) : ℤ) +
        ((paramC q - S.card : ℕ) : ℤ) * gP q p := by
    linarith
  have htotR : ((∑ r ∈ Finset.range p, ∑ j ∈ Finset.range (Sr r).card, famVal r j) +
      ((paramC q - S.card : ℕ) : ℤ) * gP q p : ℝ) ≤
      ((∑ k ∈ S, omegaP q p k.1) +
        2 * (padicValInt p (vandermondeProd (fun r : Fin S.card => -(kS r : ℤ))) : ℤ) +
        ((paramC q - S.card : ℕ) : ℤ) * gP q p : ℝ) := by
    exact_mod_cast htotZ
  unfold SigmaP
  linarith

/-- Proposition 4.4 (discrete form): For `√(2C) < p ≤ A` with `p ∤ z(z - 1)`,
`v_p(J_q) ≥ Σ_p - 2 ∑_{i=0}^{C-1} ⌊i / p⌋`. -/
theorem prop_scb_discrete (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hpz : ¬((p : ℤ) ∣ z)) (hpz1 : ¬((p : ℤ) ∣ (z - 1)))
    (hp2 : 2 * paramC q < p ^ 2) (hpA : p ≤ paramA q)
    (hJq : Jq q z a b d ≠ 0) :
    SigmaP q p - 2 * ∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℝ) ≤
      (padicValRat p (Jq q z a b d) : ℝ) := by
  have hdet_ge : PadicValGe p (Hq q z a b d).det ⌈SigmaP q p⌉ := by
    refine padicValGe_det_Hq_of_lcb (omegaP q p) (gP q p) ⌈SigmaP q p⌉
      (fun k hk => padicValGe_poleWeight p q hq hq5 z a b d hz0 hpz hp2 hk)
      (fun i j => padicValGe_Hpoly_gP p q hq hq5 z b d hz1 hpz1 hp2 i j) ?_
    intro S hSC
    have hR := sum_omegaP_add_vand_ge_SigmaP p q hq hq5 hpA S hSC
    exact Int.ceil_le.mpr (by exact_mod_cast hR)
  have hnorm_nat : hankelNormProd q =
      ((∏ i ∈ Finset.range (paramC q), (i.factorial * i.factorial) : ℕ) : ℚ) := by
    unfold hankelNormProd
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => by push_cast; ring
  have hnorm_ne : (∏ i ∈ Finset.range (paramC q), (i.factorial * i.factorial)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero i)
  have hv_norm : padicValNat p (∏ i ∈ Finset.range (paramC q), (i.factorial * i.factorial)) =
      2 * ∑ i ∈ Finset.range (paramC q), (i / p) := by
    have hprod_vp : ∀ (t : Finset ℕ) (f : ℕ → ℕ), (∀ i ∈ t, f i ≠ 0) →
        padicValNat p (∏ i ∈ t, f i) = ∑ i ∈ t, padicValNat p (f i) := by
      intro t f hf
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp [padicValNat.eq_zero_of_not_dvd (p := p) hp.out.not_dvd_one]
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          padicValNat.mul (hf a (Finset.mem_insert_self a t))
            (Finset.prod_ne_zero_iff.mpr fun b hb => hf b (Finset.mem_insert_of_mem hb)),
          ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))]
    rw [hprod_vp _ _ (fun i _ => mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero i)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [padicValNat.mul (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero i),
      padicValNat_factorial_of_lt_sq (by have := Finset.mem_range.mp hi; omega)]
    omega
  have hJq_ge : PadicValGe p (Jq q z a b d)
      (⌈SigmaP q p⌉ - 2 * ∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℤ)) := by
    unfold Jq
    rw [hnorm_nat]
    have h := hdet_ge.div_nat hnorm_ne
    rw [hv_norm] at h
    refine h.of_le ?_
    push_cast
    omega
  have hval := hJq_ge.le_padicValRat hJq
  have hceil : SigmaP q p ≤ (⌈SigmaP q p⌉ : ℝ) := Int.le_ceil _
  have hvalR : (⌈SigmaP q p⌉ : ℝ) - 2 * ∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℝ) ≤
      (padicValRat p (Jq q z a b d) : ℝ) := by
    have h1 : (((⌈SigmaP q p⌉ - 2 * ∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℤ)) : ℤ) : ℝ) ≤
        (padicValRat p (Jq q z a b d) : ℝ) := by
      exact_mod_cast hval
    have hcast_sum : ((∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℤ) : ℤ) : ℝ) =
        ∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℝ) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => Int.cast_natCast (i / p)
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hcast_sum] at h1
    exact h1
  linarith

/-! ### Lipschitz Continuity of `greedyFold` and Direct Bridge to `ExactOddIntegral.phiOdd` -/

lemma greedyFold_scale (c : ℝ) (hc : 0 ≤ c) :
    ∀ (rem : ℝ) (items : List (ℤ × ℝ)),
      greedyFold (c * rem) (items.map (fun p => (p.1, c * p.2))) = c * greedyFold rem items
  | _, [] => by simp [greedyFold]
  | rem, (v, w) :: rest => by
    simp only [List.map_cons, greedyFold]
    rw [← mul_min_of_nonneg rem w hc, ← mul_sub, greedyFold_scale c hc (rem - min rem w) rest]
    ring

lemma greedyFold_lip_rem (M : ℝ) (hM : 0 ≤ M) :
    ∀ (items : List (ℤ × ℝ)) (r₁ r₂ : ℝ),
      (∀ x ∈ items, |(x.1 : ℝ)| ≤ M) →
      |greedyFold r₁ items - greedyFold r₂ items| ≤ M * |r₁ - r₂|
  | [], r₁, r₂, _ => by
    simp only [greedyFold, sub_self, abs_zero]
    exact mul_nonneg hM (abs_nonneg _)
  | (v, w) :: rest, r₁, r₂, hbound => by
    have hv : |(v : ℝ)| ≤ M := hbound (v, w) (by simp)
    have hrest : ∀ x ∈ rest, |(x.1 : ℝ)| ≤ M := fun x hx => hbound x (by simp [hx])
    simp only [greedyFold]
    set t₁ := min r₁ w
    set t₂ := min r₂ w
    have hsplit : ((v : ℝ) * t₁ + greedyFold (r₁ - t₁) rest) - ((v : ℝ) * t₂ + greedyFold (r₂ - t₂) rest) =
        (v : ℝ) * (t₁ - t₂) + (greedyFold (r₁ - t₁) rest - greedyFold (r₂ - t₂) rest) := by ring
    rw [hsplit]
    have htri := abs_add_le ((v : ℝ) * (t₁ - t₂)) (greedyFold (r₁ - t₁) rest - greedyFold (r₂ - t₂) rest)
    have h1 : |(v : ℝ) * (t₁ - t₂)| ≤ M * |t₁ - t₂| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    have h2 := greedyFold_lip_rem M hM rest (r₁ - t₁) (r₂ - t₂) hrest
    have hsum_abs : |t₁ - t₂| + |(r₁ - t₁) - (r₂ - t₂)| = |r₁ - r₂| := by
      -- Both t = min r w and r - t = max 0 (r - w) are monotone in r with sum r
      rcases le_total r₁ r₂ with hle | hle
      · have ht : t₁ ≤ t₂ := min_le_min_right w hle
        have hd : r₁ - t₁ ≤ r₂ - t₂ := by
          simp only [t₁, t₂]
          rcases le_total r₁ w with h1 | h1 <;> rcases le_total r₂ w with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2]; linarith
          · rw [min_eq_left h1, min_eq_right h2]; linarith
          · rw [min_eq_right h1, min_eq_left h2]; linarith
          · rw [min_eq_right h1, min_eq_right h2]; linarith
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      · have ht : t₂ ≤ t₁ := min_le_min_right w hle
        have hd : r₂ - t₂ ≤ r₁ - t₁ := by
          simp only [t₁, t₂]
          rcases le_total r₁ w with h1 | h1 <;> rcases le_total r₂ w with h2 | h2
          · rw [min_eq_left h1, min_eq_left h2]; linarith
          · rw [min_eq_left h1, min_eq_right h2]; linarith
          · rw [min_eq_right h1, min_eq_left h2]; linarith
          · rw [min_eq_right h1, min_eq_right h2]; linarith
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        ring
    nlinarith

lemma greedyFold_lip_weights (M : ℝ) (hM : 0 ≤ M) :
    ∀ (vs : List ℤ) (w₁ w₂ : ℤ → ℝ) (rem : ℝ),
      (∀ v ∈ vs, |(v : ℝ)| ≤ M) →
      |greedyFold rem (vs.map fun v => (v, w₁ v)) - greedyFold rem (vs.map fun v => (v, w₂ v))| ≤
        2 * M * (vs.map fun v => |w₁ v - w₂ v|).sum
  | [], _, _, _, _ => by simp [greedyFold]
  | v :: rest, w₁, w₂, rem, hbound => by
    have hv : |(v : ℝ)| ≤ M := hbound v (by simp)
    have hrest : ∀ u ∈ rest, |(u : ℝ)| ≤ M := fun u hu => hbound u (by simp [hu])
    simp only [List.map_cons, List.sum_cons, greedyFold]
    set t₁ := min rem (w₁ v)
    set t₂ := min rem (w₂ v)
    set L₁ := rest.map fun u => (u, w₁ u)
    set L₂ := rest.map fun u => (u, w₂ u)
    have ht_diff : |t₁ - t₂| ≤ |w₁ v - w₂ v| := by
      simp only [t₁, t₂]
      rcases le_total (w₁ v) (w₂ v) with hle | hle
      · have : min rem (w₁ v) ≤ min rem (w₂ v) := min_le_min_left rem hle
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        have : min rem (w₂ v) - min rem (w₁ v) ≤ w₂ v - w₁ v := by
          rcases le_total rem (w₁ v) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (le_trans h1 hle)]; linarith
          · rw [min_eq_right h1]; linarith [min_le_right rem (w₂ v)]
        linarith
      · have : min rem (w₂ v) ≤ min rem (w₁ v) := min_le_min_left rem hle
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        have : min rem (w₁ v) - min rem (w₂ v) ≤ w₁ v - w₂ v := by
          rcases le_total rem (w₂ v) with h1 | h1
          · rw [min_eq_left h1, min_eq_left (le_trans h1 hle)]; linarith
          · rw [min_eq_right h1]; linarith [min_le_right rem (w₁ v)]
        linarith
    have hsplit : ((v : ℝ) * t₁ + greedyFold (rem - t₁) L₁) - ((v : ℝ) * t₂ + greedyFold (rem - t₂) L₂) =
        (v : ℝ) * (t₁ - t₂) + (greedyFold (rem - t₁) L₁ - greedyFold (rem - t₂) L₁) +
          (greedyFold (rem - t₂) L₁ - greedyFold (rem - t₂) L₂) := by ring
    rw [hsplit]
    have htri1 := abs_add_le ((v : ℝ) * (t₁ - t₂) + (greedyFold (rem - t₁) L₁ - greedyFold (rem - t₂) L₁))
      (greedyFold (rem - t₂) L₁ - greedyFold (rem - t₂) L₂)
    have htri2 := abs_add_le ((v : ℝ) * (t₁ - t₂)) (greedyFold (rem - t₁) L₁ - greedyFold (rem - t₂) L₁)
    have h1 : |(v : ℝ) * (t₁ - t₂)| ≤ M * |w₁ v - w₂ v| := by
      rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
        (mul_le_mul_of_nonneg_left ht_diff hM)
    have h2 : |greedyFold (rem - t₁) L₁ - greedyFold (rem - t₂) L₁| ≤ M * |w₁ v - w₂ v| := by
      have hlip := greedyFold_lip_rem M hM L₁ (rem - t₁) (rem - t₂) (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hrest u hu)
      have heq : |(rem - t₁) - (rem - t₂)| = |t₁ - t₂| := by
        rw [show (rem - t₁) - (rem - t₂) = -(t₁ - t₂) by ring, abs_neg]
      rw [heq] at hlip
      exact le_trans hlip (mul_le_mul_of_nonneg_left ht_diff hM)
    have h3 := greedyFold_lip_weights M hM rest w₁ w₂ (rem - t₂) hrest
    linarith

/-- Exact identity: `2 ∑_{i=0}^{C-1} ⌊i / p⌋ = p * normOdd(p / A) + qC(p / A)` for odd `q`. -/
lemma two_mul_sum_div_eq_normOdd (p q : ℕ) (hp : 0 < p) (hq : Odd q) :
    2 * ∑ i ∈ Finset.range (paramC q), ((i / p : ℕ) : ℝ) =
      (p : ℝ) * normOdd ((p : ℝ) / (paramA q : ℝ)) + (qC ((p : ℝ) / (paramA q : ℝ)) : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hqpos : 0 < q := hq.pos
  have hAR : (0 : ℝ) < (paramA q : ℝ) := by unfold paramA; positivity
  set x : ℝ := (p : ℝ) / (paramA q : ℝ)
  have huC : uC x = (5 * (q : ℝ)) / (2 * (p : ℝ)) := by
    unfold uC x paramA
    push_cast
    field_simp [ne_of_gt hpR, (by positivity : (q : ℝ) ≠ 0)]
    ring
  -- Write 5q = 2p * k + r with 0 ≤ r < 2p; since 5q is odd, r is odd so 1 ≤ r ≤ 2p - 1
  set k := (5 * q) / (2 * p)
  set r := (5 * q) % (2 * p)
  have hdiv : 2 * p * k + r = 5 * q := Nat.div_add_mod (5 * q) (2 * p)
  have hrlt : r < 2 * p := Nat.mod_lt (5 * q) (by omega)
  have hrodd : Odd r := by
    rcases hq with ⟨m, rfl⟩
    have hmod2 : (2 * (p * k) + r) % 2 = (5 * (2 * m + 1)) % 2 := by
      rw [show 2 * (p * k) + r = 2 * p * k + r by ring, hdiv]
    rw [Nat.mul_add_mod] at hmod2
    have : r % 2 = 1 := by omega
    exact Nat.odd_iff.mpr this
  have hr1 : 1 ≤ r := hrodd.pos
  have hqC_eq : qC x = (k : ℤ) := by
    unfold qC
    rw [huC, Int.floor_eq_iff]
    have hcast : (5 * (q : ℝ)) = 2 * (p : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    have hr_r : (r : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hrlt
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
      push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
      push_cast; linarith
  have hfC_eq : (p : ℝ) * fC x = (r : ℝ) / 2 := by
    unfold fC
    rw [huC, hqC_eq]
    have hcast : (5 * (q : ℝ)) = 2 * (p : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    push_cast
    field_simp [ne_of_gt hpR]
    linarith
  -- Compute 2 * ∑_{i < C} (i / p) = p * Q * (Q - 1) + 2 * Q * R where C = Q * p + R
  have hsum_formula : ∀ (C : ℕ),
      2 * ∑ i ∈ Finset.range C, ((i / p : ℕ) : ℝ) =
        (p : ℝ) * ((C / p : ℕ) : ℝ) * (((C / p : ℕ) : ℝ) - 1) +
          2 * ((C / p : ℕ) : ℝ) * ((C % p : ℕ) : ℝ) := by
    intro C
    induction C with
    | zero => simp
    | succ C ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      by_cases hmod : C % p + 1 < p
      · have h1 : (C + 1) / p = C / p := by
          have := Nat.div_add_mod C p
          have hC1 : C + 1 = p * (C / p) + (C % p + 1) := by omega
          rw [hC1, Nat.mul_add_div hp, Nat.div_eq_of_lt hmod, add_zero]
        have h2 : (C + 1) % p = C % p + 1 := by
          have := Nat.div_add_mod C p
          have hC1 : C + 1 = p * (C / p) + (C % p + 1) := by omega
          rw [hC1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
        rw [h1, h2]; push_cast; ring
      · have hmod_eq : C % p + 1 = p := by have := Nat.mod_lt C hp; omega
        have h1 : (C + 1) / p = C / p + 1 := by
          have := Nat.div_add_mod C p
          have hC1 : C + 1 = p * (C / p + 1) := by nlinarith
          rw [hC1, Nat.mul_div_right _ hp]
        have h2 : (C + 1) % p = 0 := by
          have := Nat.div_add_mod C p
          have hC1 : C + 1 = p * (C / p + 1) := by nlinarith
          rw [hC1, Nat.mul_mod_right]
        have hCp : ((C % p : ℕ) : ℝ) = (p : ℝ) - 1 := by
          have : ((C % p : ℕ) : ℝ) + 1 = (p : ℝ) := by
            rw [← Nat.cast_one, ← Nat.cast_add, hmod_eq]
          linarith
        rw [h1, h2, hCp]; push_cast; ring
  rw [hsum_formula (paramC q)]
  unfold normOdd
  rw [hqC_eq, show (p : ℝ) * ((k : ℤ) * ((k : ℤ) - 1) + 2 * (k : ℤ) * fC x) =
      (p : ℝ) * (k : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) * ((p : ℝ) * fC x) by push_cast; ring,
    hfC_eq]
  have h2C := two_mul_paramC hq
  rcases hrodd with ⟨t, ht⟩
  have h2C_eq : 2 * paramC q = 2 * (p * k + (t + 1)) := by
    rw [h2C, ← hdiv, ht]; ring
  have hC_eq : paramC q = p * k + (t + 1) := by omega
  by_cases hr_top : t + 1 < p
  · have hQ : paramC q / p = k := by
      rw [hC_eq, Nat.mul_add_div hp, Nat.div_eq_of_lt hr_top, add_zero]
    have hR : paramC q % p = t + 1 := by
      rw [hC_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_top]
    have hr_cast : (r : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
    rw [hQ, hR, hr_cast]
    push_cast; ring
  · have ht_eq : t + 1 = p := by omega
    have hC_mul : paramC q = p * (k + 1) := by rw [hC_eq, ht_eq]; ring
    have hQ : paramC q / p = k + 1 := by rw [hC_mul, Nat.mul_div_right _ hp]
    have hR : paramC q % p = 0 := by rw [hC_mul, Nat.mul_mod_right]
    have hr_cast : (r : ℝ) = 2 * (p : ℝ) - 1 := by
      have h1 : (r : ℝ) = 2 * (t : ℝ) + 1 := by exact_mod_cast ht
      have h2 : (t : ℝ) + 1 = (p : ℝ) := by exact_mod_cast ht_eq
      linarith
    rw [hQ, hR, hr_cast]
    push_cast; ring

/-- Proposition 4.4 + Section 5 bridge: For every prime `p` with `√(2C) < p`, `A / 32 < p ≤ A`,
and `p ∤ z(z - 1)`,
`-(v_p(J_q) : ℝ) ≤ A * Φ_odd(p / A) + 34484`. -/
theorem prop_scb_phiOdd (p q : ℕ) [hp : Fact p.Prime] (hq : Odd q) (hq5 : 5 ≤ q)
    (z a b d : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hpz : ¬((p : ℤ) ∣ z)) (hpz1 : ¬((p : ℤ) ∣ (z - 1)))
    (hp2 : 2 * paramC q < p ^ 2) (hp32 : paramA q < 32 * p) (hpA : p ≤ paramA q)
    (hJq : Jq q z a b d ≠ 0) :
    -(padicValRat p (Jq q z a b d) : ℝ) ≤
      (paramA q : ℝ) * phiOdd ((p : ℝ) / (paramA q : ℝ)) + 34484 := by
  have hp0 : 0 < p := hp.out.pos
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hAR : (0 : ℝ) < (paramA q : ℝ) := by unfold paramA; positivity
  set x : ℝ := (p : ℝ) / (paramA q : ℝ)
  have hx_gt : (1 : ℝ) / 32 < x := by
    unfold x
    rw [div_lt_div_iff₀ (by norm_num) hAR]
    have : (paramA q : ℝ) < 32 * (p : ℝ) := by exact_mod_cast hp32
    linarith
  have hphi_eq : phiOdd x = min (5 / 4) (-lambdaOdd x) := by
    unfold phiOdd
    split_ifs with h
    · linarith
    · rfl
  rw [hphi_eq, mul_min_of_nonneg _ _ (le_of_lt hAR), min_add]
  refine le_min ?_ ?_
  · -- Branch 1: uniform bound -(v_p(J_q)) ≤ 2C = (5/4) A + 1 ≤ (5/4) A + 34484
    have hunif := (prop_medium_primes_uniform p q hq hq5 z a b d hz0 hz1 hpz1 hp2).le_padicValRat hJq
    have hunifR : (-(2 * (paramC q : ℤ)) : ℝ) ≤ (padicValRat p (Jq q z a b d) : ℝ) := by
      exact_mod_cast hunif
    have h2C : (2 * (paramC q : ℝ)) = (5 / 4 : ℝ) * (paramA q : ℝ) + 1 := by
      have h := two_mul_paramC hq
      have hA : paramA q = 4 * q := rfl
      have : (2 * (paramC q : ℝ)) = 5 * (q : ℝ) + 1 := by exact_mod_cast h
      rw [hA]; push_cast; linarith
    push_cast at hunifR
    linarith
  · -- Branch 2: SCB bound -(v_p(J_q)) ≤ -A * lambdaOdd x + 34484
    have hscb := prop_scb_discrete p q hq hq5 z a b d hz0 hz1 hpz hpz1 hp2 hpA hJq
    have hnorm := two_mul_sum_div_eq_normOdd p q hp0 hq
    -- Exact floor identities for qA x, qB x, fA x, fB x, gOdd x
    have huA : uA x = (paramA q : ℝ) / (p : ℝ) := by
      unfold uA x; field_simp [ne_of_gt hpR, ne_of_gt hAR]
    have hqA_eq : qA x = ((paramA q / p : ℕ) : ℤ) := by
      unfold qA
      rw [huA, Int.floor_eq_iff]
      have hd := Nat.div_add_mod (paramA q) p
      have hm := Nat.mod_lt (paramA q) hp0
      have hdc : (paramA q : ℝ) = (p : ℝ) * ((paramA q / p : ℕ) : ℝ) + ((paramA q % p : ℕ) : ℝ) := by
        have := congrArg (Nat.cast : ℕ → ℝ) hd
        simpa [Nat.cast_add, Nat.cast_mul] using this.symm
      have hmc : ((paramA q % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hm
      constructor
      · rw [le_div_iff₀ hpR, Int.cast_natCast]; linarith [(Nat.cast_nonneg (paramA q % p) : (0 : ℝ) ≤ _)]
      · rw [div_lt_iff₀ hpR, Int.cast_natCast]; linarith
    have hqA_le : paramA q / p ≤ 31 := by
      have h1 := Nat.mul_div_le (paramA q) p
      by_contra hgt
      have : 32 ≤ paramA q / p := by omega
      nlinarith
    have hpfA : (p : ℝ) * fA x = ((paramA q % p : ℕ) : ℝ) := by
      unfold fA
      rw [huA, hqA_eq, Int.cast_natCast]
      have hd := Nat.div_add_mod (paramA q) p
      have hdc : (paramA q : ℝ) = (p : ℝ) * ((paramA q / p : ℕ) : ℝ) + ((paramA q % p : ℕ) : ℝ) := by
        have := congrArg (Nat.cast : ℕ → ℝ) hd
        simpa [Nat.cast_add, Nat.cast_mul] using this.symm
      field_simp [ne_of_gt hpR]; linarith
    -- For B: 2B = q - 1, uB x = q / (2p) = (B + 1/2) / p, and q is odd so qB x = B / p EXACTLY!
    have huB : uB x = ((paramB q : ℝ) + 1 / 2) / (p : ℝ) := by
      unfold uB x paramA
      have h2B : (2 * (paramB q : ℝ)) = (q : ℝ) - 1 := by
        have := two_mul_paramB hq
        have hq1 : 1 ≤ q := hq.pos
        have : 2 * paramB q + 1 = q := by omega
        have hc : 2 * (paramB q : ℝ) + 1 = (q : ℝ) := by exact_mod_cast this
        linarith
      push_cast
      field_simp [ne_of_gt hpR, (by positivity : (q : ℝ) ≠ 0)]
      linarith
    have hqB_eq : qB x = ((paramB q / p : ℕ) : ℤ) := by
      unfold qB
      rw [huB, Int.floor_eq_iff]
      have hd := Nat.div_add_mod (paramB q) p
      have hm := Nat.mod_lt (paramB q) hp0
      have hdc : (paramB q : ℝ) = (p : ℝ) * ((paramB q / p : ℕ) : ℝ) + ((paramB q % p : ℕ) : ℝ) := by
        have := congrArg (Nat.cast : ℕ → ℝ) hd
        simpa [Nat.cast_add, Nat.cast_mul] using this.symm
      have hmc : ((paramB q % p : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hm
      constructor
      · rw [le_div_iff₀ hpR, Int.cast_natCast]; linarith [(Nat.cast_nonneg (paramB q % p) : (0 : ℝ) ≤ _)]
      · rw [div_lt_iff₀ hpR, Int.cast_natCast]; linarith
    have hpfB : (p : ℝ) * fB x = ((paramB q % p : ℕ) : ℝ) + 1 / 2 := by
      unfold fB
      rw [huB, hqB_eq, Int.cast_natCast]
      have hd := Nat.div_add_mod (paramB q) p
      have hdc : (paramB q : ℝ) = (p : ℝ) * ((paramB q / p : ℕ) : ℝ) + ((paramB q % p : ℕ) : ℝ) := by
        have := congrArg (Nat.cast : ℕ → ℝ) hd
        simpa [Nat.cast_add, Nat.cast_mul] using this.symm
      field_simp [ne_of_gt hpR]; linarith
    have hg_eq : gOdd x = gP q p := by
      unfold gOdd gP
      rw [hqA_eq, hqB_eq]
      rw [Int.natCast_ediv, Int.natCast_ediv]
    -- Bound qC x ≤ 20
    have hqC_le : (qC x : ℝ) ≤ 20 := by
      have huC_lt : uC x < 20 := by
        unfold uC
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * x)]
        linarith
      have : qC x ≤ 20 := Int.floor_le_iff.mpr (by norm_num; linarith)
      exact_mod_cast this
    -- Exact C - p * uC x = 1 / 2
    have hpuC : (p : ℝ) * uC x = (paramC q : ℝ) - 1 / 2 := by
      unfold uC x paramA
      have h2C : (2 * (paramC q : ℝ)) = 5 * (q : ℝ) + 1 := by exact_mod_cast two_mul_paramC hq
      push_cast
      field_simp [ne_of_gt hpR, (by positivity : (q : ℝ) ≠ 0)]
      linarith
    -- Count bounds |n_k - p * l_k x| ≤ 1
    set rA := paramA q % p
    set rB := paramB q % p
    have hrA_lt : rA < p := Nat.mod_lt (paramA q) hp0
    have hrB_lt : rB < p := Nat.mod_lt (paramB q) hp0
    have hcard_Ico : ∀ (a b : ℕ), ((Finset.range p).filter (fun r => a ≤ r ∧ r < b)).card =
        min b p - min a p := by
      intro a b
      have hEq : (Finset.range p).filter (fun r => a ≤ r ∧ r < b) = Finset.Ico (min a p) (min b p) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hEq, Nat.card_Ico]
    have hn1_eq : (n1 q p : ℝ) = min ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ)) := by
      unfold n1
      have hEq : (Finset.range p).filter (fun r => r ≤ rA ∧ r + rB < p) =
          (Finset.range p).filter (fun r => 0 ≤ r ∧ r < min (rA + 1) (p - rB)) := by
        refine Finset.filter_congr fun r _ => by omega
      rw [hEq, hcard_Ico]
      have hle : min (rA + 1) (p - rB) ≤ p := le_trans (min_le_right _ _) (Nat.sub_le _ _)
      rw [min_eq_left hle, Nat.zero_min, Nat.sub_zero]
      have hcast : ((min (rA + 1) (p - rB) : ℕ) : ℝ) = min ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ)) := by
        rw [Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hrB_lt)]
      exact hcast
    have hn2_eq : (n2 q p : ℝ) = max 0 (((p : ℝ) - (rB : ℝ)) - ((rA : ℝ) + 1)) := by
      unfold n2
      have hEq : (Finset.range p).filter (fun r => rA < r ∧ r + rB < p) =
          (Finset.range p).filter (fun r => rA + 1 ≤ r ∧ r < p - rB) := by
        refine Finset.filter_congr fun r _ => by omega
      rw [hEq, hcard_Ico, min_eq_left (Nat.sub_le _ _), min_eq_left (by omega : rA + 1 ≤ p)]
      by_cases hle : rA + 1 ≤ p - rB
      · rw [Nat.cast_sub hle, Nat.cast_sub (le_of_lt hrB_lt), Nat.cast_add, Nat.cast_one,
          max_eq_right (by
            have : (rA : ℝ) + 1 ≤ (p : ℝ) - (rB : ℝ) := by
              have : rA + 1 + rB ≤ p := by omega
              have h1 : (rA : ℝ) + 1 + (rB : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
              linarith
            linarith)]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
          max_eq_left (by
            have : p < rA + 1 + rB := by omega
            have h1 : (p : ℝ) < (rA : ℝ) + 1 + (rB : ℝ) := by exact_mod_cast this
            linarith)]
    have hn3_eq : (n3 q p : ℝ) = max 0 (((rA : ℝ) + 1) - ((p : ℝ) - (rB : ℝ))) := by
      unfold n3
      have hEq : (Finset.range p).filter (fun r => r ≤ rA ∧ p ≤ r + rB) =
          (Finset.range p).filter (fun r => p - rB ≤ r ∧ r < rA + 1) := by
        refine Finset.filter_congr fun r _ => by omega
      rw [hEq, hcard_Ico, min_eq_left (Nat.sub_le _ _), min_eq_left (by omega : rA + 1 ≤ p)]
      by_cases hle : p - rB ≤ rA + 1
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hrB_lt),
          max_eq_right (by
            have : p ≤ rA + 1 + rB := by omega
            have h1 : (p : ℝ) ≤ (rA : ℝ) + 1 + (rB : ℝ) := by exact_mod_cast this
            linarith)]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
          max_eq_left (by
            have : rA + 1 + rB < p := by omega
            have h1 : (rA : ℝ) + 1 + (rB : ℝ) < (p : ℝ) := by exact_mod_cast this
            linarith)]
    have hn4_eq : (n4 q p : ℝ) = (p : ℝ) - max ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ)) := by
      unfold n4
      have hEq : (Finset.range p).filter (fun r => rA < r ∧ p ≤ r + rB) =
          (Finset.range p).filter (fun r => max (rA + 1) (p - rB) ≤ r ∧ r < p) := by
        refine Finset.filter_congr fun r hr => by rw [Finset.mem_range] at hr; omega
      rw [hEq, hcard_Ico, min_self, min_eq_left (max_le (by omega) (Nat.sub_le _ _))]
      rw [Nat.cast_sub (max_le (by omega) (Nat.sub_le _ _)), Nat.cast_max, Nat.cast_add,
        Nat.cast_one, Nat.cast_sub (le_of_lt hrB_lt)]
    -- Compare p * l1..l4 with n1..n4
    have hpl1 : (p : ℝ) * l1 x = min (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2) := by
      unfold l1; rw [mul_min_of_nonneg _ _ (le_of_lt hpR), hpfA, mul_sub, mul_one, hpfB]; ring_nf
    have hpl2 : (p : ℝ) * l2 x = max 0 ((p : ℝ) - (rB : ℝ) - 1 / 2 - (rA : ℝ)) := by
      unfold l2; rw [mul_max_of_nonneg _ _ (le_of_lt hpR), mul_zero, mul_sub, mul_sub, mul_one, hpfB, hpfA]; ring_nf
    have hpl3 : (p : ℝ) * l3 x = max 0 ((rA : ℝ) - ((p : ℝ) - (rB : ℝ) - 1 / 2)) := by
      unfold l3; rw [mul_max_of_nonneg _ _ (le_of_lt hpR), mul_zero, mul_sub, mul_sub, mul_one, hpfA, hpfB]; ring_nf
    have hpl4 : (p : ℝ) * l4 x = (p : ℝ) - max (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2) := by
      unfold l4; rw [mul_sub, mul_one, mul_max_of_nonneg _ _ (le_of_lt hpR), hpfA, mul_sub, mul_one, hpfB]; ring_nf
    have hdiff1 : |(n1 q p : ℝ) - (p : ℝ) * l1 x| ≤ 1 := by
      rw [hn1_eq, hpl1, abs_le]
      constructor
      · have hle : min (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2) ≤ min ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ)) :=
          le_min (by linarith [min_le_left (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2)])
            (by linarith [min_le_right (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2)])
        linarith
      · rcases le_total (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2) with h | h
        · rw [min_eq_left h]; linarith [min_le_left ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ))]
        · rw [min_eq_right h]; linarith [min_le_right ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ))]
    have hdiff2 : |(n2 q p : ℝ) - (p : ℝ) * l2 x| ≤ 1 := by
      rw [hn2_eq, hpl2, abs_le]
      constructor
      · rcases le_total 0 ((p : ℝ) - (rB : ℝ) - 1 / 2 - (rA : ℝ)) with h | h
        · rw [max_eq_right h]; linarith [le_max_right (0 : ℝ) (((p : ℝ) - (rB : ℝ)) - ((rA : ℝ) + 1))]
        · rw [max_eq_left h]; linarith [le_max_left (0 : ℝ) (((p : ℝ) - (rB : ℝ)) - ((rA : ℝ) + 1))]
      · exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (0 : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2 - (rA : ℝ))])
          (by linarith [le_max_right (0 : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2 - (rA : ℝ))]))
    have hdiff3 : |(n3 q p : ℝ) - (p : ℝ) * l3 x| ≤ 1 := by
      rw [hn3_eq, hpl3, abs_le]
      constructor
      · rcases le_total 0 ((rA : ℝ) - ((p : ℝ) - (rB : ℝ) - 1 / 2)) with h | h
        · rw [max_eq_right h]; linarith [le_max_right (0 : ℝ) (((rA : ℝ) + 1) - ((p : ℝ) - (rB : ℝ)))]
        · rw [max_eq_left h]; linarith [le_max_left (0 : ℝ) (((rA : ℝ) + 1) - ((p : ℝ) - (rB : ℝ)))]
      · exact sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left (0 : ℝ) ((rA : ℝ) - ((p : ℝ) - (rB : ℝ) - 1 / 2))])
          (by linarith [le_max_right (0 : ℝ) ((rA : ℝ) - ((p : ℝ) - (rB : ℝ) - 1 / 2))]))
    have hdiff4 : |(n4 q p : ℝ) - (p : ℝ) * l4 x| ≤ 1 := by
      rw [hn4_eq, hpl4, abs_le]
      constructor
      · have : max ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ)) ≤ max (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2) + 1 :=
          max_le (by linarith [le_max_left (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2)])
            (by linarith [le_max_right (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2)])
        linarith
      · have : max (rA : ℝ) ((p : ℝ) - (rB : ℝ) - 1 / 2) ≤ max ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ)) :=
          max_le (by linarith [le_max_left ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ))])
            (by linarith [le_max_right ((rA : ℝ) + 1) ((p : ℝ) - (rB : ℝ))])
        linarith
    -- Now compare SigmaP q p and p * S_odd x using greedyFold_scale + lip_rem + lip_weights!
    let vs : List ℤ := (List.range (2 * (paramA q / p) + 5)).map fun (k : ℕ) => (k : ℤ) - 2
    have hdisc_eq : discMarginalList q p = vs.map (fun v => (v, discMarginalWeight q p v)) := by
      unfold discMarginalList vs; rw [List.map_map]; rfl
    have hcont_eq : (marginalList x).map (fun a => (a.1, (p : ℝ) * a.2)) =
        vs.map (fun v => (v, (p : ℝ) * marginalWeight x v)) := by
      unfold marginalList vs
      have htoNat : (qA x).toNat = paramA q / p := by rw [hqA_eq]; exact Int.toNat_natCast _
      rw [htoNat, List.map_map, List.map_map]; rfl
    have hS_scale : (p : ℝ) * S_odd x =
        greedyFold ((p : ℝ) * uC x) (vs.map (fun v => (v, (p : ℝ) * marginalWeight x v))) := by
      unfold S_odd
      rw [← greedyFold_scale (p : ℝ) (le_of_lt hpR), hcont_eq]
    have hvs_bound : ∀ v ∈ vs, |(v : ℝ)| ≤ 64 := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨k, hk, rfl⟩
      rw [List.mem_range] at hk
      rw [abs_le]
      have hk_le : (k : ℝ) ≤ 2 * (31 : ℝ) + 4 := by
        have : k ≤ 2 * 31 + 4 := by omega
        exact_mod_cast this
      push_cast
      constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hw_diff : ∀ v : ℤ, |discMarginalWeight q p v - (p : ℝ) * marginalWeight x v| ≤
        4 + (if v == gP q p then (1 / 2 : ℝ) else 0) := by
      intro v
      unfold discMarginalWeight marginalWeight
      have hcast_qA : ((paramA q / p : ℕ) : ℤ) = (paramA q : ℤ) / (p : ℤ) :=
        (Int.natCast_ediv (paramA q) p).symm
      rw [hqA_eq, hg_eq, hcast_qA]
      have hexp : ((if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) else 0) +
          (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) else 0) +
          (if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) else 0) +
          (if inFam4 (paramA q / p : ℤ) v then (n4 q p : ℝ) else 0) +
          (if v == gP q p then (paramC q : ℝ) else 0)) -
        (p : ℝ) * ((if inFam1 (paramA q / p : ℤ) v then l1 x else 0) +
          (if inFam2 (paramA q / p : ℤ) v then l2 x else 0) +
          (if inFam3 (paramA q / p : ℤ) v then l3 x else 0) +
          (if inFam4 (paramA q / p : ℤ) v then l4 x else 0) +
          (if v == gP q p then uC x else 0)) =
        (if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) - (p : ℝ) * l1 x else 0) +
        (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) - (p : ℝ) * l2 x else 0) +
        (if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) - (p : ℝ) * l3 x else 0) +
        (if inFam4 (paramA q / p : ℤ) v then (n4 q p : ℝ) - (p : ℝ) * l4 x else 0) +
        (if v == gP q p then (paramC q : ℝ) - (p : ℝ) * uC x else 0) := by
        split_ifs <;> ring
      rw [hexp]
      have ha1 : |(if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) - (p : ℝ) * l1 x else 0)| ≤ 1 := by
        split_ifs <;> [exact hdiff1; norm_num]
      have ha2 : |(if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) - (p : ℝ) * l2 x else 0)| ≤ 1 := by
        split_ifs <;> [exact hdiff2; norm_num]
      have ha3 : |(if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) - (p : ℝ) * l3 x else 0)| ≤ 1 := by
        split_ifs <;> [exact hdiff3; norm_num]
      have ha4 : |(if inFam4 (paramA q / p : ℤ) v then (n4 q p : ℝ) - (p : ℝ) * l4 x else 0)| ≤ 1 := by
        split_ifs <;> [exact hdiff4; norm_num]
      have ha5 : |(if v == gP q p then (paramC q : ℝ) - (p : ℝ) * uC x else 0)| =
          if v == gP q p then (1 / 2 : ℝ) else 0 := by
        split_ifs
        · rw [hpuC]; norm_num
        · simp
      have ht1 := abs_add_le
        ((if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) - (p : ℝ) * l1 x else 0) +
          (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) - (p : ℝ) * l2 x else 0) +
          (if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) - (p : ℝ) * l3 x else 0) +
          (if inFam4 (paramA q / p : ℤ) v then (n4 q p : ℝ) - (p : ℝ) * l4 x else 0))
        (if v == gP q p then (paramC q : ℝ) - (p : ℝ) * uC x else 0)
      have ht2 := abs_add_le
        ((if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) - (p : ℝ) * l1 x else 0) +
          (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) - (p : ℝ) * l2 x else 0) +
          (if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) - (p : ℝ) * l3 x else 0))
        (if inFam4 (paramA q / p : ℤ) v then (n4 q p : ℝ) - (p : ℝ) * l4 x else 0)
      have ht3 := abs_add_le
        ((if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) - (p : ℝ) * l1 x else 0) +
          (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) - (p : ℝ) * l2 x else 0))
        (if inFam3 (paramA q / p : ℤ) v then (n3 q p : ℝ) - (p : ℝ) * l3 x else 0)
      have ht4 := abs_add_le
        (if inFam1 (paramA q / p : ℤ) v then (n1 q p : ℝ) - (p : ℝ) * l1 x else 0)
        (if inFam2 (paramA q / p : ℤ) v then (n2 q p : ℝ) - (p : ℝ) * l2 x else 0)
      linarith
    have hsum_w : (vs.map fun v => |discMarginalWeight q p v - (p : ℝ) * marginalWeight x v|).sum ≤ 269 := by
      have hle_each : ∀ v ∈ vs, |discMarginalWeight q p v - (p : ℝ) * marginalWeight x v| ≤
          4 + (if v == gP q p then (1 / 2 : ℝ) else 0) := fun v _ => hw_diff v
      have hsum_le : ∀ (L : List ℤ) (f g : ℤ → ℝ), (∀ v ∈ L, f v ≤ g v) →
          (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hfg
        induction L with
        | nil => simp
        | cons a ls ih =>
          simp only [List.map_cons, List.sum_cons]
          linarith [hfg a (by simp), ih (fun v hv => hfg v (by simp [hv]))]
      have h1 := hsum_le vs _ _ hle_each
      have h2 : (vs.map fun v => (4 : ℝ) + (if v == gP q p then (1 / 2 : ℝ) else 0)).sum ≤ 269 := by
        have hlen : vs.length ≤ 67 := by simp [vs]; omega
        have haux : ∀ (L : List ℤ), L.Nodup →
            (L.map fun v => (4 : ℝ) + (if v == gP q p then (1 / 2 : ℝ) else 0)).sum ≤
              4 * (L.length : ℝ) + 1 / 2 := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a ls ih =>
            intro hnd
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            by_cases hag : a = gP q p
            · rw [hag] at hnd ⊢
              have hnone : ∀ v ∈ ls, (v == gP q p) = false := fun v hv =>
                beq_false_of_ne (fun h => hnd.1 (h ▸ hv))
              have hls : (ls.map fun v => (4 : ℝ) + (if v == gP q p then (1 / 2 : ℝ) else 0)).sum =
                  4 * (ls.length : ℝ) := by
                clear hnd ih
                induction ls with
                | nil => simp
                | cons b bs ihb =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
                    hnone b (by simp), Bool.false_eq_true, ↓reduceIte, add_zero]
                  rw [ihb (fun v hv => hnone v (by simp [hv]))]; ring
              rw [hls]; simp; ring_nf; linarith
            · have hfalse : (a == gP q p) = false := beq_false_of_ne hag
              rw [hfalse]
              have := ih hnd.2
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              linarith
        have hnd : vs.Nodup := by
          unfold vs
          exact List.Nodup.map (fun a b h => by omega) List.nodup_range
        have hle := haux vs hnd
        have hlenR : (vs.length : ℝ) ≤ 67 := by exact_mod_cast hlen
        linarith
      linarith
    -- Combine Lipschitz bounds: |SigmaP q p - p * S_odd x| ≤ 34464
    have hlip1 := greedyFold_lip_rem 64 (by norm_num)
      (vs.map fun v => (v, discMarginalWeight q p v)) (paramC q : ℝ) ((p : ℝ) * uC x)
      (fun a ha => by rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩; exact hvs_bound v hv)
    have hlip2 := greedyFold_lip_weights 64 (by norm_num) vs (discMarginalWeight q p)
      (fun v => (p : ℝ) * marginalWeight x v) ((p : ℝ) * uC x) hvs_bound
    have hS_diff : |SigmaP q p - (p : ℝ) * S_odd x| ≤ 34464 := by
      unfold SigmaP
      rw [hdisc_eq, hS_scale]
      have htri := abs_add_le
        (greedyFold (paramC q : ℝ) (vs.map fun v => (v, discMarginalWeight q p v)) -
          greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, discMarginalWeight q p v)))
        (greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, discMarginalWeight q p v)) -
          greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, (p : ℝ) * marginalWeight x v)))
      have hrem_abs : |(paramC q : ℝ) - (p : ℝ) * uC x| = 1 / 2 := by
        rw [hpuC]; norm_num
      rw [hrem_abs] at hlip1
      have hsub_eq : greedyFold (paramC q : ℝ) (vs.map fun v => (v, discMarginalWeight q p v)) -
          greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, (p : ℝ) * marginalWeight x v)) =
          (greedyFold (paramC q : ℝ) (vs.map fun v => (v, discMarginalWeight q p v)) -
            greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, discMarginalWeight q p v))) +
          (greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, discMarginalWeight q p v)) -
            greedyFold ((p : ℝ) * uC x) (vs.map fun v => (v, (p : ℝ) * marginalWeight x v))) := by ring
      rw [hsub_eq]
      linarith
    have hS_lower : (p : ℝ) * S_odd x - 34464 ≤ SigmaP q p := by
      linarith [(abs_le.mp hS_diff).1]
    have hlam : (paramA q : ℝ) * (-lambdaOdd x) = (p : ℝ) * (normOdd x - S_odd x) := by
      unfold lambdaOdd x
      field_simp [ne_of_gt hAR]
      ring
    rw [hlam]
    linarith

end LinearIndependenceLog2Pi2
