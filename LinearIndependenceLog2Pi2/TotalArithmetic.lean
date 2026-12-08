import LinearIndependenceLog2Pi2.LocalPadicBounds
import LinearIndependenceLog2Pi2.QadicNonvanishing
import LinearIndependenceLog2Pi2.PrimeNumberTheorem
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Total Arithmetic Lower Bound (Proposition 5.3)

Combines `QadicNonvanishing` (Proposition 3.5), `LocalPadicBounds` (Propositions 4.3–4.4),
and `PrimeNumberTheorem` (Lemma 5.1 and `pnt_phiOdd_asymptotic_nat`) via the rational product
formula to prove Proposition 5.3:

For any `z a b d : ℤ` with `z ≠ 0`, `z ≠ 1`, `z ≠ 2`, `d ≠ 0`, and any `ε > 0`,
for all sufficiently large primes `q`,
1. `Jq q z a b d ≠ 0`, and
2. `-Real.log |(Jq q z a b d : ℝ)| ≤ (paramA q : ℝ) ^ 2 * ((I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| + ε)`.
-/

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Filter Topology

/-- Helper: `log (n : ℝ) = ∑ p ∈ n.primeFactors, (padicValNat p n : ℝ) * log p` for `n ≠ 0`. -/
lemma log_nat_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ padicValNat p n) := by
    have hfac := Nat.prod_factorization_pow_eq_self hn
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
  rw [hprod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact ne_of_gt (pow_pos hp_pos _)

/-- Helper: for any nonzero `r : ℚ` and any finite set `S` of primes containing
`r.num.natAbs.primeFactors ∪ r.den.primeFactors`,
`-Real.log |(r : ℝ)| = ∑ p ∈ S, -(padicValRat p r : ℝ) * Real.log p`. -/
lemma neg_log_abs_rat_eq_sum {r : ℚ} (hr : r ≠ 0) (S : Finset ℕ)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_num : r.num.natAbs.primeFactors ⊆ S)
    (hS_den : r.den.primeFactors ⊆ S) :
    -Real.log |(r : ℝ)| = ∑ p ∈ S, (-(padicValRat p r : ℝ)) * Real.log (p : ℝ) := by
  have hnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hnum_nat_ne : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_ne
  have hden_ne : r.den ≠ 0 := ne_of_gt r.pos
  have hnum_pos : (0 : ℝ) < (r.num.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnum_nat_ne
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have habs_eq : |(r : ℝ)| = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    have hr_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    rw [hr_eq, abs_div, abs_of_pos hden_pos]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs_eq, Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos), neg_sub]
  rw [log_nat_eq_sum_primeFactors hden_ne, log_nat_eq_sum_primeFactors hnum_nat_ne]
  have hden_ext :
      ∑ p ∈ r.den.primeFactors, (padicValNat p r.den : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ S, (padicValNat p r.den : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_subset hS_den
    intro p hpS hpnot
    have hndvd : ¬ (p ∣ r.den) := by
      intro hd
      exact hpnot (Nat.mem_primeFactors.mpr ⟨hS_prime p hpS, hd, hden_ne⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd]; simp
  have hnum_ext :
      ∑ p ∈ r.num.natAbs.primeFactors, (padicValNat p r.num.natAbs : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ S, (padicValNat p r.num.natAbs : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_subset hS_num
    intro p hpS hpnot
    have hndvd : ¬ (p ∣ r.num.natAbs) := by
      intro hd
      exact hpnot (Nat.mem_primeFactors.mpr ⟨hS_prime p hpS, hd, hnum_nat_ne⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd]; simp
  rw [hden_ext, hnum_ext, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hpS
  haveI : Fact p.Prime := ⟨hS_prime p hpS⟩
  have hval : padicValRat p r = (padicValNat p r.num.natAbs : ℤ) - (padicValNat p r.den : ℤ) := by
    have hden_neQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast hden_ne
    have hnum_neQ : (r.num : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    conv_lhs => rw [← Rat.num_div_den r]
    rw [padicValRat.div hnum_neQ hden_neQ]
    simp only [padicValRat.of_int, padicValRat.of_nat, padicValInt]
  rw [hval, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

/-- Helper: `(Nat.log p m : ℝ) * Real.log p ≤ Real.log m` for `p ≥ 2`, `m ≥ 1`. -/
lemma nat_log_mul_log_le {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (Nat.log p m : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  have hpow : p ^ Nat.log p m ≤ m := Nat.pow_log_le_self p (by omega)
  have hpowR : ((p : ℝ) ^ Nat.log p m) ≤ (m : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p m := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact pow_pos this _
  rw [← Real.log_pow]
  exact Real.log_le_log hpos hpowR

/-- Helper: for any prime `p`, `Real.log (p : ℝ) ≥ 0`. -/
private lemma log_prime_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log (p : ℝ) :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

/-- Helper: finite-set bound `∑_{p ∣ (z - 1)} (padicValInt p (z - 1) : ℝ) * log p = log |z - 1|`. -/
private lemma sum_padicValInt_log_eq {n : ℤ} (hn : n ≠ 0) :
    ∑ p ∈ n.natAbs.primeFactors, (padicValInt p n : ℝ) * Real.log (p : ℝ) =
      Real.log |(n : ℝ)| := by
  have hn_nat : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, log_nat_eq_sum_primeFactors hn_nat]
  rfl

/-- Helper: `∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p = Chebyshev.theta N`. -/
private lemma sum_log_primes_eq_theta (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) = Chebyshev.theta (N : ℝ) := by
  unfold Chebyshev.theta
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpr⟩
    exact ⟨⟨by omega, h2⟩, hpr⟩
  · rintro ⟨⟨h1, h2⟩, hpr⟩
    exact ⟨⟨by omega, h2⟩, hpr⟩

/-- Helper: for any `q ≥ 5` odd and `z a b d : ℤ` with `z ≠ 0, z ≠ 1, z ≠ 2, d ≠ 0`,
and `q > Q0 z d` prime with `q ≥ max 330 (8 * max z.natAbs (z - 1).natAbs)`,
explicit upper bound on `-Real.log |(Jq q z a b d : ℝ)|`. -/
lemma neg_log_abs_Jq_explicit_le {q : ℕ} {z a b d : ℤ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) (hd : d ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q)
    (hq_big : max 330 (8 * max z.natAbs (z - 1).natAbs) ≤ q) :
    -Real.log |(Jq q z a b d : ℝ)| ≤
      (paramA q : ℝ) * (∑ p ∈ (Finset.Icc 1 (paramA q)).filter Nat.Prime,
        phiOdd ((p : ℝ) / (paramA q : ℝ)) * Real.log (p : ℝ)) +
      (paramA q : ℝ) ^ 2 / 16 * Real.log |((z - 1 : ℤ) : ℝ)| +
      34484 * Chebyshev.theta (paramA q : ℝ) +
      2 * (paramC q : ℝ) * Real.log (2 * (paramC q : ℝ)) *
        ((Nat.sqrt (2 * paramC q) + 1 + z.natAbs + (z - 1).natAbs : ℕ) : ℝ) := by
  have hq5 : 5 ≤ q := by omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hJq : Jq q z a b d ≠ 0 := Jq_ne_zero hz0 hz1 hz2 hd hq hq0
  set A := paramA q
  set C := paramC q
  set r := Jq q z a b d
  set Pmain := (Finset.Icc 1 A).filter Nat.Prime
  set S := Pmain ∪ r.num.natAbs.primeFactors ∪ r.den.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union] at hp
    rcases hp with (hp | hp) | hp
    · exact (Finset.mem_filter.mp hp).2
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hA_eq : A = 4 * q := rfl
  have hC_pos : 1 ≤ 2 * C := by
    unfold C paramC; omega
  have h2C_le : 2 * C ≤ 5 * q + 1 := by
    unfold C paramC; omega
  -- Every prime dividing z - 1 is in Pmain (since |z - 1| ≤ A / 32 ≤ A)
  have hz1_sub : (z - 1).natAbs.primeFactors ⊆ Pmain := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ (z - 1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hz1)) hdvd
    have hA_ge : (z - 1).natAbs ≤ A := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, le_trans hle hA_ge⟩, hpr⟩
  -- Rewrite -log |r| as sum over S
  rw [neg_log_abs_rat_eq_sum hJq S hS_prime
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
    Finset.subset_union_right]
  -- Drop primes outside Pmain (they have p > A and p ∤ z - 1, so -v_p(r) ≤ 0)
  have hdrop : ∑ p ∈ S, (-(padicValRat p r : ℝ)) * Real.log (p : ℝ) ≤
      ∑ p ∈ Pmain, (-(padicValRat p r : ℝ)) * Real.log (p : ℝ) := by
    have hsub : Pmain ⊆ S :=
      Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    rw [← Finset.sum_sdiff hsub]
    suffices hle0 : ∑ p ∈ S \ Pmain, (-(padicValRat p r : ℝ)) * Real.log (p : ℝ) ≤ 0 by linarith
    apply Finset.sum_nonpos
    intro p hp
    rw [Finset.mem_sdiff] at hp
    have hpr : p.Prime := hS_prime p hp.1
    haveI : Fact p.Prime := ⟨hpr⟩
    have hpA : A < p := by
      by_contra hle
      push Not at hle
      exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hle⟩, hpr⟩)
    have hpz1 : ¬ ((p : ℤ) ∣ (z - 1)) := by
      intro hdvd
      have hnat : p ∣ (z - 1).natAbs := Int.natCast_dvd.mp hdvd
      exact hp.2 (hz1_sub (Nat.mem_primeFactors.mpr ⟨hpr, hnat, Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hz1)⟩))
    have hv := (prop_large_primes_integral p q hq_odd hq5 z a b d hz0 hz1 hpz1 hpA).le_padicValRat hJq
    have hvR : (0 : ℝ) ≤ (padicValRat p r : ℝ) := by exact_mod_cast hv
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_prime_nonneg hpr)
  -- Define the small/bad subset of Pmain: primes with p^2 ≤ 2C or p ∣ z or p ∣ (z - 1)
  set Pbad := Pmain.filter (fun p => p ^ 2 ≤ 2 * C ∨ (p : ℤ) ∣ z ∨ (p : ℤ) ∣ (z - 1))
  -- Every p ∈ Pbad satisfies p ≤ A / 32, hence phiOdd (p / A) = 5 / 4 ≥ 0
  have hbad_phi_nonneg : ∀ p ∈ Pbad, 0 ≤ phiOdd ((p : ℝ) / (A : ℝ)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp'.1).2
    have hp32 : 32 * p ≤ A := by
      rcases hp'.2 with hsq | hdz | hdz1
      · have h1 : p ≤ Nat.sqrt (2 * C) := Nat.le_sqrt.mpr (by nlinarith)
        have h2 : (32 * p) ^ 2 ≤ A ^ 2 := by
          have : p ^ 2 ≤ 5 * q + 1 := le_trans hsq h2C_le
          have hq330 : 330 ≤ q := le_trans (le_max_left _ _) hq_big
          nlinarith
        nlinarith
      · have hnat : p ∣ z.natAbs := Int.natCast_dvd.mp hdz
        have hle : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hnat
        have : 8 * z.natAbs ≤ q := le_trans (Nat.mul_le_mul_left 8 (le_max_left _ _))
          (le_trans (le_max_right _ _) hq_big)
        omega
      · have hnat : p ∣ (z - 1).natAbs := Int.natCast_dvd.mp hdz1
        have hle : p ≤ (z - 1).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hz1)) hnat
        have : 8 * (z - 1).natAbs ≤ q := le_trans (Nat.mul_le_mul_left 8 (le_max_right _ _))
          (le_trans (le_max_right _ _) hq_big)
        omega
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hdiv : (p : ℝ) / (A : ℝ) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ hApos (by norm_num)]
      have : (32 * p : ℝ) ≤ (A : ℝ) := by exact_mod_cast hp32
      linarith
    unfold phiOdd
    rw [if_pos hdiv]
    norm_num
  -- Pointwise bound for every p ∈ Pmain:
  -- -(v_p(r)) * log p ≤ A * phiOdd(p/A) * log p + 34484 * log p
  --                   + (if p ∈ Pbad then (q*(q-1)*v_p(z-1)*log p + 2C * log(2C)) else 0)
  have hpt : ∀ p ∈ Pmain,
      (-(padicValRat p r : ℝ)) * Real.log (p : ℝ) ≤
      (A : ℝ) * phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ) +
      34484 * Real.log (p : ℝ) +
      (if p ∈ Pbad then
        ((q : ℝ) * ((q : ℝ) - 1) * (padicValInt p (z - 1) : ℝ) * Real.log (p : ℝ) +
          2 * (C : ℝ) * Real.log (2 * (C : ℝ)))
      else 0) := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hpr : p.Prime := hp_mem.2
    haveI : Fact p.Prime := ⟨hpr⟩
    have hlogp : 0 ≤ Real.log (p : ℝ) := log_prime_nonneg hpr
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    by_cases hbad : p ∈ Pbad
    · rw [if_pos hbad]
      have hv := (prop_small_primes_all p q hq_odd hq5 z a b d hz0 hz1).le_padicValRat hJq
      have hvR : -((padicValRat p r : ℝ)) ≤
          (q : ℝ) * ((q : ℝ) - 1) * (padicValInt p (z - 1) : ℝ) +
            2 * (C : ℝ) * (Nat.log p (2 * C) : ℝ) := by
        have h' : -((q : ℝ) * ((q : ℝ) - 1) * (padicValInt p (z - 1) : ℝ)) -
            2 * (C : ℝ) * (Nat.log p (2 * C) : ℝ) ≤ (padicValRat p r : ℝ) := by
          exact_mod_cast hv
        linarith
      have hmul : (-(padicValRat p r : ℝ)) * Real.log (p : ℝ) ≤
          (q : ℝ) * ((q : ℝ) - 1) * (padicValInt p (z - 1) : ℝ) * Real.log (p : ℝ) +
            2 * (C : ℝ) * ((Nat.log p (2 * C) : ℝ) * Real.log (p : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hvR hlogp
        linarith
      have hlog_le : (Nat.log p (2 * C) : ℝ) * Real.log (p : ℝ) ≤ Real.log (2 * (C : ℝ)) := by
        have := nat_log_mul_log_le hpr.two_le hC_pos
        simpa [Nat.cast_mul, Nat.cast_ofNat] using this
      have hC_nn : (0 : ℝ) ≤ 2 * (C : ℝ) := by positivity
      have hphi_nn : 0 ≤ (A : ℝ) * phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ) :=
        mul_nonneg (mul_nonneg (le_of_lt hApos) (hbad_phi_nonneg p hbad)) hlogp
      nlinarith
    · rw [if_neg hbad]
      have hnot : ¬ (p ^ 2 ≤ 2 * C ∨ (p : ℤ) ∣ z ∨ (p : ℤ) ∣ (z - 1)) := by
        intro h; exact hbad (Finset.mem_filter.mpr ⟨hp, h⟩)
      push Not at hnot
      obtain ⟨hp2, hpz, hpz1⟩ := hnot
      have hpA : p ≤ A := (Finset.mem_Icc.mp hp_mem.1).2
      by_cases hp32 : A < 32 * p
      · have hscb := prop_scb_phiOdd p q hq_odd hq5 z a b d hz0 hz1 hpz hpz1 hp2 hp32 hpA hJq
        have := mul_le_mul_of_nonneg_right hscb hlogp
        linarith
      · push Not at hp32
        have hmed := (prop_medium_primes_uniform p q hq_odd hq5 z a b d hz0 hz1 hpz1 hp2).le_padicValRat hJq
        have hmedR : -(padicValRat p r : ℝ) ≤ 2 * (C : ℝ) := by
          have : -(2 * (C : ℝ)) ≤ (padicValRat p r : ℝ) := by exact_mod_cast hmed
          linarith
        have hdiv : (p : ℝ) / (A : ℝ) ≤ 1 / 32 := by
          rw [div_le_div_iff₀ hApos (by norm_num)]
          have : (32 * p : ℝ) ≤ (A : ℝ) := by exact_mod_cast hp32
          linarith
        have hphi_eq : phiOdd ((p : ℝ) / (A : ℝ)) = 5 / 4 := by
          unfold phiOdd; rw [if_pos hdiv]
        have h2C_A : 2 * (C : ℝ) ≤ (A : ℝ) * (5 / 4 : ℝ) + 34484 := by
          have h1 : (2 * C : ℝ) ≤ (5 * q + 1 : ℝ) := by exact_mod_cast h2C_le
          have h2 : (A : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hA_eq
          linarith
        rw [hphi_eq]
        have hmul := mul_le_mul_of_nonneg_right (le_trans hmedR h2C_A) hlogp
        linarith
  -- Sum the pointwise bound over Pmain
  have hsum_le := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  -- Term 1: A * ∑ phiOdd(p/A) log p
  have ht1 : ∑ p ∈ Pmain, (A : ℝ) * phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ) =
      (A : ℝ) * ∑ p ∈ Pmain, phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  -- Term 2: 34484 * theta(A)
  have ht2 : ∑ p ∈ Pmain, 34484 * Real.log (p : ℝ) = 34484 * Chebyshev.theta (A : ℝ) := by
    rw [← Finset.mul_sum, sum_log_primes_eq_theta]
  -- Term 3: sum over Pbad
  have ht3_eq : ∑ p ∈ Pmain, (if p ∈ Pbad then
        ((q : ℝ) * ((q : ℝ) - 1) * (padicValInt p (z - 1) : ℝ) * Real.log (p : ℝ) +
          2 * (C : ℝ) * Real.log (2 * (C : ℝ))) else 0) =
      (q : ℝ) * ((q : ℝ) - 1) * (∑ p ∈ Pbad, (padicValInt p (z - 1) : ℝ) * Real.log (p : ℝ)) +
      (Pbad.card : ℝ) * (2 * (C : ℝ) * Real.log (2 * (C : ℝ))) := by
    rw [← Finset.sum_filter]
    have hfilt : Pmain.filter (fun p => p ∈ Pbad) = Pbad := by
      ext p; simp only [Finset.mem_filter, Pbad, and_iff_right_iff_imp]
      exact fun h => h.1
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro p _; ring
  -- Bound the (z-1) sum over Pbad by log |z - 1|
  have hz1_sum_eq : ∑ p ∈ Pbad, (padicValInt p (z - 1) : ℝ) * Real.log (p : ℝ) =
      Real.log |((z - 1 : ℤ) : ℝ)| := by
    rw [← sum_padicValInt_log_eq (sub_ne_zero.mpr hz1)]
    symm
    apply Finset.sum_subset
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd : (p : ℤ) ∣ (z - 1) := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr ⟨hz1_sub hp, Or.inr (Or.inr hdvd)⟩
    · intro p hpB hpnot
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2
      have hndvd : ¬ (p ∣ (z - 1).natAbs) := by
        intro hd
        exact hpnot (Nat.mem_primeFactors.mpr ⟨hpr, hd, Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hz1)⟩)
      unfold padicValInt
      rw [padicValNat.eq_zero_of_not_dvd hndvd]; simp
  -- q*(q-1) ≤ A^2 / 16
  have hq_sq : (q : ℝ) * ((q : ℝ) - 1) ≤ (A : ℝ) ^ 2 / 16 := by
    have hA' : (A : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hA_eq
    have hq0R : (0 : ℝ) ≤ (q : ℝ) := by positivity
    nlinarith
  have hlog_z1_nn : 0 ≤ Real.log |((z - 1 : ℤ) : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |z - 1| := Int.one_le_abs (sub_ne_zero.mpr hz1)
    exact_mod_cast h1
  -- Bound Pbad.card ≤ Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs
  have hPbad_card : Pbad.card ≤ Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs := by
    set S1 := Finset.range (Nat.sqrt (2 * C) + 1)
    set S2 := Finset.Icc 1 z.natAbs
    set S3 := Finset.Icc 1 (z - 1).natAbs
    have hsub : Pbad ⊆ S1 ∪ S2 ∪ S3 := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp'.1).2
      simp only [Finset.mem_union, S1, S2, S3, Finset.mem_range, Finset.mem_Icc]
      rcases hp'.2 with hsq | hdz | hdz1
      · left; left
        have : p ≤ Nat.sqrt (2 * C) := Nat.le_sqrt.mpr (by nlinarith)
        omega
      · left; right
        exact ⟨hpr.pos, Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) (Int.natCast_dvd.mp hdz)⟩
      · right
        exact ⟨hpr.pos, Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hz1)) (Int.natCast_dvd.mp hdz1)⟩
    calc Pbad.card ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs := by
          simp [S1, S2, S3]
  have hlog2C_nn : 0 ≤ 2 * (C : ℝ) * Real.log (2 * (C : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hC_pos
    exact mul_nonneg (by positivity) (Real.log_nonneg h1)
  have hcard_mul : (Pbad.card : ℝ) * (2 * (C : ℝ) * Real.log (2 * (C : ℝ))) ≤
      2 * (C : ℝ) * Real.log (2 * (C : ℝ)) *
        ((Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs : ℕ) : ℝ) := by
    have hcr : (Pbad.card : ℝ) ≤ ((Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs : ℕ) : ℝ) := by
      exact_mod_cast hPbad_card
    nlinarith
  rw [ht1, ht2, ht3_eq, hz1_sum_eq] at hsum_le
  have hq_mul : (q : ℝ) * ((q : ℝ) - 1) * Real.log |((z - 1 : ℤ) : ℝ)| ≤
      (A : ℝ) ^ 2 / 16 * Real.log |((z - 1 : ℤ) : ℝ)| :=
    mul_le_mul_of_nonneg_right hq_sq hlog_z1_nn
  linarith

/-- **Proposition 5.3 (Total Arithmetic Lower Bound)**:
For any `z a b d : ℤ` with `z ≠ 0`, `z ≠ 1`, `z ≠ 2`, `d ≠ 0`, and any `ε > 0`,
there exists `Q₁ : ℕ` such that for every prime `q ≥ Q₁`:
1. `Jq q z a b d ≠ 0`, and
2. `-Real.log |(Jq q z a b d : ℝ)| ≤ (paramA q : ℝ) ^ 2 * ((I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| + ε)`. -/
theorem prop_5_3_total_arithmetic {z a b d : ℤ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) (hd : d ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₁ : ℕ, ∀ q : ℕ, q.Prime → Q₁ ≤ q →
      Jq q z a b d ≠ 0 ∧
      -Real.log |(Jq q z a b d : ℝ)| ≤
        (paramA q : ℝ) ^ 2 *
          ((I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| + ε) := by
  -- Step 1: PNT limit for phiOdd sum: eventually ≤ I_odd_rat + ε / 3
  have hphi_ev : ∀ᶠ A : ℕ in atTop,
      (1 / (A : ℝ)) * ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
        phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ) ≤ (I_odd_rat : ℝ) + ε / 3 := by
    have hlt := pnt_phiOdd_asymptotic_nat.eventually (gt_mem_nhds (by linarith : (I_odd_rat : ℝ) < (I_odd_rat : ℝ) + ε / 3))
    exact hlt.mono fun _ h => le_of_lt h
  -- Step 2: Chebyshev theta(x) / x → 1, so eventually theta(x) ≤ 2 * x
  have htheta_ev : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x ≤ 2 * x := by
    have h1 := chebyshev_theta_asymptotic.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have h2 : ∀ᶠ x : ℝ in atTop, (0 : ℝ) < x := eventually_gt_atTop 0
    filter_upwards [h1, h2] with x hx1 hx0
    have := (div_lt_iff₀ hx0).mp hx1
    linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hphi_ev
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp htheta_ev
  -- Choose Q1 large enough so all o(A^2) error terms are ≤ (ε / 3) * A^2
  set Kz : ℕ := z.natAbs + (z - 1).natAbs
  -- Use elementary log(x) ≤ 2 * x^(1/4) or simply log(5*q) ≤ 5 * √q? Even simpler:
  -- Real.log y ≤ y^(1/4) * 4? Even simpler: for all y > 0, log y ≤ y / c; for log(5q) we can use
  -- log(5q) ≤ (5q)^(1/3) * 3, or simply use `Real.log_le_rpow_div` / `isLittleO_log_rpow_atTop`!
  -- Actually `Tendsto (fun q : ℕ => Real.log (5 * (q : ℝ)) / Real.sqrt (q : ℝ)) atTop (nhds 0)`!
  -- Even simpler: for t > 0, Real.log t ≤ t ^ (1/4) / (1/4) = 4 * t ^ (1/4) (since log(s) ≤ s - 1 for s = t^(1/4))!
  have hlog_quarter : ∀ t : ℝ, 0 < t → Real.log t ≤ 4 * (t ^ (1 / 4 : ℝ)) := by
    intro t ht
    have hs : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _
    have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_rpow ht] at h1
    linarith
  -- For q ≥ Q_err, the error term / (16 q^2) ≤ ε / 3
  -- Specifically:
  -- 34484 * 2 * (4q) / (16 q^2) = 34484 / (2 q) ≤ ε / 3 when q ≥ ⌈34484 * 3 / (2 ε)⌉
  -- 2C * log(2C) * (√(2C) + 1 + Kz) ≤ (5q) * (4 * (5q)^(1/4)) * (3 * √q + 1 + Kz)
  -- For q ≥ (1 + Kz)^2: 3 * √q + 1 + Kz ≤ 4 * √q, so product ≤ 80 * 5^(1/4) * q^(7/4) ≤ 160 * q^(7/4)
  -- Divided by 16 q^2: 10 / q^(1/4) ≤ ε / 3 when q ≥ (30 / ε)^4!
  set M_err1 : ℕ := Nat.ceil (100000 / ε) + 1
  set M_err2 : ℕ := Nat.ceil ((40 / ε) ^ 4) + 1
  set M_X2 : ℕ := Nat.ceil (max X2 0) + 1
  set Q₁ : ℕ := max (Q0 z d + 1) (max (max 330 (8 * max z.natAbs (z - 1).natAbs))
    (max N1 (max M_X2 (max ((1 + Kz) ^ 2 + 1) (max M_err1 M_err2)))))
  refine ⟨Q₁, fun q hq hqQ => ?_⟩
  have hq0 : Q0 z d < q := by
    have : Q0 z d + 1 ≤ q := le_trans (le_max_left _ _) hqQ
    omega
  have hq_big : max 330 (8 * max z.natAbs (z - 1).natAbs) ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqQ
  have hJq : Jq q z a b d ≠ 0 := Jq_ne_zero hz0 hz1 hz2 hd hq hq0
  refine ⟨hJq, ?_⟩
  have hexp := neg_log_abs_Jq_explicit_le (a := a) (b := b) hz0 hz1 hz2 hd hq hq0 hq_big
  set A := paramA q
  set C := paramC q
  have hA_eq : (A : ℝ) = 4 * (q : ℝ) := by exact_mod_cast (rfl : A = 4 * q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  -- Bound Term 1: A * ∑ phiOdd * log p ≤ A^2 * (I_odd_rat + ε / 3)
  have hA_ge_N1 : N1 ≤ A := by
    have hqN1 : N1 ≤ q := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hqQ
    change N1 ≤ 4 * q; omega
  have ht1 : (A : ℝ) * (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
      phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ)) ≤ (A : ℝ) ^ 2 * ((I_odd_rat : ℝ) + ε / 3) := by
    have h := hN1 A hA_ge_N1
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (A : ℝ))
    have hsimp : (A : ℝ) ^ 2 * ((1 / (A : ℝ)) * ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
        phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ)) =
        (A : ℝ) * ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
          phiOdd ((p : ℝ) / (A : ℝ)) * Real.log (p : ℝ) := by
      field_simp [ne_of_gt hA_pos]
    linarith
  -- Bound Term 2: 34484 * theta(A) ≤ A^2 * (ε / 3)
  have hA_ge_X2 : X2 ≤ (A : ℝ) := by
    have hqX : M_X2 ≤ q := by
      have : M_X2 ≤ Q₁ := by unfold Q₁; omega
      omega
    have h1 : X2 ≤ (M_X2 : ℝ) := le_trans (le_max_left X2 (0 : ℝ)) (le_trans (Nat.le_ceil (max X2 (0 : ℝ))) (by unfold M_X2; push_cast; linarith))
    have h2 : (M_X2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqX
    linarith
  have htheta_le : Chebyshev.theta (A : ℝ) ≤ 2 * (A : ℝ) := hX2 (A : ℝ) hA_ge_X2
  have hq_ge_M1 : (100000 / ε) ≤ (q : ℝ) := by
    have hqM1 : M_err1 ≤ q := by
      have : M_err1 ≤ Q₁ := by unfold Q₁; omega
      omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (100000 / ε) ≤ q))
  have ht2 : 34484 * Chebyshev.theta (A : ℝ) ≤ (A : ℝ) ^ 2 * (ε / 3) := by
    have hqε : 100000 ≤ (q : ℝ) * ε := by
      have := (div_le_iff₀ hε).mp hq_ge_M1; linarith
    nlinarith
  -- Bound Term 3: 2C * log(2C) * (sqrt(2C) + 1 + Kz) ≤ A^2 * (ε / 3)
  have h2C_le_5q : 2 * (C : ℝ) ≤ 6 * (q : ℝ) := by
    have hq1 : 1 ≤ q := hq.pos
    have : 2 * C ≤ 6 * q := by unfold C paramC; omega
    exact_mod_cast this
  have h2C_pos : (0 : ℝ) < 2 * (C : ℝ) := by
    have : 1 ≤ 2 * C := by unfold C paramC; omega
    exact_mod_cast (by omega : 0 < 2 * C)
  have hlog2C : Real.log (2 * (C : ℝ)) ≤ 4 * ((6 * (q : ℝ)) ^ (1 / 4 : ℝ)) := by
    calc Real.log (2 * (C : ℝ)) ≤ Real.log (6 * (q : ℝ)) := Real.log_le_log h2C_pos h2C_le_5q
      _ ≤ 4 * ((6 * (q : ℝ)) ^ (1 / 4 : ℝ)) := hlog_quarter (6 * (q : ℝ)) (by positivity)
  have h5_rpow : (6 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h1 : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hgt
    push Not at hgt
    have : (2 : ℝ) ^ (4 : ℕ) < ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    rw [h1] at this; norm_num at this
  have hlog2C' : Real.log (2 * (C : ℝ)) ≤ 8 * ((q : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (le_of_lt hq_pos)] at hlog2C
    have hqp : 0 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (le_of_lt hq_pos) _
    nlinarith
  have hsqrt_le : ((Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs : ℕ) : ℝ) ≤
      4 * ((q : ℝ) ^ (1 / 2 : ℝ)) := by
    have hqKz : (1 + Kz) ^ 2 ≤ q := by
      have h1 : (1 + Kz) ^ 2 + 1 ≤ q := by
        have : (1 + Kz) ^ 2 + 1 ≤ Q₁ := by unfold Q₁; omega
        omega
      omega
    have hKzR : (1 + (Kz : ℝ)) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (1 + (Kz : ℝ)) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hqKz
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le h1
    have hsqrtC : (Nat.sqrt (2 * C) : ℝ) ≤ 3 * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (Nat.sqrt (2 * C) : ℝ) ^ 2 ≤ 6 * (q : ℝ) := by
        have h1 : Nat.sqrt (2 * C) * Nat.sqrt (2 * C) ≤ 2 * C := Nat.sqrt_le (2 * C)
        have h2 : (Nat.sqrt (2 * C) : ℝ) ^ 2 ≤ (2 * C : ℝ) := by
          have : (Nat.sqrt (2 * C)) ^ 2 ≤ 2 * C := by rwa [sq]
          exact_mod_cast this
        linarith
      rw [← Real.sqrt_eq_rpow]
      have h1 : (Nat.sqrt (2 * C) : ℝ) ≤ Real.sqrt (6 * (q : ℝ)) := Real.le_sqrt_of_sq_le hsq
      have h2 : Real.sqrt (6 * (q : ℝ)) ≤ 3 * Real.sqrt (q : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith [Real.sqrt_nonneg (q : ℝ)]
      linarith
    push_cast [Kz] at hKzR ⊢
    linarith
  have hq_ge_M2 : (40 / ε) ^ 4 ≤ (q : ℝ) := by
    have hqM2 : M_err2 ≤ q := by
      apply le_trans _ hqQ
      apply le_trans (le_max_right M_err1 M_err2)
      apply le_trans (le_max_right ((1 + Kz) ^ 2 + 1) _)
      apply le_trans (le_max_right M_X2 _)
      apply le_trans (le_max_right N1 _)
      apply le_trans (le_max_right (max 330 (8 * max z.natAbs (z - 1).natAbs)) _)
      exact le_max_right (Q0 z d + 1) _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil ((40 / ε) ^ 4) ≤ q))
  have hq14 : 40 / ε ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((40 / ε) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hq_ge_M2 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have ht3 : 2 * (C : ℝ) * Real.log (2 * (C : ℝ)) *
      ((Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs : ℕ) : ℝ) ≤ (A : ℝ) ^ 2 * (ε / 3) := by
    have hlog_nn : 0 ≤ Real.log (2 * (C : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by unfold C paramC; omega : 1 ≤ 2 * C))
    have hprod1 : 2 * (C : ℝ) * Real.log (2 * (C : ℝ)) ≤ 48 * (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 2 * (C : ℝ) * Real.log (2 * (C : ℝ)) ≤ (6 * (q : ℝ)) * (8 * ((q : ℝ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul h2C_le_5q hlog2C' hlog_nn (by positivity)
      linarith
    have hprod2 : 2 * (C : ℝ) * Real.log (2 * (C : ℝ)) *
        ((Nat.sqrt (2 * C) + 1 + z.natAbs + (z - 1).natAbs : ℕ) : ℝ) ≤
        192 * (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) := by
      have := mul_le_mul hprod1 hsqrt_le (by positivity) (by positivity)
      linarith
    have hpow_mul : (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ)) =
        (q : ℝ) ^ 2 := by
      have h1 : ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ)) = (q : ℝ) := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        norm_num
      calc (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ))
          = (q : ℝ) * (((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ))) := by ring
        _ = (q : ℝ) * (q : ℝ) := by rw [h1]
        _ = (q : ℝ) ^ 2 := by ring
    have h30 : 40 ≤ ε * ((q : ℝ) ^ (1 / 4 : ℝ)) := by
      have := (div_le_iff₀ hε).mp hq14; linarith
    have hq14_pos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hq_pos _
    have hkey : 192 * (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) ≤
        (16 * (q : ℝ) ^ 2) * (ε / 3) := by
      have hmul : 192 * (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ)) ≤
          (16 * (q : ℝ) ^ 2) * (ε / 3) * ((q : ℝ) ^ (1 / 4 : ℝ)) := by
        have hrew : 192 * (q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ)) =
            192 * ((q : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ)) * ((q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ))) := by ring
        rw [hrew, hpow_mul]
        nlinarith [sq_nonneg (q : ℝ)]
      exact le_of_mul_le_mul_right hmul hq14_pos
    rw [hA_eq]
    nlinarith
  linarith

end LinearIndependenceLog2Pi2
