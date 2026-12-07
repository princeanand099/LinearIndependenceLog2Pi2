import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Nonvanishing Foundations (Sections 1–3)

This file formalizes the core combinatorial parameters, truncated harmonic sums,
rational continuation `Tr`, the four explicit integer polynomials `P0, P1, P2, P3`
with Lemma 3.1 (no integer roots and exact values at `z = -1`), and the Vandermonde
factorization identities (Lemma 3.4) used in the `q`-adic nonvanishing proof.
-/

namespace LinearIndependenceLog2Pi2

/-! ## 1. Prime-Indexed Parameters and Partial-Fraction Coefficients -/

/-- Parameter `A = 4q` in the `8 : 1 : 5` regime. -/
def paramA (q : ℕ) : ℕ := 4 * q

/-- Parameter `B = (q - 1) / 2` in the `8 : 1 : 5` regime. -/
def paramB (q : ℕ) : ℕ := (q - 1) / 2

/-- Parameter `C = (5q + 1) / 2` in the `8 : 1 : 5` regime. -/
def paramC (q : ℕ) : ℕ := (5 * q + 1) / 2

/-- Partial-fraction residue coefficient
`c_k = (-1)^k * choose(A, k) * choose(k + B, B)^2`. -/
def cCoeff (q k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * ((paramA q).choose k : ℤ) * (((k + paramB q).choose (paramB q) : ℤ) ^ 2)

lemma two_mul_paramB {q : ℕ} (hq : Odd q) : 2 * paramB q = q - 1 := by
  rcases hq with ⟨m, rfl⟩
  unfold paramB
  omega

lemma two_mul_paramC {q : ℕ} (hq : Odd q) : 2 * paramC q = 5 * q + 1 := by
  rcases hq with ⟨m, rfl⟩
  unfold paramC
  omega

lemma paramA_sub_two_paramB {q : ℕ} (hq : Odd q) :
    paramA q - 2 * paramB q = 3 * q + 1 := by
  have hB := two_mul_paramB hq
  rcases hq with ⟨m, rfl⟩
  unfold paramA
  omega

lemma cCoeff_zero (q : ℕ) : cCoeff q 0 = 1 := by
  simp [cCoeff]

/-! ## 2. Truncated Harmonic Sums over `ℚ` -/

/-- First-order truncated polylogarithmic harmonic sum
`H_k(w) = ∑_{j=1}^k w^j / j`. -/
def harm1 (k : ℕ) (w : ℚ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 k, w ^ j / (j : ℚ)

/-- Second-order truncated polylogarithmic harmonic sum
`H_{k,2}(w) = ∑_{j=1}^k w^j / j^2`. -/
def harm2 (k : ℕ) (w : ℚ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 k, w ^ j / ((j : ℚ) ^ 2)

@[simp] lemma harm1_zero (w : ℚ) : harm1 0 w = 0 := by
  simp [harm1]

@[simp] lemma harm2_zero (w : ℚ) : harm2 0 w = 0 := by
  simp [harm2]

lemma harm1_succ (k : ℕ) (w : ℚ) :
    harm1 (k + 1) w = harm1 k w + w ^ (k + 1) / ((k + 1 : ℕ) : ℚ) := by
  unfold harm1
  rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

lemma harm2_succ (k : ℕ) (w : ℚ) :
    harm2 (k + 1) w = harm2 k w + w ^ (k + 1) / (((k + 1 : ℕ) : ℚ) ^ 2) := by
  unfold harm2
  rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

/-! ## 3. Rational Continuation `Tr` -/

/-- Rational continuation of `T_r(w) = ∑_{k=1}^∞ k^r w^{-k}` defined recursively by
`T_0(w) = (w - 1)⁻¹` and `T_{r+1}(w) = (1 + ∑_{s=0}^r choose(r+1, s) T_s(w)) / (w - 1)`. -/
def Tr : ℕ → ℚ → ℚ
  | 0, w => (w - 1)⁻¹
  | r + 1, w =>
      (1 + ∑ s : Fin (r + 1), ((r + 1).choose s.1 : ℚ) * Tr s.1 w) / (w - 1)
termination_by r _ => r

@[simp] lemma Tr_zero (w : ℚ) : Tr 0 w = (w - 1)⁻¹ := by
  rw [Tr]

lemma Tr_succ (r : ℕ) (w : ℚ) :
    Tr (r + 1) w =
      (1 + ∑ s ∈ Finset.range (r + 1), ((r + 1).choose s : ℚ) * Tr s w) / (w - 1) := by
  rw [Tr, Fin.sum_univ_eq_sum_range (fun s => ((r + 1).choose s : ℚ) * Tr s w)]

theorem Tr_zero_neg_one : Tr 0 (-1) = -1 / 2 := by
  rw [Tr_zero]
  norm_num

theorem Tr_one_neg_one : Tr 1 (-1) = -1 / 4 := by
  rw [Tr_succ, Finset.sum_range_one, Tr_zero]
  norm_num

/-- Integer numerator `TrNum r z` satisfying `Tr r z = TrNum r z / (z - 1)^(r + 1)`
for every integer `z ≠ 1`. -/
def TrNum : ℕ → ℤ → ℤ
  | 0, _ => 1
  | r + 1, z =>
      (z - 1) ^ (r + 1) +
        ∑ s : Fin (r + 1),
          ((r + 1).choose s.1 : ℤ) * TrNum s.1 z * (z - 1) ^ (r - s.1)
termination_by r _ => r

@[simp] lemma TrNum_zero (z : ℤ) : TrNum 0 z = 1 := by
  rw [TrNum]

lemma TrNum_succ (r : ℕ) (z : ℤ) :
    TrNum (r + 1) z =
      (z - 1) ^ (r + 1) +
        ∑ s ∈ Finset.range (r + 1),
          ((r + 1).choose s : ℤ) * TrNum s z * (z - 1) ^ (r - s) := by
  rw [TrNum,
    Fin.sum_univ_eq_sum_range (fun s => ((r + 1).choose s : ℤ) * TrNum s z * (z - 1) ^ (r - s))]

lemma Tr_eq_TrNum_div (r : ℕ) (z : ℤ) (hz : z ≠ 1) :
    Tr r (z : ℚ) = (TrNum r z : ℚ) / (((z : ℚ) - 1) ^ (r + 1)) := by
  have hz' : (z : ℚ) - 1 ≠ 0 := by
    intro h
    apply hz
    exact_mod_cast sub_eq_zero.mp h
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero =>
      rw [Tr_zero, TrNum_zero]
      simp [one_div]
    | succ r =>
      rw [Tr_succ]
      have hsum :
          ∑ s ∈ Finset.range (r + 1), ((r + 1).choose s : ℚ) * Tr s (z : ℚ) =
            (∑ s ∈ Finset.range (r + 1),
              ((r + 1).choose s : ℚ) * (TrNum s z : ℚ) * ((z : ℚ) - 1) ^ (r - s)) /
              (((z : ℚ) - 1) ^ (r + 1)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hslt : s < r + 1 := Finset.mem_range.mp hs
        rw [ih s hslt]
        have hpow : ((z : ℚ) - 1) ^ (r + 1) =
            ((z : ℚ) - 1) ^ (s + 1) * ((z : ℚ) - 1) ^ (r - s) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        have hpow1 : ((z : ℚ) - 1) ^ (s + 1) ≠ 0 := pow_ne_zero _ hz'
        have hpow2 : ((z : ℚ) - 1) ^ (r - s) ≠ 0 := pow_ne_zero _ hz'
        field_simp [hpow1, hpow2]
      rw [hsum]
      have hpow : ((z : ℚ) - 1) ^ (r + 1) ≠ 0 := pow_ne_zero _ hz'
      have hcast :
          (TrNum (r + 1) z : ℚ) =
            ((z : ℚ) - 1) ^ (r + 1) +
              ∑ s ∈ Finset.range (r + 1),
                ((r + 1).choose s : ℚ) * (TrNum s z : ℚ) * ((z : ℚ) - 1) ^ (r - s) := by
        rw [TrNum_succ]
        push_cast
        rfl
      rw [hcast, pow_succ ((z : ℚ) - 1) (r + 1)]
      field_simp [hz', hpow]

/-- Denominator divisibility for `Tr`: for `z ∈ ℤ \ {1}`, `(z - 1)^(r + 1) * Tr r z`
is an integer. -/
theorem Tr_den_dvd (r : ℕ) (z : ℤ) (hz : z ≠ 1) :
    ∃ m : ℤ, Tr r (z : ℚ) = (m : ℚ) / (((z : ℚ) - 1) ^ (r + 1)) :=
  ⟨TrNum r z, Tr_eq_TrNum_div r z hz⟩

lemma Tr_mul_den_eq_int (r : ℕ) (z : ℤ) (hz : z ≠ 1) :
    (((z : ℚ) - 1) ^ (r + 1)) * Tr r (z : ℚ) = (TrNum r z : ℚ) := by
  have hz' : (z : ℚ) - 1 ≠ 0 := by
    intro h
    apply hz
    exact_mod_cast sub_eq_zero.mp h
  rw [Tr_eq_TrNum_div r z hz]
  field_simp [pow_ne_zero (r + 1) hz']

/-! ## 4. The Four Integer Polynomials of Section 3 and Lemma 3.1 -/

/-- `P_0(z) = 4z + 1`. -/
def P0 (z : ℤ) : ℤ := 4 * z + 1

/-- `P_1(z) = 36z^2 + 9z + 4`. -/
def P1 (z : ℤ) : ℤ := 36 * z ^ 2 + 9 * z + 4

/-- `P_2(z) = 1296z^3 - 1656z^2 + 621z + 23`. -/
def P2 (z : ℤ) : ℤ := 1296 * z ^ 3 - 1656 * z ^ 2 + 621 * z + 23

/-- `P_3(z) = 20736z^6 - 108864z^5 + 132912z^4 - 21132z^3 - 22568z^2 - 743z - 216`. -/
def P3 (z : ℤ) : ℤ :=
  20736 * z ^ 6 - 108864 * z ^ 5 + 132912 * z ^ 4 - 21132 * z ^ 3 -
    22568 * z ^ 2 - 743 * z - 216

/-- Rational versions of `P_0, P_1, P_2, P_3`. -/
def P0_rat (z : ℚ) : ℚ := 4 * z + 1
def P1_rat (z : ℚ) : ℚ := 36 * z ^ 2 + 9 * z + 4
def P2_rat (z : ℚ) : ℚ := 1296 * z ^ 3 - 1656 * z ^ 2 + 621 * z + 23
def P3_rat (z : ℚ) : ℚ :=
  20736 * z ^ 6 - 108864 * z ^ 5 + 132912 * z ^ 4 - 21132 * z ^ 3 -
    22568 * z ^ 2 - 743 * z - 216

@[simp] lemma P0_rat_intCast (z : ℤ) : P0_rat (z : ℚ) = (P0 z : ℚ) := by
  simp [P0_rat, P0]

@[simp] lemma P1_rat_intCast (z : ℤ) : P1_rat (z : ℚ) = (P1 z : ℚ) := by
  simp [P1_rat, P1]

@[simp] lemma P2_rat_intCast (z : ℤ) : P2_rat (z : ℚ) = (P2 z : ℚ) := by
  simp [P2_rat, P2]

@[simp] lemma P3_rat_intCast (z : ℤ) : P3_rat (z : ℚ) = (P3 z : ℚ) := by
  simp [P3_rat, P3]

/-- Exact value `P_0(-1) = -3`. -/
theorem P0_neg_one : P0 (-1) = -3 := by norm_num [P0]

/-- Exact value `P_1(-1) = 31`. -/
theorem P1_neg_one : P1 (-1) = 31 := by norm_num [P1]

/-- Exact value `P_2(-1) = -3550`. -/
theorem P2_neg_one : P2 (-1) = -3550 := by norm_num [P2]

/-- Exact value `P_3(-1) = 261603`. -/
theorem P3_neg_one : P3 (-1) = 261603 := by norm_num [P3]

/-- Lemma 3.1 (part 1): `P_0(z) ≠ 0` for all `z ∈ ℤ` (since `P_0(z) ≡ 1 (mod 4)`). -/
theorem P0_ne_zero (z : ℤ) : P0 z ≠ 0 := by
  unfold P0
  omega

/-- `P_1(z) > 0` for all `z ∈ ℤ`. -/
theorem P1_pos (z : ℤ) : 0 < P1 z := by
  unfold P1
  nlinarith [sq_nonneg (24 * z + 3)]

/-- Lemma 3.1 (part 2): `P_1(z) ≠ 0` for all `z ∈ ℤ`. -/
theorem P1_ne_zero (z : ℤ) : P1 z ≠ 0 :=
  ne_of_gt (P1_pos z)

/-- Lemma 3.1 (part 3): `P_2(z) ≠ 0` for all `z ∈ ℤ` (since `P_2(z) ≡ 2 (mod 3)`). -/
theorem P2_ne_zero (z : ℤ) : P2 z ≠ 0 := by
  have hmod : P2 z = 3 * (432 * z ^ 3 - 552 * z ^ 2 + 207 * z + 7) + 2 := by
    unfold P2
    ring
  omega

private lemma P3_pos_of_le_neg_one {z : ℤ} (hz : z ≤ -1) : 0 < P3 z := by
  set t : ℤ := -1 - z
  have ht : 0 ≤ t := by omega
  have hz_eq : z = -1 - t := by omega
  have hpoly :
      P3 z =
        20736 * t ^ 6 + 233280 * t ^ 5 + 988272 * t ^ 4 + 2056140 * t ^ 3 +
          2237980 * t ^ 2 + 1219387 * t + 261603 := by
    rw [hz_eq]
    unfold P3
    ring
  rw [hpoly]
  positivity

private lemma P3_pos_of_four_le {z : ℤ} (hz : 4 ≤ z) : 0 < P3 z := by
  set t : ℤ := z - 4
  have ht : 0 ≤ t := by omega
  have hz_eq : z = 4 + t := by omega
  have hpoly :
      P3 z =
        20736 * t ^ 6 + 388800 * t ^ 5 + 2932272 * t ^ 4 + 11229300 * t ^ 3 +
          22436680 * t ^ 2 + 20885913 * t + 5766668 := by
    rw [hz_eq]
    unfold P3
    ring
  rw [hpoly]
  positivity

/-- Lemma 3.1 (part 4): `P_3(z) ≠ 0` for all `z ∈ ℤ`. -/
theorem P3_ne_zero (z : ℤ) : P3 z ≠ 0 := by
  by_cases hneg : z ≤ -1
  · exact ne_of_gt (P3_pos_of_le_neg_one hneg)
  · by_cases hpos : 4 ≤ z
    · exact ne_of_gt (P3_pos_of_four_le hpos)
    · interval_cases z <;> norm_num [P3]

/-! ## 5. Leading `q`-adic Weight Factors and Lemma 3.4 (Vandermonde Identities) -/

/-- `h_m(z) = ∑_{j=1}^m j^{-2} z^{-j} = H_{m,2}(z⁻¹)`. -/
def hm (m : ℕ) (z : ℚ) : ℚ :=
  harm2 m z⁻¹

/-- `α_m(z) = (-1)^m * choose(3, m) * (m + 1)^2 * z^m * h_m(z)`. -/
def alphaPoly (m : ℕ) (z : ℚ) : ℚ :=
  (-1 : ℚ) ^ m * ((3 : ℕ).choose m : ℚ) * ((m + 1 : ℚ) ^ 2) * z ^ m * hm m z

/-- `β_m(z) = (-1)^m * choose(4, m) * z^m * h_m(z)`. -/
def betaPoly (m : ℕ) (z : ℚ) : ℚ :=
  (-1 : ℚ) ^ m * ((4 : ℕ).choose m : ℚ) * z ^ m * hm m z

lemma hm_one (z : ℚ) : hm 1 z = z⁻¹ := by
  unfold hm
  rw [harm2_succ, harm2_zero]
  norm_num

lemma hm_two (z : ℚ) (hz : z ≠ 0) : hm 2 z = P0_rat z / (4 * z ^ 2) := by
  unfold hm
  rw [harm2_succ, harm2_succ, harm2_zero]
  unfold P0_rat
  simp only [inv_pow]
  field_simp [hz]
  ring

lemma hm_three (z : ℚ) (hz : z ≠ 0) : hm 3 z = P1_rat z / (36 * z ^ 3) := by
  unfold hm
  rw [harm2_succ, harm2_succ, harm2_succ, harm2_zero]
  unfold P1_rat
  simp only [inv_pow]
  field_simp [hz]
  ring

lemma hm_four (z : ℚ) (hz : z ≠ 0) :
    hm 4 z = (144 * z ^ 3 + 36 * z ^ 2 + 16 * z + 9) / (144 * z ^ 4) := by
  unfold hm
  rw [harm2_succ, harm2_succ, harm2_succ, harm2_succ, harm2_zero]
  simp only [inv_pow]
  field_simp [hz]
  ring

lemma alphaPoly_one (z : ℚ) (hz : z ≠ 0) : alphaPoly 1 z = -12 := by
  unfold alphaPoly
  rw [hm_one]
  have hc : (3 : ℕ).choose 1 = 3 := by decide
  rw [hc]
  field_simp [hz]
  norm_num

lemma alphaPoly_two (z : ℚ) (hz : z ≠ 0) : alphaPoly 2 z = 27 * P0_rat z / 4 := by
  unfold alphaPoly
  rw [hm_two z hz]
  have hc : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc]
  field_simp [hz]
  ring

lemma alphaPoly_three (z : ℚ) (hz : z ≠ 0) : alphaPoly 3 z = -4 * P1_rat z / 9 := by
  unfold alphaPoly
  rw [hm_three z hz]
  have hc : (3 : ℕ).choose 3 = 1 := by decide
  rw [hc]
  field_simp [hz]
  ring

lemma betaPoly_one (z : ℚ) (hz : z ≠ 0) : betaPoly 1 z = -4 := by
  unfold betaPoly
  rw [hm_one]
  have hc : (4 : ℕ).choose 1 = 4 := by decide
  rw [hc]
  field_simp [hz]
  norm_num

lemma betaPoly_two (z : ℚ) (hz : z ≠ 0) : betaPoly 2 z = 3 * P0_rat z / 2 := by
  unfold betaPoly
  rw [hm_two z hz]
  have hc : (4 : ℕ).choose 2 = 6 := by decide
  rw [hc]
  field_simp [hz]
  ring

lemma betaPoly_three (z : ℚ) (hz : z ≠ 0) : betaPoly 3 z = -P1_rat z / 9 := by
  unfold betaPoly
  rw [hm_three z hz]
  have hc : (4 : ℕ).choose 3 = 4 := by decide
  rw [hc]
  field_simp [hz]
  ring

lemma betaPoly_four (z : ℚ) (hz : z ≠ 0) :
    betaPoly 4 z = (144 * z ^ 3 + 36 * z ^ 2 + 16 * z + 9) / 144 := by
  unfold betaPoly
  rw [hm_four z hz]
  have hc : (4 : ℕ).choose 4 = 1 := by decide
  rw [hc]
  field_simp [hz]
  ring

/-- Lemma 3.4 (part 1): Vandermonde sum identity for `α_m(z)` over `1 ≤ m₁ < m₂ ≤ 3`. -/
theorem alpha_vandermonde_sum (z : ℚ) (hz : z ≠ 0) :
    alphaPoly 1 z * alphaPoly 2 z * ((2 : ℚ) - 1) ^ 2 +
      alphaPoly 1 z * alphaPoly 3 z * ((3 : ℚ) - 1) ^ 2 +
      alphaPoly 2 z * alphaPoly 3 z * ((3 : ℚ) - 2) ^ 2 =
        -(P2_rat z) / 3 := by
  rw [alphaPoly_one z hz, alphaPoly_two z hz, alphaPoly_three z hz]
  unfold P0_rat P1_rat P2_rat
  ring

/-- Lemma 3.4 (part 2): Vandermonde sum identity for `β_m(z)` over `1 ≤ m₁ < m₂ < m₃ ≤ 4`. -/
theorem beta_vandermonde_sum (z : ℚ) (hz : z ≠ 0) :
    betaPoly 1 z * betaPoly 2 z * betaPoly 3 z *
        (((2 : ℚ) - 1) * ((3 : ℚ) - 1) * ((3 : ℚ) - 2)) ^ 2 +
      betaPoly 1 z * betaPoly 2 z * betaPoly 4 z *
        (((2 : ℚ) - 1) * ((4 : ℚ) - 1) * ((4 : ℚ) - 2)) ^ 2 +
      betaPoly 1 z * betaPoly 3 z * betaPoly 4 z *
        (((3 : ℚ) - 1) * ((4 : ℚ) - 1) * ((4 : ℚ) - 3)) ^ 2 +
      betaPoly 2 z * betaPoly 3 z * betaPoly 4 z *
        (((3 : ℚ) - 2) * ((4 : ℚ) - 2) * ((4 : ℚ) - 3)) ^ 2 =
        -(P3_rat z) / 216 := by
  rw [betaPoly_one z hz, betaPoly_two z hz, betaPoly_three z hz, betaPoly_four z hz]
  unfold P0_rat P1_rat P3_rat
  ring

end LinearIndependenceLog2Pi2
