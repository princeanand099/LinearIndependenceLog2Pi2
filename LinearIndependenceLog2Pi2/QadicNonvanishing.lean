import LinearIndependenceLog2Pi2.HankelDefs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# `q`-adic Nonvanishing of the Hankel Determinants (Section 3)

This file formalizes Section 3 of the manuscript:
- Lemma 3.2: `v_q((H_poly)_{i,j}) ≥ 4` for all primes `q > Q0 z d`.
- Lemma 3.3: `q`-adic valuations and leading coefficients of `poleWeight q z a b d (m * q + r)`
  across all three residue-class regimes modulo `q`.
- Row-expansion / Cauchy–Binet decomposition and Vandermonde divisibility for `det (Hpole + Hpoly)`.
- Proposition 3.5: For `z ≠ 0, 1, 2`, `d ≠ 0`, and every prime `q > Q0 z d`,
  `padicValRat q (Hq q z a b d).det = 7 * (q - 1) / 2`, `(Hq q z a b d).det ≠ 0`,
  and `Jq q z a b d ≠ 0`.
-/

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Polynomial

/-! ## 1. `q`-adic Integrality, Valuation Lower Bounds, and Residue Map -/

/-- A rational number `x` is `q`-adically integral (`x ∈ ℤ_(q)`) if `q` does not divide its
reduced denominator. -/
def IsQInt (q : ℕ) (x : ℚ) : Prop :=
  ¬ q ∣ x.den

/-- `x ∈ q^k ℤ_(q)` for an integer `k : ℤ`. Holds trivially for `x = 0`. -/
def QValGe (q : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  IsQInt q (x / (q : ℚ) ^ k)

/-- Reduction modulo `q` of a rational number, well-behaved on `ℤ_(q)`. -/
noncomputable def qResidue (q : ℕ) (x : ℚ) : ZMod q :=
  (x.num : ZMod q) * (x.den : ZMod q)⁻¹

section QIntAPI

lemma isQInt_of_eq_div_int {q : ℕ} (hq : q.Prime) {x : ℚ} {a b : ℤ}
    (hx : x = (a : ℚ) / (b : ℚ)) (hb : ¬ (q : ℤ) ∣ b) : IsQInt q x := by
  intro hdvd
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  have hmul : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
    have hx' : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den]; exact hx
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hb0' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    field_simp [hden0, hb0'] at hx'
    linarith
  have hmulZ : x.num * b = a * (x.den : ℤ) := by exact_mod_cast hmul
  have hq_dvd_rhs : (q : ℤ) ∣ a * (x.den : ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) a
  have hq_dvd_lhs : (q : ℤ) ∣ x.num * b := hmulZ ▸ hq_dvd_rhs
  have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hprimeZ.dvd_or_dvd hq_dvd_lhs with hq_num | hq_b
  · have hq_num_nat : q ∣ x.num.natAbs := Int.natCast_dvd.mp hq_num
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have hq_dvd_one : q ∣ 1 := hcop ▸ Nat.dvd_gcd hq_num_nat hdvd
    exact hq.not_dvd_one hq_dvd_one
  · exact hb hq_b

lemma isQInt_intCast {q : ℕ} (hq : q.Prime) (a : ℤ) : IsQInt q (a : ℚ) := by
  unfold IsQInt
  simpa using hq.not_dvd_one

lemma isQInt_natCast {q : ℕ} (hq : q.Prime) (n : ℕ) : IsQInt q (n : ℚ) := by
  simpa using isQInt_intCast hq (n : ℤ)

lemma isQInt_zero {q : ℕ} (hq : q.Prime) : IsQInt q 0 := by
  simpa using isQInt_natCast hq 0

lemma isQInt_one {q : ℕ} (hq : q.Prime) : IsQInt q 1 := by
  simpa using isQInt_natCast hq 1

lemma isQInt_neg {q : ℕ} {x : ℚ} (hx : IsQInt q x) : IsQInt q (-x) := by
  simpa [IsQInt] using hx

lemma isQInt_add {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : IsQInt q x) (hy : IsQInt q y) :
    IsQInt q (x + y) := by
  refine isQInt_of_eq_div_int hq (a := x.num * y.den + y.num * x.den) (b := (x.den : ℤ) * y.den) ?_ ?_
  · have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  · intro hdvd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hprimeZ.dvd_or_dvd hdvd with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)

lemma isQInt_sub {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : IsQInt q x) (hy : IsQInt q y) :
    IsQInt q (x - y) := by
  rw [sub_eq_add_neg]
  exact isQInt_add hq hx (isQInt_neg hy)

lemma isQInt_mul {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : IsQInt q x) (hy : IsQInt q y) :
    IsQInt q (x * y) := by
  refine isQInt_of_eq_div_int hq (a := x.num * y.num) (b := (x.den : ℤ) * y.den) ?_ ?_
  · conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  · intro hdvd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hprimeZ.dvd_or_dvd hdvd with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)

lemma isQInt_pow {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : IsQInt q x) (n : ℕ) :
    IsQInt q (x ^ n) := by
  induction n with
  | zero => simpa using isQInt_one hq
  | succ n ih => rw [pow_succ]; exact isQInt_mul hq ih hx

lemma isQInt_sum {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsQInt q (f i)) : IsQInt q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQInt_zero hq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isQInt_add hq (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isQInt_prod {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsQInt q (f i)) : IsQInt q (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQInt_one hq
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isQInt_mul hq (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma qResidue_eq_of_eq_div_int {q : ℕ} (hq : q.Prime) {x : ℚ} {a b : ℤ}
    (hx : x = (a : ℚ) / (b : ℚ)) (hb : ¬ (q : ℤ) ∣ b) :
    qResidue q x = (a : ZMod q) * (b : ZMod q)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hxint : IsQInt q x := isQInt_of_eq_div_int hq hx hb
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero _)
  have hmul : x.num * b = a * (x.den : ℤ) := by
    have hx' : (x.num : ℚ) / (x.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den]; exact hx
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hb0' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    have hqeq : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (x.den : ℚ) := by
      field_simp [hden0, hb0'] at hx'
      linarith
    exact_mod_cast hqeq
  have hcast : (x.num : ZMod q) * (b : ZMod q) = (a : ZMod q) * (x.den : ZMod q) := by
    simpa using congrArg (Int.cast : ℤ → ZMod q) hmul
  have hden_ne : (x.den : ZMod q) ≠ 0 := by
    intro h
    exact hxint ((ZMod.natCast_eq_zero_iff x.den q).mp h)
  have hb_ne : (b : ZMod q) ≠ 0 := by
    intro h
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp h)
  unfold qResidue
  field_simp [hden_ne, hb_ne]
  rw [mul_comm (x.den : ZMod q) (a : ZMod q)]
  exact hcast

lemma qResidue_intCast {q : ℕ} (hq : q.Prime) (a : ℤ) : qResidue q (a : ℚ) = (a : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : ¬ (q : ℤ) ∣ (1 : ℤ) := by
    intro hd
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
  rw [qResidue_eq_of_eq_div_int hq (a := a) (b := 1) (by simp) h1]
  simp

lemma qResidue_natCast {q : ℕ} (hq : q.Prime) (n : ℕ) : qResidue q (n : ℚ) = (n : ZMod q) := by
  simpa using qResidue_intCast hq (n : ℤ)

lemma qResidue_zero {q : ℕ} (hq : q.Prime) : qResidue q 0 = 0 := by
  simpa using qResidue_natCast hq 0

lemma qResidue_one {q : ℕ} (hq : q.Prime) : qResidue q 1 = 1 := by
  simpa using qResidue_natCast hq 1

lemma qResidue_neg {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : IsQInt q x) :
    qResidue q (-x) = -qResidue q x := by
  have : Fact q.Prime := ⟨hq⟩
  have hden : ¬ (q : ℤ) ∣ (x.den : ℤ) := fun hd => hx (Int.natCast_dvd_natCast.mp hd)
  have hneg : -x = ((-x.num : ℤ) : ℚ) / ((x.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    ring
  rw [qResidue_eq_of_eq_div_int hq hneg hden]
  unfold qResidue
  push_cast
  ring

lemma qResidue_add {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : IsQInt q x) (hy : IsQInt q y) :
    qResidue q (x + y) = qResidue q x + qResidue q y := by
  have : Fact q.Prime := ⟨hq⟩
  have hden_ne_x : (x.den : ZMod q) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hden_ne_y : (y.den : ZMod q) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hden_xy : ¬ (q : ℤ) ∣ ((x.den : ℤ) * y.den) := by
    intro hdvd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hprimeZ.dvd_or_dvd hdvd with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)
  have hxy : x + y = (((x.num * y.den + y.num * x.den : ℤ) : ℚ)) / (((x.den : ℤ) * y.den : ℤ) : ℚ) := by
    have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hx0, hy0]
  rw [qResidue_eq_of_eq_div_int hq hxy hden_xy]
  unfold qResidue
  push_cast
  field_simp [hden_ne_x, hden_ne_y]

lemma qResidue_sub {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : IsQInt q x) (hy : IsQInt q y) :
    qResidue q (x - y) = qResidue q x - qResidue q y := by
  rw [sub_eq_add_neg, qResidue_add hq hx (isQInt_neg hy), qResidue_neg hq hy, sub_eq_add_neg]

lemma qResidue_mul {q : ℕ} (hq : q.Prime) {x y : ℚ} (hx : IsQInt q x) (hy : IsQInt q y) :
    qResidue q (x * y) = qResidue q x * qResidue q y := by
  have : Fact q.Prime := ⟨hq⟩
  have hden_xy : ¬ (q : ℤ) ∣ ((x.den : ℤ) * y.den) := by
    intro hdvd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hprimeZ.dvd_or_dvd hdvd with h1 | h2
    · exact hx (Int.natCast_dvd_natCast.mp h1)
    · exact hy (Int.natCast_dvd_natCast.mp h2)
  have hxy : x * y = (((x.num * y.num : ℤ) : ℚ)) / (((x.den : ℤ) * y.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  rw [qResidue_eq_of_eq_div_int hq hxy hden_xy]
  unfold qResidue
  push_cast
  ring

lemma qResidue_pow {q : ℕ} (hq : q.Prime) {x : ℚ} (hx : IsQInt q x) (n : ℕ) :
    qResidue q (x ^ n) = (qResidue q x) ^ n := by
  induction n with
  | zero => simp [qResidue_one hq]
  | succ n ih =>
    rw [pow_succ, pow_succ, qResidue_mul hq (isQInt_pow hq hx n) hx, ih]

lemma qResidue_sum {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsQInt q (f i)) :
    qResidue q (∑ i ∈ s, f i) = ∑ i ∈ s, qResidue q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qResidue_zero hq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [qResidue_add hq (hf a (Finset.mem_insert_self a s))
      (isQInt_sum hq s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma qResidue_prod {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsQInt q (f i)) :
    qResidue q (∏ i ∈ s, f i) = ∏ i ∈ s, qResidue q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qResidue_one hq]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [qResidue_mul hq (hf a (Finset.mem_insert_self a s))
      (isQInt_prod hq s f fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma isQInt_inv_of_qResidue_ne_zero {q : ℕ} (hq : q.Prime) {x : ℚ}
    (hr : qResidue q x ≠ 0) : IsQInt q x⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hnum_ne : (x.num : ZMod q) ≠ 0 := by
    intro h
    apply hr
    simp [qResidue, h]
  have hndvd : ¬ (q : ℤ) ∣ x.num := fun hd => hnum_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
  refine isQInt_of_eq_div_int hq (a := (x.den : ℤ)) (b := x.num) ?_ hndvd
  conv_lhs => rw [← Rat.num_div_den x]
  simp [inv_div]

lemma qResidue_inv_of_qResidue_ne_zero {q : ℕ} (hq : q.Prime) {x : ℚ}
    (hx : IsQInt q x) (hr : qResidue q x ≠ 0) : qResidue q x⁻¹ = (qResidue q x)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hinv : IsQInt q x⁻¹ := isQInt_inv_of_qResidue_ne_zero hq hr
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, qResidue_zero hq] at hr
    exact hr rfl
  have hmul : qResidue q x * qResidue q x⁻¹ = 1 := by
    rw [← qResidue_mul hq hx hinv, mul_inv_cancel₀ hx0, qResidue_one hq]
  exact eq_inv_of_mul_eq_one_right hmul

lemma isQInt_div_of_qResidue_ne_zero {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : IsQInt q x) (hr : qResidue q y ≠ 0) : IsQInt q (x / y) := by
  rw [div_eq_mul_inv]
  exact isQInt_mul hq hx (isQInt_inv_of_qResidue_ne_zero hq hr)

lemma qResidue_div_of_qResidue_ne_zero {q : ℕ} (hq : q.Prime) {x y : ℚ}
    (hx : IsQInt q x) (hy : IsQInt q y) (hr : qResidue q y ≠ 0) :
    qResidue q (x / y) = qResidue q x * (qResidue q y)⁻¹ := by
  rw [div_eq_mul_inv,
    qResidue_mul hq hx (isQInt_inv_of_qResidue_ne_zero hq hr),
    qResidue_inv_of_qResidue_ne_zero hq hy hr]

lemma qValGe_zero_iff {q : ℕ} {x : ℚ} : QValGe q 0 x ↔ IsQInt q x := by
  simp [QValGe]

lemma qValGe_zero {q : ℕ} (hq : q.Prime) (k : ℤ) : QValGe q k 0 := by
  simpa [QValGe] using isQInt_zero hq

lemma qValGe_mono {q : ℕ} (hq : q.Prime) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) {x : ℚ}
    (hx : QValGe q k₂ x) : QValGe q k₁ x := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have heq : x / (q : ℚ) ^ k₁ = (x / (q : ℚ) ^ k₂) * ((q : ℚ) ^ (k₂ - k₁).toNat) := by
    have hnat : ((k₂ - k₁).toNat : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
    rw [← zpow_natCast (q : ℚ) (k₂ - k₁).toNat, hnat]
    rw [div_mul_eq_mul_div]
    have h1 : k₁ = k₂ - (k₂ - k₁) := by omega
    conv_lhs => rw [h1]
    rw [zpow_sub₀ hq0, div_div_eq_mul_div]
  unfold QValGe
  rw [heq]
  exact isQInt_mul hq hx (isQInt_pow hq (isQInt_natCast hq q) _)

lemma qResidue_eq_zero_of_qValGe_lt {q : ℕ} (hq : q.Prime) {k₁ k₂ : ℤ} (hk : k₁ < k₂) {x : ℚ}
    (hx : QValGe q k₂ x) : qResidue q (x / (q : ℚ) ^ k₁) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpos : 0 < (k₂ - k₁).toNat := by omega
  have heq : x / (q : ℚ) ^ k₁ = (x / (q : ℚ) ^ k₂) * ((q : ℚ) ^ (k₂ - k₁).toNat) := by
    have hnat : ((k₂ - k₁).toNat : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast (q : ℚ) (k₂ - k₁).toNat, hnat]
    rw [div_mul_eq_mul_div]
    have h1 : k₁ = k₂ - (k₂ - k₁) := by omega
    conv_lhs => rw [h1]
    rw [zpow_sub₀ hq0, div_div_eq_mul_div]
  rw [heq, qResidue_mul hq hx (isQInt_pow hq (isQInt_natCast hq q) _),
    qResidue_pow hq (isQInt_natCast hq q), qResidue_natCast hq q]
  simp [zero_pow (Nat.ne_of_gt hpos)]

lemma qValGe_add {q : ℕ} (hq : q.Prime) {k : ℤ} {x y : ℚ}
    (hx : QValGe q k x) (hy : QValGe q k y) : QValGe q k (x + y) := by
  unfold QValGe
  rw [add_div]
  exact isQInt_add hq hx hy

lemma qValGe_sub {q : ℕ} (hq : q.Prime) {k : ℤ} {x y : ℚ}
    (hx : QValGe q k x) (hy : QValGe q k y) : QValGe q k (x - y) := by
  unfold QValGe
  rw [sub_div]
  exact isQInt_sub hq hx hy

lemma qValGe_neg {q : ℕ} {k : ℤ} {x : ℚ} (hx : QValGe q k x) : QValGe q k (-x) := by
  unfold QValGe
  rw [neg_div]
  exact isQInt_neg hx

lemma qValGe_mul {q : ℕ} (hq : q.Prime) {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : QValGe q k₁ x) (hy : QValGe q k₂ y) : QValGe q (k₁ + k₂) (x * y) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  unfold QValGe
  rw [zpow_add₀ hq0, mul_div_mul_comm]
  exact isQInt_mul hq hx hy

lemma qValGe_sum {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (k : ℤ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, QValGe q k (f i)) : QValGe q k (∑ i ∈ s, f i) := by
  unfold QValGe
  rw [Finset.sum_div]
  exact isQInt_sum hq s (fun i => f i / (q : ℚ) ^ k) hf

lemma qValGe_prod {q : ℕ} (hq : q.Prime) {ι : Type*} (s : Finset ι) (k : ι → ℤ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, QValGe q (k i) (f i)) :
    QValGe q (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [QValGe] using isQInt_one hq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact qValGe_mul hq (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma zpow_sum_rat {x : ℚ} (hx : x ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

lemma qResidue_mul_div_zpow {q : ℕ} (hq : q.Prime) {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : QValGe q k₁ x) (hy : QValGe q k₂ y) :
    qResidue q ((x * y) / (q : ℚ) ^ (k₁ + k₂)) =
      qResidue q (x / (q : ℚ) ^ k₁) * qResidue q (y / (q : ℚ) ^ k₂) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [zpow_add₀ hq0, mul_div_mul_comm, qResidue_mul hq hx hy]

lemma padicValRat_eq_zero_of_isQInt_of_qResidue_ne_zero {q : ℕ} (hq : q.Prime) {x : ℚ}
    (hx : IsQInt q x) (hr : qResidue q x ≠ 0) : x ≠ 0 ∧ padicValRat q x = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, qResidue_zero hq] at hr
    exact hr rfl
  have hnum_ndvd : ¬ (q : ℤ) ∣ x.num := by
    intro hd
    apply hr
    have h0 : (x.num : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simp [qResidue, h0]
  refine ⟨hx0, ?_⟩
  unfold padicValRat
  rw [padicValInt.eq_zero_of_not_dvd hnum_ndvd, padicValNat.eq_zero_of_not_dvd hx]
  simp

lemma padicValRat_eq_of_qValGe_of_qResidue_ne_zero {q : ℕ} (hq : q.Prime) {x : ℚ} {k : ℤ}
    (hx : QValGe q k x) (hr : qResidue q (x / (q : ℚ) ^ k) ≠ 0) :
    x ≠ 0 ∧ padicValRat q x = k := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpow0 : (q : ℚ) ^ k ≠ 0 := zpow_ne_zero k hq0
  obtain ⟨hy0, hval0⟩ := padicValRat_eq_zero_of_isQInt_of_qResidue_ne_zero hq hx hr
  have hx0 : x ≠ 0 := fun h => hy0 (by simp [h])
  refine ⟨hx0, ?_⟩
  have hmul : x = (q : ℚ) ^ k * (x / (q : ℚ) ^ k) := by
    field_simp [hpow0]
  rw [hmul, padicValRat.mul hpow0 hy0, padicValRat.zpow, padicValRat.self hq.one_lt, hval0]
  ring

lemma le_padicValRat_of_qValGe {q : ℕ} (hq : q.Prime) {x : ℚ} {k : ℤ}
    (hx0 : x ≠ 0) (hx : QValGe q k x) : k ≤ padicValRat q x := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpow0 : (q : ℚ) ^ k ≠ 0 := zpow_ne_zero k hq0
  have hy0 : x / (q : ℚ) ^ k ≠ 0 := div_ne_zero hx0 hpow0
  have hmul : x = (q : ℚ) ^ k * (x / (q : ℚ) ^ k) := by
    field_simp [hpow0]
  rw [hmul, padicValRat.mul hpow0 hy0, padicValRat.zpow, padicValRat.self hq.one_lt]
  have hy_nonneg : 0 ≤ padicValRat q (x / (q : ℚ) ^ k) := by
    unfold padicValRat
    rw [padicValNat.eq_zero_of_not_dvd hx]
    omega
  linarith

end QIntAPI

/-! ## 2. Prime Threshold `Q0 z d` Consequences -/

section PrimeThreshold

lemma prime_gt_Q0_seven_lt {q : ℕ} {z d : ℤ} (hq0 : Q0 z d < q) : 7 < q :=
  lt_of_le_of_lt (le_max_left _ _) hq0

lemma prime_gt_Q0_odd {q : ℕ} {z d : ℤ} (hq : q.Prime) (hq0 : Q0 z d < q) : Odd q :=
  hq.odd_of_ne_two (by have := prime_gt_Q0_seven_lt hq0; omega)

lemma not_dvd_of_natAbs_lt {q : ℕ} {m : ℤ} (hm : m ≠ 0) (h : m.natAbs < q) :
    ¬ (q : ℤ) ∣ m := by
  intro hd
  have hd_nat : q ∣ m.natAbs := Int.natCast_dvd.mp hd
  have hle : q ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd_nat
  omega

lemma prime_gt_Q0_not_dvd_d {q : ℕ} {z d : ℤ} (hd : d ≠ 0) (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ d :=
  not_dvd_of_natAbs_lt hd (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hq0)

lemma prime_gt_Q0_not_dvd_z {q : ℕ} {z d : ℤ} (hz : z ≠ 0) (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ z :=
  not_dvd_of_natAbs_lt hz
    (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq0)

lemma prime_gt_Q0_not_dvd_z_sub_one {q : ℕ} {z d : ℤ} (hz1 : z ≠ 1) (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ (z - 1) :=
  not_dvd_of_natAbs_lt (sub_ne_zero.mpr hz1)
    (lt_of_le_of_lt
      (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hq0)

lemma prime_gt_Q0_not_dvd_P0 {q : ℕ} {z d : ℤ} (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ P0 z :=
  not_dvd_of_natAbs_lt (P0_ne_zero z) (by unfold Q0 at hq0; omega)

lemma prime_gt_Q0_not_dvd_P1 {q : ℕ} {z d : ℤ} (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ P1 z :=
  not_dvd_of_natAbs_lt (P1_ne_zero z) (by unfold Q0 at hq0; omega)

lemma prime_gt_Q0_not_dvd_P2 {q : ℕ} {z d : ℤ} (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ P2 z :=
  not_dvd_of_natAbs_lt (P2_ne_zero z) (by unfold Q0 at hq0; omega)

lemma prime_gt_Q0_not_dvd_P3 {q : ℕ} {z d : ℤ} (hq0 : Q0 z d < q) :
    ¬ (q : ℤ) ∣ P3 z :=
  not_dvd_of_natAbs_lt (P3_ne_zero z) (by unfold Q0 at hq0; omega)

end PrimeThreshold

/-! ## 3. Lemma 3.2: `q`-adic Valuation of `Hpoly` -/

section Lemma32

/-- Integer rising factorial polynomial `∏_{j=0}^{n-1} (X + a + j)` in `ℤ[X]`. -/
noncomputable def pochPolyInt (a : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (a + (j : ℤ)))

lemma pochPolyInt_monic (a : ℤ) (n : ℕ) : (pochPolyInt a n).Monic := by
  unfold pochPolyInt
  exact Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _

lemma pochPolyInt_map_rat (a : ℤ) (n : ℕ) :
    (pochPolyInt a n).map (Int.castRingHom ℚ) = pochPoly (a : ℚ) n := by
  unfold pochPolyInt pochPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

lemma RqNumPoly_eq_map (q : ℕ) :
    RqNumPoly q = ((pochPolyInt (-(paramB q : ℤ)) (paramB q)) ^ 2).map (Int.castRingHom ℚ) := by
  unfold RqNumPoly
  rw [Polynomial.map_pow, pochPolyInt_map_rat]
  simp

lemma RqDenPoly_eq_map (q : ℕ) :
    RqDenPoly q = (pochPolyInt 0 (paramA q + 1)).map (Int.castRingHom ℚ) := by
  unfold RqDenPoly
  rw [pochPolyInt_map_rat]
  simp

lemma C_mul_divByMonic_rat (c : ℚ) (P D : Polynomial ℚ) (hD : D.Monic) :
    (Polynomial.C c * P) /ₘ D = Polynomial.C c * (P /ₘ D) := by
  have h1 : Polynomial.C c * (P %ₘ D) + D * (Polynomial.C c * (P /ₘ D)) = Polynomial.C c * P := by
    have h0 := Polynomial.modByMonic_add_div P D
    calc
      Polynomial.C c * (P %ₘ D) + D * (Polynomial.C c * (P /ₘ D))
          = Polynomial.C c * (P %ₘ D + D * (P /ₘ D)) := by ring
      _ = Polynomial.C c * P := by rw [h0]
  have hdeg : (Polynomial.C c * (P %ₘ D)).degree < D.degree := by
    by_cases hc : c = 0
    · simp [hc]
      exact lt_of_le_of_lt (bot_le) (Polynomial.degree_modByMonic_lt P hD)
    · rw [Polynomial.degree_C_mul hc]
      exact Polynomial.degree_modByMonic_lt P hD
  exact (Polynomial.div_modByMonic_unique (Polynomial.C c * (P /ₘ D))
    (Polynomial.C c * (P %ₘ D)) hD ⟨h1, hdeg⟩).1

lemma prime_dvd_factorial_iff {q n : ℕ} (hq : q.Prime) : q ∣ n.factorial ↔ q ≤ n := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.dvd_one]
    constructor
    · intro h; exact absurd h hq.ne_one
    · intro h; exact absurd h (by have := hq.two_le; omega)
  | succ n ih =>
    rw [Nat.factorial_succ, hq.dvd_mul, ih]
    constructor
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos n) h
      · omega
    · intro h
      rcases lt_or_eq_of_le h with hlt | rfl
      · exact Or.inr (by omega)
      · exact Or.inl dvd_rfl

lemma prime_dvd_choose_self {q k : ℕ} (hq : q.Prime) (hk0 : k ≠ 0) (hkq : k < q) :
    q ∣ q.choose k := by
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hkq)
  have hdvd : q ∣ q.choose k * k.factorial * (q - k).factorial := by
    rw [hmul]
    exact (prime_dvd_factorial_iff hq).mpr le_rfl
  rcases hq.dvd_mul.mp hdvd with h1 | h2
  · rcases hq.dvd_mul.mp h1 with hch | hkfac
    · exact hch
    · exfalso; have := (prime_dvd_factorial_iff hq).mp hkfac; omega
  · exfalso; have := (prime_dvd_factorial_iff hq).mp h2; omega

lemma quotPoly_X_pow_coeff_eq_scale_mul_int (q m r : ℕ) :
    ∃ c : ℤ, (quotPoly q (Polynomial.X ^ m)).coeff r = RqScale q * (c : ℚ) := by
  let numZ : Polynomial ℤ := Polynomial.X ^ m * (pochPolyInt (-(paramB q : ℤ)) (paramB q)) ^ 2
  let denZ : Polynomial ℤ := pochPolyInt 0 (paramA q + 1)
  have hden_monic : denZ.Monic := pochPolyInt_monic 0 (paramA q + 1)
  have hden_map : RqDenPoly q = denZ.map (Int.castRingHom ℚ) := RqDenPoly_eq_map q
  have hden_monic_rat : (RqDenPoly q).Monic := by
    rw [hden_map]
    exact hden_monic.map (Int.castRingHom ℚ)
  have hnum_map : Polynomial.X ^ m * RqNumPoly q = numZ.map (Int.castRingHom ℚ) := by
    simp [numZ, RqNumPoly_eq_map]
  have hdiv_map :
      (Polynomial.X ^ m * RqNumPoly q) /ₘ RqDenPoly q =
        (numZ /ₘ denZ).map (Int.castRingHom ℚ) := by
    rw [hnum_map, hden_map, Polynomial.map_divByMonic (Int.castRingHom ℚ) hden_monic]
  have hquot :
      quotPoly q (Polynomial.X ^ m) =
        Polynomial.C (RqScale q) * ((numZ /ₘ denZ).map (Int.castRingHom ℚ)) := by
    unfold quotPoly
    rw [mul_assoc, C_mul_divByMonic_rat _ _ _ hden_monic_rat, hdiv_map]
  refine ⟨(numZ /ₘ denZ).coeff r, ?_⟩
  rw [hquot, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  rfl

lemma prod_Icc_eq_factorial (n : ℕ) : ∏ x ∈ Finset.Icc 1 n, x = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih, Nat.factorial_succ, mul_comm]

lemma q_pow_four_dvd_factorial_four_mul {q : ℕ} (hq : q.Prime) :
    q ^ 4 ∣ (4 * q).factorial := by
  have hqpos : 0 < q := hq.pos
  have hsub : ({q, 2 * q, 3 * q, 4 * q} : Finset ℕ) ⊆ Finset.Icc 1 (4 * q) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Icc]
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hprod_dvd :
      ∏ x ∈ ({q, 2 * q, 3 * q, 4 * q} : Finset ℕ), x ∣ ∏ x ∈ Finset.Icc 1 (4 * q), x :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hfac : ∏ x ∈ Finset.Icc 1 (4 * q), x = (4 * q).factorial := prod_Icc_eq_factorial (4 * q)
  have h1 : q ≠ 2 * q := by omega
  have h2 : q ≠ 3 * q := by omega
  have h3 : q ≠ 4 * q := by omega
  have h4 : 2 * q ≠ 3 * q := by omega
  have h5 : 2 * q ≠ 4 * q := by omega
  have h6 : 3 * q ≠ 4 * q := by omega
  have hlhs : ∏ x ∈ ({q, 2 * q, 3 * q, 4 * q} : Finset ℕ), x = 24 * q ^ 4 := by
    simp [Finset.prod_insert, h1, h2, h3, h4, h5, h6]
    ring
  rw [hlhs, hfac] at hprod_dvd
  exact dvd_trans ⟨24, by ring⟩ hprod_dvd

lemma RqScale_qValGe_four {q : ℕ} (hq : q.Prime) : QValGe q 4 (RqScale q) := by
  obtain ⟨M, hM⟩ := q_pow_four_dvd_factorial_four_mul hq
  have hB_lt : paramB q < q := by
    unfold paramB
    have := hq.two_le
    omega
  have hndvd_B : ¬ q ∣ (paramB q).factorial := by
    rw [prime_dvd_factorial_iff hq]
    omega
  have hndvd_B2 : ¬ (q : ℤ) ∣ (((paramB q).factorial : ℤ) ^ 2) := by
    intro hd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hd1 : (q : ℤ) ∣ ((paramB q).factorial : ℤ) := hprimeZ.dvd_of_dvd_pow hd
    exact hndvd_B (Int.natCast_dvd_natCast.mp hd1)
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  unfold QValGe
  refine isQInt_of_eq_div_int hq (a := (M : ℤ)) (b := ((paramB q).factorial : ℤ) ^ 2) ?_ hndvd_B2
  unfold RqScale paramA
  rw [hM]
  push_cast
  have hq4 : (q : ℚ) ^ (4 : ℤ) = (q : ℚ) ^ (4 : ℕ) := by norm_cast
  rw [hq4]
  field_simp [hq0]

lemma Tr_isQInt {q : ℕ} (hq : q.Prime) {z : ℤ} (hz1 : z ≠ 1) (hndvd : ¬ (q : ℤ) ∣ (z - 1))
    (r : ℕ) : IsQInt q (Tr r (z : ℚ)) := by
  obtain ⟨m, hm⟩ := Tr_den_dvd r z hz1
  refine isQInt_of_eq_div_int hq (a := m) (b := (z - 1) ^ (r + 1)) ?_ ?_
  · rw [hm]; push_cast; rfl
  · intro hd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    exact hndvd (hprimeZ.dvd_of_dvd_pow hd)

/-- **Lemma 3.2** (integrality form): For every prime `q > Q0 z d` with `z ≠ 1`,
every entry of `Hpoly q z b d` lies in `q^4 ℤ_(q)`. -/
theorem Hpoly_entry_qValGe_four {q : ℕ} {z b d : ℤ} (hz1 : z ≠ 1)
    (hq : q.Prime) (hq0 : Q0 z d < q) (i j : Fin (paramC q)) :
    QValGe q 4 ((Hpoly q z b d) i j) := by
  have hndvd : ¬ (q : ℤ) ∣ (z - 1) := prime_gt_Q0_not_dvd_z_sub_one hz1 hq0
  have hscale : QValGe q 4 (RqScale q) := RqScale_qValGe_four hq
  unfold Hpoly LqPoly
  dsimp only
  apply qValGe_sub hq
  · have h1 : QValGe q 0 (-(b : ℚ)) := qValGe_zero_iff.mpr (isQInt_neg (isQInt_intCast hq b))
    have h2 : QValGe q 4 (∑ r ∈ Finset.range ((quotPoly q (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))).natDegree + 1),
        (quotPoly q (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))).coeff r * Tr r (z : ℚ)) := by
      refine qValGe_sum hq _ 4 _ fun r _ => ?_
      obtain ⟨c, hc⟩ := quotPoly_X_pow_coeff_eq_scale_mul_int q ((i : ℕ) + (j : ℕ)) r
      rw [hc, mul_assoc]
      have hct : QValGe q 0 ((c : ℚ) * Tr r (z : ℚ)) :=
        qValGe_zero_iff.mpr (isQInt_mul hq (isQInt_intCast hq c) (Tr_isQInt hq hz1 hndvd r))
      simpa using qValGe_mul hq hscale hct
    simpa using qValGe_mul hq h1 h2
  · have h1 : QValGe q 0 (d : ℚ) := qValGe_zero_iff.mpr (isQInt_intCast hq d)
    have h2 : QValGe q 4 (∑ r ∈ Finset.Icc 1 (quotPoly q (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))).natDegree,
        (r : ℚ) * (quotPoly q (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))).coeff r * Tr (r - 1) (z : ℚ)) := by
      refine qValGe_sum hq _ 4 _ fun r _ => ?_
      obtain ⟨c, hc⟩ := quotPoly_X_pow_coeff_eq_scale_mul_int q ((i : ℕ) + (j : ℕ)) r
      rw [hc]
      have heq : (r : ℚ) * (RqScale q * (c : ℚ)) * Tr (r - 1) (z : ℚ) =
          RqScale q * ((r : ℚ) * (c : ℚ) * Tr (r - 1) (z : ℚ)) := by ring
      rw [heq]
      have hct : QValGe q 0 ((r : ℚ) * (c : ℚ) * Tr (r - 1) (z : ℚ)) :=
        qValGe_zero_iff.mpr (isQInt_mul hq (isQInt_mul hq (isQInt_natCast hq r) (isQInt_intCast hq c))
          (Tr_isQInt hq hz1 hndvd (r - 1)))
      simpa using qValGe_mul hq hscale hct
    simpa using qValGe_mul hq h1 h2

/-- **Lemma 3.2** (valuation form): Every nonzero entry of `Hpoly q z b d` has `q`-adic valuation `≥ 4`. -/
theorem Hpoly_entry_padicVal_ge_four {q : ℕ} {z b d : ℤ} (hz1 : z ≠ 1)
    (hq : q.Prime) (hq0 : Q0 z d < q) (i j : Fin (paramC q))
    (hne : (Hpoly q z b d) i j ≠ 0) :
    (4 : ℤ) ≤ padicValRat q ((Hpoly q z b d) i j) :=
  le_padicValRat_of_qValGe hq hne (Hpoly_entry_qValGe_four hz1 hq hq0 i j)

end Lemma32

/-! ## 4. Lucas's Theorem and Lemma 3.3: `q`-adic Expansions of Pole Weights -/

section Lemma33

/-- Lucas's theorem in `ZMod q` for a single base-`q` digit split:
`choose (a * q + b) (c * q + d) ≡ choose a c * choose b d (mod q)` for `b, d < q`. -/
lemma lucas_zmod {q : ℕ} (hq : q.Prime) (a b c d : ℕ) (hb : b < q) (hd : d < q) :
    (((a * q + b).choose (c * q + d) : ℕ) : ZMod q) =
      ((a.choose c : ℕ) : ZMod q) * ((b.choose d : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hpoly :
      ((1 + Polynomial.X : Polynomial (ZMod q)) ^ (a * q + b)) =
        ((1 + Polynomial.X ^ q : Polynomial (ZMod q)) ^ a) *
          ((1 + Polynomial.X : Polynomial (ZMod q)) ^ b) := by
    rw [pow_add, pow_mul', add_pow_char (1 : Polynomial (ZMod q)) Polynomial.X q, one_pow]
  have hcoeff := congrArg (fun P => P.coeff (c * q + d)) hpoly
  have hcoeff_pow_X : ∀ n j : ℕ, ((1 + Polynomial.X : Polynomial (ZMod q)) ^ n).coeff j =
      ((n.choose j : ℕ) : ZMod q) := by
    intro n j
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    simp only [one_pow, mul_one, Polynomial.coeff_X_pow_mul']
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      split_ifs with hle
      · rw [Polynomial.coeff_natCast_ite]
        simp [show j - k ≠ 0 by omega]
      · rfl
    · intro hmem
      simp only [Finset.mem_range, not_lt] at hmem
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have hlhs := hcoeff_pow_X (a * q + b) (c * q + d)
  have hcoeff_b := hcoeff_pow_X b
  have hcoeff_a : ∀ i : ℕ, ((1 + Polynomial.X ^ q : Polynomial (ZMod q)) ^ a).coeff i =
      if q ∣ i then ((a.choose (i / q) : ℕ) : ZMod q) else 0 := by
    intro i
    rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
    simp only [one_pow, mul_one, ← pow_mul, Polynomial.coeff_X_pow_mul']
    by_cases hdiv : q ∣ i
    · rcases hdiv with ⟨m, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨m, rfl⟩ h), Nat.mul_div_cancel_left m hq.pos]
      rw [Finset.sum_eq_single m]
      · simp [mul_comm q m]
      · intro k _ hk
        split_ifs with hle
        · rw [Polynomial.coeff_natCast_ite]
          have hne : q * m - q * k ≠ 0 := by
            intro h0
            have heq : q * k = q * m := by omega
            exact hk (Nat.eq_of_mul_eq_mul_left hq.pos heq)
          simp [hne]
        · rfl
      · intro hmem
        simp only [Finset.mem_range, not_lt] at hmem
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdiv)]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hle
      · rw [Polynomial.coeff_natCast_ite]
        have hne : i - q * k ≠ 0 := by
          intro h0; exact hdiv ⟨k, by omega⟩
        simp [hne]
      · rfl
  rw [hlhs, Polynomial.coeff_mul] at hcoeff
  rw [hcoeff]
  rw [Finset.sum_eq_single (c * q, d)]
  · rw [hcoeff_a (c * q), ite_eq_left_iff.mpr (fun h => absurd ⟨c, mul_comm c q⟩ h),
      Nat.mul_div_cancel c hq.pos, hcoeff_b d]
  · intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    rw [hcoeff_a p.1, hcoeff_b p.2]
    by_cases hdiv : q ∣ p.1
    · rcases hdiv with ⟨m, hm⟩
      have hp2_gt : b < p.2 := by
        by_contra hle
        have hle' : p.2 ≤ b := by omega
        have hp2_lt : p.2 < q := lt_of_le_of_lt hle' hb
        have hmod : (c * q + d) % q = d := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]
        have hmod2 : (p.1 + p.2) % q = p.2 := by
          rw [hm, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp2_lt]
        have hp2_eq : p.2 = d := by rw [← hmod2, hp, hmod]
        have hp1_eq : p.1 = c * q := by omega
        exact hne (Prod.ext hp1_eq hp2_eq)
      rw [Nat.choose_eq_zero_of_lt hp2_gt]
      simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdiv), zero_mul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

lemma choose_q_sub_one_zmod {q : ℕ} (hq : q.Prime) (j : ℕ) (hj : j < q) :
    (((q - 1).choose j : ℕ) : ZMod q) = (-1 : ZMod q) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < q := by omega
    have hq_eq : q - 1 + 1 = q := by have := hq.pos; omega
    have hzero : ((q.choose (j + 1) : ℕ) : ZMod q) = 0 := by
      have hdvd : q ∣ q.choose (j + 1) := prime_dvd_choose_self hq (Nat.succ_ne_zero j) hj
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hrec_nat : q.choose (j + 1) = (q - 1).choose j + (q - 1).choose (j + 1) := by
      conv_lhs => rw [← hq_eq]
      exact Nat.choose_succ_succ (q - 1) j
    have hrec : ((q.choose (j + 1) : ℕ) : ZMod q) =
        (((q - 1).choose j : ℕ) : ZMod q) + (((q - 1).choose (j + 1) : ℕ) : ZMod q) := by
      rw [hrec_nat]
      push_cast
      rfl
    rw [hzero, ih hj'] at hrec
    have : (((q - 1).choose (j + 1) : ℕ) : ZMod q) = -((-1 : ZMod q) ^ j) := by
      linear_combination -hrec
    rw [this, pow_succ]
    ring

lemma hm_isQInt {q : ℕ} (hq : q.Prime) {z : ℤ} (hz : z ≠ 0) (hq0 : Q0 z d < q)
    {m : ℕ} (hm_le : m ≤ 4) : IsQInt q (hm m (z : ℚ)) := by
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hndvd_z : ¬ (q : ℤ) ∣ z := prime_gt_Q0_not_dvd_z hz hq0
  have hz_inv : IsQInt q ((z : ℚ)⁻¹) := by
    refine isQInt_of_eq_div_int hq (a := 1) (b := z) (by simp [one_div]) hndvd_z
  unfold hm harm2
  refine isQInt_sum hq _ _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hj_lt : j < q := by omega
  have hndvd_j : ¬ (q : ℤ) ∣ ((j : ℤ) ^ 2) := by
    intro hd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hd1 : q ∣ j := Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd)
    have hle : q ≤ j := Nat.le_of_dvd (by omega) hd1
    omega
  rw [div_eq_mul_inv]
  refine isQInt_mul hq (isQInt_pow hq hz_inv j) ?_
  exact isQInt_of_eq_div_int hq (a := 1) (b := (j : ℤ) ^ 2) (by push_cast; simp [one_div]) hndvd_j

lemma harm1_isQInt_of_lt {q : ℕ} (hq : q.Prime) {z d : ℤ} (hz : z ≠ 0) (hq0 : Q0 z d < q)
    {r : ℕ} (hr : r < q) : IsQInt q (harm1 r (z : ℚ)⁻¹) := by
  have hndvd_z : ¬ (q : ℤ) ∣ z := prime_gt_Q0_not_dvd_z hz hq0
  have hz_inv : IsQInt q ((z : ℚ)⁻¹) :=
    isQInt_of_eq_div_int hq (a := 1) (b := z) (by simp [one_div]) hndvd_z
  unfold harm1
  refine isQInt_sum hq _ _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hndvd_j : ¬ (q : ℤ) ∣ (j : ℤ) := by
    intro hd
    have hle : q ≤ j := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
    omega
  rw [div_eq_mul_inv]
  exact isQInt_mul hq (isQInt_pow hq hz_inv j)
    (isQInt_of_eq_div_int hq (a := 1) (b := (j : ℤ)) (by simp [one_div]) hndvd_j)

lemma harm2_isQInt_of_lt {q : ℕ} (hq : q.Prime) {z d : ℤ} (hz : z ≠ 0) (hq0 : Q0 z d < q)
    {r : ℕ} (hr : r < q) : IsQInt q (harm2 r (z : ℚ)⁻¹) := by
  have hndvd_z : ¬ (q : ℤ) ∣ z := prime_gt_Q0_not_dvd_z hz hq0
  have hz_inv : IsQInt q ((z : ℚ)⁻¹) :=
    isQInt_of_eq_div_int hq (a := 1) (b := z) (by simp [one_div]) hndvd_z
  unfold harm2
  refine isQInt_sum hq _ _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hndvd_j : ¬ (q : ℤ) ∣ ((j : ℤ) ^ 2) := by
    intro hd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hd1 : q ∣ j := Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd)
    have hle : q ≤ j := Nat.le_of_dvd (by omega) hd1
    omega
  rw [div_eq_mul_inv]
  exact isQInt_mul hq (isQInt_pow hq hz_inv j)
    (isQInt_of_eq_div_int hq (a := 1) (b := (j : ℤ) ^ 2) (by push_cast; simp [one_div]) hndvd_j)

lemma harm1_qValGe_neg_one {q : ℕ} (hq : q.Prime) {z d : ℤ} (hz : z ≠ 0) (hq0 : Q0 z d < q)
    {k : ℕ} (hk : k ≤ 4 * q) : QValGe q (-1) (harm1 k (z : ℚ)⁻¹) := by
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hndvd_z : ¬ (q : ℤ) ∣ z := prime_gt_Q0_not_dvd_z hz hq0
  have hz_inv : IsQInt q ((z : ℚ)⁻¹) :=
    isQInt_of_eq_div_int hq (a := 1) (b := z) (by simp [one_div]) hndvd_z
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  unfold harm1
  refine qValGe_sum hq _ (-1) _ fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  unfold QValGe
  have hdiv : ((z : ℚ)⁻¹ ^ j / (j : ℚ)) / (q : ℚ) ^ (-1 : ℤ) =
      (z : ℚ)⁻¹ ^ j * ((q : ℚ) / (j : ℚ)) := by
    rw [zpow_neg_one, div_inv_eq_mul]
    ring
  rw [hdiv]
  refine isQInt_mul hq (isQInt_pow hq hz_inv j) ?_
  by_cases hdiv_j : q ∣ j
  · rcases hdiv_j with ⟨ℓ, rfl⟩
    have hℓ_pos : 1 ≤ ℓ := by nlinarith
    have hℓ_le : ℓ ≤ 4 := by nlinarith
    have hndvd_ℓ : ¬ (q : ℤ) ∣ (ℓ : ℤ) := by
      intro hd
      have hle : q ≤ ℓ := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hd)
      omega
    refine isQInt_of_eq_div_int hq (a := 1) (b := (ℓ : ℤ)) ?_ hndvd_ℓ
    push_cast
    field_simp [hq0']
  · have hndvd_j : ¬ (q : ℤ) ∣ (j : ℤ) := fun hd => hdiv_j (Int.natCast_dvd_natCast.mp hd)
    exact isQInt_of_eq_div_int hq (a := (q : ℤ)) (b := (j : ℤ)) (by push_cast; rfl) hndvd_j

lemma harm2_qValGe_neg_two_and_residue {q : ℕ} (hq : q.Prime) {z d : ℤ} (hz : z ≠ 0)
    (hq0 : Q0 z d < q) {m r : ℕ} (hm_le : m ≤ 4) (hr : r < q) (hkr : m * q + r ≤ 4 * q) :
    QValGe q (-2) (harm2 (m * q + r) (z : ℚ)⁻¹) ∧
      qResidue q (harm2 (m * q + r) (z : ℚ)⁻¹ / (q : ℚ) ^ (-2 : ℤ)) =
        qResidue q (hm m (z : ℚ)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hndvd_z : ¬ (q : ℤ) ∣ z := prime_gt_Q0_not_dvd_z hz hq0
  have hz_inv : IsQInt q ((z : ℚ)⁻¹) :=
    isQInt_of_eq_div_int hq (a := 1) (b := z) (by simp [one_div]) hndvd_z
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hterm_int : ∀ j ∈ Finset.Icc 1 (m * q + r),
      IsQInt q (((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) / (q : ℚ) ^ (-2 : ℤ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hrew : ((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) / (q : ℚ) ^ (-2 : ℤ) =
        (z : ℚ)⁻¹ ^ j * ((q : ℚ) ^ 2 / (j : ℚ) ^ 2) := by
      have : (q : ℚ) ^ (-2 : ℤ) = ((q : ℚ) ^ (2 : ℕ))⁻¹ := by norm_cast
      rw [this, div_inv_eq_mul]
      ring
    rw [hrew]
    refine isQInt_mul hq (isQInt_pow hq hz_inv j) ?_
    by_cases hdiv_j : q ∣ j
    · rcases hdiv_j with ⟨ℓ, rfl⟩
      have hℓ_pos : 1 ≤ ℓ := by nlinarith
      have hℓ_le : ℓ ≤ 4 := by nlinarith
      have hndvd_ℓ2 : ¬ (q : ℤ) ∣ ((ℓ : ℤ) ^ 2) := by
        intro hd
        have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        have hd1 : q ∣ ℓ := Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd)
        have hle : q ≤ ℓ := Nat.le_of_dvd (by omega) hd1
        omega
      refine isQInt_of_eq_div_int hq (a := 1) (b := (ℓ : ℤ) ^ 2) ?_ hndvd_ℓ2
      push_cast
      field_simp [hq0']
    · have hndvd_j2 : ¬ (q : ℤ) ∣ ((j : ℤ) ^ 2) := by
        intro hd
        have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        exact hdiv_j (Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd))
      exact isQInt_of_eq_div_int hq (a := (q : ℤ) ^ 2) (b := (j : ℤ) ^ 2) (by push_cast; rfl) hndvd_j2
  have hval : QValGe q (-2) (harm2 (m * q + r) (z : ℚ)⁻¹) := by
    unfold QValGe harm2
    rw [Finset.sum_div]
    exact isQInt_sum hq _ _ hterm_int
  refine ⟨hval, ?_⟩
  unfold harm2
  rw [Finset.sum_div, qResidue_sum hq _ _ hterm_int]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m * q + r)) (fun j => q ∣ j)]
  have hnondiv_zero :
      ∑ j ∈ (Finset.Icc 1 (m * q + r)).filter (fun j => ¬ q ∣ j),
        qResidue q (((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) / (q : ℚ) ^ (-2 : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hrew : ((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) / (q : ℚ) ^ (-2 : ℤ) =
        ((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) * (q : ℚ) ^ (2 : ℕ) := by
      have : (q : ℚ) ^ (-2 : ℤ) = ((q : ℚ) ^ (2 : ℕ))⁻¹ := by norm_cast
      rw [this, div_inv_eq_mul]
    have hndvd_j2 : ¬ (q : ℤ) ∣ ((j : ℤ) ^ 2) := by
      intro hd
      have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      exact hj.2 (Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd))
    have hterm0 : IsQInt q ((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) := by
      rw [div_eq_mul_inv]
      exact isQInt_mul hq (isQInt_pow hq hz_inv j)
        (isQInt_of_eq_div_int hq (a := 1) (b := (j : ℤ) ^ 2) (by push_cast; simp [one_div]) hndvd_j2)
    rw [hrew, qResidue_mul hq hterm0 (isQInt_pow hq (isQInt_natCast hq q) 2),
      qResidue_pow hq (isQInt_natCast hq q) 2, qResidue_natCast hq q]
    simp
  rw [hnondiv_zero, add_zero]
  -- Biject `{j ∈ Icc 1 (m*q+r) | q ∣ j}` with `Icc 1 m` via `ℓ ↦ ℓ * q`
  have hbij :
      ∑ j ∈ (Finset.Icc 1 (m * q + r)).filter (fun j => q ∣ j),
        qResidue q (((z : ℚ)⁻¹ ^ j / (j : ℚ) ^ 2) / (q : ℚ) ^ (-2 : ℤ)) =
      ∑ ℓ ∈ Finset.Icc 1 m,
        qResidue q (((z : ℚ)⁻¹ ^ (ℓ * q) / (ℓ * q : ℚ) ^ 2) / (q : ℚ) ^ (-2 : ℤ)) := by
    symm
    refine Finset.sum_nbij (fun ℓ => ℓ * q) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨ℓ, mul_comm ℓ q⟩⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hq.pos hab
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
      rcases hj.2 with ⟨ℓ, rfl⟩
      refine ⟨ℓ, ?_, mul_comm ℓ q⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨by nlinarith, ?_⟩
      by_contra hgt
      have hgt' : m + 1 ≤ ℓ := by omega
      have : (m + 1) * q ≤ ℓ * q := Nat.mul_le_mul_right q hgt'
      nlinarith
    · intro ℓ _
      push_cast
      rfl
  rw [hbij]
  unfold hm harm2
  rw [qResidue_sum hq _ _ (fun ℓ hℓ => by
    rw [Finset.mem_Icc] at hℓ
    have hndvd_ℓ2 : ¬ (q : ℤ) ∣ ((ℓ : ℤ) ^ 2) := by
      intro hd
      have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hd1 : q ∣ ℓ := Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd)
      have hle : q ≤ ℓ := Nat.le_of_dvd (by omega) hd1
      omega
    rw [div_eq_mul_inv]
    exact isQInt_mul hq (isQInt_pow hq hz_inv ℓ)
      (isQInt_of_eq_div_int hq (a := 1) (b := (ℓ : ℤ) ^ 2) (by push_cast; simp [one_div]) hndvd_ℓ2))]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [Finset.mem_Icc] at hℓ
  have hndvd_ℓ2 : ¬ (q : ℤ) ∣ ((ℓ : ℤ) ^ 2) := by
    intro hd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hd1 : q ∣ ℓ := Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd)
    have hle : q ≤ ℓ := Nat.le_of_dvd (by omega) hd1
    omega
  have hinv_ℓ2 : IsQInt q (((ℓ : ℚ) ^ 2)⁻¹) :=
    isQInt_of_eq_div_int hq (a := 1) (b := (ℓ : ℤ) ^ 2) (by push_cast; simp [one_div]) hndvd_ℓ2
  have hsimp : (((z : ℚ)⁻¹ ^ (ℓ * q) / ((ℓ : ℚ) * (q : ℚ)) ^ 2) / (q : ℚ) ^ (-2 : ℤ)) =
      ((z : ℚ)⁻¹ ^ q) ^ ℓ * ((ℓ : ℚ) ^ 2)⁻¹ := by
    have : (q : ℚ) ^ (-2 : ℤ) = ((q : ℚ) ^ (2 : ℕ))⁻¹ := by norm_cast
    rw [this, div_inv_eq_mul, ← pow_mul, mul_comm q ℓ]
    field_simp [hq0']
  rw [hsimp, div_eq_mul_inv,
    qResidue_mul hq (isQInt_pow hq (isQInt_pow hq hz_inv q) ℓ) hinv_ℓ2,
    qResidue_mul hq (isQInt_pow hq hz_inv ℓ) hinv_ℓ2,
    qResidue_pow hq (isQInt_pow hq hz_inv q) ℓ,
    qResidue_pow hq hz_inv q,
    qResidue_pow hq hz_inv ℓ,
    ZMod.pow_card]

lemma harmFactor_qValGe_neg_two_and_residue {q : ℕ} (hq : q.Prime) {z a b d : ℤ}
    (hz : z ≠ 0) (hq0 : Q0 z d < q) {m r : ℕ} (hm_le : m ≤ 4) (hr : r < q)
    (hkr : m * q + r ≤ 4 * q) :
    QValGe q (-2) (-(a : ℚ) + (b : ℚ) * harm1 (m * q + r) (z : ℚ)⁻¹ -
        (d : ℚ) * harm2 (m * q + r) (z : ℚ)⁻¹) ∧
      qResidue q ((-(a : ℚ) + (b : ℚ) * harm1 (m * q + r) (z : ℚ)⁻¹ -
          (d : ℚ) * harm2 (m * q + r) (z : ℚ)⁻¹) / (q : ℚ) ^ (-2 : ℤ)) =
        -(d : ZMod q) * qResidue q (hm m (z : ℚ)) := by
  have ha0 : QValGe q 0 (-(a : ℚ)) := qValGe_zero_iff.mpr (isQInt_neg (isQInt_intCast hq a))
  have ha2 : QValGe q (-2) (-(a : ℚ)) := qValGe_mono hq (by omega) ha0
  have hb1 : QValGe q (-1) ((b : ℚ) * harm1 (m * q + r) (z : ℚ)⁻¹) := by
    have h0 : QValGe q 0 (b : ℚ) := qValGe_zero_iff.mpr (isQInt_intCast hq b)
    simpa using qValGe_mul hq h0 (harm1_qValGe_neg_one hq hz hq0 hkr)
  have hb2 : QValGe q (-2) ((b : ℚ) * harm1 (m * q + r) (z : ℚ)⁻¹) :=
    qValGe_mono hq (by omega) hb1
  obtain ⟨hh2, hres2⟩ := harm2_qValGe_neg_two_and_residue hq hz hq0 hm_le hr hkr
  have hd2 : QValGe q (-2) ((d : ℚ) * harm2 (m * q + r) (z : ℚ)⁻¹) := by
    have h0 : QValGe q 0 (d : ℚ) := qValGe_zero_iff.mpr (isQInt_intCast hq d)
    simpa using qValGe_mul hq h0 hh2
  refine ⟨qValGe_sub hq (qValGe_add hq ha2 hb2) hd2, ?_⟩
  rw [sub_div, add_div, qResidue_sub hq (isQInt_add hq ha2 hb2) hd2,
    qResidue_add hq ha2 hb2,
    qResidue_eq_zero_of_qValGe_lt hq (k₁ := -2) (k₂ := 0) (by omega) ha0,
    qResidue_eq_zero_of_qValGe_lt hq (k₁ := -2) (k₂ := -1) (by omega) hb1,
    zero_add, zero_sub]
  have hd_eq : ((d : ℚ) * harm2 (m * q + r) (z : ℚ)⁻¹) / (q : ℚ) ^ (-2 : ℤ) =
      (d : ℚ) * (harm2 (m * q + r) (z : ℚ)⁻¹ / (q : ℚ) ^ (-2 : ℤ)) := by ring
  rw [hd_eq, qResidue_mul hq (isQInt_intCast hq d) hh2, qResidue_intCast hq d, hres2]
  ring

/-- Unit `u_r` from Lemma 3.3(2) in `ZMod q` for `1 ≤ r ≤ B`. -/
noncomputable def uR (q : ℕ) (z d : ℤ) (r : ℕ) : ZMod q :=
  (4 : ZMod q) * (d : ZMod q) * (r : ZMod q)⁻¹ * (z : ZMod q) ^ r *
    ((((r + paramB q).choose (paramB q) : ℕ) : ZMod q) ^ 2)

lemma uR_ne_zero {q : ℕ} (hq : q.Prime) {z d : ℤ} (hz : z ≠ 0) (hd : d ≠ 0) (hq0 : Q0 z d < q)
    {r : ℕ} (hr1 : 1 ≤ r) (hrB : r ≤ paramB q) : uR q z d r ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have h4 : (4 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hd_ne : (d : ZMod q) ≠ 0 := fun h =>
    prime_gt_Q0_not_dvd_d hd hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h)
  have hz_ne : (z : ZMod q) ≠ 0 := fun h =>
    prime_gt_Q0_not_dvd_z hz hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h)
  have hr_ne : (r : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hch_ne : (((r + paramB q).choose (paramB q) : ℕ) : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ (r + paramB q).choose (paramB q) := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (paramB q) r)
    have hdvd_fac : q ∣ (r + paramB q).factorial := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    rw [prime_dvd_factorial_iff hq] at hdvd_fac
    omega
  unfold uR
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hd_ne) (inv_ne_zero hr_ne))
    (pow_ne_zero r hz_ne)) (pow_ne_zero 2 hch_ne)

/-- The `m`-independent unit `γ_r` from Lemma 3.3(3) in `ZMod q` for `B + 1 ≤ r ≤ q - 1`. -/
noncomputable def gammaR (q r : ℕ) : ZMod q :=
  let B := paramB q
  let s := r + B - q
  (((s.factorial : ℕ) : ZMod q) * (-1 : ZMod q) ^ (B - 1 - s) *
      (((B - 1 - s).factorial : ℕ) : ZMod q)) * (((B.factorial : ℕ) : ZMod q)⁻¹)

lemma gammaR_ne_zero {q r : ℕ} (hq : q.Prime) (hodd : Odd q) (hr1 : paramB q + 1 ≤ r)
    (hr2 : r ≤ q - 1) : gammaR q r ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hs_lt : r + paramB q - q < paramB q := by omega
  have hB_lt : paramB q < q := by omega
  have hfac_ne : ∀ n < q, ((n.factorial : ℕ) : ZMod q) ≠ 0 := by
    intro n hn h
    have hdvd : q ∣ n.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h
    rw [prime_dvd_factorial_iff hq] at hdvd
    omega
  unfold gammaR
  dsimp only
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hfac_ne _ (by omega)) (pow_ne_zero _ (by simp)))
    (hfac_ne _ (by omega))) (inv_ne_zero (hfac_ne _ hB_lt))

/-- Unit `ũ_r` from Lemma 3.3(3) in `ZMod q` for `B + 1 ≤ r ≤ q - 1`. -/
noncomputable def uTildeR (q : ℕ) (z d : ℤ) (r : ℕ) : ZMod q :=
  (4 : ZMod q) * (d : ZMod q) * (r : ZMod q)⁻¹ * (z : ZMod q) ^ r * (gammaR q r) ^ 2

lemma uTildeR_ne_zero {q : ℕ} (hq : q.Prime) {z d : ℤ} (hz : z ≠ 0) (hd : d ≠ 0)
    (hq0 : Q0 z d < q) {r : ℕ} (hr1 : paramB q + 1 ≤ r) (hr2 : r ≤ q - 1) :
    uTildeR q z d r ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have h4 : (4 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 4 := (ZMod.natCast_eq_zero_iff 4 q).mp h
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hd_ne : (d : ZMod q) ≠ 0 := fun h =>
    prime_gt_Q0_not_dvd_d hd hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h)
  have hz_ne : (z : ZMod q) ≠ 0 := fun h =>
    prime_gt_Q0_not_dvd_z hz hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h)
  have hr_ne : (r : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold uTildeR
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 hd_ne) (inv_ne_zero hr_ne))
    (pow_ne_zero r hz_ne)) (pow_ne_zero 2 (gammaR_ne_zero hq hodd hr1 hr2))

/-- Congruence for `choose (4q) (m*q + r) / q` for `1 ≤ r < q` and `m ≤ 3`. -/
lemma choose_four_q_div_q {q m r : ℕ} (hq : q.Prime) (h7 : 7 < q) (hr1 : 1 ≤ r) (hr2 : r < q) :
    QValGe q 1 (((4 * q).choose (m * q + r) : ℕ) : ℚ) ∧
      qResidue q ((((4 * q).choose (m * q + r) : ℕ) : ℚ) / (q : ℚ) ^ (1 : ℤ)) =
        (4 : ZMod q) * ((3 : ℕ).choose m : ZMod q) * (-1 : ZMod q) ^ (r - 1) * (r : ZMod q)⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hmqr_pos : 0 < m * q + r := by omega
  have hmul : (m * q + r) * (4 * q).choose (m * q + r) =
      (4 * q) * (4 * q - 1).choose (m * q + r - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (4 * q - 1) (m * q + r - 1)
    have hA : 4 * q - 1 + 1 = 4 * q := by omega
    have hk : m * q + r - 1 + 1 = m * q + r := by omega
    rw [hA, hk] at h1
    linarith
  have hdiv_eq :
      ((((4 * q).choose (m * q + r) : ℕ) : ℚ) / (q : ℚ) ^ (1 : ℤ)) =
        ((4 * ((4 * q - 1).choose (m * q + r - 1) : ℤ) : ℤ) : ℚ) / (((m * q + r : ℕ) : ℤ) : ℚ) := by
    have hmulQ : ((m * q + r : ℕ) : ℚ) * (((4 * q).choose (m * q + r) : ℕ) : ℚ) =
        (4 : ℚ) * (q : ℚ) * (((4 * q - 1).choose (m * q + r - 1) : ℕ) : ℚ) := by
      exact_mod_cast hmul
    have hmqr_ne : ((m * q + r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [zpow_one]
    push_cast at hmulQ ⊢
    field_simp [hq0, hmqr_ne]
    linarith
  have hndvd_mqr : ¬ (q : ℤ) ∣ ((m * q + r : ℕ) : ℤ) := by
    intro hd
    have hd_nat : q ∣ m * q + r := Int.natCast_dvd_natCast.mp hd
    have hd_r : q ∣ r := (Nat.dvd_add_right ⟨m, mul_comm m q⟩).mp hd_nat
    have := Nat.le_of_dvd (by omega) hd_r
    omega
  refine ⟨isQInt_of_eq_div_int hq hdiv_eq hndvd_mqr, ?_⟩
  rw [qResidue_eq_of_eq_div_int hq hdiv_eq hndvd_mqr]
  have h4q1 : 4 * q - 1 = 3 * q + (q - 1) := by omega
  have hmqr1 : m * q + r - 1 = m * q + (r - 1) := by omega
  have hr1_lt : r - 1 < q := by omega
  have hq1_lt : q - 1 < q := by omega
  push_cast
  rw [h4q1, hmqr1, lucas_zmod hq 3 (q - 1) m (r - 1) hq1_lt hr1_lt,
    choose_q_sub_one_zmod hq (r - 1) hr1_lt]
  have hmqr_mod : ((m : ZMod q) * (q : ZMod q) + (r : ZMod q)) = (r : ZMod q) := by
    simp
  rw [hmqr_mod]
  ring

/-- Congruence for `choose ((m+1)*q + s) B / q` for `0 ≤ s < B`. -/
lemma choose_shift_B_div_q {q m r : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hr1 : paramB q + 1 ≤ r) (hr2 : r ≤ q - 1) :
    QValGe q 1 ((((m * q + r + paramB q).choose (paramB q) : ℕ) : ℚ)) ∧
      qResidue q ((((m * q + r + paramB q).choose (paramB q) : ℕ) : ℚ) / (q : ℚ) ^ (1 : ℤ)) =
        ((m + 1 : ℕ) : ZMod q) * gammaR q r := by
  have : Fact q.Prime := ⟨hq⟩
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  set B := paramB q
  set s := r + B - q
  have hs_lt : s < B := by omega
  have hB_lt : B < q := by omega
  have hmq_eq : m * q + r + B = (m + 1) * q + s := by
    have : r + B = q + s := by omega
    linarith
  have hdesc : ((m + 1) * q + s).descFactorial B =
      B.factorial * ((m + 1) * q + s).choose B :=
    Nat.descFactorial_eq_factorial_mul_choose _ _
  have hprod_desc :
      ∏ j ∈ Finset.range B, ((m + 1) * q + s - j) = ((m + 1) * q + s).descFactorial B := by
    clear hdesc hmq_eq
    induction B with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  -- Pull out the factor `j = s` from `∏ j ∈ range B, ((m+1)*q + s - j)`
  have hs_mem : s ∈ Finset.range B := Finset.mem_range.mpr hs_lt
  have hprod_split :
      ∏ j ∈ Finset.range B, ((m + 1) * q + s - j) =
        ((m + 1) * q) * ∏ j ∈ (Finset.range B).erase s, ((m + 1) * q + s - j) := by
    rw [← Finset.mul_prod_erase (Finset.range B) (fun j => (m + 1) * q + s - j) hs_mem]
    simp
  set P_erase : ℕ := ∏ j ∈ (Finset.range B).erase s, ((m + 1) * q + s - j)
  have hndvd_Bfac : ¬ (q : ℤ) ∣ ((B.factorial : ℕ) : ℤ) := by
    intro hd
    have hd_nat : q ∣ B.factorial := Int.natCast_dvd_natCast.mp hd
    rw [prime_dvd_factorial_iff hq] at hd_nat
    omega
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hBfac0 : ((B.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)
  have hdiv_eq :
      ((((m * q + r + B).choose B : ℕ) : ℚ) / (q : ℚ) ^ (1 : ℤ)) =
        (((m + 1 : ℕ) * P_erase : ℤ) : ℚ) / ((B.factorial : ℤ) : ℚ) := by
    rw [hmq_eq, zpow_one]
    have hnat : B.factorial * ((m + 1) * q + s).choose B = (m + 1) * q * P_erase := by
      rw [← hdesc, ← hprod_desc, hprod_split]
    have hrat : (B.factorial : ℚ) * ((((m + 1) * q + s).choose B : ℕ) : ℚ) =
        ((m + 1 : ℕ) : ℚ) * (q : ℚ) * (P_erase : ℚ) := by
      exact_mod_cast hnat
    push_cast at hrat ⊢
    field_simp [hq0, hBfac0]
    linarith
  refine ⟨isQInt_of_eq_div_int hq hdiv_eq hndvd_Bfac, ?_⟩
  rw [qResidue_eq_of_eq_div_int hq hdiv_eq hndvd_Bfac]
  -- Evaluate `(P_erase : ZMod q)` by splitting `erase s` into `j < s` and `j > s`
  have hP_zmod : (P_erase : ZMod q) =
      ((s.factorial : ℕ) : ZMod q) * (-1 : ZMod q) ^ (B - 1 - s) *
        (((B - 1 - s).factorial : ℕ) : ZMod q) := by
    unfold P_erase
    push_cast
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range B).erase s) (fun j => j < s)]
    have hpart1 :
        ∏ j ∈ ((Finset.range B).erase s).filter (fun j => j < s),
          (((m + 1) * q + s - j : ℕ) : ZMod q) = ((s.factorial : ℕ) : ZMod q) := by
      have hset : ((Finset.range B).erase s).filter (fun j => j < s) = Finset.range s := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
        omega
      rw [hset]
      have hcongr :
          ∏ j ∈ Finset.range s, (((m + 1) * q + s - j : ℕ) : ZMod q) =
            ∏ j ∈ Finset.range s, ((s - j : ℕ) : ZMod q) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hsub : (m + 1) * q + s - j = (m + 1) * q + (s - j) := by omega
        rw [hsub]
        push_cast
        simp
      rw [hcongr]
      have hbij : ∏ j ∈ Finset.range s, ((s - j : ℕ) : ZMod q) =
          ∏ k ∈ Finset.Icc 1 s, (k : ZMod q) := by
        refine Finset.prod_nbij (fun j => s - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨s - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij, ← Nat.cast_prod, prod_Icc_eq_factorial]
    have hpart2 :
        ∏ j ∈ ((Finset.range B).erase s).filter (fun j => ¬ j < s),
          (((m + 1) * q + s - j : ℕ) : ZMod q) =
          (-1 : ZMod q) ^ (B - 1 - s) * (((B - 1 - s).factorial : ℕ) : ZMod q) := by
      have hset : ((Finset.range B).erase s).filter (fun j => ¬ j < s) =
          Finset.Icc (s + 1) (B - 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hset]
      have hcongr :
          ∏ j ∈ Finset.Icc (s + 1) (B - 1), (((m + 1) * q + s - j : ℕ) : ZMod q) =
            ∏ j ∈ Finset.Icc (s + 1) (B - 1), (-(j - s : ℕ) : ZMod q) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hadd : ((m + 1) * q + s - j) + (j - s) = (m + 1) * q := by
          have hj_le : j ≤ (m + 1) * q + s := by
            have : q ≤ (m + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos m)
            omega
          omega
        have hcast : (((m + 1) * q + s - j : ℕ) : ZMod q) + ((j - s : ℕ) : ZMod q) = 0 := by
          have := congrArg (Nat.cast : ℕ → ZMod q) hadd
          push_cast at this
          simpa using this
        linear_combination hcast
      rw [hcongr]
      have hbij :
          ∏ j ∈ Finset.Icc (s + 1) (B - 1), (-(j - s : ℕ) : ZMod q) =
            ∏ k ∈ Finset.Icc 1 (B - 1 - s), (-(k : ZMod q)) := by
        refine Finset.prod_nbij (fun j => j - s) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          dsimp only at hab
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k + s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hneg_prod :
          ∏ k ∈ Finset.Icc 1 (B - 1 - s), (-(k : ZMod q)) =
            ∏ k ∈ Finset.Icc 1 (B - 1 - s), ((-1 : ZMod q) * (k : ZMod q)) :=
        Finset.prod_congr rfl fun k _ => neg_eq_neg_one_mul (k : ZMod q)
      rw [hneg_prod]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      have hcard : B - 1 - s + 1 - 1 = B - 1 - s := by omega
      rw [hcard, ← Nat.cast_prod, prod_Icc_eq_factorial]
    rw [hpart1, hpart2]
    ring
  unfold gammaR
  dsimp only
  push_cast
  rw [hP_zmod]
  ring

/-- **Lemma 3.3 (1a)**: For `k = 0`, `v_q(w_0) ≥ 0`. -/
theorem poleWeight_zero_qValGe {q : ℕ} {z a b d : ℤ} (hq : q.Prime) :
    QValGe q 0 (poleWeight q z a b d 0) := by
  unfold poleWeight
  rw [cCoeff_zero, harm1_zero, harm2_zero]
  simp only [Int.cast_one, pow_zero, mul_one, mul_zero, add_zero, sub_zero, one_mul]
  exact qValGe_zero_iff.mpr (isQInt_neg (isQInt_intCast hq a))

/-- **Lemma 3.3 (1b)**: For `r = 0` and `1 ≤ m ≤ 4`, `w_{mq} ∈ q^{-2} ℤ_(q)` with leading
coefficient `-d * β_m(z) (mod q)`. -/
theorem poleWeight_r0_qValGe_and_residue {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) {m : ℕ} (_hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    QValGe q (-2) (poleWeight q z a b d (m * q)) ∧
      qResidue q (poleWeight q z a b d (m * q) / (q : ℚ) ^ (-2 : ℤ)) =
        -(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hB_lt : paramB q < q := by omega
  obtain ⟨hhval, hhres⟩ := harmFactor_qValGe_neg_two_and_residue hq (a := a) (b := b) (m := m) (r := 0)
    hz hq0 hm4 hq.pos (by nlinarith)
  simp only [add_zero] at hhval hhres
  have hc_int : QValGe q 0 ((cCoeff q (m * q) : ℚ) * (z : ℚ) ^ (m * q)) :=
    qValGe_zero_iff.mpr (isQInt_mul hq (isQInt_intCast hq _) (isQInt_pow hq (isQInt_intCast hq z) _))
  have hval : QValGe q (-2) (poleWeight q z a b d (m * q)) := by
    unfold poleWeight
    simpa using qValGe_mul hq hc_int hhval
  refine ⟨hval, ?_⟩
  unfold poleWeight
  have hsplit :
      ((cCoeff q (m * q) : ℚ) * (z : ℚ) ^ (m * q) *
        (-(a : ℚ) + (b : ℚ) * harm1 (m * q) (z : ℚ)⁻¹ - (d : ℚ) * harm2 (m * q) (z : ℚ)⁻¹)) /
        (q : ℚ) ^ (-2 : ℤ) =
      ((cCoeff q (m * q) : ℚ) * (z : ℚ) ^ (m * q)) *
        ((-(a : ℚ) + (b : ℚ) * harm1 (m * q) (z : ℚ)⁻¹ - (d : ℚ) * harm2 (m * q) (z : ℚ)⁻¹) /
          (q : ℚ) ^ (-2 : ℤ)) := by ring
  rw [hsplit, qResidue_mul hq (qValGe_zero_iff.mp hc_int) hhval, hhres]
  rw [qResidue_mul hq (isQInt_intCast hq _) (isQInt_pow hq (isQInt_intCast hq z) _),
    qResidue_intCast hq _, qResidue_pow hq (isQInt_intCast hq z) _, qResidue_intCast hq z]
  -- Evaluate `cCoeff q (m * q)` in `ZMod q`
  have hc_mod : (cCoeff q (m * q) : ZMod q) = (-1 : ZMod q) ^ m * ((4 : ℕ).choose m : ZMod q) := by
    unfold cCoeff paramA
    push_cast
    have h1 : (((4 * q).choose (m * q) : ℕ) : ZMod q) = ((4 : ℕ).choose m : ZMod q) := by
      have := lucas_zmod hq 4 0 m 0 hq.pos hq.pos
      simpa using this
    have h2 : (((m * q + paramB q).choose (paramB q) : ℕ) : ZMod q) = 1 := by
      have := lucas_zmod hq m (paramB q) 0 (paramB q) hB_lt hB_lt
      simpa using this
    have hsign : (-1 : ZMod q) ^ (m * q) = (-1 : ZMod q) ^ m := by
      rw [pow_mul, ZMod.pow_card]
    rw [h1, h2, hsign]
    ring
  have hz_pow : (z : ZMod q) ^ (m * q) = (z : ZMod q) ^ m := by
    rw [pow_mul', ZMod.pow_card]
  rw [hc_mod, hz_pow]
  -- Compare with `betaPoly m z`
  have hbeta : qResidue q (betaPoly m (z : ℚ)) =
      (-1 : ZMod q) ^ m * ((4 : ℕ).choose m : ZMod q) * (z : ZMod q) ^ m *
        qResidue q (hm m (z : ℚ)) := by
    unfold betaPoly
    have h1 : IsQInt q ((-1 : ℚ) ^ m * ((4 : ℕ).choose m : ℚ) * (z : ℚ) ^ m) :=
      isQInt_mul hq (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
        (isQInt_natCast hq _)) (isQInt_pow hq (isQInt_intCast hq z) m)
    rw [qResidue_mul hq h1 (hm_isQInt hq hz hq0 hm4),
      qResidue_mul hq (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
        (isQInt_natCast hq _)) (isQInt_pow hq (isQInt_intCast hq z) m),
      qResidue_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m) (isQInt_natCast hq _),
      qResidue_pow hq (isQInt_neg (isQInt_one hq)) m, qResidue_neg hq (isQInt_one hq),
      qResidue_one hq, qResidue_natCast hq _, qResidue_pow hq (isQInt_intCast hq z) m,
      qResidue_intCast hq z]
  rw [hbeta]
  ring

/-- **Lemma 3.3 (2a)**: For `1 ≤ r ≤ B` and `m = 0`, `w_r ∈ q^1 ℤ_(q)`. -/
theorem poleWeight_low_m0_qValGe {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) {r : ℕ} (hr1 : 1 ≤ r) (hrB : r ≤ paramB q) :
    QValGe q 1 (poleWeight q z a b d r) := by
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hr_lt : r < q := by omega
  have hch := (choose_four_q_div_q hq h7 (m := 0) hr1 hr_lt).1
  simp only [zero_mul, zero_add] at hch
  have hH : IsQInt q (-(a : ℚ) + (b : ℚ) * harm1 r (z : ℚ)⁻¹ - (d : ℚ) * harm2 r (z : ℚ)⁻¹) :=
    isQInt_sub hq
      (isQInt_add hq (isQInt_neg (isQInt_intCast hq a))
        (isQInt_mul hq (isQInt_intCast hq b) (harm1_isQInt_of_lt hq hz hq0 hr_lt)))
      (isQInt_mul hq (isQInt_intCast hq d) (harm2_isQInt_of_lt hq hz hq0 hr_lt))
  have hrest : IsQInt q (((-1 : ℚ) ^ r * (((r + paramB q).choose (paramB q) : ℚ) ^ 2) *
      (z : ℚ) ^ r) * (-(a : ℚ) + (b : ℚ) * harm1 r (z : ℚ)⁻¹ - (d : ℚ) * harm2 r (z : ℚ)⁻¹)) :=
    isQInt_mul hq
      (isQInt_mul hq
        (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) r)
          (isQInt_pow hq (isQInt_natCast hq _) 2))
        (isQInt_pow hq (isQInt_intCast hq z) r)) hH
  have heq : poleWeight q z a b d r =
      (((4 * q).choose r : ℕ) : ℚ) *
        (((-1 : ℚ) ^ r * (((r + paramB q).choose (paramB q) : ℚ) ^ 2) * (z : ℚ) ^ r) *
          (-(a : ℚ) + (b : ℚ) * harm1 r (z : ℚ)⁻¹ - (d : ℚ) * harm2 r (z : ℚ)⁻¹)) := by
    unfold poleWeight cCoeff paramA
    push_cast
    ring
  rw [heq]
  simpa using qValGe_mul hq hch (qValGe_zero_iff.mpr hrest)

/-- **Lemma 3.3 (2b)**: For `1 ≤ r ≤ B` and `1 ≤ m ≤ 3`, `w_{mq+r} ∈ q^{-1} ℤ_(q)` with
leading coefficient `u_r * (-1)^m * choose(3, m) * z^m * h_m(z) (mod q)`. -/
theorem poleWeight_low_qValGe_and_residue {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) {m r : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hr1 : 1 ≤ r) (hrB : r ≤ paramB q) :
    QValGe q (-1) (poleWeight q z a b d (m * q + r)) ∧
      qResidue q (poleWeight q z a b d (m * q + r) / (q : ℚ) ^ (-1 : ℤ)) =
        uR q z d r * (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) *
          (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hr_lt : r < q := by omega
  have hrB_lt : r + paramB q < q := by omega
  obtain ⟨hch_val, hch_res⟩ := choose_four_q_div_q hq h7 (m := m) hr1 hr_lt
  obtain ⟨hh_val, hh_res⟩ := harmFactor_qValGe_neg_two_and_residue hq (a := a) (b := b) (m := m) (r := r)
    hz hq0 (by omega) hr_lt (by nlinarith)
  set A1 : ℚ := (((4 * q).choose (m * q + r) : ℕ) : ℚ)
  set A2 : ℚ := (-1 : ℚ) ^ (m * q + r) * (((m * q + r + paramB q).choose (paramB q) : ℚ) ^ 2) *
      (z : ℚ) ^ (m * q + r)
  set A3 : ℚ := -(a : ℚ) + (b : ℚ) * harm1 (m * q + r) (z : ℚ)⁻¹ -
      (d : ℚ) * harm2 (m * q + r) (z : ℚ)⁻¹
  have hA2_int : IsQInt q A2 :=
    isQInt_mul hq
      (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) _)
        (isQInt_pow hq (isQInt_natCast hq _) 2))
      (isQInt_pow hq (isQInt_intCast hq z) _)
  have heq : poleWeight q z a b d (m * q + r) = (A1 * A3) * A2 := by
    unfold poleWeight cCoeff paramA A1 A2 A3
    push_cast
    ring
  have hA13 : QValGe q (-1) (A1 * A3) := by
    simpa using qValGe_mul hq hch_val hh_val
  have hval : QValGe q (-1) (poleWeight q z a b d (m * q + r)) := by
    rw [heq]
    simpa using qValGe_mul hq hA13 (qValGe_zero_iff.mpr hA2_int)
  refine ⟨hval, ?_⟩
  rw [heq]
  have hres1 : qResidue q (((A1 * A3) * A2) / (q : ℚ) ^ (-1 : ℤ)) =
      qResidue q ((A1 * A3) / (q : ℚ) ^ (-1 : ℤ)) * qResidue q A2 := by
    have := qResidue_mul_div_zpow hq hA13 (qValGe_zero_iff.mpr hA2_int)
    simpa using this
  have hres2 : qResidue q ((A1 * A3) / (q : ℚ) ^ (-1 : ℤ)) =
      qResidue q (A1 / (q : ℚ) ^ (1 : ℤ)) * qResidue q (A3 / (q : ℚ) ^ (-2 : ℤ)) := by
    have := qResidue_mul_div_zpow hq hch_val hh_val
    simpa using this
  rw [hres1, hres2, hch_res, hh_res]
  have hA2_res : qResidue q A2 =
      (-1 : ZMod q) ^ (m * q + r) * ((((r + paramB q).choose (paramB q) : ℕ) : ZMod q) ^ 2) *
        ((z : ZMod q) ^ m * (z : ZMod q) ^ r) := by
    unfold A2
    rw [qResidue_mul hq
          (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) _)
            (isQInt_pow hq (isQInt_natCast hq _) 2))
          (isQInt_pow hq (isQInt_intCast hq z) _),
        qResidue_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) _)
          (isQInt_pow hq (isQInt_natCast hq _) 2),
        qResidue_pow hq (isQInt_neg (isQInt_one hq)) _, qResidue_neg hq (isQInt_one hq),
        qResidue_one hq,
        qResidue_pow hq (isQInt_natCast hq _) 2, qResidue_natCast hq _,
        qResidue_pow hq (isQInt_intCast hq z) _, qResidue_intCast hq z]
    have hluc : (((m * q + (r + paramB q)).choose (0 * q + paramB q) : ℕ) : ZMod q) =
        ((m.choose 0 : ℕ) : ZMod q) * (((r + paramB q).choose (paramB q) : ℕ) : ZMod q) :=
      lucas_zmod hq m (r + paramB q) 0 (paramB q) hrB_lt (by omega)
    have hluc' : (((m * q + r + paramB q).choose (paramB q) : ℕ) : ZMod q) =
        (((r + paramB q).choose (paramB q) : ℕ) : ZMod q) := by
      have : m * q + r + paramB q = m * q + (r + paramB q) := by omega
      rw [this]
      simpa using hluc
    have hzpow : (z : ZMod q) ^ (m * q + r) = (z : ZMod q) ^ m * (z : ZMod q) ^ r := by
      rw [pow_add, pow_mul', ZMod.pow_card]
    rw [hluc', hzpow]
  rw [hA2_res]
  have hsign : (-1 : ZMod q) ^ (r - 1) * (-1 : ZMod q) ^ (m * q + r) = -((-1 : ZMod q) ^ m) := by
    rw [← pow_add, show r - 1 + (m * q + r) = m * q + (2 * r - 1) by omega, pow_add,
      pow_mul, ZMod.pow_card]
    have h2r1 : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    rw [h2r1.neg_one_pow]
    ring
  unfold uR
  calc
    (4 : ZMod q) * ((3 : ℕ).choose m : ZMod q) * (-1 : ZMod q) ^ (r - 1) * (r : ZMod q)⁻¹ *
        (-(d : ZMod q) * qResidue q (hm m (z : ℚ))) *
        ((-1 : ZMod q) ^ (m * q + r) * ((((r + paramB q).choose (paramB q) : ℕ) : ZMod q) ^ 2) *
          ((z : ZMod q) ^ m * (z : ZMod q) ^ r))
        = (4 : ZMod q) * (d : ZMod q) * (r : ZMod q)⁻¹ * (z : ZMod q) ^ r *
            ((((r + paramB q).choose (paramB q) : ℕ) : ZMod q) ^ 2) *
            ((3 : ℕ).choose m : ZMod q) * (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)) *
            (-((-1 : ZMod q) ^ (r - 1) * (-1 : ZMod q) ^ (m * q + r))) := by ring
    _ = (4 : ZMod q) * (d : ZMod q) * (r : ZMod q)⁻¹ * (z : ZMod q) ^ r *
          ((((r + paramB q).choose (paramB q) : ℕ) : ZMod q) ^ 2) *
          (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) *
          (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)) := by rw [hsign]; ring

/-- **Lemma 3.3 (3a)**: For `B + 1 ≤ r ≤ q - 1` and `m = 0`, `w_r ∈ q^3 ℤ_(q)`. -/
theorem poleWeight_high_m0_qValGe {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) {r : ℕ} (hr1 : paramB q + 1 ≤ r) (hr2 : r ≤ q - 1) :
    QValGe q 3 (poleWeight q z a b d r) := by
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < q := by omega
  have hch1 := (choose_four_q_div_q hq h7 (m := 0) hr_pos hr_lt).1
  simp only [zero_mul, zero_add] at hch1
  have hch2 := (choose_shift_B_div_q hq hodd (m := 0) hr1 hr2).1
  simp only [zero_mul, zero_add] at hch2
  have hch2_sq : QValGe q 2 ((((r + paramB q).choose (paramB q) : ℕ) : ℚ) ^ 2) := by
    rw [sq]
    simpa using qValGe_mul hq hch2 hch2
  have hH : IsQInt q (-(a : ℚ) + (b : ℚ) * harm1 r (z : ℚ)⁻¹ - (d : ℚ) * harm2 r (z : ℚ)⁻¹) :=
    isQInt_sub hq
      (isQInt_add hq (isQInt_neg (isQInt_intCast hq a))
        (isQInt_mul hq (isQInt_intCast hq b) (harm1_isQInt_of_lt hq hz hq0 hr_lt)))
      (isQInt_mul hq (isQInt_intCast hq d) (harm2_isQInt_of_lt hq hz hq0 hr_lt))
  have hrest : IsQInt q (((-1 : ℚ) ^ r * (z : ℚ) ^ r) *
      (-(a : ℚ) + (b : ℚ) * harm1 r (z : ℚ)⁻¹ - (d : ℚ) * harm2 r (z : ℚ)⁻¹)) :=
    isQInt_mul hq
      (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) r)
        (isQInt_pow hq (isQInt_intCast hq z) r)) hH
  have heq : poleWeight q z a b d r =
      ((((4 * q).choose r : ℕ) : ℚ) * ((((r + paramB q).choose (paramB q) : ℕ) : ℚ) ^ 2)) *
        (((-1 : ℚ) ^ r * (z : ℚ) ^ r) *
          (-(a : ℚ) + (b : ℚ) * harm1 r (z : ℚ)⁻¹ - (d : ℚ) * harm2 r (z : ℚ)⁻¹)) := by
    unfold poleWeight cCoeff paramA
    push_cast
    ring
  rw [heq]
  have h12 : QValGe q 3 ((((4 * q).choose r : ℕ) : ℚ) *
      ((((r + paramB q).choose (paramB q) : ℕ) : ℚ) ^ 2)) := by
    simpa using qValGe_mul hq hch1 hch2_sq
  simpa using qValGe_mul hq h12 (qValGe_zero_iff.mpr hrest)

/-- **Lemma 3.3 (3b)**: For `B + 1 ≤ r ≤ q - 1` and `1 ≤ m ≤ 3`, `w_{mq+r} ∈ q^1 ℤ_(q)` with
leading coefficient `ũ_r * α_m(z) (mod q)`. -/
theorem poleWeight_high_qValGe_and_residue {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) {m r : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hr1 : paramB q + 1 ≤ r) (hr2 : r ≤ q - 1) :
    QValGe q 1 (poleWeight q z a b d (m * q + r)) ∧
      qResidue q (poleWeight q z a b d (m * q + r) / (q : ℚ) ^ (1 : ℤ)) =
        uTildeR q z d r * qResidue q (alphaPoly m (z : ℚ)) := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < q := by omega
  obtain ⟨hch1_val, hch1_res⟩ := choose_four_q_div_q hq h7 (m := m) hr_pos hr_lt
  obtain ⟨hch2_val, hch2_res⟩ := choose_shift_B_div_q hq hodd (m := m) hr1 hr2
  obtain ⟨hh_val, hh_res⟩ := harmFactor_qValGe_neg_two_and_residue hq (a := a) (b := b) (m := m) (r := r)
    hz hq0 (by omega) hr_lt (by nlinarith)
  set A1 : ℚ := (((4 * q).choose (m * q + r) : ℕ) : ℚ)
  set A2 : ℚ := (((m * q + r + paramB q).choose (paramB q) : ℕ) : ℚ)
  set A3 : ℚ := -(a : ℚ) + (b : ℚ) * harm1 (m * q + r) (z : ℚ)⁻¹ -
      (d : ℚ) * harm2 (m * q + r) (z : ℚ)⁻¹
  set A4 : ℚ := (-1 : ℚ) ^ (m * q + r) * (z : ℚ) ^ (m * q + r)
  have hA2sq_val : QValGe q 2 (A2 ^ 2) := by
    rw [sq]; simpa using qValGe_mul hq hch2_val hch2_val
  have hA2sq_res : qResidue q (A2 ^ 2 / (q : ℚ) ^ (2 : ℤ)) =
      (((m + 1 : ℕ) : ZMod q) * gammaR q r) ^ 2 := by
    rw [sq, show (2 : ℤ) = 1 + 1 by norm_num, qResidue_mul_div_zpow hq hch2_val hch2_val,
      hch2_res, ← sq]
  have hA12_val : QValGe q 3 (A1 * A2 ^ 2) := by
    simpa using qValGe_mul hq hch1_val hA2sq_val
  have hA123_val : QValGe q 1 ((A1 * A2 ^ 2) * A3) := by
    simpa using qValGe_mul hq hA12_val hh_val
  have hA4_int : IsQInt q A4 :=
    isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) _)
      (isQInt_pow hq (isQInt_intCast hq z) _)
  have heq : poleWeight q z a b d (m * q + r) = ((A1 * A2 ^ 2) * A3) * A4 := by
    unfold poleWeight cCoeff paramA A1 A2 A3 A4
    push_cast
    ring
  have hval : QValGe q 1 (poleWeight q z a b d (m * q + r)) := by
    rw [heq]
    simpa using qValGe_mul hq hA123_val (qValGe_zero_iff.mpr hA4_int)
  refine ⟨hval, ?_⟩
  rw [heq]
  have hr1' : qResidue q ((((A1 * A2 ^ 2) * A3) * A4) / (q : ℚ) ^ (1 : ℤ)) =
      qResidue q (((A1 * A2 ^ 2) * A3) / (q : ℚ) ^ (1 : ℤ)) * qResidue q A4 := by
    simpa using qResidue_mul_div_zpow hq hA123_val (qValGe_zero_iff.mpr hA4_int)
  have hr2' : qResidue q (((A1 * A2 ^ 2) * A3) / (q : ℚ) ^ (1 : ℤ)) =
      qResidue q ((A1 * A2 ^ 2) / (q : ℚ) ^ (3 : ℤ)) * qResidue q (A3 / (q : ℚ) ^ (-2 : ℤ)) := by
    simpa using qResidue_mul_div_zpow hq hA12_val hh_val
  have hr3' : qResidue q ((A1 * A2 ^ 2) / (q : ℚ) ^ (3 : ℤ)) =
      qResidue q (A1 / (q : ℚ) ^ (1 : ℤ)) * qResidue q (A2 ^ 2 / (q : ℚ) ^ (2 : ℤ)) := by
    simpa using qResidue_mul_div_zpow hq hch1_val hA2sq_val
  rw [hr1', hr2', hr3', hch1_res, hA2sq_res, hh_res]
  have hA4_res : qResidue q A4 = (-1 : ZMod q) ^ (m * q + r) * ((z : ZMod q) ^ m * (z : ZMod q) ^ r) := by
    unfold A4
    rw [qResidue_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) _)
          (isQInt_pow hq (isQInt_intCast hq z) _),
        qResidue_pow hq (isQInt_neg (isQInt_one hq)) _, qResidue_neg hq (isQInt_one hq),
        qResidue_one hq,
        qResidue_pow hq (isQInt_intCast hq z) _, qResidue_intCast hq z]
    rw [pow_add (z : ZMod q), pow_mul' (z : ZMod q), ZMod.pow_card]
  rw [hA4_res]
  have hsign : (-1 : ZMod q) ^ (r - 1) * (-1 : ZMod q) ^ (m * q + r) = -((-1 : ZMod q) ^ m) := by
    rw [← pow_add, show r - 1 + (m * q + r) = m * q + (2 * r - 1) by omega, pow_add,
      pow_mul, ZMod.pow_card]
    have h2r1 : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
    rw [h2r1.neg_one_pow]
    ring
  have halpha : qResidue q (alphaPoly m (z : ℚ)) =
      (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) * ((m + 1 : ℕ) : ZMod q) ^ 2 *
        (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)) := by
    unfold alphaPoly
    have h1 : IsQInt q ((-1 : ℚ) ^ m * ((3 : ℕ).choose m : ℚ) * ((m + 1 : ℚ) ^ 2) * (z : ℚ) ^ m) :=
      isQInt_mul hq
        (isQInt_mul hq
          (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
            (isQInt_natCast hq _))
          (isQInt_pow hq (isQInt_add hq (isQInt_natCast hq m) (isQInt_one hq)) 2))
        (isQInt_pow hq (isQInt_intCast hq z) m)
    rw [qResidue_mul hq h1 (hm_isQInt hq hz hq0 (by omega)),
      qResidue_mul hq
        (isQInt_mul hq
          (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
            (isQInt_natCast hq _))
          (isQInt_pow hq (isQInt_add hq (isQInt_natCast hq m) (isQInt_one hq)) 2))
        (isQInt_pow hq (isQInt_intCast hq z) m),
      qResidue_mul hq
        (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
          (isQInt_natCast hq _))
        (isQInt_pow hq (isQInt_add hq (isQInt_natCast hq m) (isQInt_one hq)) 2),
      qResidue_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m) (isQInt_natCast hq _),
      qResidue_pow hq (isQInt_neg (isQInt_one hq)) m, qResidue_neg hq (isQInt_one hq),
      qResidue_one hq, qResidue_natCast hq _,
      qResidue_pow hq (isQInt_add hq (isQInt_natCast hq m) (isQInt_one hq)) 2,
      qResidue_add hq (isQInt_natCast hq m) (isQInt_one hq),
      qResidue_natCast hq m, qResidue_one hq,
      qResidue_pow hq (isQInt_intCast hq z) m, qResidue_intCast hq z]
    push_cast
    ring
  rw [halpha]
  unfold uTildeR
  calc
    (4 : ZMod q) * ((3 : ℕ).choose m : ZMod q) * (-1 : ZMod q) ^ (r - 1) * (r : ZMod q)⁻¹ *
        (((m + 1 : ℕ) : ZMod q) * gammaR q r) ^ 2 *
        (-(d : ZMod q) * qResidue q (hm m (z : ℚ))) *
        ((-1 : ZMod q) ^ (m * q + r) * ((z : ZMod q) ^ m * (z : ZMod q) ^ r))
        = (4 : ZMod q) * (d : ZMod q) * (r : ZMod q)⁻¹ * (z : ZMod q) ^ r * (gammaR q r) ^ 2 *
            ((3 : ℕ).choose m : ZMod q) * ((m + 1 : ℕ) : ZMod q) ^ 2 *
            (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)) *
            (-((-1 : ZMod q) ^ (r - 1) * (-1 : ZMod q) ^ (m * q + r))) := by ring
    _ = (4 : ZMod q) * (d : ZMod q) * (r : ZMod q)⁻¹ * (z : ZMod q) ^ r * (gammaR q r) ^ 2 *
          ((-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) * ((m + 1 : ℕ) : ZMod q) ^ 2 *
            (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ))) := by rw [hsign]; ring

end Lemma33


/-! ## 5. Vandermonde Determinant and Alternating Polynomial Divisibility -/

section VandermondeDivisibility

/-- Strictly ordered pairs `(i, j)` in `Fin n × Fin n` with `i < j`. -/
def vandermondePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)

/-- Vandermonde product `∏_{i < j} (v j - v i)`. -/
def qVandermondeProd {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) : R :=
  ∏ p ∈ vandermondePairs n, (v p.2 - v p.1)

lemma qVandermondeProd_neg_sq {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (qVandermondeProd (fun i => -v i)) ^ 2 = (qVandermondeProd v) ^ 2 := by
  unfold qVandermondeProd
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  ring

lemma qVandermondeProd_succ {R : Type*} [CommRing R] {n : ℕ} (v : Fin (n + 1) → R) :
    qVandermondeProd v =
      (∏ i : Fin n, (v i.succ - v 0)) * qVandermondeProd (fun i : Fin n => v i.succ) := by
  unfold qVandermondeProd
  rw [← Finset.prod_filter_mul_prod_filter_not (vandermondePairs (n + 1)) (fun p => p.1 = 0)]
  congr 1
  · symm
    refine Finset.prod_nbij (fun i : Fin n => ((0 : Fin (n + 1)), i.succ)) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨Fin.succ_pos i, trivial⟩
    · intro a _ b _ hab
      exact Fin.succ_injective _ (congrArg Prod.snd hab)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, vandermondePairs, Finset.mem_product,
        Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hlt, hp1⟩
      have hp2 : p.2 ≠ 0 := by
        intro h0; rw [hp1, h0] at hlt; exact lt_irrefl _ hlt
      refine ⟨p.2.pred hp2, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext
      · simp [hp1]
      · simp
    · intro i _; rfl
  · symm
    refine Finset.prod_nbij (fun p : Fin n × Fin n => (p.1.succ, p.2.succ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact ⟨Fin.succ_lt_succ_iff.mpr hp, Fin.succ_ne_zero p.1⟩
    · intro a _ b _ hab
      exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst hab))
        (Fin.succ_injective _ (congrArg Prod.snd hab))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, vandermondePairs, Finset.mem_product,
        Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hlt, hp1⟩
      have hp2 : p.2 ≠ 0 := by
        intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
      refine ⟨(p.1.pred hp1, p.2.pred hp2), ?_, ?_⟩
      · simp only [Finset.mem_coe, vandermondePairs, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact (Fin.succ_lt_succ_iff).mp (by simpa using hlt)
      · exact Prod.ext (Fin.succ_pred _ hp1) (Fin.succ_pred _ hp2)
    · intro p _; rfl

/-- Standard Vandermonde determinant formula over any commutative ring. -/
theorem det_vandermonde_eq {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (Matrix.of (fun i j : Fin n => v i ^ (j : ℕ))).det = qVandermondeProd v := by
  induction n with
  | zero =>
    simp [qVandermondeProd, vandermondePairs]
  | succ n ih =>
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of (fun i j => v i ^ (j : ℕ))
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      Matrix.of (fun i j => if i = j then 1 else if (i : ℕ) + 1 = (j : ℕ) then -v 0 else 0)
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      change (if i = j then (1 : R) else if (i : ℕ) + 1 = (j : ℕ) then -v 0 else 0) = 0
      have hne : i ≠ j := ne_of_gt hij
      have hne2 : (i : ℕ) + 1 ≠ (j : ℕ) := by
        have : (j : ℕ) < (i : ℕ) := hij
        omega
      simp [hne, hne2]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [U]
    have hVU_col0 : ∀ i : Fin (n + 1), (V * U) i 0 = 1 := by
      intro i
      simp only [Matrix.mul_apply, V, U, Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hVU_colSucc : ∀ (i : Fin (n + 1)) (j : Fin n),
        (V * U) i j.succ = (v i - v 0) * v i ^ (j : ℕ) := by
      intro i j
      simp only [Matrix.mul_apply, V, U, Matrix.of_apply]
      have hne_js : j.castSucc ≠ j.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Finset.sum_eq_add j.castSucc j.succ hne_js]
      · simp only [hne_js, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, pow_succ]
        ring
      · intro k _ ⟨hk1, hk2⟩
        have hne_val : (k : ℕ) ≠ (j : ℕ) := by
          intro h
          apply hk1
          exact Fin.ext h
        simp [hk2, hne_val]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdet_eq : V.det = (V * U).det := by
      rw [Matrix.det_mul, hU_det, mul_one]
    rw [hdet_eq, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hVU_col0 0]
      have hsub : (V * U).submatrix Fin.succ Fin.succ =
          Matrix.diagonal (fun i : Fin n => v i.succ - v 0) *
            Matrix.of (fun i j : Fin n => (v i.succ) ^ (j : ℕ)) := by
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.of_apply]
        exact hVU_colSucc i.succ j
      rw [Fin.succAbove_zero, hsub, Matrix.det_mul, Matrix.det_diagonal, ih (fun i => v i.succ),
        qVandermondeProd_succ]
    · intro j _ hj
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
      rw [hVU_colSucc 0 j']
      simp
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-factor divisibility in `MvPolynomial (Fin s) ℤ`: if substituting `X a := X b`
annihilates `P`, then `X b - X a ∣ P`. -/
lemma X_sub_X_dvd_of_aeval_eq_zero {s : ℕ} (a b : Fin s) (hab : a ≠ b)
    (P : MvPolynomial (Fin s) ℤ)
    (hP : MvPolynomial.aeval
        (fun k : Fin s => if k = a then (MvPolynomial.X b : MvPolynomial (Fin s) ℤ)
          else MvPolynomial.X k) P = 0) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣ P := by
  let e : Option {k : Fin s // k ≠ a} ≃ Fin s := Equiv.optionSubtypeNe a
  let Φ : MvPolynomial (Fin s) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {k : Fin s // k ≠ a} ℤ) :=
    (MvPolynomial.renameEquiv ℤ e.symm).trans (MvPolynomial.optionEquivLeft ℤ _)
  let b' : {k : Fin s // k ≠ a} := ⟨b, hab.symm⟩
  have hΦ_a : Φ (MvPolynomial.X a) = Polynomial.X := by
    simp only [Φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have he : e.symm a = none := by simp [e]
    rw [he]
    simp [MvPolynomial.optionEquivLeft_X_none]
  have hΦ_ne : ∀ (k : Fin s) (hk : k ≠ a),
      Φ (MvPolynomial.X k) = Polynomial.C (MvPolynomial.X ⟨k, hk⟩) := by
    intro k hk
    simp only [Φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have he : e.symm k = some ⟨k, hk⟩ := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [he]
    simp [MvPolynomial.optionEquivLeft_X_some]
  let ι : MvPolynomial {k : Fin s // k ≠ a} ℤ →ₐ[ℤ] MvPolynomial (Fin s) ℤ :=
    MvPolynomial.rename Subtype.val
  have hι_inj : Function.Injective ι := MvPolynomial.rename_injective _ Subtype.val_injective
  have hcomp :
      ι (Polynomial.eval (MvPolynomial.X b') (Φ P)) =
        MvPolynomial.aeval
          (fun k : Fin s => if k = a then (MvPolynomial.X b : MvPolynomial (Fin s) ℤ)
            else MvPolynomial.X k) P := by
    let f1 : MvPolynomial (Fin s) ℤ →+* MvPolynomial (Fin s) ℤ :=
      ι.toRingHom.comp ((Polynomial.evalRingHom (MvPolynomial.X b')).comp Φ.toRingHom)
    let f2 : MvPolynomial (Fin s) ℤ →+* MvPolynomial (Fin s) ℤ :=
      (MvPolynomial.aeval (R := ℤ)
        (fun k : Fin s => if k = a then (MvPolynomial.X b : MvPolynomial (Fin s) ℤ)
          else MvPolynomial.X k)).toRingHom
    change f1 P = f2 P
    have hf : f1 = f2 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [f1, f2, ι, Φ]
      · intro k
        by_cases hk : k = a
        · subst hk
          change ι (Polynomial.eval (MvPolynomial.X b') (Φ (MvPolynomial.X k))) =
            MvPolynomial.aeval (R := ℤ) (fun j => if j = k then MvPolynomial.X b else MvPolynomial.X j)
              (MvPolynomial.X k)
          rw [hΦ_a, Polynomial.eval_X, MvPolynomial.aeval_X]
          simp [ι, b']
        · change ι (Polynomial.eval (MvPolynomial.X b') (Φ (MvPolynomial.X k))) =
            MvPolynomial.aeval (R := ℤ) (fun j => if j = a then MvPolynomial.X b else MvPolynomial.X j)
              (MvPolynomial.X k)
          rw [hΦ_ne k hk, Polynomial.eval_C, MvPolynomial.aeval_X]
          simp [ι, hk]
    rw [hf]
  have hroot : Polynomial.IsRoot (Φ P) (MvPolynomial.X b') := by
    unfold Polynomial.IsRoot
    apply hι_inj
    rw [hcomp, hP, map_zero]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-(Φ.symm Q), ?_⟩
  apply Φ.injective
  rw [map_mul, map_sub, hΦ_ne b hab.symm, hΦ_a, map_neg, Φ.apply_symm_apply, hQ]
  ring

/-- Vandermonde divisibility in `MvPolynomial (Fin s) ℤ`: any polynomial vanishing whenever
`X a = X b` (`a < b`) is divisible by `∏_{a < b} (X b - X a)`. -/
lemma vandermonde_dvd_mvPoly_of_alternating {s : ℕ} (P : MvPolynomial (Fin s) ℤ)
    (hP : ∀ a b : Fin s, a < b →
      MvPolynomial.aeval
        (fun k : Fin s => if k = a then (MvPolynomial.X b : MvPolynomial (Fin s) ℤ)
          else MvPolynomial.X k) P = 0) :
    (∏ p ∈ vandermondePairs s, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ∣ P := by
  suffices hsub : ∀ T : Finset (Fin s × Fin s), T ⊆ vandermondePairs s →
      (∏ p ∈ T, (MvPolynomial.X p.2 - MvPolynomial.X p.1)) ∣ P by
    exact hsub (vandermondePairs s) Finset.Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert p T hp ih =>
    intro hTsub
    have hp_mem : p ∈ vandermondePairs s := hTsub (Finset.mem_insert_self p T)
    have hTsub' : T ⊆ vandermondePairs s :=
      Finset.Subset.trans (Finset.subset_insert p T) hTsub
    obtain ⟨Q, hQ⟩ := ih hTsub'
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp_mem).2
    let ev : MvPolynomial (Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) ℤ :=
      MvPolynomial.aeval (fun k : Fin s => if k = p.1 then MvPolynomial.X p.2 else MvPolynomial.X k)
    have hev_P : ev P = 0 := hP p.1 p.2 hp_lt
    rw [hQ, map_mul, map_prod] at hev_P
    have hprod_ne : ∏ q ∈ T, ev (MvPolynomial.X q.2 - MvPolynomial.X q.1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro q hq
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (hTsub' hq)).2
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      simp only [ev, map_sub, MvPolynomial.aeval_X]
      set i2 : Fin s := if q.2 = p.1 then p.2 else q.2
      set i1 : Fin s := if q.1 = p.1 then p.2 else q.1
      have hi_ne : i2 ≠ i1 := by
        intro heq
        by_cases h1 : q.1 = p.1 <;> by_cases h2 : q.2 = p.1
        · exact (ne_of_lt hq_lt) (h1.trans h2.symm)
        · simp only [i1, i2, h1, h2, ↓reduceIte] at heq
          exact hqp (Prod.ext h1 heq)
        · simp only [i1, i2, h1, h2, ↓reduceIte] at heq
          have : q.1 < q.2 := hq_lt
          have : p.1 < p.2 := hp_lt
          omega
        · simp only [i1, i2, h1, h2, ↓reduceIte] at heq
          exact (ne_of_gt hq_lt) heq
      intro hzero
      have hzero' : (MvPolynomial.X i2 : MvPolynomial (Fin s) ℤ) - MvPolynomial.X i1 = 0 := by
        simpa [i1, i2, apply_ite MvPolynomial.X] using hzero
      have h1 := congrArg (MvPolynomial.eval (fun k : Fin s => if k = i2 then (1 : ℤ) else 0)) hzero'
      simp [hi_ne.symm] at h1
    have hev_Q : ev Q = 0 := (mul_eq_zero.mp hev_P).resolve_left hprod_ne
    obtain ⟨R, hR⟩ := X_sub_X_dvd_of_aeval_eq_zero p.1 p.2 (ne_of_lt hp_lt) Q hev_Q
    refine ⟨R, ?_⟩
    rw [Finset.prod_insert hp, hQ, hR]
    ring

/-- Integer Vandermonde divisibility for any matrix whose rows in `I` are monomials `v_a^{exp j}`
and whose rows outside `I` are arbitrary integers. -/
lemma vandermonde_dvd_det_of_pow_rows {n : ℕ} (I : Finset (Fin n)) (e : Fin I.card ≃ I)
    (exp : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (v : Fin I.card → ℤ) :
    qVandermondeProd v ∣
      (Matrix.of fun i j : Fin n =>
        if hi : i ∈ I then (v (e.symm ⟨i, hi⟩)) ^ (exp j) else B i j).det := by
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin I.card) ℤ) :=
    Matrix.of fun i j =>
      if hi : i ∈ I then (MvPolynomial.X (e.symm ⟨i, hi⟩)) ^ (exp j)
      else MvPolynomial.C (B i j)
  have halt : ∀ a b : Fin I.card, a < b →
      MvPolynomial.aeval
        (fun k : Fin I.card => if k = a then (MvPolynomial.X b : MvPolynomial (Fin I.card) ℤ)
          else MvPolynomial.X k) M.det = 0 := by
    intro a b hab
    let ev := MvPolynomial.aeval (R := ℤ)
      (fun k : Fin I.card => if k = a then (MvPolynomial.X b : MvPolynomial (Fin I.card) ℤ)
        else MvPolynomial.X k)
    change ev.toRingHom M.det = 0
    rw [RingHom.map_det]
    apply Matrix.det_zero_of_row_eq (i := (e a).1) (j := (e b).1)
    · intro h
      exact (ne_of_lt hab) (e.injective (Subtype.ext h))
    · ext j
      simp [M, ev, ne_of_gt hab]
  obtain ⟨Q, hQ⟩ := vandermonde_dvd_mvPoly_of_alternating M.det halt
  refine ⟨MvPolynomial.eval v Q, ?_⟩
  have hev := congrArg (MvPolynomial.eval v) hQ
  rw [map_mul, map_prod] at hev
  have hdet : MvPolynomial.eval v M.det =
      (Matrix.of fun i j : Fin n =>
        if hi : i ∈ I then (v (e.symm ⟨i, hi⟩)) ^ (exp j) else B i j).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hi : i ∈ I <;> simp [M, hi]
  rw [hdet] at hev
  simpa [qVandermondeProd] using hev

end VandermondeDivisibility

/-! ## 6. Row-Expansion of `det(Hpole + Hpoly)` and Cauchy–Binet Decomposition -/

section DeterminantExpansion

/-- Multilinear row expansion of `det (A + B)` over all row subsets `I ⊆ Fin n`. -/
lemma det_add_eq_sum_finset {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    (A + B).det =
      ∑ I : Finset (Fin n), (Matrix.of fun i j => if i ∈ I then A i j else B i j).det := by
  suffices h : ∀ (S : Finset (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℚ),
      (Matrix.of fun i j => if i ∈ S then A i j + B₀ i j else B₀ i j).det =
        ∑ I ∈ S.powerset, (Matrix.of fun i j => if i ∈ I then A i j else B₀ i j).det by
    have h1 := h Finset.univ B
    have hlhs : (Matrix.of fun i j => if i ∈ (Finset.univ : Finset (Fin n)) then A i j + B i j else B i j) =
        A + B := by ext i j; simp
    rw [hlhs, Finset.powerset_univ] at h1
    exact h1
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro B₀; simp
  | insert r S hr ih =>
    intro B₀
    let M0 : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ S then A i j + B₀ i j else B₀ i j
    have hupd :
        (Matrix.of fun i j => if i ∈ insert r S then A i j + B₀ i j else B₀ i j) =
          M0.updateRow r (A r + B₀ r) := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [M0]
      · simp [M0, hir]
    have hupdA :
        M0.updateRow r (A r) =
          Matrix.of fun i j => if i ∈ S then A i j + (B₀.updateRow r (A r)) i j
            else (B₀.updateRow r (A r)) i j := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [M0, hr]
      · simp [M0, hir]
    have hupdB : M0.updateRow r (B₀ r) = M0 := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [M0, hr]
      · simp [M0, hir]
    rw [hupd, Matrix.det_updateRow_add, hupdA, hupdB, ih (B₀.updateRow r (A r)), ih B₀]
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [add_comm]
      congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun I hI => ?_
        have hrI : r ∉ I := fun h => hr (Finset.mem_powerset.mp hI h)
        congr 1
        ext i j
        by_cases hir : i = r
        · subst hir; simp [hrI]
        · simp [hir]
      · intro I₁ hI₁ I₂ hI₂ heq
        have hr1 : r ∉ I₁ := fun h => hr (Finset.mem_powerset.mp hI₁ h)
        have hr2 : r ∉ I₂ := fun h => hr (Finset.mem_powerset.mp hI₂ h)
        have := congrArg (fun T => T.erase r) heq
        simpa [Finset.erase_insert hr1, Finset.erase_insert hr2] using this
    · rw [Finset.disjoint_left]
      intro I hI hImg
      rcases Finset.mem_image.mp hImg with ⟨I', _, rfl⟩
      exact hr (Finset.mem_powerset.mp hI (Finset.mem_insert_self r I'))

/-- Multilinear row expansion when each row `i ∈ I` is a linear combination
`∑ k : Fin m, c i k * row k`. -/
lemma det_sum_rows_finset {n m : ℕ} (I : Finset (Fin n))
    (c : Fin n → Fin m → ℚ) (row : Fin m → Fin n → ℚ) (B : Matrix (Fin n) (Fin n) ℚ) :
    (Matrix.of fun i j => if i ∈ I then ∑ k : Fin m, c i k * row k j else B i j).det =
      ∑ f : I → Fin m,
        (∏ i : I, c i.1 (f i)) *
          (Matrix.of fun i j => if hi : i ∈ I then row (f ⟨i, hi⟩) j else B i j).det := by
  induction I using Finset.induction_on generalizing B with
  | empty =>
    simp
  | insert r I hr ih =>
    let M0 : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j => if i ∈ I then ∑ k : Fin m, c i k * row k j else B i j
    have hupd :
        (Matrix.of fun i j => if i ∈ insert r I then ∑ k : Fin m, c i k * row k j else B i j) =
          M0.updateRow r (∑ k : Fin m, c r k • row k) := by
      ext i j
      by_cases hir : i = r
      · subst hir; simp [M0, Finset.sum_apply]
      · simp [M0, hir]
    have hsum_det : ∀ (T : Finset (Fin m)),
        (M0.updateRow r (∑ k ∈ T, c r k • row k)).det =
          ∑ k ∈ T, (M0.updateRow r (c r k • row k)).det := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Matrix.det_eq_zero_of_row_eq_zero r (fun j => by simp)
      | insert a T ha ihT =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ihT]
    rw [hupd, hsum_det Finset.univ]
    have hterm : ∀ k : Fin m,
        (M0.updateRow r (c r k • row k)).det =
          c r k * ∑ g : I → Fin m,
            (∏ i : I, c i.1 (g i)) *
              (Matrix.of fun i j =>
                if hi : i ∈ I then row (g ⟨i, hi⟩) j
                else if i = r then row k j else B i j).det := by
      intro k
      rw [Matrix.det_updateRow_smul]
      congr 1
      have hmat :
          M0.updateRow r (row k) =
            Matrix.of fun i j =>
              if i ∈ I then ∑ k' : Fin m, c i k' * row k' j else (B.updateRow r (row k)) i j := by
        ext i j
        by_cases hir : i = r
        · subst hir; simp [M0, hr]
        · simp [M0, hir]
      rw [hmat, ih (B.updateRow r (row k))]
      refine Finset.sum_congr rfl fun g _ => ?_
      congr 2
      ext i j
      by_cases hi : i ∈ I
      · simp [hi]
      · by_cases hir : i = r
        · subst hir; simp [hi]
        · simp [hi, hir]
    simp_rw [hterm, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    -- Biject `Fin m × (I → Fin m)` with `((insert r I : Finset (Fin n)) → Fin m)`
    let eFun : (Fin m × (I → Fin m)) ≃ ({x : Fin n // x ∈ insert r I} → Fin m) :=
      { toFun := fun p x =>
          if h : x.1 = r then p.1
          else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun f => (f ⟨r, Finset.mem_insert_self r I⟩,
          fun x => f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        left_inv := fun ⟨k, g⟩ => by
          ext
          · simp
          · rename_i x
            have hx : x.1 ≠ r := fun h => hr (h ▸ x.2)
            simp [hx]
        right_inv := fun f => by
          ext x
          by_cases hx : x.1 = r
          · simp only [hx, ↓reduceDIte]
            have hsub : (⟨r, Finset.mem_insert_self r I⟩ : {y : Fin n // y ∈ insert r I}) = x :=
              Subtype.ext hx.symm
            rw [hsub]
          · simp [hx] }
    refine Fintype.sum_equiv eFun _ _ fun ⟨k, g⟩ => ?_
    have hprod :
        c r k * ∏ i : I, c i.1 (g i) =
          ∏ i : {x : Fin n // x ∈ insert r I}, c i.1 (eFun (k, g) i) := by
      have h1 :
          ∏ i : {x : Fin n // x ∈ insert r I}, c i.1 (eFun (k, g) i) =
            ∏ x ∈ (insert r I).attach, c x.1 (eFun (k, g) x) := rfl
      rw [h1]
      have hmem : (⟨r, Finset.mem_insert_self r I⟩ : {x : Fin n // x ∈ insert r I}) ∈
          (insert r I).attach := Finset.mem_attach _ _
      rw [← Finset.mul_prod_erase _ _ hmem]
      congr 1
      · simp [eFun]
      · refine Finset.prod_nbij (fun x : I => (⟨x.1, Finset.mem_insert_of_mem x.2⟩ :
            {x : Fin n // x ∈ insert r I})) ?_ ?_ ?_ ?_
        · intro x _
          simp only [Finset.mem_erase, Finset.mem_attach, and_true]
          intro h
          have hx : x.1 = r := congrArg Subtype.val h
          exact hr (hx ▸ x.2)
        · intro a _ b _ hab
          have hval : (⟨a.1, Finset.mem_insert_of_mem a.2⟩ : {x : Fin n // x ∈ insert r I}).1 =
              (⟨b.1, Finset.mem_insert_of_mem b.2⟩ : {x : Fin n // x ∈ insert r I}).1 :=
            congrArg Subtype.val hab
          exact Subtype.ext hval
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_attach, and_true] at hy
          have hyr : y.1 ≠ r := fun h => hy (Subtype.ext h)
          exact ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hyr⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Subtype.ext rfl⟩
        · intro x _
          have hx : x.1 ≠ r := fun h => hr (h ▸ x.2)
          simp [eFun, hx]
    rw [← mul_assoc, hprod]
    congr 2
    ext i j
    by_cases hi : i ∈ I
    · have hir : i ≠ r := fun h => hr (h ▸ hi)
      have hi' : i ∈ insert r I := Finset.mem_insert_of_mem hi
      simp [hi, eFun, hir]
    · by_cases hir : i = r
      · subst hir
        simp [hi, eFun]
      · have hi' : i ∉ insert r I := by simp [hi, hir]
        simp [hi, hir]

/-- Extending a permutation on `I` to a permutation on `Fin n` fixing `Iᶜ` preserves the sign. -/
lemma sign_extendDomain_finset {n : ℕ} (I : Finset (Fin n)) (π : Equiv.Perm I) :
    Equiv.Perm.sign (Equiv.Perm.ofSubtype π) = Equiv.Perm.sign π := by
  exact Equiv.Perm.sign_ofSubtype π

/-- The row-subset Cauchy–Binet formula for `M_I` (rows `i ∈ I` from `Hpole`, rows `i ∉ I` from `Hpoly`). -/
lemma det_mixed_Hpole_Hpoly (q : ℕ) (z a b d : ℤ) (I : Finset (Fin (paramC q)))
    {s : ℕ} (hIcard : I.card = s) :
    (Matrix.of fun i j : Fin (paramC q) =>
        if i ∈ I then Hpole q z a b d i j else Hpoly q z b d i j).det =
      ∑ S ∈ (Finset.univ : Finset (Fin (paramA q + 1))).powersetCard s,
        let eI : Fin s ≃o I := I.orderIsoOfFin hIcard
        let f0 : Fin s → Fin (paramA q + 1) := fun t =>
          if h : S.card = s then (S.orderIsoOfFin h t).1 else 0
        (∏ k ∈ S, poleWeight q z a b d k.1) *
          (Matrix.of fun u v : Fin s => (-((f0 u : ℕ) : ℚ)) ^ ((eI v).1 : ℕ)).det *
          (Matrix.of fun i j : Fin (paramC q) =>
            if hi : i ∈ I then (-((f0 (eI.symm ⟨i, hi⟩) : ℕ) : ℚ)) ^ (j : ℕ)
            else Hpoly q z b d i j).det := by
  subst hIcard
  -- Express `Hpole i j` as `∑ k : Fin (A+1), (poleWeight k * (-k)^i) * (-k)^j`
  have hHpole_eq : ∀ i j : Fin (paramC q),
      Hpole q z a b d i j =
        ∑ k : Fin (paramA q + 1),
          (poleWeight q z a b d k.1 * (-((k : ℕ) : ℚ)) ^ (i : ℕ)) *
            (-((k : ℕ) : ℚ)) ^ (j : ℕ) := by
    intro i j
    unfold Hpole LqPole poleWeight
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((cCoeff q k : ℚ) * (z : ℚ) ^ k *
        (-(a : ℚ) + (b : ℚ) * harm1 k (z : ℚ)⁻¹ - (d : ℚ) * harm2 k (z : ℚ)⁻¹) *
        (-(k : ℚ)) ^ (i : ℕ)) * (-(k : ℚ)) ^ (j : ℕ))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X, pow_add]
    ring
  have hmat_eq :
      (Matrix.of fun i j : Fin (paramC q) =>
          if i ∈ I then Hpole q z a b d i j else Hpoly q z b d i j) =
        Matrix.of fun i j : Fin (paramC q) =>
          if i ∈ I then
            ∑ k : Fin (paramA q + 1),
              (poleWeight q z a b d k.1 * (-((k : ℕ) : ℚ)) ^ (i : ℕ)) *
                (-((k : ℕ) : ℚ)) ^ (j : ℕ)
          else Hpoly q z b d i j := by
    ext i j
    by_cases hi : i ∈ I <;> simp [hi, hHpole_eq]
  rw [hmat_eq, det_sum_rows_finset]
  -- Drop non-injective `f : I → Fin (A+1)` because two rows are equal
  have hnoninj :
      ∑ f : I → Fin (paramA q + 1),
        (∏ i : I, poleWeight q z a b d (f i).1 * (-((f i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
          (Matrix.of fun i j : Fin (paramC q) =>
            if hi : i ∈ I then (-((f ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det =
      ∑ f ∈ Finset.univ.filter (fun f : I → Fin (paramA q + 1) => Function.Injective f),
        (∏ i : I, poleWeight q z a b d (f i).1 * (-((f i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
          (Matrix.of fun i j : Fin (paramC q) =>
            if hi : i ∈ I then (-((f ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    rw [Finset.mem_filter] at hf
    have hnot : ¬ Function.Injective f := fun hinj => hf ⟨Finset.mem_univ f, hinj⟩
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨x, y, hxy, hne⟩
    have hdet0 :
        (Matrix.of fun i j : Fin (paramC q) =>
          if hi : i ∈ I then (-((f ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := x.1) (j := y.1) (fun h => hne (Subtype.ext h))
      ext j
      simp [x.2, y.2, hxy]
    rw [hdet0, mul_zero]
  rw [hnoninj]
  -- Group injective `f : I → Fin (A+1)` by their image `S = Finset.image f univ`
  have hfiber :
      ∑ f ∈ Finset.univ.filter (fun f : I → Fin (paramA q + 1) => Function.Injective f),
        (∏ i : I, poleWeight q z a b d (f i).1 * (-((f i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
          (Matrix.of fun i j : Fin (paramC q) =>
            if hi : i ∈ I then (-((f ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det =
      ∑ S ∈ (Finset.univ : Finset (Fin (paramA q + 1))).powersetCard I.card,
        ∑ f ∈ (Finset.univ.filter (fun f : I → Fin (paramA q + 1) => Function.Injective f)).filter
            (fun f => Finset.image f Finset.univ = S),
          (∏ i : I, poleWeight q z a b d (f i).1 * (-((f i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
            (Matrix.of fun i j : Fin (paramC q) =>
              if hi : i ∈ I then (-((f ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun f hf => ?_) _
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hf.2, Finset.card_univ, Fintype.card_coe]
  rw [hfiber]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = I.card := (Finset.mem_powersetCard.mp hS).2
  set eI : Fin I.card ≃o I := I.orderIsoOfFin rfl
  set eS : Fin I.card ≃o S := S.orderIsoOfFin hScard
  let f0 : Fin I.card → Fin (paramA q + 1) := fun t => (eS t).1
  dsimp only
  simp only [hScard, ↓reduceDIte]
  change _ = (∏ k ∈ S, poleWeight q z a b d k.1) *
      (Matrix.of fun u v : Fin I.card => (-((f0 u : ℕ) : ℚ)) ^ ((eI v).1 : ℕ)).det *
      (Matrix.of fun i j : Fin (paramC q) =>
        if hi : i ∈ I then (-((f0 (eI.symm ⟨i, hi⟩) : ℕ) : ℚ)) ^ (j : ℕ)
        else Hpoly q z b d i j).det
  -- Biject `π : Equiv.Perm (Fin I.card)` with injective `f : I → Fin (A+1)` of image `S`
  let toF : Equiv.Perm (Fin I.card) → (I → Fin (paramA q + 1)) :=
    fun π x => f0 (π (eI.symm x))
  have hsum_perm :
      ∑ f ∈ (Finset.univ.filter (fun f : I → Fin (paramA q + 1) => Function.Injective f)).filter
          (fun f => Finset.image f Finset.univ = S),
        (∏ i : I, poleWeight q z a b d (f i).1 * (-((f i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
          (Matrix.of fun i j : Fin (paramC q) =>
            if hi : i ∈ I then (-((f ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det =
      ∑ π : Equiv.Perm (Fin I.card),
        (∏ i : I, poleWeight q z a b d (toF π i).1 * (-((toF π i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
          (Matrix.of fun i j : Fin (paramC q) =>
            if hi : i ∈ I then (-((toF π ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det := by
    symm
    refine Finset.sum_nbij toF ?_ ?_ ?_ ?_
    · intro π _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have h1 : eS (π (eI.symm x)) = eS (π (eI.symm y)) := Subtype.ext hxy
        exact eI.symm.injective (π.injective (eS.injective h1))
      · ext k
        simp only [Finset.mem_image, Finset.mem_univ, true_and, toF, f0]
        constructor
        · rintro ⟨x, rfl⟩; exact (eS _).2
        · intro hk
          refine ⟨eI (π.symm (eS.symm ⟨k, hk⟩)), ?_⟩
          simp
    · intro π₁ _ π₂ _ hEq
      ext t
      have h1 := congrFun hEq (eI t)
      simp only [toF, f0, OrderIso.symm_apply_apply] at h1
      exact congrArg Fin.val (eS.injective (Subtype.ext h1))
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨hinj, himg⟩
      have hmem : ∀ t : Fin I.card, f (eI t) ∈ S := by
        intro t
        rw [← himg]
        exact Finset.mem_image.mpr ⟨eI t, Finset.mem_univ _, rfl⟩
      let g : Fin I.card → Fin I.card := fun t => eS.symm ⟨f (eI t), hmem t⟩
      have hg_inj : Function.Injective g := by
        intro a b hab
        have h1 := congrArg (fun u => (eS u).1) hab
        simp only [g, OrderIso.apply_symm_apply] at h1
        exact eI.injective (hinj h1)
      let π : Equiv.Perm (Fin I.card) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨π, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      simp [toF, f0, π, g]
    · intro _ _; rfl
  rw [hsum_perm]
  -- For each `π`, factor out `∏ k ∈ S, w_k`, `sign π`, and `det (N_mat f0)`
  have hterm_perm : ∀ π : Equiv.Perm (Fin I.card),
      (∏ i : I, poleWeight q z a b d (toF π i).1 * (-((toF π i : ℕ) : ℚ)) ^ (i.1 : ℕ)) *
        (Matrix.of fun i j : Fin (paramC q) =>
          if hi : i ∈ I then (-((toF π ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j).det =
      ((∏ k ∈ S, poleWeight q z a b d k.1) *
        (Matrix.of fun i j : Fin (paramC q) =>
          if hi : i ∈ I then (-((f0 (eI.symm ⟨i, hi⟩) : ℕ) : ℚ)) ^ (j : ℕ)
          else Hpoly q z b d i j).det) *
        ((Equiv.Perm.sign π : ℚ) *
          ∏ v : Fin I.card, (-((f0 (π v) : ℕ) : ℚ)) ^ ((eI v).1 : ℕ)) := by
    intro π
    rw [Finset.prod_mul_distrib]
    have hw_prod :
        ∏ i : I, poleWeight q z a b d (toF π i).1 = ∏ k ∈ S, poleWeight q z a b d k.1 := by
      have h1 : ∏ k ∈ S, poleWeight q z a b d k.1 = ∏ k : S, poleWeight q z a b d k.1.1 := by
        rw [← Finset.prod_attach S]
        rfl
      rw [h1]
      let eIS : I ≃ S := (eI.toEquiv.symm.trans π).trans eS.toEquiv
      exact Fintype.prod_equiv eIS _ _ fun i => rfl
    have hv_prod :
        ∏ i : I, (-((toF π i : ℕ) : ℚ)) ^ (i.1 : ℕ) =
          ∏ v : Fin I.card, (-((f0 (π v) : ℕ) : ℚ)) ^ ((eI v).1 : ℕ) := by
      exact (Fintype.prod_equiv eI.toEquiv _ _ fun v => by simp [toF]).symm
    -- Permute the rows of `N_mat f0` by `π` on `I`
    let πI : Equiv.Perm I := (eI.toEquiv.symm.trans π).trans eI.toEquiv
    let πFull : Equiv.Perm (Fin (paramC q)) := Equiv.Perm.ofSubtype πI
    have hsign_full : Equiv.Perm.sign πFull = Equiv.Perm.sign π := by
      rw [sign_extendDomain_finset]
      change Equiv.Perm.sign (eI.toEquiv.symm.trans (π.trans eI.toEquiv)) = Equiv.Perm.sign π
      rw [show (eI.toEquiv.symm.trans (π.trans eI.toEquiv)) = eI.toEquiv.permCongr π by rfl]
      exact Equiv.Perm.sign_permCongr eI.toEquiv π
    have hN_sub :
        (Matrix.of fun i j : Fin (paramC q) =>
          if hi : i ∈ I then (-((toF π ⟨i, hi⟩ : ℕ) : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j) =
        (Matrix.of fun i j : Fin (paramC q) =>
          if hi : i ∈ I then (-((f0 (eI.symm ⟨i, hi⟩) : ℕ) : ℚ)) ^ (j : ℕ)
          else Hpoly q z b d i j).submatrix πFull id := by
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
      by_cases hi : i ∈ I
      · have hπi : πFull i = (πI ⟨i, hi⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem πI hi
        have hπmem : πFull i ∈ I := hπi ▸ (πI ⟨i, hi⟩).2
        simp only [hi, hπmem, ↓reduceDIte, toF]
        congr 3
        have : (⟨πFull i, hπmem⟩ : I) = πI ⟨i, hi⟩ := Subtype.ext hπi
        rw [this]
        simp [πI]
      · have hπi : πFull i = i := Equiv.Perm.ofSubtype_apply_of_not_mem πI hi
        simp [hi, hπi]
    rw [hN_sub, Matrix.det_permute, hsign_full, hw_prod, hv_prod]
    ring
  simp_rw [hterm_perm, ← Finset.mul_sum]
  have hdetV :
      (Matrix.of fun u v : Fin I.card => (-((f0 u : ℕ) : ℚ)) ^ ((eI v).1 : ℕ)).det =
        ∑ π : Equiv.Perm (Fin I.card),
          (Equiv.Perm.sign π : ℚ) *
            ∏ v : Fin I.card, (-((f0 (π v) : ℕ) : ℚ)) ^ ((eI v).1 : ℕ) := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Matrix.of_apply]
  rw [← hdetV]
  ring

/-- Special case `I = Finset.univ`: Cauchy–Binet formula for `det (Hpole)`. -/
lemma strictMono_fin_id {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) : ∀ i, f i = i := by
  have hge : ∀ i : Fin n, i.1 ≤ (f i).1 := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (by simp [Fin.lt_def])
      have h1 : k ≤ (f ⟨k, by omega⟩).1 := ih (by omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
  have hle : ∀ i : Fin n, (f i).1 ≤ i.1 := by
    intro i
    by_contra h
    have hgt : i.1 < (f i).1 := by omega
    have hrec : ∀ d : ℕ, (hd : i.1 + d < n) → i.1 + d < (f ⟨i.1 + d, hd⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simpa using hgt
      | succ d ih =>
        intro hd
        have hlt : f ⟨i.1 + d, by omega⟩ < f ⟨i.1 + (d + 1), hd⟩ := hf (by simp [Fin.lt_def])
        have h1 := ih (by omega)
        exact lt_of_le_of_lt (Nat.succ_le_of_lt h1) hlt
    have := hrec (n - 1 - i.1) (by omega)
    have hlt_n := (f ⟨i.1 + (n - 1 - i.1), by omega⟩).2
    omega
  intro i
  exact Fin.ext (le_antisymm (hle i) (hge i))

lemma det_Hpole_eq_sum_vandermonde_sq (q : ℕ) (z a b d : ℤ) :
    (Hpole q z a b d).det =
      ∑ S ∈ (Finset.univ : Finset (Fin (paramA q + 1))).powersetCard (paramC q),
        (∏ k ∈ S, poleWeight q z a b d k.1) *
          (qVandermondeProd (fun t : Fin (paramC q) =>
            if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) ^ 2 := by
  have hcard : (Finset.univ : Finset (Fin (paramC q))).card = paramC q := Finset.card_fin _
  have h1 := det_mixed_Hpole_Hpoly q z a b d Finset.univ hcard
  have hlhs :
      (Matrix.of fun i j : Fin (paramC q) =>
        if i ∈ (Finset.univ : Finset (Fin (paramC q))) then Hpole q z a b d i j
        else Hpoly q z b d i j) = Hpole q z a b d := by
    ext i j; simp
  rw [hlhs] at h1
  rw [h1]
  have heI : ∀ v : Fin (paramC q),
      ((Finset.univ : Finset (Fin (paramC q))).orderIsoOfFin hcard v).1 = v :=
    strictMono_fin_id _ (fun a b hab => (Finset.orderIsoOfFin _ hcard).strictMono hab)
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = paramC q := (Finset.mem_powersetCard.mp hS).2
  set v : Fin (paramC q) → ℚ := fun t => ((S.orderIsoOfFin hScard t).1 : ℚ)
  dsimp only
  simp only [hScard, ↓reduceDIte, Finset.mem_univ]
  have hM1 :
      (Matrix.of fun u j : Fin (paramC q) =>
        (-(((S.orderIsoOfFin hScard u).1 : ℕ) : ℚ)) ^
          (((Finset.univ : Finset (Fin (paramC q))).orderIsoOfFin hcard j).1 : ℕ)) =
      Matrix.of fun u j : Fin (paramC q) => (-v u) ^ (j : ℕ) := by
    ext u j
    simp only [Matrix.of_apply, v, heI j]
  have hM2 :
      (Matrix.of fun i j : Fin (paramC q) =>
        (-(((S.orderIsoOfFin hScard ((Finset.univ.orderIsoOfFin hcard).symm ⟨i, Finset.mem_univ i⟩)).1 : ℕ) : ℚ)) ^
          (j : ℕ)) =
      Matrix.of fun i j : Fin (paramC q) => (-v i) ^ (j : ℕ) := by
    ext i j
    simp only [Matrix.of_apply, v]
    have hsymm : ((Finset.univ : Finset (Fin (paramC q))).orderIsoOfFin hcard).symm
        ⟨i, Finset.mem_univ i⟩ = i := by
      apply ((Finset.univ : Finset (Fin (paramC q))).orderIsoOfFin hcard).injective
      apply Subtype.ext
      simp only [OrderIso.apply_symm_apply]
      exact (heI i).symm
    rw [hsymm]
  rw [hM1, hM2, det_vandermonde_eq, mul_assoc, ← sq, qVandermondeProd_neg_sq]

end DeterminantExpansion


/-! ## 7. Valuation Counting, Leading Coefficient Factorization, and Proposition 3.5 -/

section Proposition35

/-- Pointwise `q`-adic valuation lower bound on `poleWeight q z a b d k` for `0 ≤ k ≤ 4q`. -/
def wValLower (q k : ℕ) : ℤ :=
  if k % q = 0 then (if k = 0 then 0 else -2)
  else if k % q ≤ paramB q then (if k < q then 1 else -1)
  else (if k < q then 3 else 1)

lemma poleWeight_qValGe_wValLower {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) {k : ℕ} (hk : k ≤ paramA q) :
    QValGe q (wValLower q k) (poleWeight q z a b d k) := by
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  set m := k / q
  set r := k % q
  have hkr : m * q + r = k := by
    have := Nat.div_add_mod k q
    rw [mul_comm] at this
    exact this
  have hr_lt : r < q := Nat.mod_lt k hqpos
  have hm_le : m ≤ 4 := by
    unfold paramA at hk
    have : m * q ≤ 4 * q := by omega
    exact Nat.le_of_mul_le_mul_right this hqpos
  unfold wValLower
  by_cases hr0 : r = 0
  · change QValGe q (if r = 0 then (if k = 0 then 0 else -2)
      else if r ≤ paramB q then (if k < q then 1 else -1)
      else (if k < q then 3 else 1)) (poleWeight q z a b d k)
    simp only [hr0, ↓reduceIte]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      exact poleWeight_zero_qValGe hq
    · simp only [hk0, ↓reduceIte]
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
        rw [hm0, zero_mul, hr0, add_zero] at hkr
        exact hk0 hkr.symm
      have hk_eq : k = m * q := by rw [← hkr, hr0, add_zero]
      rw [hk_eq]
      exact (poleWeight_r0_qValGe_and_residue hz hq hq0 hm1 hm_le).1
  · change QValGe q (if r = 0 then (if k = 0 then 0 else -2)
      else if r ≤ paramB q then (if k < q then 1 else -1)
      else (if k < q then 3 else 1)) (poleWeight q z a b d k)
    simp only [hr0, ↓reduceIte]
    have hr1 : 1 ≤ r := by omega
    have hm_le3 : m ≤ 3 := by
      unfold paramA at hk
      by_contra hgt
      have hm4 : m = 4 := by omega
      rw [hm4] at hkr
      omega
    by_cases hrB : r ≤ paramB q
    · simp only [hrB, ↓reduceIte]
      by_cases hkq : k < q
      · simp only [hkq, ↓reduceIte]
        have hm0 : m = 0 := Nat.div_eq_of_lt hkq
        have hk_eq : k = r := by rw [← hkr, hm0, zero_mul, zero_add]
        rw [hk_eq]
        exact poleWeight_low_m0_qValGe hz hq hq0 hr1 hrB
      · simp only [hkq, ↓reduceIte]
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
          rw [hm0, zero_mul, zero_add] at hkr
          omega
        rw [← hkr]
        exact (poleWeight_low_qValGe_and_residue hz hq hq0 hm1 hm_le3 hr1 hrB).1
    · simp only [hrB, ↓reduceIte]
      have hr1' : paramB q + 1 ≤ r := by omega
      have hr2' : r ≤ q - 1 := by omega
      by_cases hkq : k < q
      · simp only [hkq, ↓reduceIte]
        have hm0 : m = 0 := Nat.div_eq_of_lt hkq
        have hk_eq : k = r := by rw [← hkr, hm0, zero_mul, zero_add]
        rw [hk_eq]
        exact poleWeight_high_m0_qValGe hz hq hq0 hr1' hr2'
      · simp only [hkq, ↓reduceIte]
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
          rw [hm0, zero_mul, zero_add] at hkr
          omega
        rw [← hkr]
        exact (poleWeight_high_qValGe_and_residue hz hq hq0 hm1 hm_le3 hr1' hr2').1

/-- Residue-class slice of `S ⊆ Fin (A + 1)`. -/
def classSlice (q : ℕ) (S : Finset (Fin (paramA q + 1))) (r : Fin q) :
    Finset (Fin (paramA q + 1)) :=
  S.filter (fun k => k.1 % q = r.1)

lemma sum_classSlice_card {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1))) :
    ∑ r : Fin q, (classSlice q S r).card = S.card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin q)))
    (f := fun k : Fin (paramA q + 1) => (⟨k.1 % q, Nat.mod_lt k.1 hq.pos⟩ : Fin q))
    (fun k _ => Finset.mem_univ _)
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1

lemma sum_wValLower_eq_sum_classSlice {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1))) :
    ∑ k ∈ S, wValLower q k.1 = ∑ r : Fin q, ∑ k ∈ classSlice q S r, wValLower q k.1 := by
  have h := Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (Fin q)))
    (g := fun k : Fin (paramA q + 1) => (⟨k.1 % q, Nat.mod_lt k.1 hq.pos⟩ : Fin q))
    (fun k _ => Finset.mem_univ _) (fun k => wValLower q k.1)
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  simp [classSlice, Fin.ext_iff]

lemma card_intraClass_pairs {q s : ℕ} (hq : q.Prime)
    (S : Finset (Fin (paramA q + 1))) (hScard : S.card = s) :
    ((vandermondePairs s).filter (fun p =>
        ((S.orderIsoOfFin hScard p.1).1 : ℕ) % q =
          ((S.orderIsoOfFin hScard p.2).1 : ℕ) % q)).card =
      ∑ r : Fin q, (classSlice q S r).card.choose 2 := by
  set eS := S.orderIsoOfFin hScard
  let intra := (vandermondePairs s).filter (fun p => (eS p.1).1.1 % q = (eS p.2).1.1 % q)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := intra) (t := (Finset.univ : Finset (Fin q)))
    (f := fun p => (⟨(eS p.1).1.1 % q, Nat.mod_lt _ hq.pos⟩ : Fin q))
    (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.card_powersetCard 2 (classSlice q S r)]
  refine Finset.card_bij (fun p _ => ({(eS p.1).1, (eS p.2).1} : Finset (Fin (paramA q + 1)))) ?_ ?_ ?_
  · intro p hp
    simp only [intra, Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
      true_and, Fin.ext_iff] at hp
    rcases hp with ⟨⟨hlt, hmod⟩, hr1⟩
    rw [Finset.mem_powersetCard]
    have hne : (eS p.1).1 ≠ (eS p.2).1 := ne_of_lt (eS.strictMono hlt)
    refine ⟨?_, Finset.card_pair hne⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨(eS p.1).2, hr1⟩
    · exact Finset.mem_filter.mpr ⟨(eS p.2).2, hmod.symm.trans hr1⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [intra, Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
      true_and] at hp₁ hp₂
    have hlt1 : (eS p₁.1).1 < (eS p₁.2).1 := eS.strictMono hp₁.1.1
    have hlt2 : (eS p₂.1).1 < (eS p₂.2).1 := eS.strictMono hp₂.1.1
    have hmem1 : (eS p₁.1).1 ∈ ({(eS p₂.1).1, (eS p₂.2).1} : Finset _) := by
      rw [← hEq]; exact Finset.mem_insert_self _ _
    have hmem2 : (eS p₁.2).1 ∈ ({(eS p₂.1).1, (eS p₂.2).1} : Finset _) := by
      rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    have h1 : (eS p₁.1).1 = (eS p₂.1).1 := by
      rcases hmem1 with h | h
      · exact h
      · rcases hmem2 with h' | h'
        · exfalso; exact not_lt.mpr (le_of_lt hlt2) (h' ▸ h ▸ hlt1)
        · exfalso; exact ne_of_lt hlt1 (h.trans h'.symm)
    have h2 : (eS p₁.2).1 = (eS p₂.2).1 := by
      rcases hmem2 with h' | h'
      · exfalso; exact ne_of_lt hlt1 (h1.trans h'.symm)
      · exact h'
    exact Prod.ext (eS.injective (Subtype.ext h1)) (eS.injective (Subtype.ext h2))
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rcases hT with ⟨hTsub, hTcard⟩
    rw [Finset.card_eq_two] at hTcard
    rcases hTcard with ⟨x, y, hxy, rfl⟩
    have hx : x ∈ classSlice q S r := hTsub (Finset.mem_insert_self _ _)
    have hy : y ∈ classSlice q S r := hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [classSlice, Finset.mem_filter] at hx hy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨(eS.symm ⟨x, hx.1⟩, eS.symm ⟨y, hy.1⟩), ?_, ?_⟩
      · simp only [intra, Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
          true_and, OrderIso.apply_symm_apply, Fin.ext_iff]
        exact ⟨⟨eS.symm.strictMono hlt, hx.2.trans hy.2.symm⟩, hx.2⟩
      · simp
    · refine ⟨(eS.symm ⟨y, hy.1⟩, eS.symm ⟨x, hx.1⟩), ?_, ?_⟩
      · simp only [intra, Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
          true_and, OrderIso.apply_symm_apply, Fin.ext_iff]
        exact ⟨⟨eS.symm.strictMono hgt, hy.2.trans hx.2.symm⟩, hy.2⟩
      · simp [Finset.pair_comm]

lemma qVandermondeProd_qValGe_intraClass {q s : ℕ} (hq : q.Prime)
    (S : Finset (Fin (paramA q + 1))) (hScard : S.card = s) :
    QValGe q (∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
      (qVandermondeProd (fun t : Fin s => ((S.orderIsoOfFin hScard t).1 : ℚ))) := by
  set eS := S.orderIsoOfFin hScard
  let P : Fin s × Fin s → Prop := fun p => (eS p.1).1.1 % q = (eS p.2).1.1 % q
  have hval : ∀ p ∈ vandermondePairs s,
      QValGe q (if P p then 1 else 0) (((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) := by
    intro p _
    by_cases hp : P p
    · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
      have hdvd : (q : ℤ) ∣ (((eS p.2).1.1 : ℤ) - ((eS p.1).1.1 : ℤ)) := by
        have hmod : ((eS p.1).1.1 : ℤ) % (q : ℤ) = ((eS p.2).1.1 : ℤ) % (q : ℤ) := by
          exact_mod_cast hp
        exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      rcases hdvd with ⟨m, hm⟩
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      unfold QValGe
      have heq : (((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) / (q : ℚ) ^ (1 : ℤ) = (m : ℚ) := by
        have hmQ : ((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ) = (q : ℚ) * (m : ℚ) := by exact_mod_cast hm
        rw [zpow_one, hmQ]
        field_simp [hq0]
      rw [heq]
      exact isQInt_intCast hq m
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]
      exact qValGe_zero_iff.mpr (isQInt_sub hq (isQInt_natCast hq _) (isQInt_natCast hq _))
  have hprod := qValGe_prod hq (vandermondePairs s) (fun p => if P p then (1 : ℤ) else 0)
    (fun p => ((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) hval
  have hsum_eq :
      ∑ p ∈ vandermondePairs s, (if P p then (1 : ℤ) else 0) =
        ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ) := by
    rw [Finset.sum_boole, ← Nat.cast_sum, ← card_intraClass_pairs hq S hScard]
  rw [hsum_eq] at hprod
  exact hprod

lemma vandermonde_dvd_det_pow_matrix {s : ℕ} (exp : Fin s → ℕ) (v : Fin s → ℤ) :
    qVandermondeProd v ∣ (Matrix.of fun i j : Fin s => (v i) ^ (exp j)).det := by
  let M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) ℤ) :=
    Matrix.of fun i j => (MvPolynomial.X i) ^ (exp j)
  have halt : ∀ a b : Fin s, a < b →
      MvPolynomial.aeval (R := ℤ)
        (fun k : Fin s => if k = a then (MvPolynomial.X b : MvPolynomial (Fin s) ℤ)
          else MvPolynomial.X k) M.det = 0 := by
    intro a b hab
    let ev := MvPolynomial.aeval (R := ℤ)
      (fun k : Fin s => if k = a then (MvPolynomial.X b : MvPolynomial (Fin s) ℤ)
        else MvPolynomial.X k)
    change ev.toRingHom M.det = 0
    rw [RingHom.map_det]
    apply Matrix.det_zero_of_row_eq (i := a) (j := b) (ne_of_lt hab)
    ext j
    simp [M, ev, ne_of_gt hab]
  obtain ⟨Q, hQ⟩ := vandermonde_dvd_mvPoly_of_alternating M.det halt
  refine ⟨MvPolynomial.eval v Q, ?_⟩
  have hev := congrArg (MvPolynomial.eval v) hQ
  rw [map_mul, map_prod] at hev
  have hdet : MvPolynomial.eval v M.det = (Matrix.of fun i j : Fin s => (v i) ^ (exp j)).det := by
    rw [RingHom.map_det]
    congr 1; ext i j; simp [M]
  rw [hdet] at hev
  simpa [qVandermondeProd] using hev

lemma det_V_qValGe {q s : ℕ} (hq : q.Prime) (I : Finset (Fin (paramC q))) (hIcard : I.card = s)
    (S : Finset (Fin (paramA q + 1))) (hScard : S.card = s) :
    QValGe q (∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
      (Matrix.of fun u v : Fin s =>
        (-(((S.orderIsoOfFin hScard u).1 : ℕ) : ℚ)) ^ (((I.orderIsoOfFin hIcard v).1 : ℕ))).det := by
  set eS := S.orderIsoOfFin hScard
  set eI := I.orderIsoOfFin hIcard
  let M_int : Matrix (Fin s) (Fin s) ℤ :=
    Matrix.of fun u v => (-((eS u).1.1 : ℤ)) ^ ((eI v).1.1)
  have hdet_cast :
      (Matrix.of fun u v : Fin s => (-((eS u).1.1 : ℚ)) ^ ((eI v).1.1)).det = (M_int.det : ℚ) := by
    change _ = (Int.castRingHom ℚ) M_int.det
    rw [RingHom.map_det]
    congr 1; ext u v; simp [M_int]
  have hdvd : qVandermondeProd (fun u : Fin s => -((eS u).1.1 : ℤ)) ∣ M_int.det :=
    vandermonde_dvd_det_pow_matrix (fun v => (eI v).1.1) (fun u => -((eS u).1.1 : ℤ))
  rcases hdvd with ⟨c, hc⟩
  have hvp_neg :
      ((qVandermondeProd (fun u : Fin s => -((eS u).1.1 : ℤ)) : ℤ) : ℚ) =
        (-1 : ℚ) ^ (vandermondePairs s).card *
          qVandermondeProd (fun u : Fin s => ((eS u).1.1 : ℚ)) := by
    unfold qVandermondeProd
    push_cast
    have hcongr :
        ∏ p ∈ vandermondePairs s, (-((eS p.2).1.1 : ℚ) - -((eS p.1).1.1 : ℚ)) =
          ∏ p ∈ vandermondePairs s, ((-1 : ℚ) * (((eS p.2).1.1 : ℚ) - ((eS p.1).1.1 : ℚ))) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const]
  rw [hdet_cast, hc]
  have hc_cast : ((qVandermondeProd (fun u : Fin s => -((eS u).1.1 : ℤ)) * c : ℤ) : ℚ) =
      qVandermondeProd (fun u : Fin s => ((eS u).1.1 : ℚ)) *
        ((-1 : ℚ) ^ (vandermondePairs s).card * (c : ℚ)) := by
    rw [Int.cast_mul, hvp_neg]; ring
  rw [hc_cast]
  have h1 := qVandermondeProd_qValGe_intraClass hq S hScard
  have h2 := qValGe_zero_iff.mpr (isQInt_mul hq
    (isQInt_pow hq (isQInt_neg (isQInt_one hq)) (vandermondePairs s).card) (isQInt_intCast hq c))
  simpa only [add_zero] using qValGe_mul hq h1 h2

lemma det_N_qValGe {q s : ℕ} {z b d : ℤ} (hz1 : z ≠ 1) (hq : q.Prime) (hq0 : Q0 z d < q)
    (I : Finset (Fin (paramC q))) (hIcard : I.card = s)
    (S : Finset (Fin (paramA q + 1))) (hScard : S.card = s) :
    QValGe q (4 * ((paramC q - s : ℕ) : ℤ) + ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
      (Matrix.of fun i j : Fin (paramC q) =>
        if hi : i ∈ I then (-(((S.orderIsoOfFin hScard ((I.orderIsoOfFin hIcard).symm ⟨i, hi⟩)).1 : ℕ) : ℚ)) ^ (j : ℕ)
        else Hpoly q z b d i j).det := by
  set eS := S.orderIsoOfFin hScard
  set eI := I.orderIsoOfFin hIcard
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  let D : ℕ := ∏ i : Fin (paramC q), ∏ j : Fin (paramC q),
    ((Hpoly q z b d i j) / (q : ℚ) ^ (4 : ℤ)).den
  have hD_ndvd : ¬ q ∣ D := by
    intro hd
    have hprod_ndvd : ∀ (T : Finset (Fin (paramC q))) (g : Fin (paramC q) → ℕ),
        (∀ x ∈ T, ¬ q ∣ g x) → ¬ q ∣ ∏ x ∈ T, g x := by
      intro T g hg
      induction T using Finset.induction_on with
      | empty => simpa using hq.not_dvd_one
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, hq.dvd_mul]
        rintro (h1 | h2)
        · exact hg a (Finset.mem_insert_self a T) h1
        · exact ih (fun x hx => hg x (Finset.mem_insert_of_mem hx)) h2
    exact hprod_ndvd Finset.univ _ (fun i _ =>
      hprod_ndvd Finset.univ _ (fun j _ => Hpoly_entry_qValGe_four hz1 hq hq0 i j)) hd
  have hD_pos : 0 < D := by
    apply Finset.prod_pos; intro i _; apply Finset.prod_pos; intro j _; exact Rat.den_pos _
  have hB_int : ∀ i j : Fin (paramC q),
      ∃ m : ℤ, (D : ℚ) * ((Hpoly q z b d i j) / (q : ℚ) ^ (4 : ℤ)) = (m : ℚ) := by
    intro i j
    set x := (Hpoly q z b d i j) / (q : ℚ) ^ (4 : ℤ)
    have hdvd_den : x.den ∣ D := by
      have h1 : x.den ∣ ∏ j' : Fin (paramC q), ((Hpoly q z b d i j') / (q : ℚ) ^ (4 : ℤ)).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have h2 : (∏ j' : Fin (paramC q), ((Hpoly q z b d i j') / (q : ℚ) ^ (4 : ℤ)).den) ∣ D :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact dvd_trans h1 h2
    rcases hdvd_den with ⟨k, hk⟩
    refine ⟨x.num * (k : ℤ), ?_⟩
    have hxden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    calc
      (D : ℚ) * x = ((x.den * k : ℕ) : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) := by
        rw [hk, Rat.num_div_den]
      _ = ((x.num * (k : ℤ) : ℤ) : ℚ) := by
        push_cast
        field_simp [hxden0]
  choose B hB using hB_int
  let scale : Fin (paramC q) → ℚ := fun i => if i ∈ I then 1 else (D : ℚ) / (q : ℚ) ^ (4 : ℤ)
  let N_orig : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
    Matrix.of fun i j =>
      if hi : i ∈ I then (-((eS (eI.symm ⟨i, hi⟩)).1.1 : ℚ)) ^ (j : ℕ) else Hpoly q z b d i j
  let N_int : Matrix (Fin (paramC q)) (Fin (paramC q)) ℤ :=
    Matrix.of fun i j =>
      if hi : i ∈ I then (-((eS (eI.symm ⟨i, hi⟩)).1.1 : ℤ)) ^ (j : ℕ) else B i j
  have hN_mul : Matrix.diagonal scale * N_orig = N_int.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.diagonal_mul, N_orig, N_int, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom]
    by_cases hi : i ∈ I
    · simp [scale, hi]
    · simp only [scale, hi, ↓reduceIte, ↓reduceDIte]
      rw [div_mul_eq_mul_div, mul_div_assoc, hB i j]
  have hdet_rel : (∏ i : Fin (paramC q), scale i) * N_orig.det = (N_int.det : ℚ) := by
    have := congrArg Matrix.det hN_mul
    rw [Matrix.det_mul, Matrix.det_diagonal] at this
    change _ = (Int.castRingHom ℚ) N_int.det
    rw [RingHom.map_det]
    exact this
  have hprod_scale :
      ∏ i : Fin (paramC q), scale i =
        ((D : ℚ) / (q : ℚ) ^ (4 : ℤ)) ^ (paramC q - s) := by
    have hcomp : (Finset.univ \ I).card = paramC q - s := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hIcard]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ I)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i => i ∈ I), scale i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [scale, (Finset.mem_filter.mp hi).2]
    have h2 : Finset.univ.filter (fun i => i ∉ I) = Finset.univ \ I := by
      ext i; simp
    rw [h1, one_mul, h2]
    have h3 : ∏ i ∈ Finset.univ \ I, scale i = ∏ _i ∈ Finset.univ \ I, ((D : ℚ) / (q : ℚ) ^ (4 : ℤ)) :=
      Finset.prod_congr rfl fun i hi => by simp [scale, (Finset.mem_sdiff.mp hi).2]
    rw [h3, Finset.prod_const, hcomp]
  have hdvd : qVandermondeProd (fun u : Fin s => -((eS u).1.1 : ℤ)) ∣ N_int.det := by
    subst hIcard
    exact vandermonde_dvd_det_of_pow_rows I eI.toEquiv (fun j => (j : ℕ)) B
      (fun u => -((eS u).1.1 : ℤ))
  rcases hdvd with ⟨c, hc⟩
  have hD_pow_ndvd : ¬ (q : ℤ) ∣ ((D : ℤ) ^ (paramC q - s)) := by
    intro hd
    have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    exact hD_ndvd (Int.natCast_dvd_natCast.mp (hprimeZ.dvd_of_dvd_pow hd))
  have hD_inv : IsQInt q (((D : ℚ) ^ (paramC q - s))⁻¹) :=
    isQInt_of_eq_div_int hq (a := 1) (b := (D : ℤ) ^ (paramC q - s))
      (by push_cast; simp [one_div]) hD_pow_ndvd
  have hD_pow_ne : (D : ℚ) ^ (paramC q - s) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))
  have hN_eq :
      N_orig.det =
        ((q : ℚ) ^ (4 * ((paramC q - s : ℕ) : ℤ))) *
          (qVandermondeProd (fun u : Fin s => ((eS u).1.1 : ℚ)) *
            ((-1 : ℚ) ^ (vandermondePairs s).card * (c : ℚ) * ((D : ℚ) ^ (paramC q - s))⁻¹)) := by
    rw [hprod_scale, div_pow, hc] at hdet_rel
    have hvp_neg :
        ((qVandermondeProd (fun u : Fin s => -((eS u).1.1 : ℤ)) : ℤ) : ℚ) =
          (-1 : ℚ) ^ (vandermondePairs s).card *
            qVandermondeProd (fun u : Fin s => ((eS u).1.1 : ℚ)) := by
      unfold qVandermondeProd
      push_cast
      have hcongr :
          ∏ p ∈ vandermondePairs s, (-((eS p.2).1.1 : ℚ) - -((eS p.1).1.1 : ℚ)) =
            ∏ p ∈ vandermondePairs s, ((-1 : ℚ) * (((eS p.2).1.1 : ℚ) - ((eS p.1).1.1 : ℚ))) :=
        Finset.prod_congr rfl fun p _ => by ring
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const]
    rw [Int.cast_mul, hvp_neg] at hdet_rel
    have hqpow : ((q : ℚ) ^ (4 : ℤ)) ^ (paramC q - s) = (q : ℚ) ^ (4 * ((paramC q - s : ℕ) : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
    rw [hqpow] at hdet_rel
    have hqpow_ne : (q : ℚ) ^ (4 * ((paramC q - s : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hq0'
    field_simp [hD_pow_ne, hqpow_ne] at hdet_rel ⊢
    linarith
  rw [hN_eq]
  have hq4 : QValGe q (4 * ((paramC q - s : ℕ) : ℤ)) ((q : ℚ) ^ (4 * ((paramC q - s : ℕ) : ℤ))) := by
    unfold QValGe
    rw [div_self (zpow_ne_zero _ hq0')]
    exact isQInt_one hq
  have hrest : QValGe q (∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
      (qVandermondeProd (fun u : Fin s => ((eS u).1.1 : ℚ)) *
        ((-1 : ℚ) ^ (vandermondePairs s).card * (c : ℚ) * ((D : ℚ) ^ (paramC q - s))⁻¹)) := by
    have h1 := qVandermondeProd_qValGe_intraClass hq S hScard
    have h2 := qValGe_zero_iff.mpr (isQInt_mul hq
      (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) (vandermondePairs s).card)
        (isQInt_intCast hq c)) hD_inv)
    simpa only [add_zero] using qValGe_mul hq h1 h2
  exact qValGe_mul hq hq4 hrest

/-! ### The `7/2`-Marginal Valuation Inequality -/

/-- Target `q`-adic valuation `N = 7 * (q - 1) / 2`. -/
def targetVal (q : ℕ) : ℕ := 7 * (q - 1) / 2

lemma two_mul_targetVal {q : ℕ} (hq : Odd q) : 2 * targetVal q = 7 * (q - 1) := by
  rcases hq with ⟨m, rfl⟩
  unfold targetVal
  omega

/-- Per-class valuation contribution `F_r = ∑_{k ∈ S_r} wValLower(k) + 2 * choose(|S_r|, 2)`. -/
def classF (q : ℕ) (S : Finset (Fin (paramA q + 1))) (r : Fin q) : ℤ :=
  (∑ k ∈ classSlice q S r, wValLower q k.1) + 2 * (((classSlice q S r).card.choose 2 : ℕ) : ℤ)

/-- Shifted doubled per-class potential `H_r = 2 * F_r - 7 * |S_r|`. -/
def classH (q : ℕ) (S : Finset (Fin (paramA q + 1))) (r : Fin q) : ℤ :=
  2 * classF q S r - 7 * ((classSlice q S r).card : ℤ)

lemma classSlice_card_le_five_r0 {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1)))
    (r : Fin q) (hr0 : r.1 = 0) :
    (classSlice q S r).card ≤ 5 ∧
      ((⟨0, Nat.succ_pos _⟩ : Fin (paramA q + 1)) ∉ classSlice q S r → (classSlice q S r).card ≤ 4) := by
  have hsub : classSlice q S r ⊆ (Finset.range 5).image (fun m =>
      (⟨min (m * q) (paramA q), by omega⟩ : Fin (paramA q + 1))) := by
    intro k hk
    rw [classSlice, Finset.mem_filter] at hk
    have hdiv : q ∣ k.1 := Nat.dvd_of_mod_eq_zero (hk.2.trans hr0)
    rcases hdiv with ⟨m, hm⟩
    have hm_lt : m < 5 := by
      have hk_le : k.1 ≤ 4 * q := by have := k.2; unfold paramA at this; omega
      have hqpos := hq.pos
      nlinarith
    rw [Finset.mem_image]
    refine ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    apply Fin.ext
    have hk_le : m * q ≤ paramA q := by unfold paramA; nlinarith
    change min (m * q) (paramA q) = k.1; rw [Nat.min_eq_left hk_le, hm, mul_comm]
  refine ⟨le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp)), ?_⟩
  intro hnot0
  have hsub4 : classSlice q S r ⊆ (Finset.Icc 1 4).image (fun m =>
      (⟨min (m * q) (paramA q), by omega⟩ : Fin (paramA q + 1))) := by
    intro k hk
    rw [classSlice, Finset.mem_filter] at hk
    have hdiv : q ∣ k.1 := Nat.dvd_of_mod_eq_zero (hk.2.trans hr0)
    rcases hdiv with ⟨m, hm⟩
    have hk0 : k.1 ≠ 0 := fun h => hnot0 (by
      have : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext h
      rw [← this]; exact Finset.mem_filter.mpr hk)
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hm0, mul_zero] at hm
      exact hk0 hm
    have hm_le : m ≤ 4 := by
      have hk_le : k.1 ≤ 4 * q := by have := k.2; unfold paramA at this; omega
      have hqpos := hq.pos
      nlinarith
    rw [Finset.mem_image]
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
    apply Fin.ext
    have hk_le : m * q ≤ paramA q := by unfold paramA; nlinarith
    change min (m * q) (paramA q) = k.1; rw [Nat.min_eq_left hk_le, hm, mul_comm]
  exact le_trans (Finset.card_le_card hsub4) (le_trans Finset.card_image_le (by decide))

lemma classSlice_card_le_four_pos {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1)))
    (r : Fin q) (hr0 : r.1 ≠ 0) :
    (classSlice q S r).card ≤ 4 ∧
      ((⟨r.1, by unfold paramA; have := r.2; omega⟩ : Fin (paramA q + 1)) ∉ classSlice q S r →
        (classSlice q S r).card ≤ 3) := by
  have hsub : classSlice q S r ⊆ (Finset.range 4).image (fun m =>
      (⟨min (m * q + r.1) (paramA q), by omega⟩ : Fin (paramA q + 1))) := by
    intro k hk
    rw [classSlice, Finset.mem_filter] at hk
    have hm_lt : k.1 / q < 4 := by
      have hk_le : k.1 ≤ 4 * q := by have := k.2; unfold paramA at this; omega
      have hdiv_mod := Nat.div_add_mod k.1 q
      have hqpos := hq.pos
      by_contra hge
      have h4 : 4 ≤ k.1 / q := by omega
      have : 4 * q ≤ q * (k.1 / q) := by nlinarith
      omega
    rw [Finset.mem_image]
    refine ⟨k.1 / q, Finset.mem_range.mpr hm_lt, ?_⟩
    apply Fin.ext
    have hdm : (k.1 / q) * q + r.1 = k.1 := by
      have := Nat.div_add_mod k.1 q; linarith [hk.2]
    have hk_le : (k.1 / q) * q + r.1 ≤ paramA q := by have := k.2; omega
    change min ((k.1 / q) * q + r.1) (paramA q) = k.1; rw [Nat.min_eq_left hk_le, hdm]
  refine ⟨le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp)), ?_⟩
  intro hnotr
  have hsub3 : classSlice q S r ⊆ (Finset.Icc 1 3).image (fun m =>
      (⟨min (m * q + r.1) (paramA q), by omega⟩ : Fin (paramA q + 1))) := by
    intro k hk
    rw [classSlice, Finset.mem_filter] at hk
    have hkr_ne : k.1 ≠ r.1 := fun h => hnotr (by
      have : k = ⟨r.1, by unfold paramA; have := r.2; omega⟩ := Fin.ext h
      rw [← this]; exact Finset.mem_filter.mpr hk)
    have hdm : (k.1 / q) * q + r.1 = k.1 := by
      have := Nat.div_add_mod k.1 q; linarith [hk.2]
    have hm_pos : 1 ≤ k.1 / q := by
      by_contra h0
      have hdiv0 : k.1 / q = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hdiv0, zero_mul, zero_add] at hdm
      exact hkr_ne hdm.symm
    have hm_le : k.1 / q ≤ 3 := by
      have hk_le : k.1 ≤ 4 * q := by have := k.2; unfold paramA at this; omega
      have hqpos := hq.pos
      by_contra hgt
      have h4 : 4 ≤ k.1 / q := by omega
      have : 4 * q ≤ (k.1 / q) * q := by nlinarith
      omega
    rw [Finset.mem_image]
    refine ⟨k.1 / q, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
    apply Fin.ext
    have hk_le : (k.1 / q) * q + r.1 ≤ paramA q := by have := k.2; omega
    change min ((k.1 / q) * q + r.1) (paramA q) = k.1; rw [Nat.min_eq_left hk_le, hdm]
  exact le_trans (Finset.card_le_card hsub3) (le_trans Finset.card_image_le (by decide))

lemma classH_r0_ge_neg_21 {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1)))
    (r : Fin q) (hr0 : r.1 = 0) :
    -21 ≤ classH q S r ∧
      (classH q S r = -21 ↔
        (classSlice q S r).card = 3 ∧
          (⟨0, Nat.succ_pos _⟩ : Fin (paramA q + 1)) ∉ classSlice q S r) := by
  set T := classSlice q S r
  set z0 : Fin (paramA q + 1) := ⟨0, Nat.succ_pos _⟩
  obtain ⟨hcard5, hcard4⟩ := classSlice_card_le_five_r0 hq S r hr0
  have hsum :
      ∑ k ∈ T, wValLower q k.1 =
        if z0 ∈ T then -2 * ((T.card : ℤ) - 1) else -2 * (T.card : ℤ) := by
    by_cases hz : z0 ∈ T
    · rw [ite_eq_left_iff.mpr (fun h => absurd hz h), ← Finset.add_sum_erase _ _ hz]
      have hw0 : wValLower q z0.1 = 0 := by simp [wValLower, z0]
      have hrest : ∑ k ∈ T.erase z0, wValLower q k.1 = ∑ _k ∈ T.erase z0, (-2 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkT := (Finset.mem_erase.mp hk).2
        have hkne : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hmod : k.1 % q = 0 := (Finset.mem_filter.mp hkT).2.trans hr0
        unfold wValLower; simp [hmod, hkne]
      rw [hw0, zero_add, hrest, Finset.sum_const, Finset.card_erase_of_mem hz]
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨z0, hz⟩
      simp only [nsmul_eq_mul]
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
      have hrest : ∑ k ∈ T, wValLower q k.1 = ∑ _k ∈ T, (-2 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkne : k.1 ≠ 0 := fun h => hz ((show k = z0 from Fin.ext h) ▸ hk)
        have hmod : k.1 % q = 0 := (Finset.mem_filter.mp hk).2.trans hr0
        unfold wValLower; simp [hmod, hkne]
      rw [hrest, Finset.sum_const, nsmul_eq_mul]
      ring
  unfold classH classF
  change -21 ≤ 2 * ((∑ k ∈ T, wValLower q k.1) + 2 * ((T.card.choose 2 : ℕ) : ℤ)) - 7 * (T.card : ℤ) ∧ _
  rw [hsum]
  by_cases hz : z0 ∈ T
  · rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
    have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨z0, hz⟩
    interval_cases h : T.card <;> (simp [hz]; try decide)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
    have h4 := hcard4 hz
    interval_cases h : T.card <;> (simp [hz]; try decide)

lemma classH_low_ge_neg_15 {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1)))
    (r : Fin q) (hr1 : 1 ≤ r.1) (hrB : r.1 ≤ paramB q) :
    -15 ≤ classH q S r ∧
      (classH q S r = -15 ↔
        (classSlice q S r).card = 3 ∧
          (⟨r.1, by unfold paramA; have := r.2; omega⟩ : Fin (paramA q + 1)) ∉ classSlice q S r) := by
  set T := classSlice q S r
  set zr : Fin (paramA q + 1) := ⟨r.1, by unfold paramA; have := r.2; omega⟩
  have hr0 : r.1 ≠ 0 := by omega
  obtain ⟨hcard4, hcard3⟩ := classSlice_card_le_four_pos hq S r hr0
  have hsum :
      ∑ k ∈ T, wValLower q k.1 =
        if zr ∈ T then 1 - ((T.card : ℤ) - 1) else -(T.card : ℤ) := by
    by_cases hz : zr ∈ T
    · rw [ite_eq_left_iff.mpr (fun h => absurd hz h), ← Finset.add_sum_erase _ _ hz]
      have hwr : wValLower q zr.1 = 1 := by
        have hmod : r.1 % q = r.1 := Nat.mod_eq_of_lt r.2
        simp [wValLower, zr, hmod, hr0, hrB, r.2]
      have hrest : ∑ k ∈ T.erase zr, wValLower q k.1 = ∑ _k ∈ T.erase zr, (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkT := (Finset.mem_erase.mp hk).2
        have hmod : k.1 % q = r.1 := (Finset.mem_filter.mp hkT).2
        have hkne : k.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hkq : ¬ k.1 < q := by
          intro hlt
          exact hkne (by rw [← Nat.mod_eq_of_lt hlt, hmod])
        unfold wValLower; simp [hmod, hr0, hrB, hkq]
      rw [hwr, hrest, Finset.sum_const, Finset.card_erase_of_mem hz]
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨zr, hz⟩
      simp only [nsmul_eq_mul]
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
      have hrest : ∑ k ∈ T, wValLower q k.1 = ∑ _k ∈ T, (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmod : k.1 % q = r.1 := (Finset.mem_filter.mp hk).2
        have hkne : k.1 ≠ r.1 := fun h => hz ((show k = zr from Fin.ext h) ▸ hk)
        have hkq : ¬ k.1 < q := by
          intro hlt
          exact hkne (by rw [← Nat.mod_eq_of_lt hlt, hmod])
        unfold wValLower; simp [hmod, hr0, hrB, hkq]
      rw [hrest, Finset.sum_const, nsmul_eq_mul]
      ring
  unfold classH classF
  change -15 ≤ 2 * ((∑ k ∈ T, wValLower q k.1) + 2 * ((T.card.choose 2 : ℕ) : ℤ)) - 7 * (T.card : ℤ) ∧ _
  rw [hsum]
  by_cases hz : zr ∈ T
  · rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
    have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨zr, hz⟩
    interval_cases h : T.card <;> (simp [hz]; try decide)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
    have h3 := hcard3 hz
    interval_cases h : T.card <;> simp [hz]

lemma classH_high_ge_neg_6 {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1)))
    (r : Fin q) (hr1 : paramB q + 1 ≤ r.1) :
    -6 ≤ classH q S r ∧
      (classH q S r = -6 ↔
        (classSlice q S r).card = 2 ∧
          (⟨r.1, by unfold paramA; have := r.2; omega⟩ : Fin (paramA q + 1)) ∉ classSlice q S r) := by
  set T := classSlice q S r
  set zr : Fin (paramA q + 1) := ⟨r.1, by unfold paramA; have := r.2; omega⟩
  have hr0 : r.1 ≠ 0 := by omega
  have hrB : ¬ r.1 ≤ paramB q := by omega
  obtain ⟨hcard4, hcard3⟩ := classSlice_card_le_four_pos hq S r hr0
  have hsum :
      ∑ k ∈ T, wValLower q k.1 =
        if zr ∈ T then 3 + ((T.card : ℤ) - 1) else (T.card : ℤ) := by
    by_cases hz : zr ∈ T
    · rw [ite_eq_left_iff.mpr (fun h => absurd hz h), ← Finset.add_sum_erase _ _ hz]
      have hwr : wValLower q zr.1 = 3 := by
        have hmod : r.1 % q = r.1 := Nat.mod_eq_of_lt r.2
        simp [wValLower, zr, hmod, hr0, hrB, r.2]
      have hrest : ∑ k ∈ T.erase zr, wValLower q k.1 = ∑ _k ∈ T.erase zr, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkT := (Finset.mem_erase.mp hk).2
        have hmod : k.1 % q = r.1 := (Finset.mem_filter.mp hkT).2
        have hkne : k.1 ≠ r.1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hkq : ¬ k.1 < q := by
          intro hlt
          exact hkne (by rw [← Nat.mod_eq_of_lt hlt, hmod])
        unfold wValLower; simp [hmod, hr0, hrB, hkq]
      rw [hwr, hrest, Finset.sum_const, Finset.card_erase_of_mem hz]
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨zr, hz⟩
      simp only [nsmul_eq_mul]
      omega
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
      have hrest : ∑ k ∈ T, wValLower q k.1 = ∑ _k ∈ T, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmod : k.1 % q = r.1 := (Finset.mem_filter.mp hk).2
        have hkne : k.1 ≠ r.1 := fun h => hz ((show k = zr from Fin.ext h) ▸ hk)
        have hkq : ¬ k.1 < q := by
          intro hlt
          exact hkne (by rw [← Nat.mod_eq_of_lt hlt, hmod])
        unfold wValLower; simp [hmod, hr0, hrB, hkq]
      rw [hrest, Finset.sum_const, nsmul_eq_mul]
      ring
  unfold classH classF
  change -6 ≤ 2 * ((∑ k ∈ T, wValLower q k.1) + 2 * ((T.card.choose 2 : ℕ) : ℤ)) - 7 * (T.card : ℤ) ∧ _
  rw [hsum]
  by_cases hz : zr ∈ T
  · rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
    have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨zr, hz⟩
    interval_cases h : T.card <;> (simp [hz]; try decide)
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
    have h3 := hcard3 hz
    interval_cases h : T.card <;> simp [hz]

/-- Target per-class minimum of `classH`. -/
def classHMin (q : ℕ) (r : Fin q) : ℤ :=
  if r.1 = 0 then -21 else if r.1 ≤ paramB q then -15 else -6

lemma sum_classHMin {q : ℕ} (hq : q.Prime) (hodd : Odd q) :
    ∑ r : Fin q, classHMin q r = -21 - 21 * (paramB q : ℤ) := by
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  unfold classHMin; rw [Fin.sum_univ_eq_sum_range (fun r => if r = 0 then (-21 : ℤ) else if r ≤ paramB q then -15 else -6)]
  have hsplit :
      Finset.range q = {0} ∪ Finset.Icc 1 (paramB q) ∪ Finset.Icc (paramB q + 1) (q - 1) := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_singleton, ↓reduceIte]
    have hlow : ∑ r ∈ Finset.Icc 1 (paramB q),
        (if r = 0 then (-21 : ℤ) else if r ≤ paramB q then -15 else -6) =
        -15 * (paramB q : ℤ) := by
      have hc : ∑ r ∈ Finset.Icc 1 (paramB q),
          (if r = 0 then (-21 : ℤ) else if r ≤ paramB q then -15 else -6) =
          ∑ _r ∈ Finset.Icc 1 (paramB q), (-15 : ℤ) :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Icc] at hr; simp [show r ≠ 0 by omega, hr.2]
      rw [hc, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; omega
    have hhigh : ∑ r ∈ Finset.Icc (paramB q + 1) (q - 1),
        (if r = 0 then (-21 : ℤ) else if r ≤ paramB q then -15 else -6) =
        -6 * (paramB q : ℤ) := by
      have hc : ∑ r ∈ Finset.Icc (paramB q + 1) (q - 1),
          (if r = 0 then (-21 : ℤ) else if r ≤ paramB q then -15 else -6) =
          ∑ _r ∈ Finset.Icc (paramB q + 1) (q - 1), (-6 : ℤ) :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Icc] at hr; simp [show r ≠ 0 by omega, show ¬ r ≤ paramB q by omega]
      rw [hc, Finset.sum_const, Nat.card_Icc]
      have hcard : q - 1 + 1 - (paramB q + 1) = paramB q := by omega
      rw [hcard, nsmul_eq_mul]; ring
    rw [hlow, hhigh]; ring
  · rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2; omega
  · rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2; omega

/-- Minimizing subset predicate from Proposition 3.5. -/
def IsMinimizing (q : ℕ) (S : Finset (Fin (paramA q + 1))) : Prop :=
  ∀ r : Fin q, classH q S r = classHMin q r

/-- Key valuation identity. -/
lemma total_val_identity {q s : ℕ} (hq : q.Prime) (hodd : Odd q)
    (S : Finset (Fin (paramA q + 1))) (hScard : S.card = s) (hs : s ≤ paramC q) :
    2 * (4 * ((paramC q - s : ℕ) : ℤ) + ∑ r : Fin q, classF q S r) =
      2 * (targetVal q : ℤ) + ((paramC q - s : ℕ) : ℤ) +
        ∑ r : Fin q, (classH q S r - classHMin q r) := by
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have h2C : 2 * paramC q = 5 * q + 1 := two_mul_paramC hodd
  have h2N : 2 * targetVal q = 7 * (q - 1) := two_mul_targetVal hodd
  have hsum_card : ∑ r : Fin q, ((classSlice q S r).card : ℤ) = (s : ℤ) := by
    rw [← Nat.cast_sum, sum_classSlice_card hq S, hScard]
  have hsum_H :
      ∑ r : Fin q, classH q S r = 2 * (∑ r : Fin q, classF q S r) - 7 * (s : ℤ) := by
    unfold classH
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_card]
  rw [Finset.sum_sub_distrib, hsum_H, sum_classHMin hq hodd]
  omega

lemma classH_ge_classHMin {q : ℕ} (hq : q.Prime) (S : Finset (Fin (paramA q + 1))) (r : Fin q) :
    classHMin q r ≤ classH q S r := by
  unfold classHMin
  by_cases hr0 : r.1 = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hr0 h)]; exact (classH_r0_ge_neg_21 hq S r hr0).1
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hr0)]
    by_cases hrB : r.1 ≤ paramB q
    · rw [ite_eq_left_iff.mpr (fun h => absurd hrB h)]; exact (classH_low_ge_neg_15 hq S r (by omega) hrB).1
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hrB)]; exact (classH_high_ge_neg_6 hq S r (by omega)).1

lemma mixed_term_qValGe_succ_of_lt {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hq : q.Prime) (hq0 : Q0 z d < q) (I : Finset (Fin (paramC q))) (hI_ne : I ≠ Finset.univ) :
    QValGe q ((targetVal q : ℤ) + 1)
      (Matrix.of fun i j : Fin (paramC q) =>
        if i ∈ I then Hpole q z a b d i j else Hpoly q z b d i j).det := by
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have hI_lt : I.card < paramC q := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI_ne)
    simpa [Finset.card_fin] using hlt
  rw [det_mixed_Hpole_Hpoly q z a b d I rfl]
  refine qValGe_sum hq _ ((targetVal q : ℤ) + 1) _ fun S hS => ?_
  have hScard : S.card = I.card := (Finset.mem_powersetCard.mp hS).2
  dsimp only
  simp only [hScard, ↓reduceDIte]
  have hw : QValGe q (∑ k ∈ S, wValLower q k.1) (∏ k ∈ S, poleWeight q z a b d k.1) :=
    qValGe_prod hq S (fun k => wValLower q k.1) (fun k => poleWeight q z a b d k.1)
      fun k _ => poleWeight_qValGe_wValLower hz hq hq0 (Nat.lt_succ_iff.mp k.2)
  have hV := det_V_qValGe hq I rfl S hScard
  have hN := det_N_qValGe (b := b) hz1 hq hq0 I rfl S hScard
  have hmul := qValGe_mul hq (qValGe_mul hq hw hV) hN
  refine qValGe_mono hq ?_ hmul
  have hid := total_val_identity hq hodd S hScard (le_of_lt hI_lt)
  have hsum_nonneg : 0 ≤ ∑ r : Fin q, (classH q S r - classHMin q r) :=
    Finset.sum_nonneg fun r _ => sub_nonneg.mpr (classH_ge_classHMin hq S r)
  have hF_eq :
      ∑ r : Fin q, classF q S r =
        (∑ k ∈ S, wValLower q k.1) + 2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ) := by
    unfold classF
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_wValLower_eq_sum_classSlice hq S]
  omega

lemma hpole_term_qValGe_succ_of_not_min {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) (S : Finset (Fin (paramA q + 1)))
    (hScard : S.card = paramC q) (hnot : ¬ IsMinimizing q S) :
    QValGe q ((targetVal q : ℤ) + 1)
      ((∏ k ∈ S, poleWeight q z a b d k.1) *
        (qVandermondeProd (fun t : Fin (paramC q) =>
          if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) ^ 2) := by
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have hw : QValGe q (∑ k ∈ S, wValLower q k.1) (∏ k ∈ S, poleWeight q z a b d k.1) :=
    qValGe_prod hq S (fun k => wValLower q k.1) (fun k => poleWeight q z a b d k.1)
      fun k _ => poleWeight_qValGe_wValLower hz hq hq0 (Nat.lt_succ_iff.mp k.2)
  have hvp : QValGe q (∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
      (qVandermondeProd (fun t : Fin (paramC q) =>
        if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) := by
    simp only [hScard, ↓reduceDIte]
    exact qVandermondeProd_qValGe_intraClass hq S hScard
  have hvpsq : QValGe q (2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
      ((qVandermondeProd (fun t : Fin (paramC q) =>
        if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) ^ 2) := by
    rw [sq, two_mul]
    exact qValGe_mul hq hvp hvp
  refine qValGe_mono hq ?_ (qValGe_mul hq hw hvpsq)
  have hid := total_val_identity hq hodd S hScard le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add, add_zero] at hid
  have hnot' : ∃ r : Fin q, classHMin q r < classH q S r := by
    unfold IsMinimizing at hnot
    push Not at hnot
    rcases hnot with ⟨r, hr⟩
    exact ⟨r, lt_of_le_of_ne (classH_ge_classHMin hq S r) (Ne.symm hr)⟩
  rcases hnot' with ⟨r0, hr0⟩
  have hsum_pos : 0 < ∑ r : Fin q, (classH q S r - classHMin q r) := by
    apply Finset.sum_pos' (fun r _ => sub_nonneg.mpr (classH_ge_classHMin hq S r))
    exact ⟨r0, Finset.mem_univ r0, sub_pos.mpr hr0⟩
  have hF_eq :
      ∑ r : Fin q, classF q S r =
        (∑ k ∈ S, wValLower q k.1) + 2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ) := by
    unfold classF
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_wValLower_eq_sum_classSlice hq S]
  omega

/-! ### Leading `q`-adic Coefficient over Minimizing Subsets -/

/-- Target class multiplicity `m_r`: `3` for `r = 0`, `3` for `1 ≤ r ≤ B`, `2` for `B + 1 ≤ r ≤ q - 1`. -/
def targetMult (q : ℕ) (r : Fin q) : ℕ :=
  if r.1 = 0 then 3 else if r.1 ≤ paramB q then 3 else 2

/-- Common cross-class Vandermonde unit `U_q` in `ZMod q`. -/
def crossClassUnit (q : ℕ) : ZMod q :=
  ∏ p ∈ vandermondePairs q,
    (((p.2.1 : ZMod q) - (p.1.1 : ZMod q)) ^ (2 * targetMult q p.1 * targetMult q p.2))

lemma crossClassUnit_ne_zero {q : ℕ} (hq : q.Prime) : crossClassUnit q ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  unfold crossClassUnit
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
  apply pow_ne_zero
  intro h0
  have hsub : ((p.2.1 - p.1.1 : ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_sub (le_of_lt hlt)]
    exact h0
  have hdvd : q ∣ (p.2.1 - p.1.1) := (ZMod.natCast_eq_zero_iff _ _).mp hsub
  have hle := Nat.le_of_dvd (by omega) hdvd
  have := p.2.2
  omega

/-- High residue classes `B + 1 ≤ r ≤ q - 1`. -/
abbrev HighClass (q : ℕ) := {r : Fin q // paramB q + 1 ≤ r.1}

/-- Choice space parameterizing minimizing subsets. -/
abbrev MinChoice (q : ℕ) :=
  ({T : Finset ℕ // T ∈ (Finset.Icc 1 4).powersetCard 3}) ×
    (HighClass q → {T : Finset ℕ // T ∈ (Finset.Icc 1 3).powersetCard 2})

/-- Reconstruct a subset `S ⊆ Fin (4q + 1)` from a `MinChoice q`. -/
def minChoiceToSet {q : ℕ} (_hq : q.Prime) (_hodd : Odd q) (c : MinChoice q) :
    Finset (Fin (paramA q + 1)) :=
  (c.1.1.image (fun m => (⟨min (m * q) (paramA q), by omega⟩ : Fin (paramA q + 1)))) ∪
    ((Finset.Icc 1 (paramB q)).biUnion fun r =>
      (Finset.Icc 1 3).image fun m =>
        (⟨min (m * q + r) (paramA q), by omega⟩ : Fin (paramA q + 1))) ∪
    ((Finset.univ : Finset (HighClass q)).biUnion fun r =>
      (c.2 r).1.image fun m =>
        (⟨min (m * q + r.1.1) (paramA q), by omega⟩ : Fin (paramA q + 1)))

lemma mem_minChoiceToSet_iff {q : ℕ} (hq : q.Prime) (hodd : Odd q) (c : MinChoice q)
    (k : Fin (paramA q + 1)) :
    k ∈ minChoiceToSet hq hodd c ↔
      (k.1 % q = 0 ∧ k.1 / q ∈ c.1.1) ∨
      (1 ≤ k.1 % q ∧ k.1 % q ≤ paramB q ∧ 1 ≤ k.1 / q ∧ k.1 / q ≤ 3) ∨
      (∃ hr : paramB q + 1 ≤ k.1 % q, k.1 / q ∈ (c.2 ⟨⟨k.1 % q, Nat.mod_lt _ hq.pos⟩, hr⟩).1) := by
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  have hc1_sub : c.1.1 ⊆ Finset.Icc 1 4 := (Finset.mem_powersetCard.mp c.1.2).1
  have hc2_sub : ∀ r : HighClass q, (c.2 r).1 ⊆ Finset.Icc 1 3 := fun r =>
    (Finset.mem_powersetCard.mp (c.2 r).2).1
  unfold minChoiceToSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_Icc]
  constructor
  · rintro ((⟨m, hm, hmk⟩ | ⟨r, ⟨hr1, hrB⟩, m, ⟨hm1, hm3⟩, hmk⟩) | ⟨r, m, hm, hmk⟩)
    · left
      have hm_le : m ≤ 4 := (Finset.mem_Icc.mp (hc1_sub hm)).2
      have hmin : min (m * q) (paramA q) = m * q := Nat.min_eq_left (by unfold paramA; nlinarith)
      have hk_val : k.1 = m * q := by
        have := congrArg Fin.val hmk; simp only [hmin] at this; exact this.symm
      rw [hk_val, Nat.mul_mod_left, Nat.mul_div_cancel m hqpos]
      exact ⟨rfl, hm⟩
    · right; left
      have hmin : min (m * q + r) (paramA q) = m * q + r := by
        apply Nat.min_eq_left
        unfold paramA
        have hrq : r < q := by omega
        have h3q : m * q ≤ 3 * q := Nat.mul_le_mul_right q hm3
        linarith
      have hk_val : k.1 = m * q + r := by
        have := congrArg Fin.val hmk; simp only [hmin] at this; exact this.symm
      have hr_lt : r < q := by omega
      have hmod : (m * q + r) % q = r := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr_lt]
      have hdiv : (m * q + r) / q = m := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt hr_lt, zero_add]
      rw [hk_val, hmod, hdiv]
      exact ⟨hr1, hrB, hm1, hm3⟩
    · right; right
      have hm_le : m ≤ 3 := (Finset.mem_Icc.mp (hc2_sub r hm)).2
      have hmin : min (m * q + r.1.1) (paramA q) = m * q + r.1.1 :=
        Nat.min_eq_left (by unfold paramA; have := r.1.2; nlinarith)
      have hk_val : k.1 = m * q + r.1.1 := by
        have := congrArg Fin.val hmk; simp only [hmin] at this; exact this.symm
      have hmod : (m * q + r.1.1) % q = r.1.1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.1.2]
      have hdiv : (m * q + r.1.1) / q = m := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.1.2, zero_add]
      have hr_ge : paramB q + 1 ≤ k.1 % q := by rw [hk_val, hmod]; exact r.2
      have hr_eq : (⟨⟨k.1 % q, Nat.mod_lt _ hqpos⟩, hr_ge⟩ : HighClass q) = r := by
        apply Subtype.ext; apply Fin.ext; simp [hk_val, hmod]
      refine ⟨hr_ge, ?_⟩
      rw [hr_eq, hk_val, hdiv]
      exact hm
  · rintro (⟨hmod, hdiv⟩ | ⟨hr1, hrB, hm1, hm3⟩ | ⟨hr, hdiv⟩)
    · left; left
      refine ⟨k.1 / q, hdiv, ?_⟩
      apply Fin.ext
      have hm_le : k.1 / q ≤ 4 := (Finset.mem_Icc.mp (hc1_sub hdiv)).2
      have hmin : min ((k.1 / q) * q) (paramA q) = (k.1 / q) * q :=
        Nat.min_eq_left (by unfold paramA; nlinarith)
      have hdm := Nat.div_add_mod k.1 q
      simp [hmin]; linarith
    · left; right
      refine ⟨k.1 % q, ⟨hr1, hrB⟩, k.1 / q, ⟨hm1, hm3⟩, ?_⟩
      apply Fin.ext
      have hmin : min ((k.1 / q) * q + k.1 % q) (paramA q) = (k.1 / q) * q + k.1 % q :=
        Nat.min_eq_left (by unfold paramA; have := Nat.mod_lt k.1 hqpos; nlinarith)
      have hdm := Nat.div_add_mod k.1 q
      simp [hmin]; linarith
    · right
      let r : HighClass q := ⟨⟨k.1 % q, Nat.mod_lt _ hqpos⟩, hr⟩
      refine ⟨r, k.1 / q, hdiv, ?_⟩
      apply Fin.ext
      have hm_le : k.1 / q ≤ 3 := (Finset.mem_Icc.mp (hc2_sub r hdiv)).2
      have hmin : min ((k.1 / q) * q + r.1.1) (paramA q) = (k.1 / q) * q + r.1.1 :=
        Nat.min_eq_left (by unfold paramA; have := r.1.2; nlinarith)
      have hdm := Nat.div_add_mod k.1 q
      simp [hmin, r]; linarith

lemma classSlice_minChoiceToSet {q : ℕ} (hq : q.Prime) (hodd : Odd q) (c : MinChoice q) (r : Fin q) :
    (classSlice q (minChoiceToSet hq hodd c) r).card = targetMult q r ∧
      (if r.1 = 0 then (⟨0, Nat.succ_pos _⟩ : Fin (paramA q + 1)) ∉ classSlice q (minChoiceToSet hq hodd c) r
       else (⟨r.1, by unfold paramA; have := r.2; omega⟩ : Fin (paramA q + 1)) ∉
         classSlice q (minChoiceToSet hq hodd c) r) := by
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  have hc1_sub : c.1.1 ⊆ Finset.Icc 1 4 := (Finset.mem_powersetCard.mp c.1.2).1
  have hc1_card : c.1.1.card = 3 := (Finset.mem_powersetCard.mp c.1.2).2
  have hc2_sub : ∀ r' : HighClass q, (c.2 r').1 ⊆ Finset.Icc 1 3 := fun r' =>
    (Finset.mem_powersetCard.mp (c.2 r').2).1
  have hc2_card : ∀ r' : HighClass q, (c.2 r').1.card = 2 := fun r' =>
    (Finset.mem_powersetCard.mp (c.2 r').2).2
  by_cases hr0 : r.1 = 0
  · simp only [targetMult, hr0, ↓reduceIte]
    have hcard : (classSlice q (minChoiceToSet hq hodd c) r).card = 3 := by
      rw [← hc1_card]
      refine Finset.card_bij (fun k _ => k.1 / q) ?_ ?_ ?_
      · intro k hk
        rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff] at hk
        rcases hk with ⟨hmem, hmod⟩
        rcases hmem with ⟨_, hdiv⟩ | ⟨hr1, _, _, _⟩ | ⟨hr', _⟩
        · exact hdiv
        · omega
        · omega
      · intro a ha b hb hab
        rw [classSlice, Finset.mem_filter] at ha hb
        apply Fin.ext
        have hdiv : a.1 / q = b.1 / q := hab
        rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha.2, hb.2]
      · intro m hm
        have hm_le : m ≤ 4 := (Finset.mem_Icc.mp (hc1_sub hm)).2
        refine ⟨⟨m * q, by unfold paramA; nlinarith⟩, ?_, Nat.mul_div_cancel m hqpos⟩
        rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff]
        refine ⟨Or.inl ⟨Nat.mul_mod_left m q, by rwa [Nat.mul_div_cancel m hqpos]⟩, ?_⟩
        rw [Nat.mul_mod_left, hr0]
    refine ⟨hcard, ?_⟩
    intro h0
    rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff] at h0
    rcases h0.1 with ⟨_, hdiv⟩ | ⟨hr1, _, _, _⟩ | ⟨hr', _⟩
    · have := (Finset.mem_Icc.mp (hc1_sub hdiv)).1; simp at this
    · simp at hr1
    · simp at hr'
  · simp only [targetMult, hr0, ↓reduceIte]
    by_cases hrB : r.1 ≤ paramB q
    · simp only [hrB, ↓reduceIte]
      have hcard : (classSlice q (minChoiceToSet hq hodd c) r).card = 3 := by
        change (classSlice q (minChoiceToSet hq hodd c) r).card = (Finset.Icc 1 3).card
        refine Finset.card_bij (fun k _ => k.1 / q) ?_ ?_ ?_
        · intro k hk
          rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff] at hk
          rcases hk with ⟨hmem, hmod⟩
          rcases hmem with ⟨h0, _⟩ | ⟨_, _, hm1, hm3⟩ | ⟨hr', _⟩
          · omega
          · exact Finset.mem_Icc.mpr ⟨hm1, hm3⟩
          · omega
        · intro a ha b hb hab
          rw [classSlice, Finset.mem_filter] at ha hb
          apply Fin.ext
          have hdiv : a.1 / q = b.1 / q := hab
          rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha.2, hb.2]
        · intro m hm
          rw [Finset.mem_Icc] at hm
          have hmod : (m * q + r.1) % q = r.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
          have hdiv : (m * q + r.1) / q = m := by
            rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.2, zero_add]
          refine ⟨⟨m * q + r.1, by unfold paramA; have := r.2; nlinarith⟩, ?_, hdiv⟩
          rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff]
          refine ⟨Or.inr (Or.inl ⟨by rw [hmod]; omega, by rw [hmod]; exact hrB, by rw [hdiv]; exact hm.1,
            by rw [hdiv]; exact hm.2⟩), hmod⟩
      refine ⟨hcard, ?_⟩
      intro hr_mem
      rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff] at hr_mem
      have hdiv0 : r.1 / q = 0 := Nat.div_eq_of_lt r.2
      rcases hr_mem.1 with ⟨h0, _⟩ | ⟨_, _, hm1, _⟩ | ⟨hr', _⟩
      · rw [Nat.mod_eq_of_lt r.2] at h0; exact hr0 h0
      · change 1 ≤ r.1 / q at hm1; omega
      · change paramB q + 1 ≤ r.1 % q at hr'; rw [Nat.mod_eq_of_lt r.2] at hr'; omega
    · simp only [hrB, ↓reduceIte]
      let rH : HighClass q := ⟨r, by omega⟩
      have hcard : (classSlice q (minChoiceToSet hq hodd c) r).card = 2 := by
        rw [← hc2_card rH]
        refine Finset.card_bij (fun k _ => k.1 / q) ?_ ?_ ?_
        · intro k hk
          rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff] at hk
          rcases hk with ⟨hmem, hmod⟩
          rcases hmem with ⟨h0, _⟩ | ⟨_, hrB', _, _⟩ | ⟨hr', hdiv⟩
          · omega
          · omega
          · have hr_eq : (⟨⟨k.1 % q, Nat.mod_lt _ hqpos⟩, hr'⟩ : HighClass q) = rH := by
              apply Subtype.ext; apply Fin.ext; exact hmod
            rwa [hr_eq] at hdiv
        · intro a ha b hb hab
          rw [classSlice, Finset.mem_filter] at ha hb
          apply Fin.ext
          have hdiv : a.1 / q = b.1 / q := hab
          rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha.2, hb.2]
        · intro m hm
          have hm_le : m ≤ 3 := (Finset.mem_Icc.mp (hc2_sub rH hm)).2
          have hmod : (m * q + r.1) % q = r.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
          have hdiv : (m * q + r.1) / q = m := by
            rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.2, zero_add]
          refine ⟨⟨m * q + r.1, by unfold paramA; have := r.2; nlinarith⟩, ?_, hdiv⟩
          rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff]
          refine ⟨Or.inr (Or.inr ⟨by rw [hmod]; exact rH.2, ?_⟩), hmod⟩
          have hr_ge : paramB q + 1 ≤ (m * q + r.1) % q := by rw [hmod]; exact rH.2
          have hr_eq : (⟨⟨(m * q + r.1) % q, Nat.mod_lt _ hqpos⟩, hr_ge⟩ : HighClass q) = rH := by
            apply Subtype.ext; apply Fin.ext; exact hmod
          rw [hr_eq, hdiv]
          exact hm
      refine ⟨hcard, ?_⟩
      intro hr_mem
      rw [classSlice, Finset.mem_filter, mem_minChoiceToSet_iff] at hr_mem
      have hdiv0 : r.1 / q = 0 := Nat.div_eq_of_lt r.2
      rcases hr_mem.1 with ⟨h0, _⟩ | ⟨_, hrB', _, _⟩ | ⟨hr', hdiv⟩
      · change r.1 % q = 0 at h0; rw [Nat.mod_eq_of_lt r.2] at h0; exact hr0 h0
      · change r.1 % q ≤ paramB q at hrB'; rw [Nat.mod_eq_of_lt r.2] at hrB'; exact hrB hrB'
      · have h1 := (Finset.mem_Icc.mp (hc2_sub _ hdiv)).1; change 1 ≤ r.1 / q at h1; omega

lemma minChoiceToSet_isMinimizing {q : ℕ} (hq : q.Prime) (hodd : Odd q) (c : MinChoice q) :
    IsMinimizing q (minChoiceToSet hq hodd c) ∧ (minChoiceToSet hq hodd c).card = paramC q := by
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have h2C : 2 * paramC q = 5 * q + 1 := two_mul_paramC hodd
  have hmin : IsMinimizing q (minChoiceToSet hq hodd c) := by
    intro r
    obtain ⟨hcard, hnot⟩ := classSlice_minChoiceToSet hq hodd c r
    unfold classHMin
    by_cases hr0 : r.1 = 0
    · simp only [hr0, ↓reduceIte, targetMult] at hcard hnot ⊢
      exact (classH_r0_ge_neg_21 hq _ r hr0).2.mpr ⟨hcard, hnot⟩
    · simp only [hr0, ↓reduceIte, targetMult] at hcard hnot ⊢
      by_cases hrB : r.1 ≤ paramB q
      · simp only [hrB, ↓reduceIte] at hcard ⊢
        exact (classH_low_ge_neg_15 hq _ r (by omega) hrB).2.mpr ⟨hcard, hnot⟩
      · simp only [hrB, ↓reduceIte] at hcard ⊢
        exact (classH_high_ge_neg_6 hq _ r (by omega)).2.mpr ⟨hcard, hnot⟩
  refine ⟨hmin, ?_⟩
  rw [← sum_classSlice_card hq]
  have hsum : ∑ r : Fin q, (classSlice q (minChoiceToSet hq hodd c) r).card =
      ∑ r : Fin q, targetMult q r :=
    Finset.sum_congr rfl fun r _ => (classSlice_minChoiceToSet hq hodd c r).1
  rw [hsum]; unfold targetMult; rw [Fin.sum_univ_eq_sum_range (fun r => if r = 0 then 3 else if r ≤ paramB q then 3 else 2)]
  have hsplit :
      Finset.range q = {0} ∪ Finset.Icc 1 (paramB q) ∪ Finset.Icc (paramB q + 1) (q - 1) := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    have := hq.pos; omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · simp only [Finset.sum_singleton, ↓reduceIte]
    have hlow : ∑ r ∈ Finset.Icc 1 (paramB q), (if r = 0 then 3 else if r ≤ paramB q then 3 else 2) =
        3 * paramB q := by
      have hc : ∑ r ∈ Finset.Icc 1 (paramB q), (if r = 0 then 3 else if r ≤ paramB q then 3 else 2) =
          ∑ _r ∈ Finset.Icc 1 (paramB q), 3 :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Icc] at hr; simp [show r ≠ 0 by omega, hr.2]
      rw [hc, Finset.sum_const, Nat.card_Icc]; simp [mul_comm]
    have hhigh : ∑ r ∈ Finset.Icc (paramB q + 1) (q - 1),
        (if r = 0 then 3 else if r ≤ paramB q then 3 else 2) = 2 * paramB q := by
      have hc : ∑ r ∈ Finset.Icc (paramB q + 1) (q - 1),
          (if r = 0 then 3 else if r ≤ paramB q then 3 else 2) =
          ∑ _r ∈ Finset.Icc (paramB q + 1) (q - 1), 2 :=
        Finset.sum_congr rfl fun r hr => by
          rw [Finset.mem_Icc] at hr; simp [show r ≠ 0 by omega, show ¬ r ≤ paramB q by omega]
      rw [hc, Finset.sum_const, Nat.card_Icc]
      have : q - 1 + 1 - (paramB q + 1) = paramB q := by omega
      rw [this]; simp [mul_comm]
    rw [hlow, hhigh]; omega
  · rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2; omega
  · rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc] at hr1 hr2; omega

/-- Bijection between `MinChoice q` and minimizing subsets in `powersetCard (paramC q) univ`. -/
lemma minChoiceToSet_bijective {q : ℕ} (hq : q.Prime) (hodd : Odd q) :
    Function.Injective (minChoiceToSet hq hodd) ∧
      ∀ S ∈ (Finset.univ : Finset (Fin (paramA q + 1))).powersetCard (paramC q),
        IsMinimizing q S → ∃ c : MinChoice q, minChoiceToSet hq hodd c = S := by
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ hEq
    have h1 : c₁.1 = c₂.1 := by
      apply Subtype.ext
      ext m
      by_cases hm : m ∈ Finset.Icc 1 4
      · have hm_le : m ≤ 4 := (Finset.mem_Icc.mp hm).2
        let k : Fin (paramA q + 1) := ⟨m * q, by unfold paramA; nlinarith⟩
        have hmem := congrArg (fun T => k ∈ T) hEq
        simp only [mem_minChoiceToSet_iff, k, Nat.mul_mod_left, Nat.mul_div_cancel m hqpos] at hmem
        have hclean : ∀ c : MinChoice q,
            ((True ∧ m ∈ c.1.1) ∨ (1 ≤ 0 ∧ 0 ≤ paramB q ∧ 1 ≤ m ∧ m ≤ 3) ∨
              (∃ hr : paramB q + 1 ≤ 0, m ∈ (c.2 ⟨⟨0, hqpos⟩, hr⟩).1)) ↔ m ∈ c.1.1 := by
          intro c; constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩); exact h; omega; omega
          · intro h; exact Or.inl ⟨trivial, h⟩
        rw [hclean c₁, hclean c₂] at hmem; exact eq_iff_iff.mp hmem
      · have h1 := (Finset.mem_powersetCard.mp c₁.1.2).1
        have h2 := (Finset.mem_powersetCard.mp c₂.1.2).1
        constructor
        · intro h; exact absurd (h1 h) hm
        · intro h; exact absurd (h2 h) hm
    have h2 : c₁.2 = c₂.2 := by
      funext r
      apply Subtype.ext
      ext m
      by_cases hm : m ∈ Finset.Icc 1 3
      · have hm_le : m ≤ 3 := (Finset.mem_Icc.mp hm).2
        let k : Fin (paramA q + 1) := ⟨m * q + r.1.1, by unfold paramA; have := r.1.2; nlinarith⟩
        have hmod : k.1 % q = r.1.1 := by
          simp only [k]
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.1.2]
        have hdiv : k.1 / q = m := by
          simp only [k]
          rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.1.2, zero_add]
        have hmem := congrArg (fun T => k ∈ T) hEq
        simp only [mem_minChoiceToSet_iff, hmod, hdiv] at hmem
        have hclean : ∀ c : MinChoice q,
            ((r.1.1 = 0 ∧ m ∈ c.1.1) ∨ (1 ≤ r.1.1 ∧ r.1.1 ≤ paramB q ∧ 1 ≤ m ∧ m ≤ 3) ∨
              (∃ hr : paramB q + 1 ≤ r.1.1, m ∈ (c.2 ⟨⟨r.1.1, r.1.2⟩, hr⟩).1)) ↔
              m ∈ (c.2 r).1 := by
          intro c
          have hr_eq : (⟨⟨r.1.1, r.1.2⟩, r.2⟩ : HighClass q) = r := by
            apply Subtype.ext; apply Fin.ext; rfl
          constructor
          · rintro (⟨h0, _⟩ | ⟨_, hrB, _, _⟩ | ⟨hr', h⟩)
            · have := r.2; omega
            · have := r.2; omega
            · simpa [hr_eq] using h
          · intro h; exact Or.inr (Or.inr ⟨r.2, by simpa [hr_eq] using h⟩)
        rw [hclean c₁, hclean c₂] at hmem; exact eq_iff_iff.mp hmem
      · have h1 := (Finset.mem_powersetCard.mp (c₁.2 r).2).1
        have h2 := (Finset.mem_powersetCard.mp (c₂.2 r).2).1
        constructor
        · intro h; exact absurd (h1 h) hm
        · intro h; exact absurd (h2 h) hm
    exact Prod.ext h1 h2
  · intro S _ hmin
    let r0 : Fin q := ⟨0, hqpos⟩
    have h0 := (classH_r0_ge_neg_21 hq S r0 rfl).2.mp (by simpa [classHMin, r0] using hmin r0)
    let T0 : Finset ℕ := (classSlice q S r0).image (fun k => k.1 / q)
    have hT0_mem : T0 ∈ (Finset.Icc 1 4).powersetCard 3 := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hk' := Finset.mem_filter.mp hk
        have hkne : k.1 ≠ 0 := fun h => h0.2 ((show k = ⟨0, Nat.succ_pos _⟩ from Fin.ext h) ▸ hk)
        have hdm := Nat.div_add_mod k.1 q
        have hk_le : k.1 ≤ 4 * q := by have := k.2; unfold paramA at this; omega
        rw [Finset.mem_Icc]
        refine ⟨by by_contra hlt; have hdiv0 : k.1 / q = 0 := Nat.lt_one_iff.mp (not_le.mp hlt); rw [hdiv0, mul_zero, zero_add] at hdm; have : k.1 % q = 0 := hk'.2; omega, ?_⟩
        nlinarith
      · rw [Finset.card_image_of_injOn, h0.1]
        intro a ha b hb hab
        rw [Finset.mem_coe, classSlice, Finset.mem_filter] at ha hb
        apply Fin.ext
        have hdiv : a.1 / q = b.1 / q := hab
        rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha.2, hb.2]
    have hTr_mem : ∀ r : HighClass q,
        ((classSlice q S r.1).image (fun k => k.1 / q)) ∈ (Finset.Icc 1 3).powersetCard 2 := by
      intro r
      have hr := (classH_high_ge_neg_6 hq S r.1 r.2).2.mp (by
        have hr0' : r.1.1 ≠ 0 := by have := r.2; omega
        have hrB' : ¬ r.1.1 ≤ paramB q := by have := r.2; omega
        simpa [classHMin, hr0', hrB'] using hmin r.1)
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hk' := Finset.mem_filter.mp hk
        have hkne : k.1 ≠ r.1.1 := fun h => hr.2 ((show k = ⟨r.1.1, by unfold paramA; have := r.1.2; omega⟩ from Fin.ext h) ▸ hk)
        have hdm := Nat.div_add_mod k.1 q
        have hk_le : k.1 ≤ 4 * q := by have := k.2; unfold paramA at this; omega
        rw [Finset.mem_Icc]
        refine ⟨by by_contra hlt; have hdiv0 : k.1 / q = 0 := Nat.lt_one_iff.mp (not_le.mp hlt); rw [hdiv0, mul_zero, zero_add] at hdm; exact hkne (hdm.symm.trans hk'.2), ?_⟩
        by_contra hgt
        have h4 : 4 ≤ k.1 / q := by omega
        have : 4 * q ≤ q * (k.1 / q) := by nlinarith
        have := r.2; omega
      · rw [Finset.card_image_of_injOn, hr.1]
        intro a ha b hb hab
        rw [Finset.mem_coe, classSlice, Finset.mem_filter] at ha hb
        apply Fin.ext
        have hdiv : a.1 / q = b.1 / q := hab
        rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha.2, hb.2]
    let c : MinChoice q := (⟨T0, hT0_mem⟩, fun r => ⟨(classSlice q S r.1).image (fun k => k.1 / q), hTr_mem r⟩)
    refine ⟨c, ?_⟩
    ext k
    rw [mem_minChoiceToSet_iff]
    set r : Fin q := ⟨k.1 % q, Nat.mod_lt _ hqpos⟩
    by_cases hr0' : r.1 = 0
    · have hreq : r = r0 := Fin.ext hr0'
      constructor
      · rintro (⟨_, hdiv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
        · rcases Finset.mem_image.mp hdiv with ⟨k', hk', hkk'⟩
          have hk'' := Finset.mem_filter.mp hk'
          have hkeq : k' = k := by
            apply Fin.ext
            have hmod' : k'.1 % q = k.1 % q := by rw [hk''.2]; exact hr0'.symm
            rw [← Nat.div_add_mod k'.1 q, ← Nat.div_add_mod k.1 q, hkk', hmod']
          exact hkeq ▸ hk''.1
        · change k.1 % q = 0 at hr0'; omega
        · change k.1 % q = 0 at hr0'; omega
      · intro hkS
        left
        refine ⟨hr0', Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨hkS, hr0'⟩
    · by_cases hrB : r.1 ≤ paramB q
      · have hlow := (classH_low_ge_neg_15 hq S r (by omega) hrB).2.mp (by
          simpa [classHMin, hr0', hrB] using hmin r)
        have hslice_eq :
            classSlice q S r = (Finset.Icc 1 3).image (fun m =>
              (⟨min (m * q + r.1) (paramA q), by omega⟩ : Fin (paramA q + 1))) := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            have hx' := Finset.mem_filter.mp hx
            have hxne : x.1 ≠ r.1 := fun h => hlow.2 ((show x = ⟨r.1, by unfold paramA; have := r.2; omega⟩ from Fin.ext h) ▸ hx)
            have hdm := Nat.div_add_mod x.1 q
            have hx_le : x.1 ≤ 4 * q := by have := x.2; unfold paramA at this; omega
            have hm1 : 1 ≤ x.1 / q := by
              by_contra h; have h0 : x.1 / q = 0 := Nat.lt_one_iff.mp (not_le.mp h)
              rw [h0, mul_zero, zero_add] at hdm; exact hxne (hdm.symm.trans hx'.2)
            have hm3 : x.1 / q ≤ 3 := by
              by_contra hgt; have h4 : 4 ≤ x.1 / q := by omega
              have h4q : 4 * q ≤ q * (x.1 / q) := by rw [mul_comm 4 q]; exact Nat.mul_le_mul_left q h4
              have hrpos : 0 < x.1 % q := by rw [hx'.2]; omega
              omega
            rw [Finset.mem_image]
            refine ⟨x.1 / q, Finset.mem_Icc.mpr ⟨hm1, hm3⟩, ?_⟩
            apply Fin.ext
            have hx_eq : (x.1 / q) * q + r.1 = x.1 := by rw [mul_comm, ← hx'.2, hdm]
            have hmin : min ((x.1 / q) * q + r.1) (paramA q) = (x.1 / q) * q + r.1 :=
              Nat.min_eq_left (by rw [hx_eq]; have := x.2; omega)
            change min ((x.1 / q) * q + r.1) (paramA q) = x.1
            rw [hmin, hx_eq]
          · rw [hlow.1]
            exact le_trans Finset.card_image_le (by decide)
        constructor
        · rintro (⟨h0', _⟩ | ⟨_, _, hm1, hm3⟩ | ⟨hgt, _⟩)
          · exact absurd h0' hr0'
          · have hk_mem : k ∈ classSlice q S r := by
              rw [hslice_eq, Finset.mem_image]
              refine ⟨k.1 / q, Finset.mem_Icc.mpr ⟨hm1, hm3⟩, ?_⟩
              apply Fin.ext
              have hdm := Nat.div_add_mod k.1 q
              have hmin : min ((k.1 / q) * q + r.1) (paramA q) = (k.1 / q) * q + r.1 :=
                Nat.min_eq_left (by unfold paramA; have := r.2; nlinarith)
              simp [hmin, r]; linarith
            exact (Finset.mem_filter.mp hk_mem).1
          · have : r.1 = k.1 % q := rfl; omega
        · intro hkS
          right; left
          have hk_sl : k ∈ classSlice q S r := Finset.mem_filter.mpr ⟨hkS, rfl⟩
          rw [hslice_eq, Finset.mem_image] at hk_sl
          rcases hk_sl with ⟨m, hm, hmk⟩
          rw [Finset.mem_Icc] at hm
          have hmin : min (m * q + r.1) (paramA q) = m * q + r.1 :=
            Nat.min_eq_left (by unfold paramA; have := r.2; nlinarith)
          have hk_val : k.1 = m * q + r.1 := by
            have := congrArg Fin.val hmk; simp only [hmin] at this; exact this.symm
          have hdiv : k.1 / q = m := by
            rw [hk_val, Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos,
              Nat.div_eq_of_lt r.2, zero_add]
          have h1 : 1 ≤ k.1 % q := by change 1 ≤ r.1; omega
          exact ⟨h1, hrB, by rw [hdiv]; exact hm.1, by rw [hdiv]; exact hm.2⟩
      · have hr_high : paramB q + 1 ≤ r.1 := by omega
        constructor
        · rintro (⟨h0', _⟩ | ⟨_, hrB', _, _⟩ | ⟨hr', hdiv⟩)
          · exact absurd h0' hr0'
          · exact absurd hrB' hrB
          · rcases Finset.mem_image.mp hdiv with ⟨k', hk', hkk'⟩
            have hk'' := Finset.mem_filter.mp hk'
            have hkeq : k' = k := by
              apply Fin.ext
              have hmod' : k'.1 % q = k.1 % q := hk''.2
              rw [← Nat.div_add_mod k'.1 q, ← Nat.div_add_mod k.1 q, hkk', hmod']
            exact hkeq ▸ hk''.1
        · intro hkS
          right; right
          refine ⟨hr_high, Finset.mem_image.mpr ⟨k, ?_, rfl⟩⟩
          exact Finset.mem_filter.mpr ⟨hkS, rfl⟩

/-- Intra-class squared Vandermonde factor `∏_{m₁ < m₂ ∈ T} (m₂ - m₁)^2` in `ZMod q`. -/
def intraClassVandermondeSqZMod (q : ℕ) (T : Finset ℕ) : ZMod q :=
  ∏ p ∈ (T ×ˢ T).filter (fun p => p.1 < p.2), (((p.2 : ZMod q) - (p.1 : ZMod q)) ^ 2)

lemma intraClassVandermondeSqZMod_Icc13 (q : ℕ) :
    intraClassVandermondeSqZMod q (Finset.Icc 1 3) = 4 := by
  unfold intraClassVandermondeSqZMod
  have hset :
      ((Finset.Icc 1 3 ×ˢ Finset.Icc 1 3).filter (fun p : ℕ × ℕ => p.1 < p.2)) =
        {(1, 2), (1, 3), (2, 3)} := by
    decide
  rw [hset]
  have h1 : ((1, 2) : ℕ × ℕ) ∉ ({(1, 3), (2, 3)} : Finset (ℕ × ℕ)) := by decide
  have h2 : ((1, 3) : ℕ × ℕ) ∉ ({(2, 3)} : Finset (ℕ × ℕ)) := by decide
  rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton]
  norm_num

lemma qVandermondeProd_sq_residue_of_minChoice {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    (c : MinChoice q) :
    let S := minChoiceToSet hq hodd c
    let hScard : S.card = paramC q := (minChoiceToSet_isMinimizing hq hodd c).2
    let e_intra : ℤ := 2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ)
    qResidue q ((qVandermondeProd (fun t : Fin (paramC q) => ((S.orderIsoOfFin hScard t).1 : ℚ))) ^ 2 /
        (q : ℚ) ^ e_intra) =
      crossClassUnit q *
        intraClassVandermondeSqZMod q c.1.1 *
        ((4 : ZMod q) ^ (paramB q)) *
        ∏ r : HighClass q, intraClassVandermondeSqZMod q (c.2 r).1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  intro S hScard e_intra
  set eS := S.orderIsoOfFin hScard
  let P : Fin (paramC q) × Fin (paramC q) → Prop := fun p => (eS p.1).1.1 % q = (eS p.2).1.1 % q
  have hcard_intra := card_intraClass_pairs hq S hScard
  have he_eq : e_intra = ∑ p ∈ vandermondePairs (paramC q), (if P p then (2 : ℤ) else 0) := by
    change 2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ) = _
    rw [← Nat.cast_sum, ← hcard_intra]
    have h1 : ∑ p ∈ vandermondePairs (paramC q), (if P p then (2 : ℤ) else 0) =
        2 * ∑ p ∈ vandermondePairs (paramC q), (if P p then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [h1, Finset.sum_boole]
  have hpair_val : ∀ p ∈ vandermondePairs (paramC q),
      QValGe q (if P p then (2 : ℤ) else 0) ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2) := by
    intro p _
    by_cases hp : P p
    · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)]
      have hdvd : (q : ℤ) ∣ (((eS p.2).1.1 : ℤ) - ((eS p.1).1.1 : ℤ)) := by
        have hmod : ((eS p.1).1.1 : ℤ) % (q : ℤ) = ((eS p.2).1.1 : ℤ) % (q : ℤ) := by exact_mod_cast hp
        exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
      rcases hdvd with ⟨m, hm⟩
      unfold QValGe
      have heq : ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2) / (q : ℚ) ^ (2 : ℤ) = (m : ℚ) ^ 2 := by
        have hmQ : ((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ) = (q : ℚ) * (m : ℚ) := by exact_mod_cast hm
        rw [hmQ, show (q : ℚ) ^ (2 : ℤ) = (q : ℚ) ^ (2 : ℕ) by norm_cast]
        field_simp [hq0']
      rw [heq]; exact isQInt_pow hq (isQInt_intCast hq m) 2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)]
      exact qValGe_zero_iff.mpr (isQInt_pow hq (isQInt_sub hq (isQInt_natCast hq _) (isQInt_natCast hq _)) 2)
  have hdiv_prod :
      ((qVandermondeProd (fun t : Fin (paramC q) => ((eS t).1 : ℚ))) ^ 2) / (q : ℚ) ^ e_intra =
        ∏ p ∈ vandermondePairs (paramC q),
          ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2 / (q : ℚ) ^ (if P p then (2 : ℤ) else 0)) := by
    unfold qVandermondeProd
    rw [← Finset.prod_pow, he_eq, zpow_sum_rat hq0', Finset.prod_div_distrib]
  rw [hdiv_prod, qResidue_prod hq _ _ hpair_val]
  rw [← Finset.prod_filter_mul_prod_filter_not (vandermondePairs (paramC q)) P]
  rw [mul_comm]
  -- Part 1: Cross-class product (`¬ P p`) equals `crossClassUnit q`
  have hcross :
      ∏ p ∈ (vandermondePairs (paramC q)).filter (fun p => ¬ P p),
        qResidue q ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2 / (q : ℚ) ^ (if P p then (2 : ℤ) else 0)) =
      crossClassUnit q := by
    have hsimp :
        ∏ p ∈ (vandermondePairs (paramC q)).filter (fun p => ¬ P p),
          qResidue q ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2 / (q : ℚ) ^ (if P p then (2 : ℤ) else 0)) =
        ∏ p ∈ (vandermondePairs (paramC q)).filter (fun p => ¬ P p),
          ((((eS p.2).1.1 % q : ℕ) : ZMod q) - (((eS p.1).1.1 % q : ℕ) : ZMod q)) ^ 2 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hnot : ¬ P p := (Finset.mem_filter.mp hp).2
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zpow_zero, div_one,
        qResidue_pow hq (isQInt_sub hq (isQInt_natCast hq _) (isQInt_natCast hq _)) 2,
        qResidue_sub hq (isQInt_natCast hq _) (isQInt_natCast hq _),
        qResidue_natCast hq _, qResidue_natCast hq _]
      congr 1
      have hmod_eq : ∀ n : ℕ, (n : ZMod q) = ((n % q : ℕ) : ZMod q) := by
        intro n
        have hdm := Nat.div_add_mod n q
        have := congrArg (Nat.cast : ℕ → ZMod q) hdm
        push_cast at this
        simp only [ZMod.natCast_self, zero_mul, zero_add] at this; exact this.symm
      rw [hmod_eq (eS p.2).1.1, hmod_eq (eS p.1).1.1]
    rw [hsimp]
    let fPair : Fin (paramC q) × Fin (paramC q) → Fin q × Fin q := fun p =>
      let r1 : Fin q := ⟨(eS p.1).1.1 % q, Nat.mod_lt _ hqpos⟩
      let r2 : Fin q := ⟨(eS p.2).1.1 % q, Nat.mod_lt _ hqpos⟩
      if r1 < r2 then (r1, r2) else (r2, r1)
    have hmaps : ∀ p ∈ (vandermondePairs (paramC q)).filter (fun p => ¬ P p),
        fPair p ∈ vandermondePairs q := by
      intro p hp
      have hnot : (eS p.1).1.1 % q ≠ (eS p.2).1.1 % q := (Finset.mem_filter.mp hp).2
      simp only [fPair, vandermondePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) (fun h => hnot (congrArg Fin.val h).symm)
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    unfold crossClassUnit
    refine Finset.prod_congr rfl fun rPair hrPair => ?_
    have hr_lt : rPair.1 < rPair.2 := (Finset.mem_filter.mp hrPair).2
    have hconst :
        ∏ p ∈ ((vandermondePairs (paramC q)).filter (fun p => ¬ P p)).filter (fun p => fPair p = rPair),
          ((((eS p.2).1.1 % q : ℕ) : ZMod q) - (((eS p.1).1.1 % q : ℕ) : ZMod q)) ^ 2 =
        ∏ _p ∈ ((vandermondePairs (paramC q)).filter (fun p => ¬ P p)).filter (fun p => fPair p = rPair),
          (((rPair.2.1 : ZMod q) - (rPair.1.1 : ZMod q)) ^ 2) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfp : fPair p = rPair := (Finset.mem_filter.mp hp).2
      simp only [fPair] at hfp
      split_ifs at hfp with hlt
      · have h1 : (eS p.1).1.1 % q = rPair.1.1 := congrArg (fun x => x.1.1) hfp
        have h2 : (eS p.2).1.1 % q = rPair.2.1 := congrArg (fun x => x.2.1) hfp
        rw [h1, h2]
      · have h1 : (eS p.2).1.1 % q = rPair.1.1 := congrArg (fun x => x.1.1) hfp
        have h2 : (eS p.1).1.1 % q = rPair.2.1 := congrArg (fun x => x.2.1) hfp
        rw [h1, h2]; ring
    rw [hconst, Finset.prod_const, ← pow_mul]
    congr 1
    have hcard_fib :
        (((vandermondePairs (paramC q)).filter (fun p => ¬ P p)).filter (fun p => fPair p = rPair)).card =
          targetMult q rPair.1 * targetMult q rPair.2 := by
      rw [← (classSlice_minChoiceToSet hq hodd c rPair.1).1,
          ← (classSlice_minChoiceToSet hq hodd c rPair.2).1,
          ← Finset.card_product]
      refine Finset.card_bij
        (fun p _ => if (eS p.1).1.1 % q = rPair.1.1 then ((eS p.1).1, (eS p.2).1)
                    else ((eS p.2).1, (eS p.1).1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
          true_and] at hp
        have hfp : fPair p = rPair := hp.2
        simp only [fPair] at hfp
        split_ifs at hfp with hlt
        · have h1 : (eS p.1).1.1 % q = rPair.1.1 := congrArg (fun x => x.1.1) hfp
          have h2 : (eS p.2).1.1 % q = rPair.2.1 := congrArg (fun x => x.2.1) hfp
          simp only [h1, ↓reduceIte, Finset.mem_product, classSlice, Finset.mem_filter]
          exact ⟨⟨(eS p.1).2, trivial⟩, ⟨(eS p.2).2, h2⟩⟩
        · have h1 : (eS p.2).1.1 % q = rPair.1.1 := congrArg (fun x => x.1.1) hfp
          have h2 : (eS p.1).1.1 % q = rPair.2.1 := congrArg (fun x => x.2.1) hfp
          have hne : (eS p.1).1.1 % q ≠ rPair.1.1 := by rw [h2]; exact ne_of_gt hr_lt
          simp only [hne, ↓reduceIte, Finset.mem_product, classSlice, Finset.mem_filter]
          exact ⟨⟨(eS p.2).2, h1⟩, ⟨(eS p.1).2, h2⟩⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
          true_and] at hp₁ hp₂
        have hlt1 : (eS p₁.1).1 < (eS p₁.2).1 := eS.strictMono hp₁.1.1
        have hlt2 : (eS p₂.1).1 < (eS p₂.2).1 := eS.strictMono hp₂.1.1
        split_ifs at hEq with h1 h2 h2
        · exact Prod.ext (eS.injective (Subtype.ext (congrArg Prod.fst hEq)))
            (eS.injective (Subtype.ext (congrArg Prod.snd hEq)))
        · exfalso
          have ha : (eS p₁.1).1 = (eS p₂.2).1 := congrArg Prod.fst hEq
          have hb : (eS p₁.2).1 = (eS p₂.1).1 := congrArg Prod.snd hEq
          exact not_lt.mpr (le_of_lt hlt2) (hb ▸ ha ▸ hlt1)
        · exfalso
          have ha : (eS p₁.2).1 = (eS p₂.1).1 := congrArg Prod.fst hEq
          have hb : (eS p₁.1).1 = (eS p₂.2).1 := congrArg Prod.snd hEq
          exact not_lt.mpr (le_of_lt hlt2) (ha ▸ hb ▸ hlt1)
        · exact Prod.ext (eS.injective (Subtype.ext (congrArg Prod.snd hEq)))
            (eS.injective (Subtype.ext (congrArg Prod.fst hEq)))
      · intro xy hxy
        rw [Finset.mem_product, classSlice, classSlice, Finset.mem_filter, Finset.mem_filter] at hxy
        rcases hxy with ⟨⟨hxS, hxr1⟩, ⟨hyS, hyr2⟩⟩
        have hxy_ne : xy.1 ≠ xy.2 := fun h => ne_of_lt hr_lt (Fin.ext (hxr1.symm.trans (h ▸ hyr2)))
        rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
        · refine ⟨(eS.symm ⟨xy.1, hxS⟩, eS.symm ⟨xy.2, hyS⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
              true_and, P, OrderIso.apply_symm_apply]
            refine ⟨⟨eS.symm.strictMono hlt, fun h => ne_of_lt hr_lt (Fin.ext (hxr1.symm.trans (h.trans hyr2)))⟩, ?_⟩
            simp only [fPair, OrderIso.apply_symm_apply]
            have hlt' : (⟨xy.1.1 % q, Nat.mod_lt _ hqpos⟩ : Fin q) <
                ⟨xy.2.1 % q, Nat.mod_lt _ hqpos⟩ := by
              change xy.1.1 % q < xy.2.1 % q; rw [hxr1, hyr2]; exact hr_lt
            rw [ite_eq_left_iff.mpr (fun h => absurd hlt' h)]
            exact Prod.ext (Fin.ext hxr1) (Fin.ext hyr2)
          · simp [hxr1]
        · refine ⟨(eS.symm ⟨xy.2, hyS⟩, eS.symm ⟨xy.1, hxS⟩), ?_, ?_⟩
          · simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
              true_and, P, OrderIso.apply_symm_apply]
            refine ⟨⟨eS.symm.strictMono hgt, fun h => ne_of_gt hr_lt (Fin.ext (hyr2.symm.trans (h.trans hxr1)))⟩, ?_⟩
            simp only [fPair, OrderIso.apply_symm_apply]
            have hnotlt : ¬ (⟨xy.2.1 % q, Nat.mod_lt _ hqpos⟩ : Fin q) <
                ⟨xy.1.1 % q, Nat.mod_lt _ hqpos⟩ := by
              change ¬ (xy.2.1 % q < xy.1.1 % q); rw [hxr1, hyr2]; exact not_lt.mpr (le_of_lt hr_lt)
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnotlt)]
            exact Prod.ext (Fin.ext hxr1) (Fin.ext hyr2)
          · have hne : xy.2.1 % q ≠ rPair.1.1 := by rw [hyr2]; exact ne_of_gt hr_lt
            simp [hne]
    rw [hcard_fib]; ring
  rw [hcross]
  -- Part 2: Intra-class product (`P p`) factors over `r : Fin q`
  have hintra :
      ∏ p ∈ (vandermondePairs (paramC q)).filter P,
        qResidue q ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2 / (q : ℚ) ^ (if P p then (2 : ℤ) else 0)) =
      intraClassVandermondeSqZMod q c.1.1 * ((4 : ZMod q) ^ (paramB q)) *
        ∏ r : HighClass q, intraClassVandermondeSqZMod q (c.2 r).1 := by
    have hsimp :
        ∏ p ∈ (vandermondePairs (paramC q)).filter P,
          qResidue q ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2 / (q : ℚ) ^ (if P p then (2 : ℤ) else 0)) =
        ∏ p ∈ (vandermondePairs (paramC q)).filter P,
          ((((eS p.2).1.1 / q : ℕ) : ZMod q) - (((eS p.1).1.1 / q : ℕ) : ZMod q)) ^ 2 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hPp : P p := (Finset.mem_filter.mp hp).2
      rw [ite_eq_left_iff.mpr (fun h => absurd hPp h)]
      have hdm1 := Nat.div_add_mod (eS p.1).1.1 q
      have hdm2 := Nat.div_add_mod (eS p.2).1.1 q
      have hdiff : ((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ) =
          (q : ℚ) * ((((eS p.2).1.1 / q : ℕ) : ℚ) - (((eS p.1).1.1 / q : ℕ) : ℚ)) := by
        have h1 : ((eS p.1).1 : ℚ) = (q : ℚ) * ((eS p.1).1.1 / q : ℕ) + ((eS p.1).1.1 % q : ℕ) := by
          exact_mod_cast hdm1.symm
        have h2 : ((eS p.2).1 : ℚ) = (q : ℚ) * ((eS p.2).1.1 / q : ℕ) + ((eS p.2).1.1 % q : ℕ) := by
          exact_mod_cast hdm2.symm
        have hmodQ : (((eS p.1).1.1 % q : ℕ) : ℚ) = (((eS p.2).1.1 % q : ℕ) : ℚ) := by
          exact_mod_cast hPp
        rw [h1, h2, hmodQ]; ring
      have heq : ((((eS p.2).1 : ℚ) - ((eS p.1).1 : ℚ)) ^ 2) / (q : ℚ) ^ (2 : ℤ) =
          ((((eS p.2).1.1 / q : ℕ) : ℚ) - (((eS p.1).1.1 / q : ℕ) : ℚ)) ^ 2 := by
        rw [hdiff, show (q : ℚ) ^ (2 : ℤ) = (q : ℚ) ^ (2 : ℕ) by norm_cast]
        field_simp [hq0']
      rw [heq, qResidue_pow hq (isQInt_sub hq (isQInt_natCast hq _) (isQInt_natCast hq _)) 2,
        qResidue_sub hq (isQInt_natCast hq _) (isQInt_natCast hq _),
        qResidue_natCast hq _, qResidue_natCast hq _]
    rw [hsimp]
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun p => (⟨(eS p.1).1.1 % q, Nat.mod_lt _ hqpos⟩ : Fin q))
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)]
    let Tr : Fin q → Finset ℕ := fun r =>
      if r.1 = 0 then c.1.1
      else if hrB : r.1 ≤ paramB q then Finset.Icc 1 3
      else (c.2 ⟨r, by omega⟩).1
    have hfib_eq : ∀ r : Fin q,
        ∏ p ∈ ((vandermondePairs (paramC q)).filter P).filter
            (fun p => (⟨(eS p.1).1.1 % q, Nat.mod_lt _ hqpos⟩ : Fin q) = r),
          ((((eS p.2).1.1 / q : ℕ) : ZMod q) - (((eS p.1).1.1 / q : ℕ) : ZMod q)) ^ 2 =
        intraClassVandermondeSqZMod q (Tr r) := by
      intro r
      unfold intraClassVandermondeSqZMod
      refine Finset.prod_nbij (fun p => ((eS p.1).1.1 / q, (eS p.2).1.1 / q)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, vandermondePairs, Finset.mem_product, Finset.mem_univ,
          true_and, P, Fin.ext_iff] at hp
        rcases hp with ⟨⟨hlt, hmod⟩, hr1⟩
        have hlt_val : (eS p.1).1.1 < (eS p.2).1.1 := eS.strictMono hlt
        have hdm1 := Nat.div_add_mod (eS p.1).1.1 q
        have hdm2 := Nat.div_add_mod (eS p.2).1.1 q
        have hdiv_lt : (eS p.1).1.1 / q < (eS p.2).1.1 / q := by nlinarith
        have hmem_Tr : ∀ k ∈ S, k.1 % q = r.1 → k.1 / q ∈ Tr r := by
          intro k hkS hkmod
          rw [mem_minChoiceToSet_iff] at hkS
          unfold Tr
          by_cases hr0 : r.1 = 0
          · simp only [hr0, ↓reduceIte]
            rcases hkS with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h
            · omega
            · omega
          · simp only [hr0, ↓reduceIte]
            by_cases hrB : r.1 ≤ paramB q
            · simp only [hrB, ↓reduceDIte]
              rcases hkS with ⟨h0, _⟩ | ⟨_, _, hm1, hm3⟩ | ⟨h1, _⟩
              · omega
              · exact Finset.mem_Icc.mpr ⟨hm1, hm3⟩
              · omega
            · simp only [hrB, ↓reduceDIte]
              rcases hkS with ⟨h0, _⟩ | ⟨_, hB', _, _⟩ | ⟨h1, hmem⟩
              · omega
              · omega
              · have heq_r : (⟨⟨k.1 % q, Nat.mod_lt _ hqpos⟩, h1⟩ : HighClass q) = ⟨r, by omega⟩ := by
                  apply Subtype.ext; apply Fin.ext; exact hkmod
                rwa [heq_r] at hmem
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hmem_Tr (eS p.1).1 (eS p.1).2 hr1, hmem_Tr (eS p.2).1 (eS p.2).2 (hmod.symm.trans hr1)⟩,
          hdiv_lt⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, vandermondePairs, Finset.mem_product,
          Finset.mem_univ, true_and, P, Fin.ext_iff] at hp₁ hp₂
        dsimp only at hEq
        have h1 : (eS p₁.1).1.1 / q = (eS p₂.1).1.1 / q := congrArg Prod.fst hEq
        have h2 : (eS p₁.2).1.1 / q = (eS p₂.2).1.1 / q := congrArg Prod.snd hEq
        have hmod1 : (eS p₁.1).1.1 % q = (eS p₂.1).1.1 % q := hp₁.2.trans hp₂.2.symm
        have hmod2 : (eS p₁.2).1.1 % q = (eS p₂.2).1.1 % q :=
          hp₁.1.2.symm.trans (hmod1.trans hp₂.1.2)
        have heq1 : (eS p₁.1).1 = (eS p₂.1).1 := by
          apply Fin.ext
          rw [← Nat.div_add_mod (eS p₁.1).1.1 q, ← Nat.div_add_mod (eS p₂.1).1.1 q, h1, hmod1]
        have heq2 : (eS p₁.2).1 = (eS p₂.2).1 := by
          apply Fin.ext
          rw [← Nat.div_add_mod (eS p₁.2).1.1 q, ← Nat.div_add_mod (eS p₂.2).1.1 q, h2, hmod2]
        exact Prod.ext (eS.injective (Subtype.ext heq1)) (eS.injective (Subtype.ext heq2))
      · intro mPair hmPair
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hmPair
        rcases hmPair with ⟨⟨hm1, hm2⟩, hmlt⟩
        have hm_le_S : ∀ m ∈ Tr r, ∃ hle : m * q + r.1 ≤ paramA q,
            (⟨m * q + r.1, by omega⟩ : Fin (paramA q + 1)) ∈ S := by
          intro m hm
          have hle : m * q + r.1 ≤ paramA q := by
            unfold Tr at hm
            by_cases hr0 : r.1 = 0
            · simp only [hr0, ↓reduceIte] at hm
              have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp c.1.2).1 hm)).2
              unfold paramA; nlinarith
            · by_cases hrB : r.1 ≤ paramB q
              · simp only [hr0, hrB, ↓reduceIte, ↓reduceDIte] at hm
                have := (Finset.mem_Icc.mp hm).2; have := r.2; unfold paramA; nlinarith
              · simp only [hr0, hrB, ↓reduceIte, ↓reduceDIte] at hm
                have := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp (c.2 ⟨r, by omega⟩).2).1 hm)).2
                have := r.2; unfold paramA; nlinarith
          refine ⟨hle, ?_⟩
          rw [mem_minChoiceToSet_iff]
          have hmod : (m * q + r.1) % q = r.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
          have hdiv : (m * q + r.1) / q = m := by
            rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.2, zero_add]
          unfold Tr at hm
          by_cases hr0 : r.1 = 0
          · simp only [hr0, ↓reduceIte] at hm
            exact Or.inl ⟨by rw [hmod, hr0], by rw [hdiv]; exact hm⟩
          · by_cases hrB : r.1 ≤ paramB q
            · simp only [hr0, hrB, ↓reduceIte, ↓reduceDIte] at hm
              rw [Finset.mem_Icc] at hm
              exact Or.inr (Or.inl ⟨by rw [hmod]; omega, by rw [hmod]; exact hrB, by rw [hdiv]; exact hm.1,
                by rw [hdiv]; exact hm.2⟩)
            · simp only [hr0, hrB, ↓reduceIte, ↓reduceDIte] at hm
              have hr_ge : paramB q + 1 ≤ (m * q + r.1) % q := by rw [hmod]; omega
              refine Or.inr (Or.inr ⟨hr_ge, ?_⟩)
              have heq_r : (⟨⟨(m * q + r.1) % q, Nat.mod_lt _ hqpos⟩, hr_ge⟩ : HighClass q) =
                  ⟨r, by omega⟩ := by apply Subtype.ext; apply Fin.ext; exact hmod
              rw [heq_r, hdiv]; exact hm
        obtain ⟨hle1, hk1S⟩ := hm_le_S mPair.1 hm1
        obtain ⟨hle2, hk2S⟩ := hm_le_S mPair.2 hm2
        let k1 : Fin (paramA q + 1) := ⟨mPair.1 * q + r.1, by omega⟩
        let k2 : Fin (paramA q + 1) := ⟨mPair.2 * q + r.1, by omega⟩
        have hmod1 : k1.1 % q = r.1 := by
          simp only [k1]; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
        have hmod2 : k2.1 % q = r.1 := by
          simp only [k2]; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
        have hdiv1 : k1.1 / q = mPair.1 := by
          simp only [k1]; rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.2, zero_add]
        have hdiv2 : k2.1 / q = mPair.2 := by
          simp only [k2]; rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.2, zero_add]
        refine ⟨(eS.symm ⟨k1, hk1S⟩, eS.symm ⟨k2, hk2S⟩), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, vandermondePairs, Finset.mem_product,
            Finset.mem_univ, true_and, P, OrderIso.apply_symm_apply, Fin.ext_iff]
          have hlt_k : (⟨k1, hk1S⟩ : S) < ⟨k2, hk2S⟩ := by
            change k1.1 < k2.1; simp only [k1, k2]; nlinarith
          exact ⟨⟨eS.symm.strictMono hlt_k, hmod1.trans hmod2.symm⟩, hmod1⟩
        · simp [OrderIso.apply_symm_apply, hdiv1, hdiv2]
      · intro _ _; rfl
    rw [Finset.prod_congr rfl fun r _ => hfib_eq r]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin q => r.1 = 0)]
    have hr0_prod :
        ∏ r ∈ Finset.univ.filter (fun r : Fin q => r.1 = 0), intraClassVandermondeSqZMod q (Tr r) =
          intraClassVandermondeSqZMod q c.1.1 := by
      have hset : Finset.univ.filter (fun r : Fin q => r.1 = 0) = {⟨0, hqpos⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hset, Finset.prod_singleton]
      simp [Tr]
    rw [hr0_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun r : Fin q => r.1 ≠ 0))
      (fun r : Fin q => r.1 ≤ paramB q)]
    have hlow_prod :
        ∏ r ∈ (Finset.univ.filter (fun r : Fin q => r.1 ≠ 0)).filter (fun r : Fin q => r.1 ≤ paramB q),
          intraClassVandermondeSqZMod q (Tr r) = (4 : ZMod q) ^ paramB q := by
      have hcongr :
          ∏ r ∈ (Finset.univ.filter (fun r : Fin q => r.1 ≠ 0)).filter (fun r : Fin q => r.1 ≤ paramB q),
            intraClassVandermondeSqZMod q (Tr r) =
          ∏ _r ∈ (Finset.univ.filter (fun r : Fin q => r.1 ≠ 0)).filter (fun r : Fin q => r.1 ≤ paramB q),
            (4 : ZMod q) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Finset.mem_filter, Finset.mem_filter] at hr
        have hTr : Tr r = Finset.Icc 1 3 := by unfold Tr; simp [hr.1.2, hr.2]
        rw [hTr, intraClassVandermondeSqZMod_Icc13]
      rw [hcongr, Finset.prod_const]
      congr 1
      have hcard :
          ((Finset.univ.filter (fun r : Fin q => r.1 ≠ 0)).filter (fun r : Fin q => r.1 ≤ paramB q)).card =
            (Finset.Icc 1 (paramB q)).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_filter, Finset.mem_filter] at hr; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; rw [Finset.mem_Icc] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcard, Nat.card_Icc]; omega
    have hhigh_prod :
        ∏ r ∈ (Finset.univ.filter (fun r : Fin q => r.1 ≠ 0)).filter (fun r : Fin q => ¬ r.1 ≤ paramB q),
          intraClassVandermondeSqZMod q (Tr r) =
        ∏ r : HighClass q, intraClassVandermondeSqZMod q (c.2 r).1 := by
      symm
      refine Finset.prod_nbij (fun r : HighClass q => r.1) ?_ ?_ ?_ ?_
      · intro r _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := r.2; omega
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨⟨r, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro r _
        have h1 : r.1.1 ≠ 0 := by have := r.2; omega
        have h2 : ¬ r.1.1 ≤ paramB q := by have := r.2; omega
        have hTr : Tr r.1 = (c.2 r).1 := by unfold Tr; simp [h1, h2]
        rw [hTr]
    rw [hlow_prod, hhigh_prod]
    ring
  rw [hintra]
  ring

/-- Residue of `∏_{k ∈ S} poleWeight k / q^{∑ wValLower}` for a minimizing subset `S = minChoiceToSet c`. -/
lemma poleWeight_prod_residue_of_minChoice {q : ℕ} {z a b d : ℤ} (hz : z ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) (c : MinChoice q) :
    let hodd : Odd q := prime_gt_Q0_odd hq hq0
    let S := minChoiceToSet hq hodd c
    let e_w : ℤ := ∑ k ∈ S, wValLower q k.1
    qResidue q ((∏ k ∈ S, poleWeight q z a b d k.1) / (q : ℚ) ^ e_w) =
      (∏ m ∈ c.1.1, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
      (∏ r ∈ Finset.Icc 1 (paramB q),
        ∏ m ∈ Finset.Icc 1 3,
          (uR q z d r * (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) *
            (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)))) *
      (∏ r : HighClass q, ∏ m ∈ (c.2 r).1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) := by
  have : Fact q.Prime := ⟨hq⟩
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have h2B : 2 * paramB q = q - 1 := two_mul_paramB hodd
  have hqpos : 0 < q := hq.pos
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  intro hodd' S e_w
  have hterm_val : ∀ k ∈ S, QValGe q (wValLower q k.1) (poleWeight q z a b d k.1) :=
    fun k _ => poleWeight_qValGe_wValLower hz hq hq0 (Nat.lt_succ_iff.mp k.2)
  have hdiv_prod :
      (∏ k ∈ S, poleWeight q z a b d k.1) / (q : ℚ) ^ e_w =
        ∏ k ∈ S, (poleWeight q z a b d k.1 / (q : ℚ) ^ (wValLower q k.1)) := by
    change _ / (q : ℚ) ^ (∑ k ∈ S, wValLower q k.1) = _
    rw [zpow_sum_rat hq0', Finset.prod_div_distrib]
  rw [hdiv_prod, qResidue_prod hq _ _ hterm_val]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun k : Fin (paramA q + 1) => (⟨k.1 % q, Nat.mod_lt _ hqpos⟩ : Fin q))
    (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin q => r.1 = 0)]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun r : Fin q => r.1 ≠ 0))
    (fun r : Fin q => r.1 ≤ paramB q)]
  rw [← mul_assoc]
  congr 1
  · congr 1
    · have hset : Finset.univ.filter (fun r : Fin q => r.1 = 0) = {⟨0, hqpos⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hset, Finset.prod_singleton]
      have hc1_sub : c.1.1 ⊆ Finset.Icc 1 4 := (Finset.mem_powersetCard.mp c.1.2).1
      refine Finset.prod_nbij (fun k => k.1 / q) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, mem_minChoiceToSet_iff] at hk
        have hmod : k.1 % q = 0 := congrArg Fin.val hk.2
        rcases hk.1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h
        · omega
        · omega
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha0 : a.1 % q = 0 := congrArg Fin.val ha.2
        have hb0 : b.1 % q = 0 := congrArg Fin.val hb.2
        apply Fin.ext
        have hdiv : a.1 / q = b.1 / q := hab
        rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv]
        rw [ha0, hb0]
      · intro m hm
        have hm' := Finset.mem_Icc.mp (hc1_sub (Finset.mem_coe.mp hm))
        refine ⟨⟨m * q, by unfold paramA; nlinarith⟩, ?_, Nat.mul_div_cancel m hqpos⟩
        rw [Finset.mem_coe, Finset.mem_filter, mem_minChoiceToSet_iff]
        refine ⟨Or.inl ⟨Nat.mul_mod_left m q, by rwa [Nat.mul_div_cancel m hqpos]⟩, ?_⟩
        exact Fin.ext (Nat.mul_mod_left m q)
      · intro k hk
        rw [Finset.mem_filter, mem_minChoiceToSet_iff] at hk
        have hmod : k.1 % q = 0 := congrArg Fin.val hk.2
        have hdiv_mem : k.1 / q ∈ c.1.1 := by
          rcases hk.1 with ⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; exact h; omega; omega
        have hm' := Finset.mem_Icc.mp (hc1_sub hdiv_mem)
        have hk_eq : k.1 = (k.1 / q) * q := by have := Nat.div_add_mod k.1 q; linarith
        have hk_ne : k.1 ≠ 0 := by rw [hk_eq]; exact Nat.mul_ne_zero (by omega) hq.ne_zero
        have hw : wValLower q k.1 = -2 := by simp [wValLower, hmod, hk_ne]
        rw [hw]
        conv_lhs => rw [hk_eq]
        exact (poleWeight_r0_qValGe_and_residue hz hq hq0 hm'.1 hm'.2).2
    · refine Finset.prod_nbij (fun r : Fin q => r.1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_filter, Finset.mem_filter] at hr; rw [Finset.mem_Icc]; omega
      · intro a _ b _ hab; exact Fin.ext hab
      · intro r hr; rw [Finset.mem_coe, Finset.mem_Icc] at hr
        refine ⟨⟨r, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_filter] at hr
        have hr1 : 1 ≤ r.1 := by omega
        have hrB : r.1 ≤ paramB q := hr.2
        refine Finset.prod_nbij (fun k => k.1 / q) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, mem_minChoiceToSet_iff] at hk
          have hmod : k.1 % q = r.1 := congrArg Fin.val hk.2
          rcases hk.1 with ⟨h0, _⟩ | ⟨_, _, hm1, hm3⟩ | ⟨h1, _⟩
          · omega
          · exact Finset.mem_Icc.mpr ⟨hm1, hm3⟩
          · omega
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          have ha' : a.1 % q = r.1 := congrArg Fin.val ha.2
          have hb' : b.1 % q = r.1 := congrArg Fin.val hb.2
          apply Fin.ext
          have hdiv : a.1 / q = b.1 / q := hab
          rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv, ha', hb']
        · intro m hm
          rw [Finset.mem_coe, Finset.mem_Icc] at hm
          have hmod : (m * q + r.1) % q = r.1 := by
            rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.2]
          have hdiv : (m * q + r.1) / q = m := by
            rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.2, zero_add]
          refine ⟨⟨m * q + r.1, by unfold paramA; have := r.2; nlinarith⟩, ?_, hdiv⟩
          rw [Finset.mem_coe, Finset.mem_filter, mem_minChoiceToSet_iff]
          refine ⟨Or.inr (Or.inl ⟨by rw [hmod]; omega, by rw [hmod]; exact hrB, by rw [hdiv]; exact hm.1,
            by rw [hdiv]; exact hm.2⟩), Fin.ext hmod⟩
        · intro k hk
          rw [Finset.mem_filter, mem_minChoiceToSet_iff] at hk
          have hmod : k.1 % q = r.1 := congrArg Fin.val hk.2
          have hm' : 1 ≤ k.1 / q ∧ k.1 / q ≤ 3 := by
            rcases hk.1 with ⟨h0, _⟩ | ⟨_, _, hm1, hm3⟩ | ⟨h1, _⟩
            · omega
            · exact ⟨hm1, hm3⟩
            · omega
          have hk_eq : k.1 = (k.1 / q) * q + r.1 := by have := Nat.div_add_mod k.1 q; linarith
          have hkq : ¬ k.1 < q := by nlinarith
          have hw : wValLower q k.1 = -1 := by simp [wValLower, hmod, show r.1 ≠ 0 by omega, hrB, hkq]
          rw [hw]
          conv_lhs => rw [hk_eq]
          exact (poleWeight_low_qValGe_and_residue hz hq hq0 hm'.1 hm'.2 hr1 hrB).2
  · symm
    refine Finset.prod_nbij (fun r : HighClass q => r.1) ?_ ?_ ?_ ?_
    · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := r.2; omega
    · intro a _ b _ hab; exact Subtype.ext hab
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨⟨r, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro r _
      have hr1 : paramB q + 1 ≤ r.1.1 := r.2
      have hr2 : r.1.1 ≤ q - 1 := by have := r.1.2; omega
      have hc2_sub : (c.2 r).1 ⊆ Finset.Icc 1 3 := (Finset.mem_powersetCard.mp (c.2 r).2).1
      symm
      refine Finset.prod_nbij (fun k => k.1 / q) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_filter, mem_minChoiceToSet_iff] at hk
        have hmod : k.1 % q = r.1.1 := congrArg Fin.val hk.2
        rcases hk.1 with ⟨h0, _⟩ | ⟨_, hB', _, _⟩ | ⟨hr', hmem⟩
        · omega
        · omega
        · have heq_r : (⟨⟨k.1 % q, Nat.mod_lt _ hqpos⟩, hr'⟩ : HighClass q) = r := by
            apply Subtype.ext; apply Fin.ext; exact hmod
          rwa [heq_r] at hmem
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have ha' : a.1 % q = r.1.1 := congrArg Fin.val ha.2
        have hb' : b.1 % q = r.1.1 := congrArg Fin.val hb.2
        apply Fin.ext
        have hdiv : a.1 / q = b.1 / q := hab
        rw [← Nat.div_add_mod a.1 q, ← Nat.div_add_mod b.1 q, hdiv]
        rw [ha', hb']
      · intro m hm
        have hm' := Finset.mem_Icc.mp (hc2_sub (Finset.mem_coe.mp hm))
        have hmod : (m * q + r.1.1) % q = r.1.1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt r.1.2]
        have hdiv : (m * q + r.1.1) / q = m := by
          rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt r.1.2, zero_add]
        refine ⟨⟨m * q + r.1.1, by unfold paramA; have := r.1.2; nlinarith⟩, ?_, hdiv⟩
        rw [Finset.mem_coe, Finset.mem_filter, mem_minChoiceToSet_iff]
        have hr_ge : paramB q + 1 ≤ (m * q + r.1.1) % q := by rw [hmod]; exact hr1
        refine ⟨Or.inr (Or.inr ⟨hr_ge, ?_⟩), Fin.ext hmod⟩
        have heq_r : (⟨⟨(m * q + r.1.1) % q, Nat.mod_lt _ hqpos⟩, hr_ge⟩ : HighClass q) = r := by
          apply Subtype.ext; apply Fin.ext; exact hmod
        rw [heq_r, hdiv]; exact Finset.mem_coe.mp hm
      · intro k hk
        rw [Finset.mem_filter, mem_minChoiceToSet_iff] at hk
        have hmod : k.1 % q = r.1.1 := congrArg Fin.val hk.2
        have hdiv_mem : k.1 / q ∈ (c.2 r).1 := by
          rcases hk.1 with ⟨h0, _⟩ | ⟨_, hB', _, _⟩ | ⟨hr', hmem⟩
          · omega
          · omega
          · have heq_r : (⟨⟨k.1 % q, Nat.mod_lt _ hqpos⟩, hr'⟩ : HighClass q) = r := by
              apply Subtype.ext; apply Fin.ext; exact hmod
            rwa [heq_r] at hmem
        have hm' := Finset.mem_Icc.mp (hc2_sub hdiv_mem)
        have hk_eq : k.1 = (k.1 / q) * q + r.1.1 := by have := Nat.div_add_mod k.1 q; linarith
        have hkq : ¬ k.1 < q := by nlinarith
        have hw : wValLower q k.1 = 1 := by
          simp [wValLower, hmod, show r.1.1 ≠ 0 by omega, show ¬ r.1.1 ≤ paramB q by omega, hkq]
        rw [hw]
        conv_lhs => rw [hk_eq]
        exact (poleWeight_high_qValGe_and_residue hz hq hq0 hm'.1 hm'.2 hr1 hr2).2

/-- Finite sum of `betaPoly` Vandermonde products over `powersetCard 3 {1,2,3,4}` in `ZMod q`. -/
lemma sum_beta_powersetCard3_ne_zero {q : ℕ} {z d : ℤ} (hz : z ≠ 0) (hd : d ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) :
    ∑ T : {T : Finset ℕ // T ∈ (Finset.Icc 1 4).powersetCard 3},
      (∏ m ∈ T.1, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
        intraClassVandermondeSqZMod q T.1 ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hbeta_int : ∀ m, m ≤ 4 → IsQInt q (betaPoly m (z : ℚ)) := fun m hm => by
    unfold betaPoly
    exact isQInt_mul hq
      (isQInt_mul hq (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
        (isQInt_natCast hq _)) (isQInt_pow hq (isQInt_intCast hq z) m))
      (hm_isQInt hq hz hq0 hm)
  have hlist : (Finset.Icc 1 4).powersetCard 3 = {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} := by
    decide
  rw [Finset.univ_eq_attach]
  have hsum_eq :
      ∑ T ∈ ((Finset.Icc 1 4).powersetCard 3).attach,
        (∏ m ∈ T.1, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q T.1 =
      ∑ T ∈ (Finset.Icc 1 4).powersetCard 3,
        (∏ m ∈ T, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q T :=
    Finset.sum_attach _ (fun T =>
      (∏ m ∈ T, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
        intraClassVandermondeSqZMod q T)
  rw [hsum_eq, hlist]
  have hv123 : intraClassVandermondeSqZMod q {1, 2, 3} = 4 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({1, 2, 3} : Finset ℕ) ×ˢ {1, 2, 3}).filter (fun p => p.1 < p.2) =
        {(1, 2), (1, 3), (2, 3)} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hv124 : intraClassVandermondeSqZMod q {1, 2, 4} = 36 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({1, 2, 4} : Finset ℕ) ×ˢ {1, 2, 4}).filter (fun p => p.1 < p.2) =
        {(1, 2), (1, 4), (2, 4)} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hv134 : intraClassVandermondeSqZMod q {1, 3, 4} = 36 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({1, 3, 4} : Finset ℕ) ×ˢ {1, 3, 4}).filter (fun p => p.1 < p.2) =
        {(1, 3), (1, 4), (3, 4)} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hv234 : intraClassVandermondeSqZMod q {2, 3, 4} = 4 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({2, 3, 4} : Finset ℕ) ×ˢ {2, 3, 4}).filter (fun p => p.1 < p.2) =
        {(2, 3), (2, 4), (3, 4)} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hbv := beta_vandermonde_sum (z : ℚ) hzQ
  have hbv_res :
      qResidue q (betaPoly 1 (z : ℚ)) * qResidue q (betaPoly 2 (z : ℚ)) * qResidue q (betaPoly 3 (z : ℚ)) * 4 +
      qResidue q (betaPoly 1 (z : ℚ)) * qResidue q (betaPoly 2 (z : ℚ)) * qResidue q (betaPoly 4 (z : ℚ)) * 36 +
      qResidue q (betaPoly 1 (z : ℚ)) * qResidue q (betaPoly 3 (z : ℚ)) * qResidue q (betaPoly 4 (z : ℚ)) * 36 +
      qResidue q (betaPoly 2 (z : ℚ)) * qResidue q (betaPoly 3 (z : ℚ)) * qResidue q (betaPoly 4 (z : ℚ)) * 4 =
        -(P3 z : ZMod q) * (216 : ZMod q)⁻¹ := by
    have h216_ndvd : ¬ (q : ℤ) ∣ (216 : ℤ) := by
      intro hd'
      have h216 : (216 : ℕ) = 2 ^ 3 * 3 ^ 3 := by norm_num
      have hd_nat : q ∣ 2 ^ 3 * 3 ^ 3 := h216 ▸ Int.natCast_dvd_natCast.mp hd'
      rcases hq.dvd_mul.mp hd_nat with h2 | h3
      · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
      · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
    have hrhs : qResidue q (-(P3_rat (z : ℚ)) / 216) = -(P3 z : ZMod q) * (216 : ZMod q)⁻¹ := by
      rw [P3_rat_intCast]
      have hdiv : -(P3 z : ℚ) / 216 = ((-P3 z : ℤ) : ℚ) / ((216 : ℤ) : ℚ) := by push_cast; ring
      rw [qResidue_eq_of_eq_div_int hq hdiv h216_ndvd]
      push_cast; ring
    rw [← hrhs, ← hbv]
    have hb1 := hbeta_int 1 (by omega)
    have hb2 := hbeta_int 2 (by omega)
    have hb3 := hbeta_int 3 (by omega)
    have hb4 := hbeta_int 4 (by omega)
    have h4 : (((2 : ℚ) - 1) * ((3 : ℚ) - 1) * ((3 : ℚ) - 2)) ^ 2 = (4 : ℕ) := by norm_num
    have h36a : (((2 : ℚ) - 1) * ((4 : ℚ) - 1) * ((4 : ℚ) - 2)) ^ 2 = (36 : ℕ) := by norm_num
    have h36b : (((3 : ℚ) - 1) * ((4 : ℚ) - 1) * ((4 : ℚ) - 3)) ^ 2 = (36 : ℕ) := by norm_num
    have h4b : (((3 : ℚ) - 2) * ((4 : ℚ) - 2) * ((4 : ℚ) - 3)) ^ 2 = (4 : ℕ) := by norm_num
    rw [h4, h36a, h36b, h4b]
    rw [qResidue_add hq (isQInt_add hq (isQInt_add hq
            (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb3) (isQInt_natCast hq 4))
            (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb4) (isQInt_natCast hq 36)))
            (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb3) hb4) (isQInt_natCast hq 36)))
          (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb2 hb3) hb4) (isQInt_natCast hq 4)),
        qResidue_add hq (isQInt_add hq
            (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb3) (isQInt_natCast hq 4))
            (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb4) (isQInt_natCast hq 36)))
          (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb3) hb4) (isQInt_natCast hq 36)),
        qResidue_add hq
          (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb3) (isQInt_natCast hq 4))
          (isQInt_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb4) (isQInt_natCast hq 36)),
        qResidue_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb3) (isQInt_natCast hq 4),
        qResidue_mul hq (isQInt_mul hq hb1 hb2) hb3, qResidue_mul hq hb1 hb2,
        qResidue_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb2) hb4) (isQInt_natCast hq 36),
        qResidue_mul hq (isQInt_mul hq hb1 hb2) hb4, qResidue_mul hq hb1 hb2,
        qResidue_mul hq (isQInt_mul hq (isQInt_mul hq hb1 hb3) hb4) (isQInt_natCast hq 36),
        qResidue_mul hq (isQInt_mul hq hb1 hb3) hb4, qResidue_mul hq hb1 hb3,
        qResidue_mul hq (isQInt_mul hq (isQInt_mul hq hb2 hb3) hb4) (isQInt_natCast hq 4),
        qResidue_mul hq (isQInt_mul hq hb2 hb3) hb4, qResidue_mul hq hb2 hb3,
        qResidue_natCast hq 4, qResidue_natCast hq 36]
    push_cast; rfl
  have hsum4 :
      ∑ T ∈ ({({1, 2, 3} : Finset ℕ), {1, 2, 4}, {1, 3, 4}, {2, 3, 4}} : Finset (Finset ℕ)),
        (∏ m ∈ T, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q T =
      (-(d : ZMod q)) ^ 3 * (-(P3 z : ZMod q) * (216 : ZMod q)⁻¹) := by
    have hne1 : ({1, 2, 3} : Finset ℕ) ∉ ({({1, 2, 4} : Finset ℕ), {1, 3, 4}, {2, 3, 4}} : Finset (Finset ℕ)) := by decide
    have hne2 : ({1, 2, 4} : Finset ℕ) ∉ ({({1, 3, 4} : Finset ℕ), {2, 3, 4}} : Finset (Finset ℕ)) := by decide
    have hne3 : ({1, 3, 4} : Finset ℕ) ∉ ({({2, 3, 4} : Finset ℕ)} : Finset (Finset ℕ)) := by decide
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
    rw [hv123, hv124, hv134, hv234]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [← hbv_res]
    ring
  rw [hsum4]
  have hd_ne : -(d : ZMod q) ≠ 0 := neg_ne_zero.mpr (fun h =>
    prime_gt_Q0_not_dvd_d hd hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h))
  have hP3_ne : -(P3 z : ZMod q) ≠ 0 := neg_ne_zero.mpr (fun h =>
    prime_gt_Q0_not_dvd_P3 hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (P3 z) q).mp h))
  have h216_ne : (216 : ZMod q) ≠ 0 := by
    intro h
    have hd_nat : q ∣ 2 ^ 3 * 3 ^ 3 := by
      have := (ZMod.natCast_eq_zero_iff 216 q).mp (by simpa using h)
      exact (show (216 : ℕ) = 2 ^ 3 * 3 ^ 3 by norm_num) ▸ this
    rcases hq.dvd_mul.mp hd_nat with h2 | h3
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
  exact mul_ne_zero (pow_ne_zero 3 hd_ne) (mul_ne_zero hP3_ne (inv_ne_zero h216_ne))

/-- Finite sum of `alphaPoly` Vandermonde products over `powersetCard 2 {1,2,3}` in `ZMod q`. -/
lemma sum_alpha_powersetCard2_ne_zero {q : ℕ} {z d : ℤ} (hz : z ≠ 0) (hd : d ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) (r : HighClass q) :
    ∑ T : {T : Finset ℕ // T ∈ (Finset.Icc 1 3).powersetCard 2},
      (∏ m ∈ T.1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
        intraClassVandermondeSqZMod q T.1 ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have halpha_int : ∀ m, m ≤ 3 → IsQInt q (alphaPoly m (z : ℚ)) := fun m hm => by
    unfold alphaPoly
    exact isQInt_mul hq
      (isQInt_mul hq
        (isQInt_mul hq (isQInt_mul hq (isQInt_pow hq (isQInt_neg (isQInt_one hq)) m)
          (isQInt_natCast hq _))
          (isQInt_pow hq (isQInt_add hq (isQInt_natCast hq m) (isQInt_one hq)) 2))
        (isQInt_pow hq (isQInt_intCast hq z) m))
      (hm_isQInt hq hz hq0 (by omega))
  have hlist : (Finset.Icc 1 3).powersetCard 2 = {{1, 2}, {1, 3}, {2, 3}} := by decide
  rw [Finset.univ_eq_attach]
  have hsum_eq :
      ∑ T ∈ ((Finset.Icc 1 3).powersetCard 2).attach,
        (∏ m ∈ T.1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q T.1 =
      ∑ T ∈ (Finset.Icc 1 3).powersetCard 2,
        (∏ m ∈ T, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q T :=
    Finset.sum_attach _ (fun T =>
      (∏ m ∈ T, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
        intraClassVandermondeSqZMod q T)
  rw [hsum_eq, hlist]
  have hv12 : intraClassVandermondeSqZMod q {1, 2} = 1 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({1, 2} : Finset ℕ) ×ˢ {1, 2}).filter (fun p => p.1 < p.2) = {(1, 2)} by decide]
    simp; norm_num
  have hv13 : intraClassVandermondeSqZMod q {1, 3} = 4 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({1, 3} : Finset ℕ) ×ˢ {1, 3}).filter (fun p => p.1 < p.2) = {(1, 3)} by decide]
    simp; norm_num
  have hv23 : intraClassVandermondeSqZMod q {2, 3} = 1 := by
    unfold intraClassVandermondeSqZMod
    rw [show (({2, 3} : Finset ℕ) ×ˢ {2, 3}).filter (fun p => p.1 < p.2) = {(2, 3)} by decide]
    simp; norm_num
  have hav := alpha_vandermonde_sum (z : ℚ) hzQ
  have hav_res :
      qResidue q (alphaPoly 1 (z : ℚ)) * qResidue q (alphaPoly 2 (z : ℚ)) * 1 +
      qResidue q (alphaPoly 1 (z : ℚ)) * qResidue q (alphaPoly 3 (z : ℚ)) * 4 +
      qResidue q (alphaPoly 2 (z : ℚ)) * qResidue q (alphaPoly 3 (z : ℚ)) * 1 =
        -(P2 z : ZMod q) * (3 : ZMod q)⁻¹ := by
    have h3_ndvd : ¬ (q : ℤ) ∣ (3 : ℤ) := by
      intro hd'; have hle : q ≤ 3 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hd'); omega
    have hrhs : qResidue q (-(P2_rat (z : ℚ)) / 3) = -(P2 z : ZMod q) * (3 : ZMod q)⁻¹ := by
      rw [P2_rat_intCast]
      have hdiv : -(P2 z : ℚ) / 3 = ((-P2 z : ℤ) : ℚ) / ((3 : ℤ) : ℚ) := by push_cast; ring
      rw [qResidue_eq_of_eq_div_int hq hdiv h3_ndvd]
      push_cast; ring
    rw [← hrhs, ← hav]
    have ha1 := halpha_int 1 (by omega)
    have ha2 := halpha_int 2 (by omega)
    have ha3 := halpha_int 3 (by omega)
    have h1a : ((2 : ℚ) - 1) ^ 2 = (1 : ℕ) := by norm_num
    have h4a : ((3 : ℚ) - 1) ^ 2 = (4 : ℕ) := by norm_num
    have h1b : ((3 : ℚ) - 2) ^ 2 = (1 : ℕ) := by norm_num
    rw [h1a, h4a, h1b]
    rw [qResidue_add hq (isQInt_add hq
            (isQInt_mul hq (isQInt_mul hq ha1 ha2) (isQInt_natCast hq 1))
            (isQInt_mul hq (isQInt_mul hq ha1 ha3) (isQInt_natCast hq 4)))
          (isQInt_mul hq (isQInt_mul hq ha2 ha3) (isQInt_natCast hq 1)),
        qResidue_add hq
          (isQInt_mul hq (isQInt_mul hq ha1 ha2) (isQInt_natCast hq 1))
          (isQInt_mul hq (isQInt_mul hq ha1 ha3) (isQInt_natCast hq 4)),
        qResidue_mul hq (isQInt_mul hq ha1 ha2) (isQInt_natCast hq 1), qResidue_mul hq ha1 ha2,
        qResidue_mul hq (isQInt_mul hq ha1 ha3) (isQInt_natCast hq 4), qResidue_mul hq ha1 ha3,
        qResidue_mul hq (isQInt_mul hq ha2 ha3) (isQInt_natCast hq 1), qResidue_mul hq ha2 ha3,
        qResidue_natCast hq 1, qResidue_natCast hq 4]
    push_cast; rfl
  have hsum3 :
      ∑ T ∈ ({({1, 2} : Finset ℕ), {1, 3}, {2, 3}} : Finset (Finset ℕ)),
        (∏ m ∈ T, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q T =
      (uTildeR q z d r.1.1) ^ 2 * (-(P2 z : ZMod q) * (3 : ZMod q)⁻¹) := by
    have hne1 : ({1, 2} : Finset ℕ) ∉ ({({1, 3} : Finset ℕ), {2, 3}} : Finset (Finset ℕ)) := by decide
    have hne2 : ({1, 3} : Finset ℕ) ∉ ({({2, 3} : Finset ℕ)} : Finset (Finset ℕ)) := by decide
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    rw [hv12, hv13, hv23]
    rw [Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [← hav_res]
    ring
  rw [hsum3]
  have hu_ne := uTildeR_ne_zero hq hz hd hq0 r.2 (by have := r.1.2; omega)
  have hP2_ne : -(P2 z : ZMod q) ≠ 0 := neg_ne_zero.mpr (fun h =>
    prime_gt_Q0_not_dvd_P2 hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (P2 z) q).mp h))
  have h3_ne : (3 : ZMod q) ≠ 0 := by
    intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp h); omega
  exact mul_ne_zero (pow_ne_zero 2 hu_ne) (mul_ne_zero hP2_ne (inv_ne_zero h3_ne))

/-- Nonvanishing of the low-class (`1 ≤ r ≤ B`) product in `ZMod q`. -/
lemma prod_low_class_ne_zero {q : ℕ} {z d : ℤ} (hz : z ≠ 0) (hd : d ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) :
    ∏ r ∈ Finset.Icc 1 (paramB q),
      ∏ m ∈ Finset.Icc 1 3,
        (uR q z d r * (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) *
          (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ))) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hzQ : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
  have hz_ne : (z : ZMod q) ≠ 0 := fun h =>
    prime_gt_Q0_not_dvd_z hz hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp h)
  have hhm_ne : ∀ m ∈ Finset.Icc 1 3, qResidue q (hm m (z : ℚ)) ≠ 0 := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm3⟩
    interval_cases m
    · rw [hm_one]
      have hdiv : (z : ℚ)⁻¹ = (1 : ℤ) / (z : ℤ) := by simp [one_div]
      rw [qResidue_eq_of_eq_div_int hq hdiv (prime_gt_Q0_not_dvd_z hz hq0)]
      simpa using inv_ne_zero hz_ne
    · rw [hm_two (z : ℚ) hzQ, P0_rat_intCast]
      have hdiv : (P0 z : ℚ) / (4 * (z : ℚ) ^ 2) = ((P0 z : ℤ) : ℚ) / ((4 * z ^ 2 : ℤ) : ℚ) := by
        push_cast; ring
      have hndvd : ¬ (q : ℤ) ∣ (4 * z ^ 2) := by
        intro hd'
        have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        rcases hprimeZ.dvd_or_dvd hd' with h4 | hz2
        · have hle : q ≤ 4 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp h4); omega
        · exact prime_gt_Q0_not_dvd_z hz hq0 (hprimeZ.dvd_of_dvd_pow hz2)
      rw [qResidue_eq_of_eq_div_int hq hdiv hndvd]
      have hP0_ne : (P0 z : ZMod q) ≠ 0 := fun h =>
        prime_gt_Q0_not_dvd_P0 hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (P0 z) q).mp h)
      have hden_ne : ((4 * z ^ 2 : ℤ) : ZMod q) ≠ 0 := fun h =>
        hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h)
      exact mul_ne_zero hP0_ne (inv_ne_zero hden_ne)
    · rw [hm_three (z : ℚ) hzQ, P1_rat_intCast]
      have hdiv : (P1 z : ℚ) / (36 * (z : ℚ) ^ 3) = ((P1 z : ℤ) : ℚ) / ((36 * z ^ 3 : ℤ) : ℚ) := by
        push_cast; ring
      have hndvd : ¬ (q : ℤ) ∣ (36 * z ^ 3) := by
        intro hd'
        have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        rcases hprimeZ.dvd_or_dvd hd' with h36 | hz3
        · have hd_nat : q ∣ 2 ^ 2 * 3 ^ 2 :=
            (show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num) ▸ Int.natCast_dvd_natCast.mp h36
          rcases hq.dvd_mul.mp hd_nat with h2 | h3
          · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
          · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
        · exact prime_gt_Q0_not_dvd_z hz hq0 (hprimeZ.dvd_of_dvd_pow hz3)
      rw [qResidue_eq_of_eq_div_int hq hdiv hndvd]
      have hP1_ne : (P1 z : ZMod q) ≠ 0 := fun h =>
        prime_gt_Q0_not_dvd_P1 hq0 ((ZMod.intCast_zmod_eq_zero_iff_dvd (P1 z) q).mp h)
      have hden_ne : ((36 * z ^ 3 : ℤ) : ZMod q) ≠ 0 := fun h =>
        hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h)
      exact mul_ne_zero hP1_ne (inv_ne_zero hden_ne)
  rw [Finset.prod_ne_zero_iff]
  intro r hr
  rw [Finset.mem_Icc] at hr
  rw [Finset.prod_ne_zero_iff]
  intro m hm
  have hch_ne : ((3 : ℕ).choose m : ZMod q) ≠ 0 := by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm3⟩
    interval_cases m
    · intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)); omega
    · intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)); omega
    · simp
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (uR_ne_zero hq hz hd hq0 hr.1 hr.2) (pow_ne_zero m (by simp))) hch_ne)
    (pow_ne_zero m hz_ne)) (hhm_ne m hm)

/-- **Proposition 3.5 (Main Determinant Valuation & Nonvanishing)**:
For any integers `z, a, b, d` with `z ≠ 0`, `z ≠ 1`, `d ≠ 0` and every prime `q > Q0 z d`:
- `(Hq q z a b d).det ≠ 0`, and
- `padicValRat q (Hq q z a b d).det = (7 * (q - 1) / 2 : ℕ)`. -/
theorem hq_det_padicVal_and_ne_zero {q : ℕ} {z a b d : ℤ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hd : d ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) :
    (Hq q z a b d).det ≠ 0 ∧
      padicValRat q (Hq q z a b d).det = ((7 * (q - 1) / 2 : ℕ) : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have h7 : 7 < q := prime_gt_Q0_seven_lt hq0
  have hodd : Odd q := prime_gt_Q0_odd hq hq0
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  set N : ℕ := targetVal q
  have hdecomp :
      (Hq q z a b d).det =
        (Hpole q z a b d).det +
          ∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin (paramC q))),
            (Matrix.of fun i j => if i ∈ I then Hpole q z a b d i j else Hpoly q z b d i j).det := by
    unfold Hq
    rw [det_add_eq_sum_finset, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin (paramC q))))]
    congr 2
    ext i j; simp
  have hrest_ge :
      QValGe q ((N : ℤ) + 1)
        (∑ I ∈ Finset.univ.erase (Finset.univ : Finset (Fin (paramC q))),
          (Matrix.of fun i j => if i ∈ I then Hpole q z a b d i j else Hpoly q z b d i j).det) :=
    qValGe_sum hq _ ((N : ℤ) + 1) _ fun I hI =>
      mixed_term_qValGe_succ_of_lt hz0 hz1 hq hq0 I (Finset.mem_erase.mp hI).1
  classical
  let allS := (Finset.univ : Finset (Fin (paramA q + 1))).powersetCard (paramC q)
  let termS : Finset (Fin (paramA q + 1)) → ℚ := fun S =>
    (∏ k ∈ S, poleWeight q z a b d k.1) *
      (qVandermondeProd (fun t : Fin (paramC q) =>
        if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) ^ 2
  have hHpole_split :
      (Hpole q z a b d).det =
        (∑ S ∈ allS.filter (IsMinimizing q), termS S) +
          (∑ S ∈ allS.filter (fun S => ¬ IsMinimizing q S), termS S) := by
    rw [det_Hpole_eq_sum_vandermonde_sq]
    exact (Finset.sum_filter_add_sum_filter_not allS (IsMinimizing q) termS).symm
  have hnonmin_ge :
      QValGe q ((N : ℤ) + 1) (∑ S ∈ allS.filter (fun S => ¬ IsMinimizing q S), termS S) :=
    qValGe_sum hq _ ((N : ℤ) + 1) _ fun S hS =>
      hpole_term_qValGe_succ_of_not_min hz0 hq hq0 S
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        (Finset.mem_filter.mp hS).2
  have hmin_term_ge : ∀ S ∈ allS.filter (IsMinimizing q), QValGe q (N : ℤ) (termS S) := by
    intro S hS
    have hScard : S.card = paramC q := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hmin : IsMinimizing q S := (Finset.mem_filter.mp hS).2
    have hw : QValGe q (∑ k ∈ S, wValLower q k.1) (∏ k ∈ S, poleWeight q z a b d k.1) :=
      qValGe_prod hq S (fun k => wValLower q k.1) (fun k => poleWeight q z a b d k.1)
        fun k _ => poleWeight_qValGe_wValLower hz0 hq hq0 (Nat.lt_succ_iff.mp k.2)
    have hvp : QValGe q (∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
        (qVandermondeProd (fun t : Fin (paramC q) =>
          if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) := by
      simp only [hScard, ↓reduceDIte]
      exact qVandermondeProd_qValGe_intraClass hq S hScard
    have hvpsq : QValGe q (2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
        ((qVandermondeProd (fun t : Fin (paramC q) =>
          if h : S.card = paramC q then ((S.orderIsoOfFin h t).1 : ℚ) else 0)) ^ 2) := by
      rw [sq, two_mul]; exact qValGe_mul hq hvp hvp
    refine qValGe_mono hq ?_ (qValGe_mul hq hw hvpsq)
    have hid := total_val_identity hq hodd S hScard le_rfl
    have hsum0 : ∑ r : Fin q, (classH q S r - classHMin q r) = 0 :=
      Finset.sum_eq_zero fun r _ => sub_eq_zero.mpr (hmin r)
    have hF_eq :
        ∑ r : Fin q, classF q S r =
          (∑ k ∈ S, wValLower q k.1) + 2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ) := by
      unfold classF
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_wValLower_eq_sum_classSlice hq S]
    omega
  have hmin_ge : QValGe q (N : ℤ) (∑ S ∈ allS.filter (IsMinimizing q), termS S) :=
    qValGe_sum hq _ (N : ℤ) _ hmin_term_ge
  have hHq_ge : QValGe q (N : ℤ) (Hq q z a b d).det := by
    rw [hdecomp, hHpole_split]
    exact qValGe_add hq (qValGe_add hq hmin_ge (qValGe_mono hq (by omega) hnonmin_ge))
      (qValGe_mono hq (by omega) hrest_ge)
  have hres_eq :
      qResidue q ((Hq q z a b d).det / (q : ℚ) ^ (N : ℤ)) =
        ∑ S ∈ allS.filter (IsMinimizing q), qResidue q (termS S / (q : ℚ) ^ (N : ℤ)) := by
    rw [hdecomp, hHpole_split, add_div,
      qResidue_add hq (qValGe_add hq hmin_ge (qValGe_mono hq (by omega) hnonmin_ge))
        (qValGe_mono hq (by omega) hrest_ge),
      add_div, qResidue_add hq hmin_ge (qValGe_mono hq (by omega) hnonmin_ge),
      qResidue_eq_zero_of_qValGe_lt hq (k₁ := (N : ℤ)) (k₂ := (N : ℤ) + 1) (by omega) hrest_ge,
      qResidue_eq_zero_of_qValGe_lt hq (k₁ := (N : ℤ)) (k₂ := (N : ℤ) + 1) (by omega) hnonmin_ge,
      add_zero, add_zero, Finset.sum_div, qResidue_sum hq _ _ hmin_term_ge]
  have hres_choice :
      ∑ S ∈ allS.filter (IsMinimizing q), qResidue q (termS S / (q : ℚ) ^ (N : ℤ)) =
        ∑ c : MinChoice q, qResidue q (termS (minChoiceToSet hq hodd c) / (q : ℚ) ^ (N : ℤ)) := by
    symm
    obtain ⟨hinj, hsurj⟩ := minChoiceToSet_bijective hq hodd
    refine Finset.sum_nbij (minChoiceToSet hq hodd) ?_ ?_ ?_ ?_
    · intro c _
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, (minChoiceToSet_isMinimizing hq hodd c).2⟩,
        (minChoiceToSet_isMinimizing hq hodd c).1⟩
    · intro c₁ _ c₂ _ hEq; exact hinj hEq
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_filter] at hS
      obtain ⟨c, hc⟩ := hsurj S hS.1 hS.2
      exact ⟨c, Finset.mem_coe.mpr (Finset.mem_univ c), hc⟩
    · intro _ _; rfl
  have hterm_c : ∀ c : MinChoice q,
      qResidue q (termS (minChoiceToSet hq hodd c) / (q : ℚ) ^ (N : ℤ)) =
        (crossClassUnit q * (4 : ZMod q) ^ paramB q *
          ∏ r ∈ Finset.Icc 1 (paramB q), ∏ m ∈ Finset.Icc 1 3,
            (uR q z d r * (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) *
              (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)))) *
        ((∏ m ∈ c.1.1, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
          intraClassVandermondeSqZMod q c.1.1) *
        (∏ r : HighClass q,
          (∏ m ∈ (c.2 r).1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
            intraClassVandermondeSqZMod q (c.2 r).1) := by
    intro c
    set S := minChoiceToSet hq hodd c
    have hScard : S.card = paramC q := (minChoiceToSet_isMinimizing hq hodd c).2
    have hmin : IsMinimizing q S := (minChoiceToSet_isMinimizing hq hodd c).1
    set e_w : ℤ := ∑ k ∈ S, wValLower q k.1
    set e_intra : ℤ := 2 * ∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ)
    have hsum_e : e_w + e_intra = (N : ℤ) := by
      have hid := total_val_identity hq hodd S hScard le_rfl
      have hsum0 : ∑ r : Fin q, (classH q S r - classHMin q r) = 0 :=
        Finset.sum_eq_zero fun r _ => sub_eq_zero.mpr (hmin r)
      have hF_eq :
          ∑ r : Fin q, classF q S r = e_w + e_intra := by
        unfold classF e_w e_intra
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_wValLower_eq_sum_classSlice hq S]
      omega
    have hw : QValGe q e_w (∏ k ∈ S, poleWeight q z a b d k.1) :=
      qValGe_prod hq S (fun k => wValLower q k.1) (fun k => poleWeight q z a b d k.1)
        fun k _ => poleWeight_qValGe_wValLower hz0 hq hq0 (Nat.lt_succ_iff.mp k.2)
    have hvp : QValGe q (∑ r : Fin q, ((classSlice q S r).card.choose 2 : ℤ))
        (qVandermondeProd (fun t : Fin (paramC q) => ((S.orderIsoOfFin hScard t).1 : ℚ))) :=
      qVandermondeProd_qValGe_intraClass hq S hScard
    have hvpsq : QValGe q e_intra
        ((qVandermondeProd (fun t : Fin (paramC q) => ((S.orderIsoOfFin hScard t).1 : ℚ))) ^ 2) := by
      unfold e_intra; rw [sq, two_mul]; exact qValGe_mul hq hvp hvp
    have hterm_eq : termS S =
        (∏ k ∈ S, poleWeight q z a b d k.1) *
          (qVandermondeProd (fun t : Fin (paramC q) => ((S.orderIsoOfFin hScard t).1 : ℚ))) ^ 2 := by
      simp [termS, hScard]
    rw [hterm_eq, ← hsum_e, qResidue_mul_div_zpow hq hw hvpsq,
      poleWeight_prod_residue_of_minChoice hz0 hq hq0 c,
      qVandermondeProd_sq_residue_of_minChoice hq hodd c]
    have hprod_high :
        (∏ r : HighClass q,
          (∏ m ∈ (c.2 r).1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
            intraClassVandermondeSqZMod q (c.2 r).1) =
        (∏ r : HighClass q, ∏ m ∈ (c.2 r).1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
          (∏ r : HighClass q, intraClassVandermondeSqZMod q (c.2 r).1) :=
      Finset.prod_mul_distrib
    rw [hprod_high]
    ring
  have hres_factor :
      qResidue q ((Hq q z a b d).det / (q : ℚ) ^ (N : ℤ)) =
        (crossClassUnit q * (4 : ZMod q) ^ paramB q *
          ∏ r ∈ Finset.Icc 1 (paramB q), ∏ m ∈ Finset.Icc 1 3,
            (uR q z d r * (-1 : ZMod q) ^ m * ((3 : ℕ).choose m : ZMod q) *
              (z : ZMod q) ^ m * qResidue q (hm m (z : ℚ)))) *
        (∑ T : {T : Finset ℕ // T ∈ (Finset.Icc 1 4).powersetCard 3},
          (∏ m ∈ T.1, (-(d : ZMod q) * qResidue q (betaPoly m (z : ℚ)))) *
            intraClassVandermondeSqZMod q T.1) *
        (∏ r : HighClass q,
          ∑ T : {T : Finset ℕ // T ∈ (Finset.Icc 1 3).powersetCard 2},
            (∏ m ∈ T.1, (uTildeR q z d r.1.1 * qResidue q (alphaPoly m (z : ℚ)))) *
              intraClassVandermondeSqZMod q T.1) := by
    rw [hres_eq, hres_choice]
    simp_rw [hterm_c]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Fintype.prod_sum, ← Finset.mul_sum]
  have hres_ne : qResidue q ((Hq q z a b d).det / (q : ℚ) ^ (N : ℤ)) ≠ 0 := by
    rw [hres_factor]
    have h4_ne : (4 : ZMod q) ≠ 0 := by
      intro h; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 4 q).mp h); omega
    refine mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (crossClassUnit_ne_zero hq) (pow_ne_zero _ h4_ne))
        (prod_low_class_ne_zero hz0 hd hq hq0))
      (sum_beta_powersetCard3_ne_zero hz0 hd hq hq0)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro r _
    exact sum_alpha_powersetCard2_ne_zero hz0 hd hq hq0 r
  exact padicValRat_eq_of_qValGe_of_qResidue_ne_zero hq hHq_ge hres_ne

/-- Normalization product `hankelNormProd q = ∏_{i < C} (i!)^2` is nonzero. -/
lemma hankelNormProd_ne_zero (q : ℕ) : hankelNormProd q ≠ 0 := by
  unfold hankelNormProd
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))

/-- **Proposition 3.5 (Nonvanishing of `J_q`)**:
For any integers `z, a, b, d` with `z ≠ 0`, `z ≠ 1`, `z ≠ 2`, `d ≠ 0` and every prime `q > Q0 z d`,
`Jq q z a b d ≠ 0`. -/
theorem Jq_ne_zero {q : ℕ} {z a b d : ℤ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (_hz2 : z ≠ 2) (hd : d ≠ 0)
    (hq : q.Prime) (hq0 : Q0 z d < q) :
    Jq q z a b d ≠ 0 := by
  unfold Jq
  exact div_ne_zero (hq_det_padicVal_and_ne_zero hz0 hz1 hd hq hq0).1 (hankelNormProd_ne_zero q)

end Proposition35

end LinearIndependenceLog2Pi2
