import LinearIndependenceLog2Pi2.TotalArithmetic
import LinearIndependenceLog2Pi2.HeineFrostman
import LinearIndependenceLog2Pi2.IntervalCertZ3
import LinearIndependenceLog2Pi2.IntervalCertZ4
import LinearIndependenceLog2Pi2.IntervalCertZm1
import LinearIndependenceLog2Pi2.IntervalCertZm2

/-!
# Section 8: Main Theorem (Theorem 1.1) and Corollary 1.2

Assembles the complete unconditional proof of:
- **Theorem 1.1** (`unified_dilog_linear_independent`): for every `z ∈ ℤ \ {0, 1, 2}`,
  the three real numbers `1`, `log(1 - 1/z)`, and `Li_2(1/z)` are linearly independent over `ℚ`.
- **Corollary 1.2** (`log2_pi2_corollary`): `1`, `log 2`, and `π^2` are linearly independent
  over `ℚ`; in particular `π^2 / log 2` and `log 2 + π^2` are irrational.
-/

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Real Set FixedPointCert

private lemma hbins_z3_full : ∀ bk ∈ bins_z3, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2 := by
  decide

private lemma hsum_z3 : (bins_z3.map (·.2.2)).sum = S := by decide

private lemma hbins_z4_full : ∀ bk ∈ bins_z4, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2 := by
  decide

private lemma hsum_z4 : (bins_z4.map (·.2.2)).sum = S := by decide

private lemma hsum_zm1 : (bins_zm1.map (·.2.2)).sum = S := by decide

private lemma hbins_zm2_full : ∀ bk ∈ bins_zm2, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2 := by
  decide

private lemma hsum_zm2 : (bins_zm2.map (·.2.2)).sum = S := by decide

private lemma bddAbove_pos_of_ge4 {z : ℤ} (hz : 4 ≤ z) :
    BddAbove ((fun u => 2 * posPotential bins_z4 u + Q_plus z u) '' Ici (1 / 8 : ℝ)) := by
  obtain ⟨M, hM⟩ := cert_z4_base.1
  refine ⟨M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hq := Q_plus_sub_le hz hu
  have hlog : 0 ≤ Real.log ((z : ℝ) / 4) := by
    have hz4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact hz4)
  have hle : 2 * posPotential bins_z4 u + Q_plus 4 u ≤ M := hM ⟨u, hu, rfl⟩
  linarith

private lemma bddAbove_neg_of_lem2 {z : ℤ} (hz : z ≤ -2) :
    BddAbove ((fun y => 2 * negPotential (9 / 20) bins_zm2 (gammaMinusPt (9 / 20) y) +
      Q_minus z (9 / 20) (gammaMinusPt (9 / 20) y)) '' univ) := by
  obtain ⟨M, hM⟩ := cert_zm2_base.1
  refine ⟨M, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  have hre : (1 / 8 : ℝ) ≤ (gammaMinusPt (9 / 20) y).re := by
    rw [gammaMinusPt_re]; linarith [mul_nonneg (show (0 : ℝ) ≤ 9 / 20 by norm_num) (abs_nonneg y)]
  have hq := Q_minus_sub_le (κ := (9 / 20 : ℝ)) hz hre
  have hlog : 0 ≤ Real.log (|(z : ℝ)| / 2) := by
    have hz2 : (2 : ℝ) ≤ |(z : ℝ)| := by
      have : (z : ℝ) ≤ -2 := by exact_mod_cast hz
      rw [abs_of_neg (by linarith)]; linarith
    exact Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact hz2)
  have hle : 2 * negPotential (9 / 20) bins_zm2 (gammaMinusPt (9 / 20) y) +
      Q_minus (-2) (9 / 20) (gammaMinusPt (9 / 20) y) ≤ M := hM ⟨y, mem_univ y, rfl⟩
  linarith

/-- Contradiction from a negative net exponent `E_up + I_odd_rat + (1/16) log |z - 1| < 0`. -/
private lemma contradiction_of_net_neg {z a b d : ℤ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2)
    (hd : d ≠ 0) {E_up : ℝ}
    (hnet : E_up + (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| < 0)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ Q₂ : ℕ, ∀ q : ℕ, Odd q → Q₂ ≤ q →
      |(Jq q z a b d : ℝ)| ≤ Real.exp ((paramA q : ℝ) ^ 2 * (E_up + ε))) : False := by
  set δ : ℝ := -(E_up + (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)|)
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨Q₁, hQ₁⟩ := prop_5_3_total_arithmetic (z := z) (a := a) (b := b) (d := d)
    hz0 hz1 hz2 hd (ε := δ / 3) (by positivity)
  obtain ⟨Q₂, hQ₂⟩ := hupper (δ / 3) (by positivity)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 3 (max Q₁ Q₂))
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq_ge
  have hq1 : Q₁ ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq_ge)
  have hq2 : Q₂ ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq_ge)
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  obtain ⟨hJq_ne, hlow⟩ := hQ₁ q hq_prime hq1
  have hup := hQ₂ q hq_odd hq2
  have hJq_pos : 0 < |(Jq q z a b d : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hJq_ne)
  have hlog_up : Real.log |(Jq q z a b d : ℝ)| ≤ (paramA q : ℝ) ^ 2 * (E_up + δ / 3) := by
    have h1 := Real.log_le_log hJq_pos hup
    rwa [Real.log_exp] at h1
  have hA_pos : (0 : ℝ) < (paramA q : ℝ) ^ 2 := by
    unfold paramA; positivity
  have hsum : 0 ≤ (paramA q : ℝ) ^ 2 *
      (E_up + (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| + 2 * (δ / 3)) := by
    linarith [hlow, hlog_up]
  have hneg : (paramA q : ℝ) ^ 2 *
      (E_up + (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| + 2 * (δ / 3)) < 0 := by
    have heq : E_up + (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| + 2 * (δ / 3) = -(δ / 3) := by
      unfold δ; ring
    rw [heq]
    nlinarith
  linarith

/-- **Theorem 1.1**: For every integer `z ∈ ℤ \ {0, 1, 2}`, the three real numbers
`1`, `log(1 - 1/z)`, and `Li_2(1/z)` are linearly independent over `ℚ`. -/
theorem unified_dilog_linear_independent (z : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) :
    LinearIndependent ℚ
      (![(1 : ℝ), Real.log (1 - 1 / (z : ℝ)), dilog (1 / (z : ℝ))] : Fin 3 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Clear denominators of `g 0, g 1, g 2 : ℚ` to obtain integers `a, b, d`
  set D : ℕ := (g 0).den * (g 1).den * (g 2).den
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (g 0).pos (g 1).pos) (g 2).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  set a : ℤ := (g 0).num * ((g 1).den * (g 2).den : ℕ)
  set b : ℤ := (g 1).num * ((g 0).den * (g 2).den : ℕ)
  set d : ℤ := (g 2).num * ((g 0).den * (g 1).den : ℕ)
  have ha_eq : (a : ℚ) = (D : ℚ) * g 0 := by
    unfold a D
    have h0 := (g 0).mul_den_eq_num
    have hden0 : ((g 0).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (g 0).pos)
    push_cast; field_simp [hden0]; linarith
  have hb_eq : (b : ℚ) = (D : ℚ) * g 1 := by
    unfold b D
    have h1 := (g 1).mul_den_eq_num
    have hden1 : ((g 1).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (g 1).pos)
    push_cast; field_simp [hden1]; linarith
  have hd_eq : (d : ℚ) = (D : ℚ) * g 2 := by
    unfold d D
    have h2 := (g 2).mul_den_eq_num
    have hden2 : ((g 2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (g 2).pos)
    push_cast; field_simp [hden2]; linarith
  have hrel : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) + (d : ℝ) * dilog (1 / (z : ℝ)) = 0 := by
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.smul_def, mul_one] at hg
    have hmul : ((D : ℚ) : ℝ) * ((g 0 : ℝ) + (g 1 : ℝ) * Real.log (1 - 1 / (z : ℝ)) +
        (g 2 : ℝ) * dilog (1 / (z : ℝ))) = 0 := by rw [hg, mul_zero]
    have haR : (a : ℝ) = ((D : ℚ) : ℝ) * (g 0 : ℝ) := by exact_mod_cast ha_eq
    have hbR : (b : ℝ) = ((D : ℚ) : ℝ) * (g 1 : ℝ) := by exact_mod_cast hb_eq
    have hdR : (d : ℝ) = ((D : ℚ) : ℝ) * (g 2 : ℝ) := by exact_mod_cast hd_eq
    rw [haR, hbR, hdR]
    linarith [hmul]
  have hd_zero : d = 0 := by
    by_contra hd_ne
    have hcases : z = 3 ∨ 4 ≤ z ∨ z = -1 ∨ z ≤ -2 := by omega
    rcases hcases with rfl | hz4 | rfl | hzm2
    · -- Regime `z = 3`
      have hnet : E_up_plus 3 (posPotential bins_z3) (posEnergy bins_z3) +
          (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |(((3 : ℤ) - 1 : ℤ) : ℝ)| < 0 := by
        have h2 : |(((3 : ℤ) - 1 : ℤ) : ℝ)| = 2 := by norm_num
        rw [h2]; exact cert_z3.2
      exact contradiction_of_net_neg hz0 hz1 hz2 hd_ne hnet
        (fun ε hε => prop_6_4_heine_frostman_pos (by norm_num) hrel bins_z3 hbins_z3_full hsum_z3 cert_z3.1 hε)
    · -- Regime `z ≥ 4`
      have hnet : E_up_plus z (posPotential bins_z4) (posEnergy bins_z4) +
          (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| < 0 := by
        have habs : |((z - 1 : ℤ) : ℝ)| = (z : ℝ) - 1 := by
          push_cast
          have hz4r : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz4
          rw [abs_of_pos (by linarith)]
        rw [habs]; exact cert_z4_ge hz4
      exact contradiction_of_net_neg hz0 hz1 hz2 hd_ne hnet
        (fun ε hε => prop_6_4_heine_frostman_pos (by omega) hrel bins_z4 hbins_z4_full hsum_z4 (bddAbove_pos_of_ge4 hz4) hε)
    · -- Regime `z = -1`
      have hnet : E_up_minus (-1) (2 / 5) (negPotential (2 / 5) bins_zm1) (negEnergy (2 / 5) bins_zm1) +
          (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |(((-1 : ℤ) - 1 : ℤ) : ℝ)| < 0 := by
        have h2 : |(((-1 : ℤ) - 1 : ℤ) : ℝ)| = 2 := by norm_num
        rw [h2]; exact cert_zm1.2
      exact contradiction_of_net_neg hz0 hz1 hz2 hd_ne hnet
        (fun ε hε => prop_6_4_heine_frostman_neg (by norm_num) (by norm_num) (by norm_num) hrel
          bins_zm1 hbins_zm1_full hsum_zm1 cert_zm1.1 hε)
    · -- Regime `z ≤ -2`
      have hnet : E_up_minus z (9 / 20) (negPotential (9 / 20) bins_zm2) (negEnergy (9 / 20) bins_zm2) +
          (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log |((z - 1 : ℤ) : ℝ)| < 0 := by
        have habs : |((z - 1 : ℤ) : ℝ)| = -(z : ℝ) + 1 := by
          push_cast
          have hzm2r : (z : ℝ) ≤ -2 := by exact_mod_cast hzm2
          rw [abs_of_neg (by linarith)]; ring
        rw [habs]; exact cert_zm2_le hzm2
      exact contradiction_of_net_neg hz0 hz1 hz2 hd_ne hnet
        (fun ε hε => prop_6_4_heine_frostman_neg (by omega) (by norm_num) (by norm_num) hrel
          bins_zm2 hbins_zm2_full hsum_zm2 (bddAbove_neg_of_lem2 hzm2) hε)
  -- Since `d = 0`, `a + b * log(1 - 1/z) = 0`, so `a = 0 ∧ b = 0` by `log_rat_ne_rat`
  have hab_zero : a = 0 ∧ b = 0 := by
    by_contra hab_ne
    have hab_or : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hab_ne
    have hrel_ab : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) = 0 := by
      rw [hd_zero, Int.cast_zero, zero_mul, add_zero] at hrel; exact hrel
    exact log_rat_ne_rat z hz0 hz1 hz2 a b hab_or hrel_ab
  intro i
  fin_cases i
  · have h0 : (D : ℚ) * g 0 = 0 := by rw [← ha_eq, hab_zero.1, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hD_ne
  · have h1 : (D : ℚ) * g 1 = 0 := by rw [← hb_eq, hab_zero.2, Int.cast_zero]
    exact (mul_eq_zero.mp h1).resolve_left hD_ne
  · have h2 : (D : ℚ) * g 2 = 0 := by rw [← hd_eq, hd_zero, Int.cast_zero]
    exact (mul_eq_zero.mp h2).resolve_left hD_ne

/-- **Corollary 1.2**: The three real numbers `1`, `log 2`, and `π^2` are linearly independent
over `ℚ`; in particular, `π^2 / log 2` and `log 2 + π^2` are irrational. -/
theorem log2_pi2_corollary :
    LinearIndependent ℚ (![(1 : ℝ), Real.log 2, Real.pi ^ 2] : Fin 3 → ℝ) ∧
    Irrational (Real.pi ^ 2 / Real.log 2) ∧
    Irrational (Real.log 2 + Real.pi ^ 2) :=
  corollary_of_unified (unified_dilog_linear_independent (-1) (by norm_num) (by norm_num) (by norm_num))

end LinearIndependenceLog2Pi2
