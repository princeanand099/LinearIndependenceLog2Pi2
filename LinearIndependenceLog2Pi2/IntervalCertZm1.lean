import LinearIndependenceLog2Pi2.IntervalCertZm1Part01
import LinearIndependenceLog2Pi2.IntervalCertZm1Part02
import LinearIndependenceLog2Pi2.IntervalCertZm1Part03
import LinearIndependenceLog2Pi2.IntervalCertZm1Part04
import LinearIndependenceLog2Pi2.IntervalCertZm1Part05
import LinearIndependenceLog2Pi2.IntervalCertZm1Part06
import LinearIndependenceLog2Pi2.IntervalCertZm1Part07
import LinearIndependenceLog2Pi2.IntervalCertZm1Part08
import LinearIndependenceLog2Pi2.IntervalCertZm1Part09
import LinearIndependenceLog2Pi2.IntervalCertZm1Part10
import LinearIndependenceLog2Pi2.IntervalCertZm1Part11
import LinearIndependenceLog2Pi2.IntervalCertZm1Part12
import LinearIndependenceLog2Pi2.IntervalCertZm1Part13
import LinearIndependenceLog2Pi2.IntervalCertZm1Part14
import LinearIndependenceLog2Pi2.IntervalCertZm1Part15
import LinearIndependenceLog2Pi2.IntervalCertZm1Part16
import LinearIndependenceLog2Pi2.IntervalCertZm1Part17
import LinearIndependenceLog2Pi2.IntervalCertZm1Part18
import LinearIndependenceLog2Pi2.IntervalCertZm1Part19

/-!
# Kernel-Verified Interval Certification for `z = -1` (Proposition 7.3)
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

private lemma hok_zm1_final :
    (let (I_pos, okP) := ivPosEnergy bins_zm1
     let (I_conj_lo, okC) := ivNegConjEnergyLo alphaIv_m1 betaIv_m1 log1k2Iv_m1 bins_zm1 8
     let I_lo := fdiv ((ivDivNatPos log1k2Iv_m1 2).lo + I_pos.lo + I_conj_lo) 2
     let (l58, ok58) := ivLogPtChecked 625000000
     let eup := (Iv.ofRat 25 64).mul (((Iv.ofRat 3 2).sub l58).add ((⟨M_sup_zm1, M_sup_zm1⟩ : Iv).sub ⟨I_lo, I_lo⟩))
     let ivA := Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul ivLog2)
     okP && okC && ok58 && decide ((eup.add ivA).hi < 0)) = true :=
  Eq.refl true

/-- **Proposition 7.3 (Regime `z = -1`, `κ = 2/5`)**: Kernel-verified negative net bound. -/
theorem cert_zm1 :
    BddAbove ((fun y => 2 * negPotential (2 / 5) bins_zm1 (gammaMinusPt (2 / 5) y) +
        Q_minus (-1) (2 / 5) (gammaMinusPt (2 / 5) y)) '' univ) ∧
    E_up_minus (-1) (2 / 5) (negPotential (2 / 5) bins_zm1) (negEnergy (2 / 5) bins_zm1) +
      (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 2 < 0 := by
  have hArith : (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul ivLog2)).Mem
      ((I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 2) := by
    apply Iv.mem_add
    · constructor <;> (unfold toR S I_odd_rat; norm_num)
    · exact Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 1) (q := 16) (by norm_num)) mem_ivLog2
  have hgrid : ∀ y : ℝ, 0 ≤ y → y ≤ 6 →
      2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
        Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
    intro y hy0 hy6
    by_cases hp0 : y ≤ toR 13183593
    · exact cert_zm1_part01 y (by linarith [toR_zero]) hp0
    · have hup0 : toR 13183593 ≤ y := le_of_not_ge hp0
      by_cases hp1 : y ≤ toR 47607421
      · exact cert_zm1_part02 y hup0 hp1
      · have hup1 : toR 47607421 ≤ y := le_of_not_ge hp1
        by_cases hp2 : y ≤ toR 73242187
        · exact cert_zm1_part03 y hup1 hp2
        · have hup2 : toR 73242187 ≤ y := le_of_not_ge hp2
          by_cases hp3 : y ≤ toR 94848632
          · exact cert_zm1_part04 y hup2 hp3
          · have hup3 : toR 94848632 ≤ y := le_of_not_ge hp3
            by_cases hp4 : y ≤ toR 127441406
            · exact cert_zm1_part05 y hup3 hp4
            · have hup4 : toR 127441406 ≤ y := le_of_not_ge hp4
              by_cases hp5 : y ≤ toR 149047851
              · exact cert_zm1_part06 y hup4 hp5
              · have hup5 : toR 149047851 ≤ y := le_of_not_ge hp5
                by_cases hp6 : y ≤ toR 179077148
                · exact cert_zm1_part07 y hup5 hp6
                · have hup6 : toR 179077148 ≤ y := le_of_not_ge hp6
                  by_cases hp7 : y ≤ toR 210937500
                  · exact cert_zm1_part08 y hup6 hp7
                  · have hup7 : toR 210937500 ≤ y := le_of_not_ge hp7
                    by_cases hp8 : y ≤ toR 232543945
                    · exact cert_zm1_part09 y hup7 hp8
                    · have hup8 : toR 232543945 ≤ y := le_of_not_ge hp8
                      by_cases hp9 : y ≤ toR 264770507
                      · exact cert_zm1_part10 y hup8 hp9
                      · have hup9 : toR 264770507 ≤ y := le_of_not_ge hp9
                        by_cases hp10 : y ≤ toR 298461914
                        · exact cert_zm1_part11 y hup9 hp10
                        · have hup10 : toR 298461914 ≤ y := le_of_not_ge hp10
                          by_cases hp11 : y ≤ toR 325195312
                          · exact cert_zm1_part12 y hup10 hp11
                          · have hup11 : toR 325195312 ≤ y := le_of_not_ge hp11
                            by_cases hp12 : y ≤ toR 354858398
                            · exact cert_zm1_part13 y hup11 hp12
                            · have hup12 : toR 354858398 ≤ y := le_of_not_ge hp12
                              by_cases hp13 : y ≤ toR 391113281
                              · exact cert_zm1_part14 y hup12 hp13
                              · have hup13 : toR 391113281 ≤ y := le_of_not_ge hp13
                                by_cases hp14 : y ≤ toR 429199218
                                · exact cert_zm1_part15 y hup13 hp14
                                · have hup14 : toR 429199218 ≤ y := le_of_not_ge hp14
                                  by_cases hp15 : y ≤ toR 467285156
                                  · exact cert_zm1_part16 y hup14 hp15
                                  · have hup15 : toR 467285156 ≤ y := le_of_not_ge hp15
                                    by_cases hp16 : y ≤ toR 511962890
                                    · exact cert_zm1_part17 y hup15 hp16
                                    · have hup16 : toR 511962890 ≤ y := le_of_not_ge hp16
                                      by_cases hp17 : y ≤ toR 621093750
                                      · exact cert_zm1_part18 y hup16 hp17
                                      · have hup17 : toR 621093750 ≤ y := le_of_not_ge hp17
                                        exact cert_zm1_part19 y hup17 (by linarith [show toR 6000000000 = (6 : ℝ) by unfold toR S; norm_num])
  have htail : ∀ y : ℝ, 6 ≤ y →
      2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
        Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
    intro y hy6
    have hpot := negPotential_le_log_two_mul_of_ge_six (κ := (2 / 5 : ℝ)) (by norm_num) (by norm_num) hbins_zm1_full (Eq.refl _) hy6
    have htb := tail_bound_minus_one (κ := (2 / 5 : ℝ)) (by norm_num) hy6
    have hM : (-23.58 : ℝ) ≤ toR M_sup_zm1 := by unfold toR M_sup_zm1 S; norm_num
    linarith [htb.1, htb.2]
  have hres := cert_neg_finalize (κ := (2 / 5 : ℝ)) (z := -1) (n_sub := 8) (by norm_num) (by norm_num) (by norm_num) hArith
    hα_m1 hβ_m1 hlog1k_m1 hbins_zm1_full hgrid htail hok_zm1_final
  exact ⟨hres.1, by linarith [hres.2]⟩

end LinearIndependenceLog2Pi2
