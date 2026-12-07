import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p13_c0 : List ℤ :=
[
  325195312, 325927734, 326660156, 327392578, 328125000, 328857421,
  329589843, 330322265, 331054687, 331787109, 332519531, 333251953,
  333984375
]

def grid_zm1_p13_c1 : List ℤ :=
[
  333984375, 334716796, 335449218, 336181640, 336914062, 337646484,
  338378906, 339111328, 339843750, 340576171, 340942382, 341308593,
  341674804
]

def grid_zm1_p13_c2 : List ℤ :=
[
  341674804, 342041015, 342407226, 342773437, 343139648, 343505859,
  343872070, 344238281, 344604492, 344970703, 345336914, 345703125,
  346069335
]

def grid_zm1_p13_c3 : List ℤ :=
[
  346069335, 346435546, 346801757, 347167968, 347534179, 347900390,
  348266601, 348632812, 348999023, 349365234, 349731445, 350097656,
  350463867
]

def grid_zm1_p13_c4 : List ℤ :=
[
  350463867, 350830078, 351196289, 351562500, 351928710, 352294921,
  352661132, 353027343, 353393554, 353759765, 354125976, 354492187,
  354858398
]

private lemma hok_zm1_p13_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p13_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p13_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p13_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p13_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p13_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p13_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p13_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p13_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p13_c4 = true :=
  Eq.refl true

theorem cert_zm1_part13 : ∀ y : ℝ, toR 325195312 ≤ y → y ≤ toR 354858398 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 333984375
  · exact checkNegGrid_on_Icc (L0 := 325195312) (R0 := 333984375) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p13_c0 y hyL h0
  · have hu0 : toR 333984375 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 341674804
    · exact checkNegGrid_on_Icc (L0 := 333984375) (R0 := 341674804) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p13_c1 y hu0 h1
    · have hu1 : toR 341674804 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 346069335
      · exact checkNegGrid_on_Icc (L0 := 341674804) (R0 := 346069335) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p13_c2 y hu1 h2
      · have hu2 : toR 346069335 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 350463867
        · exact checkNegGrid_on_Icc (L0 := 346069335) (R0 := 350463867) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p13_c3 y hu2 h3
        · have hu3 : toR 350463867 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 350463867) (R0 := 354858398) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p13_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
