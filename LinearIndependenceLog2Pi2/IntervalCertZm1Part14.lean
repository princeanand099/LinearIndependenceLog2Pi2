import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p14_c0 : List ℤ :=
[
  354858398, 355224609, 355590820, 355957031, 356689453, 357421875,
  358154296, 358886718, 359619140, 360351562, 361083984, 361816406,
  362548828
]

def grid_zm1_p14_c1 : List ℤ :=
[
  362548828, 363281250, 364013671, 364746093, 365478515, 366210937,
  366943359, 367675781, 368408203, 369140625, 369873046, 370605468,
  371337890
]

def grid_zm1_p14_c2 : List ℤ :=
[
  371337890, 372070312, 372802734, 373535156, 374267578, 375000000,
  375732421, 376464843, 377197265, 377929687, 378662109, 379394531,
  380126953
]

def grid_zm1_p14_c3 : List ℤ :=
[
  380126953, 380859375, 381591796, 382324218, 383056640, 383789062,
  384521484, 384887695, 385253906, 385620117, 385986328, 386352539,
  386718750
]

def grid_zm1_p14_c4 : List ℤ :=
[
  386718750, 387084960, 387451171, 387817382, 388183593, 388549804,
  388916015, 389282226, 389648437, 390014648, 390380859, 390747070,
  391113281
]

private lemma hok_zm1_p14_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p14_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p14_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p14_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p14_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p14_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p14_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p14_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p14_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p14_c4 = true :=
  Eq.refl true

theorem cert_zm1_part14 : ∀ y : ℝ, toR 354858398 ≤ y → y ≤ toR 391113281 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 362548828
  · exact checkNegGrid_on_Icc (L0 := 354858398) (R0 := 362548828) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p14_c0 y hyL h0
  · have hu0 : toR 362548828 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 371337890
    · exact checkNegGrid_on_Icc (L0 := 362548828) (R0 := 371337890) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p14_c1 y hu0 h1
    · have hu1 : toR 371337890 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 380126953
      · exact checkNegGrid_on_Icc (L0 := 371337890) (R0 := 380126953) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p14_c2 y hu1 h2
      · have hu2 : toR 380126953 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 386718750
        · exact checkNegGrid_on_Icc (L0 := 380126953) (R0 := 386718750) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p14_c3 y hu2 h3
        · have hu3 : toR 386718750 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 386718750) (R0 := 391113281) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p14_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
