import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p09_c0 : List ℤ :=
[
  210937500, 211303710, 211669921, 212036132, 212402343, 212768554,
  213134765, 213500976, 213867187, 214233398, 214416503, 214599609,
  214965820
]

def grid_zm1_p09_c1 : List ℤ :=
[
  214965820, 215332031, 215698242, 216064453, 216430664, 216796875,
  217163085, 217529296, 217895507, 218261718, 218627929, 218994140,
  219360351
]

def grid_zm1_p09_c2 : List ℤ :=
[
  219360351, 219726562, 220092773, 220458984, 220825195, 221191406,
  221557617, 221923828, 222290039, 222656250, 223022460, 223388671,
  223754882
]

def grid_zm1_p09_c3 : List ℤ :=
[
  223754882, 224121093, 224487304, 224853515, 225219726, 225585937,
  225952148, 226318359, 226684570, 227050781, 227416992, 227783203,
  228149414
]

def grid_zm1_p09_c4 : List ℤ :=
[
  228149414, 228515625, 228881835, 229248046, 229614257, 229980468,
  230346679, 230712890, 231079101, 231445312, 231811523, 232177734,
  232543945
]

private lemma hok_zm1_p09_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p09_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p09_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p09_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p09_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p09_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p09_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p09_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p09_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p09_c4 = true :=
  Eq.refl true

theorem cert_zm1_part09 : ∀ y : ℝ, toR 210937500 ≤ y → y ≤ toR 232543945 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 214965820
  · exact checkNegGrid_on_Icc (L0 := 210937500) (R0 := 214965820) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p09_c0 y hyL h0
  · have hu0 : toR 214965820 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 219360351
    · exact checkNegGrid_on_Icc (L0 := 214965820) (R0 := 219360351) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p09_c1 y hu0 h1
    · have hu1 : toR 219360351 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 223754882
      · exact checkNegGrid_on_Icc (L0 := 219360351) (R0 := 223754882) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p09_c2 y hu1 h2
      · have hu2 : toR 223754882 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 228149414
        · exact checkNegGrid_on_Icc (L0 := 223754882) (R0 := 228149414) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p09_c3 y hu2 h3
        · have hu3 : toR 228149414 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 228149414) (R0 := 232543945) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p09_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
