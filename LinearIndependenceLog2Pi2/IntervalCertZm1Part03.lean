import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p03_c0 : List ℤ :=
[
  47607421, 47973632, 48339843, 48706054, 49072265, 49438476,
  49804687, 50170898, 50537109, 50903320, 51269531, 51635742,
  52001953
]

def grid_zm1_p03_c1 : List ℤ :=
[
  52001953, 52368164, 52734375, 53100585, 53466796, 53833007,
  54199218, 54565429, 54931640, 55297851, 55664062, 56030273,
  56396484
]

def grid_zm1_p03_c2 : List ℤ :=
[
  56396484, 56762695, 57128906, 57495117, 57861328, 58227539,
  58593750, 58959960, 59326171, 59692382, 60058593, 60424804,
  60791015
]

def grid_zm1_p03_c3 : List ℤ :=
[
  60791015, 61157226, 61523437, 61889648, 62255859, 62622070,
  62988281, 63354492, 63720703, 64086914, 64453125, 64819335,
  65185546
]

def grid_zm1_p03_c4 : List ℤ :=
[
  65185546, 65551757, 65917968, 66650390, 67382812, 68115234,
  68847656, 69580078, 70312500, 71044921, 71777343, 72509765,
  73242187
]

private lemma hok_zm1_p03_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p03_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p03_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p03_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p03_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p03_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p03_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p03_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p03_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p03_c4 = true :=
  Eq.refl true

theorem cert_zm1_part03 : ∀ y : ℝ, toR 47607421 ≤ y → y ≤ toR 73242187 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 52001953
  · exact checkNegGrid_on_Icc (L0 := 47607421) (R0 := 52001953) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p03_c0 y hyL h0
  · have hu0 : toR 52001953 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 56396484
    · exact checkNegGrid_on_Icc (L0 := 52001953) (R0 := 56396484) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p03_c1 y hu0 h1
    · have hu1 : toR 56396484 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 60791015
      · exact checkNegGrid_on_Icc (L0 := 56396484) (R0 := 60791015) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p03_c2 y hu1 h2
      · have hu2 : toR 60791015 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 65185546
        · exact checkNegGrid_on_Icc (L0 := 60791015) (R0 := 65185546) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p03_c3 y hu2 h3
        · have hu3 : toR 65185546 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 65185546) (R0 := 73242187) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p03_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
