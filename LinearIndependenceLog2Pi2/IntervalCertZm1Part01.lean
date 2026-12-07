import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p01_c0 : List ℤ :=
[
  0, 91552, 183105, 274657, 366210, 457762,
  549315, 640868, 732421, 823973, 915526, 1098632,
  1281737
]

def grid_zm1_p01_c1 : List ℤ :=
[
  1281737, 1464843, 1647948, 1831054, 2014159, 2197265,
  2380370, 2563476, 2746581, 2929687, 3112792, 3295898,
  3479003
]

def grid_zm1_p01_c2 : List ℤ :=
[
  3479003, 3662109, 3845214, 4028320, 4211425, 4394531,
  4577636, 4760742, 4943847, 5126953, 5310058, 5493164,
  5676269
]

def grid_zm1_p01_c3 : List ℤ :=
[
  5676269, 5859375, 6042480, 6225585, 6408690, 6591796,
  6774901, 6958007, 7324218, 7690429, 8056640, 8422851,
  8789062
]

def grid_zm1_p01_c4 : List ℤ :=
[
  8789062, 9155273, 9521484, 9887695, 10253906, 10620117,
  10986328, 11352539, 11718750, 12084960, 12451171, 12817382,
  13183593
]

private lemma hok_zm1_p01_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p01_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p01_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p01_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p01_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p01_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p01_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p01_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p01_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p01_c4 = true :=
  Eq.refl true

theorem cert_zm1_part01 : ∀ y : ℝ, toR 0 ≤ y → y ≤ toR 13183593 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 1281737
  · exact checkNegGrid_on_Icc (L0 := 0) (R0 := 1281737) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p01_c0 y hyL h0
  · have hu0 : toR 1281737 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 3479003
    · exact checkNegGrid_on_Icc (L0 := 1281737) (R0 := 3479003) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p01_c1 y hu0 h1
    · have hu1 : toR 3479003 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 5676269
      · exact checkNegGrid_on_Icc (L0 := 3479003) (R0 := 5676269) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p01_c2 y hu1 h2
      · have hu2 : toR 5676269 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 8789062
        · exact checkNegGrid_on_Icc (L0 := 5676269) (R0 := 8789062) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p01_c3 y hu2 h3
        · have hu3 : toR 8789062 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 8789062) (R0 := 13183593) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p01_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
