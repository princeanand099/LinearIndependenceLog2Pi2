import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p05_c0 : List ℤ :=
[
  94848632, 95214843, 95581054, 95947265, 96313476, 96679687,
  97045898, 97412109, 97778320, 98144531, 98510742, 98876953,
  99243164
]

def grid_zm1_p05_c1 : List ℤ :=
[
  99243164, 99609375, 99975585, 100341796, 100708007, 101074218,
  101440429, 101806640, 102172851, 102539062, 102905273, 103271484,
  103637695
]

def grid_zm1_p05_c2 : List ℤ :=
[
  103637695, 104003906, 104736328, 105468750, 106201171, 106933593,
  107666015, 108398437, 109130859, 109863281, 110595703, 111328125,
  112060546
]

def grid_zm1_p05_c3 : List ℤ :=
[
  112060546, 112792968, 113525390, 114257812, 114990234, 115722656,
  116455078, 117187500, 117919921, 118652343, 119384765, 120117187,
  120849609
]

def grid_zm1_p05_c4 : List ℤ :=
[
  120849609, 121582031, 122314453, 123046875, 123779296, 124511718,
  125244140, 125610351, 125976562, 126342773, 126708984, 127075195,
  127441406
]

private lemma hok_zm1_p05_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p05_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p05_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p05_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p05_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p05_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p05_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p05_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p05_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p05_c4 = true :=
  Eq.refl true

theorem cert_zm1_part05 : ∀ y : ℝ, toR 94848632 ≤ y → y ≤ toR 127441406 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 99243164
  · exact checkNegGrid_on_Icc (L0 := 94848632) (R0 := 99243164) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p05_c0 y hyL h0
  · have hu0 : toR 99243164 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 103637695
    · exact checkNegGrid_on_Icc (L0 := 99243164) (R0 := 103637695) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p05_c1 y hu0 h1
    · have hu1 : toR 103637695 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 112060546
      · exact checkNegGrid_on_Icc (L0 := 103637695) (R0 := 112060546) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p05_c2 y hu1 h2
      · have hu2 : toR 112060546 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 120849609
        · exact checkNegGrid_on_Icc (L0 := 112060546) (R0 := 120849609) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p05_c3 y hu2 h3
        · have hu3 : toR 120849609 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 120849609) (R0 := 127441406) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p05_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
