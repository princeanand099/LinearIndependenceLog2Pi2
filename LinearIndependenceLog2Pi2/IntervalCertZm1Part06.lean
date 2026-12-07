import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p06_c0 : List ℤ :=
[
  127441406, 127807617, 128173828, 128540039, 128723144, 128906250,
  129272460, 129638671, 130004882, 130371093, 130737304, 131103515,
  131469726
]

def grid_zm1_p06_c1 : List ℤ :=
[
  131469726, 131835937, 132202148, 132568359, 132934570, 133300781,
  133666992, 134033203, 134399414, 134765625, 135131835, 135498046,
  135864257
]

def grid_zm1_p06_c2 : List ℤ :=
[
  135864257, 136230468, 136596679, 136962890, 137329101, 137695312,
  138061523, 138427734, 138793945, 139160156, 139526367, 139892578,
  140258789
]

def grid_zm1_p06_c3 : List ℤ :=
[
  140258789, 140625000, 140991210, 141357421, 141723632, 142089843,
  142456054, 142822265, 143188476, 143554687, 143920898, 144287109,
  144653320
]

def grid_zm1_p06_c4 : List ℤ :=
[
  144653320, 145019531, 145385742, 145751953, 146118164, 146484375,
  146850585, 147216796, 147583007, 147949218, 148315429, 148681640,
  149047851
]

private lemma hok_zm1_p06_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p06_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p06_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p06_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p06_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p06_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p06_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p06_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p06_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p06_c4 = true :=
  Eq.refl true

theorem cert_zm1_part06 : ∀ y : ℝ, toR 127441406 ≤ y → y ≤ toR 149047851 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 131469726
  · exact checkNegGrid_on_Icc (L0 := 127441406) (R0 := 131469726) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p06_c0 y hyL h0
  · have hu0 : toR 131469726 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 135864257
    · exact checkNegGrid_on_Icc (L0 := 131469726) (R0 := 135864257) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p06_c1 y hu0 h1
    · have hu1 : toR 135864257 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 140258789
      · exact checkNegGrid_on_Icc (L0 := 135864257) (R0 := 140258789) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p06_c2 y hu1 h2
      · have hu2 : toR 140258789 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 144653320
        · exact checkNegGrid_on_Icc (L0 := 140258789) (R0 := 144653320) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p06_c3 y hu2 h3
        · have hu3 : toR 144653320 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 144653320) (R0 := 149047851) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p06_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
