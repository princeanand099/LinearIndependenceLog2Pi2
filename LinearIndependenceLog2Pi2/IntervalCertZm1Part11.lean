import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p11_c0 : List ℤ :=
[
  264770507, 265136718, 265502929, 265869140, 266235351, 266601562,
  266967773, 267333984, 267700195, 268066406, 268432617, 268798828,
  269165039
]

def grid_zm1_p11_c1 : List ℤ :=
[
  269165039, 269531250, 269897460, 270263671, 270629882, 270996093,
  271362304, 271728515, 272094726, 272460937, 272827148, 273193359,
  273559570
]

def grid_zm1_p11_c2 : List ℤ :=
[
  273559570, 273925781, 274658203, 275390625, 276123046, 276855468,
  277587890, 278320312, 279052734, 279785156, 280517578, 281250000,
  281982421
]

def grid_zm1_p11_c3 : List ℤ :=
[
  281982421, 282714843, 283447265, 284179687, 284912109, 285644531,
  286376953, 287109375, 287841796, 288574218, 289306640, 290039062,
  290771484
]

def grid_zm1_p11_c4 : List ℤ :=
[
  290771484, 291503906, 292236328, 292968750, 293701171, 294433593,
  295166015, 295898437, 296630859, 297363281, 297729492, 298095703,
  298461914
]

private lemma hok_zm1_p11_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p11_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p11_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p11_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p11_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p11_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p11_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p11_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p11_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p11_c4 = true :=
  Eq.refl true

theorem cert_zm1_part11 : ∀ y : ℝ, toR 264770507 ≤ y → y ≤ toR 298461914 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 269165039
  · exact checkNegGrid_on_Icc (L0 := 264770507) (R0 := 269165039) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p11_c0 y hyL h0
  · have hu0 : toR 269165039 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 273559570
    · exact checkNegGrid_on_Icc (L0 := 269165039) (R0 := 273559570) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p11_c1 y hu0 h1
    · have hu1 : toR 273559570 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 281982421
      · exact checkNegGrid_on_Icc (L0 := 273559570) (R0 := 281982421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p11_c2 y hu1 h2
      · have hu2 : toR 281982421 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 290771484
        · exact checkNegGrid_on_Icc (L0 := 281982421) (R0 := 290771484) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p11_c3 y hu2 h3
        · have hu3 : toR 290771484 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 290771484) (R0 := 298461914) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p11_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
