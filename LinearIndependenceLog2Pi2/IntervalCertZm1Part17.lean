import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p17_c0 : List ℤ :=
[
  467285156, 468017578, 468750000, 469482421, 470214843, 470947265,
  471313476, 471679687, 472412109, 473144531, 473876953, 474609375,
  475341796
]

def grid_zm1_p17_c1 : List ℤ :=
[
  475341796, 476074218, 476806640, 477539062, 478271484, 479003906,
  479736328, 480468750, 481201171, 481933593, 482666015, 483398437,
  484130859
]

def grid_zm1_p17_c2 : List ℤ :=
[
  484130859, 484863281, 485595703, 486328125, 487060546, 487792968,
  488525390, 489257812, 489990234, 490722656, 491455078, 492187500,
  492919921
]

def grid_zm1_p17_c3 : List ℤ :=
[
  492919921, 493652343, 494384765, 495117187, 495849609, 496582031,
  497314453, 498046875, 498779296, 499511718, 500244140, 500976562,
  501708984
]

def grid_zm1_p17_c4 : List ℤ :=
[
  501708984, 502441406, 503173828, 503906250, 505371093, 506835937,
  507568359, 508300781, 509033203, 509765625, 510498046, 511230468,
  511962890
]

private lemma hok_zm1_p17_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p17_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p17_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p17_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p17_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p17_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p17_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p17_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p17_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p17_c4 = true :=
  Eq.refl true

theorem cert_zm1_part17 : ∀ y : ℝ, toR 467285156 ≤ y → y ≤ toR 511962890 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 475341796
  · exact checkNegGrid_on_Icc (L0 := 467285156) (R0 := 475341796) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p17_c0 y hyL h0
  · have hu0 : toR 475341796 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 484130859
    · exact checkNegGrid_on_Icc (L0 := 475341796) (R0 := 484130859) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p17_c1 y hu0 h1
    · have hu1 : toR 484130859 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 492919921
      · exact checkNegGrid_on_Icc (L0 := 484130859) (R0 := 492919921) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p17_c2 y hu1 h2
      · have hu2 : toR 492919921 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 501708984
        · exact checkNegGrid_on_Icc (L0 := 492919921) (R0 := 501708984) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p17_c3 y hu2 h3
        · have hu3 : toR 501708984 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 501708984) (R0 := 511962890) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p17_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
