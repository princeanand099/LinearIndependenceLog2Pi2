import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p12_c0 : List ℤ :=
[
  298461914, 298828125, 299194335, 299560546, 299926757, 300292968,
  300659179, 301025390, 301391601, 301757812, 302124023, 302490234,
  302856445
]

def grid_zm1_p12_c1 : List ℤ :=
[
  302856445, 303222656, 303588867, 303955078, 304321289, 304687500,
  305053710, 305419921, 305786132, 306152343, 306518554, 306884765,
  307250976
]

def grid_zm1_p12_c2 : List ℤ :=
[
  307250976, 307617187, 307983398, 308349609, 308715820, 309082031,
  309448242, 309814453, 310180664, 310546875, 310913085, 311279296,
  311645507
]

def grid_zm1_p12_c3 : List ℤ :=
[
  311645507, 312011718, 312377929, 312744140, 313110351, 313476562,
  313842773, 314208984, 314575195, 314941406, 315307617, 315673828,
  316406250
]

def grid_zm1_p12_c4 : List ℤ :=
[
  316406250, 317138671, 317871093, 318603515, 319335937, 320068359,
  320800781, 321533203, 322265625, 322998046, 323730468, 324462890,
  325195312
]

private lemma hok_zm1_p12_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p12_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p12_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p12_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p12_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p12_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p12_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p12_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p12_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p12_c4 = true :=
  Eq.refl true

theorem cert_zm1_part12 : ∀ y : ℝ, toR 298461914 ≤ y → y ≤ toR 325195312 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 302856445
  · exact checkNegGrid_on_Icc (L0 := 298461914) (R0 := 302856445) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p12_c0 y hyL h0
  · have hu0 : toR 302856445 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 307250976
    · exact checkNegGrid_on_Icc (L0 := 302856445) (R0 := 307250976) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p12_c1 y hu0 h1
    · have hu1 : toR 307250976 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 311645507
      · exact checkNegGrid_on_Icc (L0 := 307250976) (R0 := 311645507) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p12_c2 y hu1 h2
      · have hu2 : toR 311645507 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 316406250
        · exact checkNegGrid_on_Icc (L0 := 311645507) (R0 := 316406250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p12_c3 y hu2 h3
        · have hu3 : toR 316406250 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 316406250) (R0 := 325195312) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p12_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
