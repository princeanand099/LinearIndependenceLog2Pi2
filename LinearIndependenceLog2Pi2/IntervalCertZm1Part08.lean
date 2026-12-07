import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p08_c0 : List ℤ :=
[
  179077148, 179443359, 179809570, 180175781, 180541992, 180908203,
  181274414, 181640625, 182006835, 182373046, 182739257, 183105468,
  183471679
]

def grid_zm1_p08_c1 : List ℤ :=
[
  183471679, 183837890, 184204101, 184570312, 184936523, 185302734,
  185668945, 186035156, 186401367, 186767578, 187133789, 187500000,
  187866210
]

def grid_zm1_p08_c2 : List ℤ :=
[
  187866210, 188232421, 188598632, 188964843, 189331054, 189697265,
  190063476, 190429687, 191162109, 191894531, 192626953, 193359375,
  194091796
]

def grid_zm1_p08_c3 : List ℤ :=
[
  194091796, 194824218, 195556640, 196289062, 197021484, 197753906,
  198486328, 199218750, 199951171, 200683593, 201416015, 202148437,
  202880859
]

def grid_zm1_p08_c4 : List ℤ :=
[
  202880859, 203613281, 204345703, 205078125, 205810546, 206542968,
  207275390, 208007812, 208740234, 209472656, 210205078, 210571289,
  210937500
]

private lemma hok_zm1_p08_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p08_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p08_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p08_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p08_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p08_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p08_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p08_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p08_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p08_c4 = true :=
  Eq.refl true

theorem cert_zm1_part08 : ∀ y : ℝ, toR 179077148 ≤ y → y ≤ toR 210937500 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 183471679
  · exact checkNegGrid_on_Icc (L0 := 179077148) (R0 := 183471679) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p08_c0 y hyL h0
  · have hu0 : toR 183471679 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 187866210
    · exact checkNegGrid_on_Icc (L0 := 183471679) (R0 := 187866210) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p08_c1 y hu0 h1
    · have hu1 : toR 187866210 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 194091796
      · exact checkNegGrid_on_Icc (L0 := 187866210) (R0 := 194091796) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p08_c2 y hu1 h2
      · have hu2 : toR 194091796 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 202880859
        · exact checkNegGrid_on_Icc (L0 := 194091796) (R0 := 202880859) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p08_c3 y hu2 h3
        · have hu3 : toR 202880859 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 202880859) (R0 := 210937500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p08_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
