import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p15_c0 : List ℤ :=
[
  391113281, 391479492, 391845703, 392211914, 392578125, 392944335,
  393310546, 393676757, 394042968, 394409179, 394775390, 395141601,
  395507812
]

def grid_zm1_p15_c1 : List ℤ :=
[
  395507812, 396240234, 396972656, 397705078, 398437500, 399169921,
  399902343, 400634765, 401367187, 402099609, 402832031, 403564453,
  404296875
]

def grid_zm1_p15_c2 : List ℤ :=
[
  404296875, 405029296, 405761718, 406494140, 407226562, 407958984,
  408691406, 409423828, 410156250, 410888671, 411621093, 412353515,
  413085937
]

def grid_zm1_p15_c3 : List ℤ :=
[
  413085937, 413818359, 414550781, 415283203, 416015625, 416748046,
  417480468, 418212890, 418945312, 419677734, 420410156, 421142578,
  421875000
]

def grid_zm1_p15_c4 : List ℤ :=
[
  421875000, 422607421, 423339843, 424072265, 424804687, 425537109,
  426269531, 427001953, 427734375, 428100585, 428466796, 428833007,
  429199218
]

private lemma hok_zm1_p15_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p15_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p15_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p15_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p15_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p15_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p15_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p15_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p15_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p15_c4 = true :=
  Eq.refl true

theorem cert_zm1_part15 : ∀ y : ℝ, toR 391113281 ≤ y → y ≤ toR 429199218 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 395507812
  · exact checkNegGrid_on_Icc (L0 := 391113281) (R0 := 395507812) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p15_c0 y hyL h0
  · have hu0 : toR 395507812 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 404296875
    · exact checkNegGrid_on_Icc (L0 := 395507812) (R0 := 404296875) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p15_c1 y hu0 h1
    · have hu1 : toR 404296875 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 413085937
      · exact checkNegGrid_on_Icc (L0 := 404296875) (R0 := 413085937) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p15_c2 y hu1 h2
      · have hu2 : toR 413085937 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 421875000
        · exact checkNegGrid_on_Icc (L0 := 413085937) (R0 := 421875000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p15_c3 y hu2 h3
        · have hu3 : toR 421875000 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 421875000) (R0 := 429199218) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p15_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
