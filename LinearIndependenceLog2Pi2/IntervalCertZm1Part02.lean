import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p02_c0 : List ℤ :=
[
  13183593, 13549804, 13916015, 14282226, 14648437, 15014648,
  15380859, 15747070, 16113281, 16845703, 17578125, 18310546,
  19042968
]

def grid_zm1_p02_c1 : List ℤ :=
[
  19042968, 19775390, 20507812, 21240234, 21972656, 22705078,
  23437500, 24169921, 24902343, 25634765, 26367187, 27099609,
  27832031
]

def grid_zm1_p02_c2 : List ℤ :=
[
  27832031, 28564453, 29296875, 30029296, 30761718, 31494140,
  32226562, 32958984, 33691406, 34423828, 35156250, 35888671,
  36621093
]

def grid_zm1_p02_c3 : List ℤ :=
[
  36621093, 37353515, 38085937, 38818359, 39550781, 40000000,
  40283203, 41015625, 41748046, 42114257, 42480468, 42846679,
  43212890
]

def grid_zm1_p02_c4 : List ℤ :=
[
  43212890, 43579101, 43945312, 44311523, 44677734, 45043945,
  45410156, 45776367, 46142578, 46508789, 46875000, 47241210,
  47607421
]

private lemma hok_zm1_p02_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p02_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p02_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p02_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p02_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p02_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p02_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p02_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p02_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p02_c4 = true :=
  Eq.refl true

theorem cert_zm1_part02 : ∀ y : ℝ, toR 13183593 ≤ y → y ≤ toR 47607421 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 19042968
  · exact checkNegGrid_on_Icc (L0 := 13183593) (R0 := 19042968) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p02_c0 y hyL h0
  · have hu0 : toR 19042968 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 27832031
    · exact checkNegGrid_on_Icc (L0 := 19042968) (R0 := 27832031) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p02_c1 y hu0 h1
    · have hu1 : toR 27832031 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 36621093
      · exact checkNegGrid_on_Icc (L0 := 27832031) (R0 := 36621093) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p02_c2 y hu1 h2
      · have hu2 : toR 36621093 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 43212890
        · exact checkNegGrid_on_Icc (L0 := 36621093) (R0 := 43212890) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p02_c3 y hu2 h3
        · have hu3 : toR 43212890 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 43212890) (R0 := 47607421) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p02_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
