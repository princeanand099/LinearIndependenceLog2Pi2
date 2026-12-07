import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p16_c0 : List ℤ :=
[
  429199218, 429565429, 429931640, 430297851, 430664062, 431030273,
  431396484, 431762695, 432128906, 432495117, 432861328, 433227539,
  433593750
]

def grid_zm1_p16_c1 : List ℤ :=
[
  433593750, 433959960, 434326171, 434692382, 435058593, 435791015,
  436523437, 437255859, 437988281, 438720703, 439453125, 440185546,
  440917968
]

def grid_zm1_p16_c2 : List ℤ :=
[
  440917968, 441650390, 442382812, 443115234, 443847656, 444580078,
  445312500, 446044921, 446777343, 447509765, 448242187, 448974609,
  449707031
]

def grid_zm1_p16_c3 : List ℤ :=
[
  449707031, 450439453, 451171875, 451904296, 452636718, 453369140,
  454101562, 454833984, 455566406, 456298828, 457031250, 457763671,
  458496093
]

def grid_zm1_p16_c4 : List ℤ :=
[
  458496093, 459228515, 459960937, 460693359, 461425781, 462158203,
  462890625, 463623046, 464355468, 465087890, 465820312, 466552734,
  467285156
]

private lemma hok_zm1_p16_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p16_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p16_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p16_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p16_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p16_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p16_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p16_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p16_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p16_c4 = true :=
  Eq.refl true

theorem cert_zm1_part16 : ∀ y : ℝ, toR 429199218 ≤ y → y ≤ toR 467285156 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 433593750
  · exact checkNegGrid_on_Icc (L0 := 429199218) (R0 := 433593750) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p16_c0 y hyL h0
  · have hu0 : toR 433593750 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 440917968
    · exact checkNegGrid_on_Icc (L0 := 433593750) (R0 := 440917968) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p16_c1 y hu0 h1
    · have hu1 : toR 440917968 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 449707031
      · exact checkNegGrid_on_Icc (L0 := 440917968) (R0 := 449707031) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p16_c2 y hu1 h2
      · have hu2 : toR 449707031 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 458496093
        · exact checkNegGrid_on_Icc (L0 := 449707031) (R0 := 458496093) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p16_c3 y hu2 h3
        · have hu3 : toR 458496093 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 458496093) (R0 := 467285156) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p16_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
