import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p18_c0 : List ℤ :=
[
  511962890, 512695312, 513427734, 514160156, 514892578, 515625000,
  516357421, 517089843, 517822265, 518554687, 519287109, 520019531,
  520751953
]

def grid_zm1_p18_c1 : List ℤ :=
[
  520751953, 521484375, 522216796, 522949218, 523681640, 524414062,
  525146484, 525878906, 526611328, 527343750, 528076171, 528808593,
  529541015
]

def grid_zm1_p18_c2 : List ℤ :=
[
  529541015, 530273437, 531005859, 531738281, 532470703, 533203125,
  534667968, 536132812, 537597656, 539062500, 540527343, 541992187,
  543457031
]

def grid_zm1_p18_c3 : List ℤ :=
[
  543457031, 544921875, 546386718, 547851562, 549316406, 550781250,
  552246093, 553710937, 555175781, 556640625, 558105468, 559570312,
  561035156
]

def grid_zm1_p18_c4 : List ℤ :=
[
  561035156, 562500000, 565429687, 568359375, 571289062, 574218750,
  577148437, 580078125, 585937500, 591796875, 597656250, 609375000,
  621093750
]

private lemma hok_zm1_p18_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p18_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p18_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p18_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p18_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p18_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p18_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p18_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p18_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p18_c4 = true :=
  Eq.refl true

theorem cert_zm1_part18 : ∀ y : ℝ, toR 511962890 ≤ y → y ≤ toR 621093750 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 520751953
  · exact checkNegGrid_on_Icc (L0 := 511962890) (R0 := 520751953) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p18_c0 y hyL h0
  · have hu0 : toR 520751953 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 529541015
    · exact checkNegGrid_on_Icc (L0 := 520751953) (R0 := 529541015) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p18_c1 y hu0 h1
    · have hu1 : toR 529541015 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 543457031
      · exact checkNegGrid_on_Icc (L0 := 529541015) (R0 := 543457031) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p18_c2 y hu1 h2
      · have hu2 : toR 543457031 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 561035156
        · exact checkNegGrid_on_Icc (L0 := 543457031) (R0 := 561035156) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p18_c3 y hu2 h3
        · have hu3 : toR 561035156 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 561035156) (R0 := 621093750) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p18_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
