import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p10_c0 : List ℤ :=
[
  232543945, 232910156, 233642578, 234375000, 235107421, 235839843,
  236572265, 237304687, 238037109, 238769531, 239501953, 240234375,
  240966796
]

def grid_zm1_p10_c1 : List ℤ :=
[
  240966796, 241699218, 242431640, 243164062, 243896484, 244628906,
  245361328, 246093750, 246826171, 247558593, 248291015, 249023437,
  249755859
]

def grid_zm1_p10_c2 : List ℤ :=
[
  249755859, 250488281, 251220703, 251953125, 252685546, 253417968,
  253784179, 254150390, 254516601, 254882812, 255249023, 255615234,
  255981445
]

def grid_zm1_p10_c3 : List ℤ :=
[
  255981445, 256347656, 256713867, 257080078, 257446289, 257812500,
  258178710, 258544921, 258911132, 259277343, 259643554, 260009765,
  260375976
]

def grid_zm1_p10_c4 : List ℤ :=
[
  260375976, 260742187, 261108398, 261474609, 261840820, 262207031,
  262573242, 262939453, 263305664, 263671875, 264038085, 264404296,
  264770507
]

private lemma hok_zm1_p10_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p10_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p10_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p10_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p10_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p10_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p10_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p10_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p10_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p10_c4 = true :=
  Eq.refl true

theorem cert_zm1_part10 : ∀ y : ℝ, toR 232543945 ≤ y → y ≤ toR 264770507 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 240966796
  · exact checkNegGrid_on_Icc (L0 := 232543945) (R0 := 240966796) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p10_c0 y hyL h0
  · have hu0 : toR 240966796 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 249755859
    · exact checkNegGrid_on_Icc (L0 := 240966796) (R0 := 249755859) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p10_c1 y hu0 h1
    · have hu1 : toR 249755859 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 255981445
      · exact checkNegGrid_on_Icc (L0 := 249755859) (R0 := 255981445) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p10_c2 y hu1 h2
      · have hu2 : toR 255981445 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 260375976
        · exact checkNegGrid_on_Icc (L0 := 255981445) (R0 := 260375976) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p10_c3 y hu2 h3
        · have hu3 : toR 260375976 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 260375976) (R0 := 264770507) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p10_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
