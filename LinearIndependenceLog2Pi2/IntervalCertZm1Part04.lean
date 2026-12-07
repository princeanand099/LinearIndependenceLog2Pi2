import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p04_c0 : List ℤ :=
[
  73242187, 73974609, 74707031, 75439453, 76171875, 76904296,
  77636718, 78369140, 79101562, 79467773, 79833984, 80200195,
  80566406
]

def grid_zm1_p04_c1 : List ℤ :=
[
  80566406, 80932617, 81298828, 81665039, 82031250, 82397460,
  82763671, 83129882, 83496093, 83862304, 84228515, 84594726,
  84960937
]

def grid_zm1_p04_c2 : List ℤ :=
[
  84960937, 85327148, 85510253, 85693359, 85876464, 86059570,
  86242675, 86425781, 86608886, 86791992, 86975097, 87158203,
  87341308
]

def grid_zm1_p04_c3 : List ℤ :=
[
  87341308, 87524414, 87707519, 87890625, 88073730, 88256835,
  88439940, 88623046, 88989257, 89355468, 89721679, 90087890,
  90454101
]

def grid_zm1_p04_c4 : List ℤ :=
[
  90454101, 90820312, 91186523, 91552734, 91918945, 92285156,
  92651367, 93017578, 93383789, 93750000, 94116210, 94482421,
  94848632
]

private lemma hok_zm1_p04_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p04_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p04_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p04_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p04_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p04_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p04_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p04_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p04_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p04_c4 = true :=
  Eq.refl true

theorem cert_zm1_part04 : ∀ y : ℝ, toR 73242187 ≤ y → y ≤ toR 94848632 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 80566406
  · exact checkNegGrid_on_Icc (L0 := 73242187) (R0 := 80566406) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p04_c0 y hyL h0
  · have hu0 : toR 80566406 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 84960937
    · exact checkNegGrid_on_Icc (L0 := 80566406) (R0 := 84960937) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p04_c1 y hu0 h1
    · have hu1 : toR 84960937 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 87341308
      · exact checkNegGrid_on_Icc (L0 := 84960937) (R0 := 87341308) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p04_c2 y hu1 h2
      · have hu2 : toR 87341308 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 90454101
        · exact checkNegGrid_on_Icc (L0 := 87341308) (R0 := 90454101) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p04_c3 y hu2 h3
        · have hu3 : toR 90454101 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 90454101) (R0 := 94848632) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p04_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
