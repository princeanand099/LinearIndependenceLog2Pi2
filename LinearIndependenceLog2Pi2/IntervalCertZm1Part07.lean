import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p07_c0 : List ℤ :=
[
  149047851, 149414062, 150146484, 150878906, 151611328, 152343750,
  153076171, 153808593, 154541015, 155273437, 156005859, 156738281,
  157470703
]

def grid_zm1_p07_c1 : List ℤ :=
[
  157470703, 158203125, 158935546, 159667968, 160400390, 161132812,
  161865234, 162597656, 163330078, 164062500, 164794921, 165527343,
  166259765
]

def grid_zm1_p07_c2 : List ℤ :=
[
  166259765, 166625976, 166992187, 167358398, 167724609, 168090820,
  168457031, 168823242, 169189453, 169555664, 169921875, 170288085,
  170654296
]

def grid_zm1_p07_c3 : List ℤ :=
[
  170654296, 171020507, 171386718, 171569823, 171752929, 172119140,
  172485351, 172851562, 173217773, 173583984, 173950195, 174316406,
  174682617
]

def grid_zm1_p07_c4 : List ℤ :=
[
  174682617, 175048828, 175415039, 175781250, 176147460, 176513671,
  176879882, 177246093, 177612304, 177978515, 178344726, 178710937,
  179077148
]

private lemma hok_zm1_p07_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p07_c0 = true :=
  Eq.refl true

private lemma hok_zm1_p07_c1 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p07_c1 = true :=
  Eq.refl true

private lemma hok_zm1_p07_c2 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p07_c2 = true :=
  Eq.refl true

private lemma hok_zm1_p07_c3 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p07_c3 = true :=
  Eq.refl true

private lemma hok_zm1_p07_c4 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p07_c4 = true :=
  Eq.refl true

theorem cert_zm1_part07 : ∀ y : ℝ, toR 149047851 ≤ y → y ≤ toR 179077148 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  by_cases h0 : y ≤ toR 157470703
  · exact checkNegGrid_on_Icc (L0 := 149047851) (R0 := 157470703) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p07_c0 y hyL h0
  · have hu0 : toR 157470703 ≤ y := le_of_not_ge h0
    by_cases h1 : y ≤ toR 166259765
    · exact checkNegGrid_on_Icc (L0 := 157470703) (R0 := 166259765) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p07_c1 y hu0 h1
    · have hu1 : toR 166259765 ≤ y := le_of_not_ge h1
      by_cases h2 : y ≤ toR 170654296
      · exact checkNegGrid_on_Icc (L0 := 166259765) (R0 := 170654296) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p07_c2 y hu1 h2
      · have hu2 : toR 170654296 ≤ y := le_of_not_ge h2
        by_cases h3 : y ≤ toR 174682617
        · exact checkNegGrid_on_Icc (L0 := 170654296) (R0 := 174682617) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p07_c3 y hu2 h3
        · have hu3 : toR 174682617 ≤ y := le_of_not_ge h3
          exact checkNegGrid_on_Icc (L0 := 174682617) (R0 := 179077148) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p07_c4 y hu3 hyR

end LinearIndependenceLog2Pi2
