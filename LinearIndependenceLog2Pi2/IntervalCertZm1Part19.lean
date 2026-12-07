import LinearIndependenceLog2Pi2.IntervalCertZm1Common

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_zm1_p19_c0 : List ℤ :=
[
  621093750, 632812500, 656250000, 679687500, 703125000, 750000000,
  843750000, 1125000000, 1500000000, 6000000000
]

private lemma hok_zm1_p19_c0 :
    checkNegGrid bins_zm1 kIv_m1 alphaIv_m1 betaIv_m1 log1k2Iv_m1 atanKIv_m1 ivLog1_m1 M_sup_zm1 grid_zm1_p19_c0 = true :=
  Eq.refl true

theorem cert_zm1_part19 : ∀ y : ℝ, toR 621093750 ≤ y → y ≤ toR 6000000000 →
    2 * negPotential (2 / 5) bins_zm1 (uRay (2 / 5) y) +
      Q_minus (-1) (2 / 5) (uRay (2 / 5) y) ≤ toR M_sup_zm1 := by
  intro y hyL hyR
  exact checkNegGrid_on_Icc (L0 := 621093750) (R0 := 6000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_m1 hα_m1 hβ_m1 hlog1k_m1 hat_m1 hlog1_m1 hbins_zm1 (Eq.refl _) (Eq.refl _) hok_zm1_p19_c0 y hyL hyR

end LinearIndependenceLog2Pi2
