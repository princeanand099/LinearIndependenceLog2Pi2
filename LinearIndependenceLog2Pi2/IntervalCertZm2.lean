import LinearIndependenceLog2Pi2.IntervalCertNegCore

/-!
# Kernel-Verified Interval Certification for `z ≤ -2` (Proposition 7.3)
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def bins_zm2 : List (ℤ × ℤ × ℤ) :=
[
  (0, 56000000, 236720000), (56000000, 112000000, 170430000), (112000000, 168000000, 147770000),
  (168000000, 224000000, 120830000), (224000000, 280000000, 100850000), (280000000, 336000000, 82230000),
  (336000000, 392000000, 65330000), (392000000, 448000000, 48140000), (448000000, 504000000, 27700000)
]

def grid_zm2_c0 : List ℤ :=
[
  0, 1250000, 2500000, 5000000, 7500000, 10000000,
  12500000, 15000000, 20000000, 25000000, 30000000, 35000000,
  40000000, 45820312, 51640625, 54550781, 57460937, 60371093,
  63281250, 66191406, 69101562, 74921875, 80742187, 86562500,
  92382812, 98203125, 104023437, 106933593, 109843750, 112753906,
  115664062, 118574218, 121484375, 127304687, 133125000, 138945312,
  144765625, 150585937, 156406250, 162226562
]

def grid_zm2_c1 : List ℤ :=
[
  162226562, 165136718, 168046875, 170957031, 173867187, 176777343,
  179687500, 185507812, 191328125, 197148437, 202968750, 208789062,
  214609375, 220429687, 223339843, 226250000, 229160156, 232070312,
  237890625, 243710937, 249531250, 255351562, 261171875, 266992187,
  272812500, 278632812, 281542968, 284453125, 290273437, 296093750,
  301914062, 307734375, 313554687, 319375000, 325195312, 331015625,
  336835937, 342656250, 348476562, 354296875
]

def grid_zm2_c2 : List ℤ :=
[
  354296875, 360117187, 365937500, 371757812, 377578125, 383398437,
  389218750, 395039062, 400859375, 406679687, 412500000, 418320312,
  424140625, 429960937, 435781250, 441601562, 447421875, 453242187,
  459062500, 464882812, 470703125, 482343750, 493984375, 505625000,
  517265625, 528906250, 540546875, 552187500, 575468750, 598750000,
  645312500, 691875000, 785000000, 971250000, 1157500000, 1530000000,
  3020000000, 6000000000
]

def M_sup_zm2 : ℤ := -4910024168

/-- Precomputed literal intervals for `κ = 9/20` (avoids kernel recomputation). -/
def kIv_m2 : Iv := ⟨450000000, 450000000⟩
def alphaIv_m2 : Iv := ⟨663201660, 663201670⟩
def betaIv_m2 : Iv := ⟨748440740, 748440755⟩
def log1k2Iv_m2 : Iv := ⟨184395000, 184405000⟩
def atanKIv_m2 : Iv := ⟨422850000, 422858000⟩

private lemma hok_zm2_c0 :
    checkNegGrid bins_zm2 kIv_m2 alphaIv_m2 betaIv_m2 log1k2Iv_m2 atanKIv_m2 ivLog2 M_sup_zm2 grid_zm2_c0 = true :=
  Eq.refl true

private lemma hok_zm2_c1 :
    checkNegGrid bins_zm2 kIv_m2 alphaIv_m2 betaIv_m2 log1k2Iv_m2 atanKIv_m2 ivLog2 M_sup_zm2 grid_zm2_c1 = true :=
  Eq.refl true

private lemma hok_zm2_c2 :
    checkNegGrid bins_zm2 kIv_m2 alphaIv_m2 betaIv_m2 log1k2Iv_m2 atanKIv_m2 ivLog2 M_sup_zm2 grid_zm2_c2 = true :=
  Eq.refl true

private lemma hok_zm2_final :
    (let (I_pos, okP) := ivPosEnergy bins_zm2
     let (I_conj_lo, okC) := ivNegConjEnergyLo alphaIv_m2 betaIv_m2 log1k2Iv_m2 bins_zm2 2
     let I_lo := fdiv ((ivDivNatPos log1k2Iv_m2 2).lo + I_pos.lo + I_conj_lo) 2
     let (l58, ok58) := ivLogPtChecked 625000000
     let eup := (Iv.ofRat 25 64).mul (((Iv.ofRat 3 2).sub l58).add ((⟨M_sup_zm2, M_sup_zm2⟩ : Iv).sub ⟨I_lo, I_lo⟩))
     let ivA := Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul (ivLogPtChecked 4500000000).1)
     okP && okC && ok58 && decide ((eup.add ivA).hi < 0)) = true :=
  Eq.refl true

/-- **Proposition 7.3 (Regime `z ≤ -2`, base `z = -2`, `κ = 9/20`)**. -/
theorem cert_zm2_base :
    BddAbove ((fun y => 2 * negPotential (9 / 20) bins_zm2 (gammaMinusPt (9 / 20) y) +
        Q_minus (-2) (9 / 20) (gammaMinusPt (9 / 20) y)) '' univ) ∧
    E_up_minus (-2) (9 / 20) (negPotential (9 / 20) bins_zm2) (negEnergy (9 / 20) bins_zm2) +
      (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (3 / 2) < 0 := by
  have hk : kIv_m2.Mem (9 / 20 : ℝ) := by constructor <;> (unfold kIv_m2 toR S; norm_num)
  have hα : alphaIv_m2.Mem ((1 - (9 / 20 : ℝ) ^ 2) / (1 + (9 / 20 : ℝ) ^ 2)) := by
    constructor <;> (unfold alphaIv_m2 toR S; norm_num)
  have hβ : betaIv_m2.Mem ((2 * (9 / 20 : ℝ)) / (1 + (9 / 20 : ℝ) ^ 2)) := by
    constructor <;> (unfold betaIv_m2 toR S; norm_num)
  have hlog1k : log1k2Iv_m2.Mem (Real.log (1 + (9 / 20 : ℝ) ^ 2)) := by
    have hok_l1k : (ivLogNN (Iv.ofRat 481 400)).2 = true := Eq.refl true
    have hmem := mem_ivLogNN (by simpa using Iv.mem_ofRat (p := 481) (q := 400) (by norm_num)) hok_l1k
    have h481 : 1 + (9 / 20 : ℝ) ^ 2 = 481 / 400 := by norm_num
    rw [h481]
    have hlo : log1k2Iv_m2.lo ≤ (ivLogNN (Iv.ofRat 481 400)).1.lo := by decide
    have hhi : (ivLogNN (Iv.ofRat 481 400)).1.hi ≤ log1k2Iv_m2.hi := by decide
    exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩
  have hat : atanKIv_m2.Mem (Real.arctan (9 / 20 : ℝ)) := by
    have hmem := mem_ivAtanNN5 hk (by decide)
    have hlo : atanKIv_m2.lo ≤ (ivAtanNN5 kIv_m2).lo := by decide
    have hhi : (ivAtanNN5 kIv_m2).hi ≤ atanKIv_m2.hi := by decide
    exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩
  have hlog2_abs : ivLog2.Mem (Real.log |((-2 : ℤ) : ℝ)|) := by
    have : |((-2 : ℤ) : ℝ)| = 2 := by norm_num
    rw [this]; exact mem_ivLog2
  have hok_l45 : (ivLogPtChecked 4500000000).2 = true := Eq.refl true
  have hlog45 : (ivLogPtChecked 4500000000).1.Mem (Real.log (9 / 2 : ℝ)) := by
    have h := mem_ivLogPtChecked hok_l45
    have : toR 4500000000 = (9 / 2 : ℝ) := by unfold toR S; norm_num
    rwa [this] at h
  have hlog_comb : (1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (3 / 2) =
      (1 / 16 : ℝ) * Real.log (9 / 2) := by
    have : (9 / 2 : ℝ) = 3 * (3 / 2) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hArith : (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul (ivLogPtChecked 4500000000).1)).Mem
      ((I_odd_rat : ℝ) + ((1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (3 / 2))) := by
    rw [hlog_comb]
    apply Iv.mem_add
    · constructor <;> (unfold toR S I_odd_rat; norm_num)
    · exact Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 1) (q := 16) (by norm_num)) hlog45
  have hbins_full : ∀ b ∈ bins_zm2, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ S ∧ 0 ≤ b.2.2 := by decide
  have hbins : ∀ b ∈ bins_zm2, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2 :=
    fun b hb => ⟨(hbins_full b hb).1, (hbins_full b hb).2.1, (hbins_full b hb).2.2.2⟩
  have hgrid : ∀ y : ℝ, 0 ≤ y → y ≤ 6 →
      2 * negPotential (9 / 20) bins_zm2 (uRay (9 / 20) y) +
        Q_minus (-2) (9 / 20) (uRay (9 / 20) y) ≤ toR M_sup_zm2 := by
    intro y hy0 hy6
    by_cases hc0 : y ≤ toR 162226562
    · exact checkNegGrid_on_Icc (by norm_num) (le_refl 0) (by norm_num) (by norm_num)
        hk hα hβ hlog1k hat hlog2_abs hbins (Eq.refl _) (Eq.refl _) hok_zm2_c0 y
        (by linarith [toR_zero]) hc0
    · have hu0 : toR 162226562 ≤ y := le_of_not_ge hc0
      by_cases hc1 : y ≤ toR 354296875
      · exact checkNegGrid_on_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk hα hβ hlog1k hat hlog2_abs hbins (Eq.refl _) (Eq.refl _) hok_zm2_c1 y hu0 hc1
      · have hu1 : toR 354296875 ≤ y := le_of_not_ge hc1
        exact checkNegGrid_on_Icc (R0 := 6000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hk hα hβ hlog1k hat hlog2_abs hbins (Eq.refl _) (Eq.refl _) hok_zm2_c2 y hu1
          (by linarith [show toR 6000000000 = (6 : ℝ) by unfold toR S; norm_num])
  have htail : ∀ y : ℝ, 6 ≤ y →
      2 * negPotential (9 / 20) bins_zm2 (uRay (9 / 20) y) +
        Q_minus (-2) (9 / 20) (uRay (9 / 20) y) ≤ toR M_sup_zm2 := by
    intro y hy6
    have hpot := negPotential_le_log_two_mul_of_ge_six (κ := (9 / 20 : ℝ)) (by norm_num) (by norm_num) hbins_full (Eq.refl _) hy6
    have htb := tail_bound_minus_two hy6
    have hM : (-26.72 : ℝ) ≤ toR M_sup_zm2 := by unfold toR M_sup_zm2 S; norm_num
    linarith [htb.1, htb.2]
  have hres := cert_neg_finalize (κ := (9 / 20 : ℝ)) (z := -2) (n_sub := 2) (by norm_num) (by norm_num) (by norm_num) hArith
    hα hβ hlog1k hbins_full hgrid htail hok_zm2_final
  exact ⟨hres.1, by linarith [hres.2]⟩

/-- **Proposition 7.3 (Regime `z ≤ -2`, all `z ≤ -2`)**: Kernel-verified negative net bound. -/
theorem cert_zm2_le {z : ℤ} (hz : z ≤ -2) :
    E_up_minus z (9 / 20) (negPotential (9 / 20) bins_zm2) (negEnergy (9 / 20) bins_zm2) +
      (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log (-(z : ℝ) + 1) < 0 := by
  have hbase := cert_zm2_base
  have hprop := prop_6_5_neg (κ := (9 / 20 : ℝ)) hz (by norm_num) (negPotential (9 / 20) bins_zm2)
    (negEnergy (9 / 20) bins_zm2) hbase.1
  have habs : |(z : ℝ) - 1| = -(z : ℝ) + 1 := by
    have hz' : (z : ℝ) ≤ -2 := by exact_mod_cast hz
    rw [abs_of_neg (by linarith)]; ring
  rw [habs] at hprop
  have hlog32 : (0 : ℝ) ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  linarith [hbase.2, hprop, hlog32]

end LinearIndependenceLog2Pi2
