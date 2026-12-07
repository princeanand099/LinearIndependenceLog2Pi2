import LinearIndependenceLog2Pi2.IntervalCertPosCore

/-!
# Kernel-Verified Interval Certification for `z ≥ 4` (Proposition 7.3)
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def bins_z4 : List (ℤ × ℤ × ℤ) :=
[
  (125000000, 127000000, 49280000), (127000000, 136900000, 50580000), (136900000, 159200000, 82040000),
  (159200000, 197200000, 90760000), (197200000, 253900000, 100960000), (253900000, 332100000, 103530000),
  (332100000, 434300000, 103360000), (434300000, 562600000, 99750000), (562600000, 719400000, 93740000),
  (719400000, 906800000, 84810000), (906800000, 1126600000, 72030000), (1126600000, 1380900000, 53380000),
  (1380900000, 1671400000, 15780000)
]

def grid_z4 : List ℤ :=
[
  125000000, 127846537, 130693074, 133539611, 136386148, 139232685,
  142079222, 147772297, 153465371, 159158446, 164851520, 170544595,
  181930743, 187623817, 193316892, 199009966, 204703041, 210396115,
  216089190, 216089200, 225643800, 235198400, 244753000, 254307601,
  263862201, 273416802, 282971402, 292526003, 302080603, 311635203,
  321189803, 330744404, 340299004, 349853605, 359408205, 368962806,
  388072006, 407181207, 416735807, 426290408, 435845008, 445399609,
  454954209, 464508809, 483618010, 502727211, 521836412, 540945612,
  560054813, 569609413, 579164014, 598273215, 617382415, 636491616,
  655600817, 674710018, 693819218, 712928419, 722483019, 732037620,
  751146821, 770256022, 789365223, 808474424, 827583625, 846692825,
  865802026, 884911227, 904020428, 923129628, 942238829, 961348030,
  980457231, 1018675632, 1056894034, 1095112435, 1114221636, 1133330837,
  1152440037, 1171549238, 1209767640, 1247986041, 1286204443, 1324422844,
  1362641246, 1400859648, 1439078050, 1477296451, 1515514853, 1553733254,
  1591951656, 1668388459, 1744825262, 1897698868, 2050572475, 2356319687,
  2662066900, 5108044600, 10000000000
]

def M_sup_z4 : ℤ := -4659749620

private lemma hok_z4_grid :
    checkPosGrid bins_z4 (ivLogPtChecked (4 * S)).1 M_sup_z4 grid_z4 = true :=
  Eq.refl true

private lemma hok_z4_final :
    (let (I_iv, okI) := ivPosEnergy bins_z4
     let (l58, ok58) := ivLogPtChecked 625000000
     let eup := (Iv.ofRat 25 64).mul (((Iv.ofRat 3 2).sub l58).add ((⟨M_sup_z4, M_sup_z4⟩ : Iv).sub I_iv))
     okI && ok58 && decide ((eup.add (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 8).mul ivLog2))).hi < 0)) = true :=
  Eq.refl true

/-- **Proposition 7.3 (Regime `z ≥ 4`, base `z = 4`)**: Kernel-verified negative net bound. -/
theorem cert_z4_base :
    BddAbove ((fun u => 2 * posPotential bins_z4 u + Q_plus 4 u) '' Ici (1 / 8 : ℝ)) ∧
    E_up_plus 4 (posPotential bins_z4) (posEnergy bins_z4) +
      (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (4 / 3) < 0 := by
  have hlog34 : (1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (4 / 3) =
      (1 / 8 : ℝ) * Real.log 2 := by
    have h4 : (4 : ℝ) = 3 * (4 / 3) := by norm_num
    have h42 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    have hmul : Real.log 3 + Real.log (4 / 3) = Real.log 4 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← h4]
    rw [h42, Real.log_pow] at hmul
    push_cast at hmul
    linarith
  have hArith : (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 8).mul ivLog2)).Mem
      ((I_odd_rat : ℝ) + ((1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (4 / 3))) := by
    rw [hlog34]
    apply Iv.mem_add
    · constructor <;> (unfold toR S I_odd_rat; norm_num)
    · exact Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 1) (q := 8) (by norm_num)) mem_ivLog2
  have hok_log4 : (ivLogPtChecked (4 * S)).2 = true := Eq.refl true
  have hlog4 : (ivLogPtChecked (4 * S)).1.Mem (Real.log (4 : ℝ)) := by
    have h := mem_ivLogPtChecked hok_log4
    have : toR (4 * S) = (4 : ℝ) := by unfold toR S; norm_num
    rwa [this] at h
  have hbins4_full : ∀ b ∈ bins_z4, S / 8 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ 2 * S ∧ 0 ≤ b.2.2 := by decide
  have hbins4 : ∀ b ∈ bins_z4, b.1 < b.2.1 ∧ 0 ≤ b.2.2 := fun b hb => ⟨(hbins4_full b hb).2.1, (hbins4_full b hb).2.2.2⟩
  have hgrid4 : ∀ u : ℝ, (1 / 8 : ℝ) ≤ u → u ≤ 10 →
      2 * posPotential bins_z4 u + Q_plus 4 u ≤ toR M_sup_z4 := by
    intro u huL huR
    exact checkPosGrid_on_Icc 4 (by norm_num) bins_z4 grid_z4 125000000 10000000000 M_sup_z4
      (by unfold S; norm_num) hlog4 hbins4 (Eq.refl _) (Eq.refl _) hok_z4_grid u
      (by linarith [show toR 125000000 = (1 / 8 : ℝ) by unfold toR S; norm_num])
      (by linarith [show toR 10000000000 = (10 : ℝ) by unfold toR S; norm_num])
  have hres := cert_pos_finalize 4 (by norm_num) bins_z4 M_sup_z4
    ((I_odd_rat : ℝ) + ((1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (4 / 3)))
    (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 8).mul ivLog2)) hArith
    hbins4_full (Eq.refl _) hok_log4 hgrid4 (Eq.refl true) hok_z4_final
  exact ⟨hres.1, by linarith [hres.2]⟩

/-- **Proposition 7.3 (Regime `z ≥ 4`, all `z ≥ 4`)**: Kernel-verified negative net bound. -/
theorem cert_z4_ge {z : ℤ} (hz : 4 ≤ z) :
    E_up_plus z (posPotential bins_z4) (posEnergy bins_z4) +
      (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log ((z : ℝ) - 1) < 0 := by
  have hbase := cert_z4_base
  have hprop := prop_6_5_pos hz (posPotential bins_z4) (posEnergy bins_z4) hbase.1
  linarith [hbase.2, hprop]

end LinearIndependenceLog2Pi2
