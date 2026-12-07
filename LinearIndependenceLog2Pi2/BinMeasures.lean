import LinearIndependenceLog2Pi2.StirlingAndFrostman
import LinearIndependenceLog2Pi2.IntervalCertPosCore
import LinearIndependenceLog2Pi2.IntervalCertNegCore

/-!
# Section 6 (Part B1): Piecewise-Uniform Bin Probability Measures `nuPos` and `nuNeg`

Constructs the compactly supported, atomless contour probability measures `nuPos bins` (on `[1/8, 2]`)
and `nuNeg κ bins` (on `Γ_- ∩ {|Im| ≤ 1}`), and proves that their logarithmic potentials and
energies match `posPotential`/`posEnergy` and `negPotential`/`negEnergy` verbatim.
-/

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology Real FixedPointCert

private lemma sum_toR_map (l : List (ℤ × ℤ × ℤ)) :
    (l.map fun b => toR b.2.2).sum = toR (l.map (·.2.2)).sum := by
  induction l with
  | nil => simp [toR]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold toR; push_cast; ring

/-- Piecewise-constant density associated to `bins`. -/
noncomputable def posDensity (bins : List (ℤ × ℤ × ℤ)) (s : ℝ) : ℝ :=
  (bins.map fun bk =>
    if toR bk.1 ≤ s ∧ s < toR bk.2.1 then toR bk.2.2 / (toR bk.2.1 - toR bk.1) else 0).sum

lemma measurable_posDensity (bins : List (ℤ × ℤ × ℤ)) : Measurable (posDensity bins) := by
  unfold posDensity
  induction bins with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : Measurable (fun s : ℝ => if toR hd.1 ≤ s ∧ s < toR hd.2.1 then toR hd.2.2 / (toR hd.2.1 - toR hd.1) else 0) :=
      Measurable.ite (measurableSet_Ico : MeasurableSet {s : ℝ | toR hd.1 ≤ s ∧ s < toR hd.2.1})
        measurable_const measurable_const
    exact h1.add ih

lemma posDensity_nonneg_of {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2) (s : ℝ) :
    0 ≤ posDensity bins s := by
  unfold posDensity
  refine List.sum_nonneg fun x hx => ?_
  rw [List.mem_map] at hx; obtain ⟨bk, hbk, rfl⟩ := hx
  obtain ⟨had, hw⟩ := hbins bk hbk
  split_ifs
  · have hadR : toR bk.1 < toR bk.2.1 := by unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast had) S_pos
    have hwR : 0 ≤ toR bk.2.2 := by unfold toR; exact div_nonneg (by exact_mod_cast hw) (le_of_lt S_pos)
    exact div_nonneg hwR (by linarith)
  · exact le_refl 0

lemma posDensity_le_of {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, posDensity bins s ≤ M := by
  refine ⟨(bins.map fun bk => toR bk.2.2 / (toR bk.2.1 - toR bk.1)).sum, ?_, fun s => ?_⟩
  · refine List.sum_nonneg fun x hx => ?_
    rw [List.mem_map] at hx; obtain ⟨bk, hbk, rfl⟩ := hx
    obtain ⟨had, hw⟩ := hbins bk hbk
    have hadR : toR bk.1 < toR bk.2.1 := by unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast had) S_pos
    have hwR : 0 ≤ toR bk.2.2 := by unfold toR; exact div_nonneg (by exact_mod_cast hw) (le_of_lt S_pos)
    exact div_nonneg hwR (by linarith)
  · unfold posDensity
    induction bins with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hhd := hbins hd (List.mem_cons_self ..)
      have hadR : toR hd.1 < toR hd.2.1 := by unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast hhd.1) S_pos
      have hwR : 0 ≤ toR hd.2.2 := by unfold toR; exact div_nonneg (by exact_mod_cast hhd.2) (le_of_lt S_pos)
      refine add_le_add ?_ (ih fun bk hbk => hbins bk (List.mem_cons_of_mem _ hbk))
      split_ifs
      · exact le_refl _
      · exact div_nonneg hwR (by linarith)

/-- General linearity of `∫ s in Icc A B, posDensity bins s * g s` over bins contained in `[A, B]`. -/
lemma integral_posDensity_mul {A B : ℝ} {bins : List (ℤ × ℤ × ℤ)} {g : ℝ → ℝ}
    (hbins : ∀ bk ∈ bins, A ≤ toR bk.1 ∧ toR bk.1 < toR bk.2.1 ∧ toR bk.2.1 ≤ B ∧ 0 ≤ bk.2.2)
    (hg : IntegrableOn g (Icc A B) volume) :
    ∫ s in Icc A B, posDensity bins s * g s =
      (bins.map fun bk => (toR bk.2.2 / (toR bk.2.1 - toR bk.1)) * ∫ s in toR bk.1..toR bk.2.1, g s).sum := by
  induction bins with
  | nil => simp [posDensity]
  | cons hd tl ih =>
    simp only [posDensity, List.map_cons, List.sum_cons, add_mul]
    have hhd := hbins hd (List.mem_cons_self ..)
    have htl := fun bk hbk => hbins bk (List.mem_cons_of_mem _ hbk)
    have htl_ord : ∀ bk ∈ tl, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => by
      have h := htl bk hbk
      refine ⟨?_, h.2.2.2⟩
      have : (bk.1 : ℝ) < (bk.2.1 : ℝ) := by
        have := h.2.1; unfold toR at this; exact (div_lt_div_iff_of_pos_right S_pos).mp this
      exact_mod_cast this
    have hint_hd : IntegrableOn (fun s : ℝ =>
        (if toR hd.1 ≤ s ∧ s < toR hd.2.1 then toR hd.2.2 / (toR hd.2.1 - toR hd.1) else 0) * g s)
        (Icc A B) volume := by
      have heq : (fun s : ℝ =>
          (if toR hd.1 ≤ s ∧ s < toR hd.2.1 then toR hd.2.2 / (toR hd.2.1 - toR hd.1) else 0) * g s) =
          (Ico (toR hd.1) (toR hd.2.1)).indicator (fun s => (toR hd.2.2 / (toR hd.2.1 - toR hd.1)) * g s) := by
        ext s; by_cases h : toR hd.1 ≤ s ∧ s < toR hd.2.1 <;> simp [indicator, mem_Ico, h]
      rw [heq]; exact (hg.const_mul _).indicator measurableSet_Ico
    have hint_tl : IntegrableOn (fun s : ℝ => posDensity tl s * g s) (Icc A B) volume := by
      obtain ⟨Mt, _, hbdt⟩ := posDensity_le_of htl_ord
      refine (hg.norm.const_mul Mt).mono'
        ((measurable_posDensity tl).aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posDensity_nonneg_of htl_ord s)]
          exact mul_le_mul_of_nonneg_right (hbdt s) (abs_nonneg _))
    change ∫ s in Icc A B, ((if toR hd.1 ≤ s ∧ s < toR hd.2.1 then toR hd.2.2 / (toR hd.2.1 - toR hd.1) else 0) * g s + posDensity tl s * g s) = _
    rw [integral_add hint_hd hint_tl, ih htl]
    congr 1
    have heq : (fun s : ℝ =>
        (if toR hd.1 ≤ s ∧ s < toR hd.2.1 then toR hd.2.2 / (toR hd.2.1 - toR hd.1) else 0) * g s) =
        (Ico (toR hd.1) (toR hd.2.1)).indicator (fun s => (toR hd.2.2 / (toR hd.2.1 - toR hd.1)) * g s) := by
      ext s; by_cases h : toR hd.1 ≤ s ∧ s < toR hd.2.1 <;> simp [indicator, mem_Ico, h]
    rw [heq, setIntegral_indicator measurableSet_Ico,
      inter_eq_right.mpr (show Ico (toR hd.1) (toR hd.2.1) ⊆ Icc A B from fun s hs => ⟨le_trans hhd.1 hs.1, le_trans (le_of_lt hs.2) hhd.2.2.1⟩),
      MeasureTheory.integral_const_mul, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hhd.2.1)]

private lemma pos_bins_toR {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2) :
    ∀ bk ∈ bins, (1 / 8 : ℝ) ≤ toR bk.1 ∧ toR bk.1 < toR bk.2.1 ∧ toR bk.2.1 ≤ 2 ∧ 0 ≤ bk.2.2 := by
  intro bk hbk
  obtain ⟨h1, h2, h3, h4⟩ := hbins bk hbk
  refine ⟨?_, ?_, ?_, h4⟩
  · have hS8 : (S / 8 : ℤ) = 125000000 := by unfold S; norm_num
    have h1' : (125000000 : ℝ) ≤ (bk.1 : ℝ) := by exact_mod_cast (show (125000000 : ℤ) ≤ bk.1 by linarith)
    unfold toR S; linarith
  · unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast h2) S_pos
  · unfold toR; rw [div_le_iff₀ S_pos]; exact_mod_cast h3

private lemma neg_bins_toR {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2) :
    ∀ bk ∈ bins, (0 : ℝ) ≤ toR bk.1 ∧ toR bk.1 < toR bk.2.1 ∧ toR bk.2.1 ≤ 1 ∧ 0 ≤ bk.2.2 := by
  intro bk hbk
  obtain ⟨h1, h2, h3, h4⟩ := hbins bk hbk
  refine ⟨?_, ?_, ?_, h4⟩
  · unfold toR; exact div_nonneg (by exact_mod_cast h1) (le_of_lt S_pos)
  · unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast h2) S_pos
  · unfold toR; rw [div_le_one S_pos]; exact_mod_cast h3

private lemma integrableOn_contour_log_one (γ : ℝ → ℂ) (hγ_cont : Continuous γ)
    (hγ_exp : ∀ s t : ℝ, |s - t| ≤ ‖γ s - γ t‖) (a b : ℝ) (hab : a ≤ b) (w : ℂ) :
    IntegrableOn (fun s : ℝ => Real.log ‖w - γ s‖) (Icc a b) volume := by
  have h := integrableOn_contour_log γ hγ_cont hγ_exp (fun _ => (1 : ℝ)) aestronglyMeasurable_const
    a b 1 hab zero_le_one (fun _ _ => zero_le_one) (fun _ _ => le_refl 1) w
  simpa only [mul_one] using h

/-! ### Part 1: Positive-Regime Measure `nuPos` -/

/-- Probability measure on `ℂ` supported on `[1/8, 2]` with density `posDensity bins`. -/
noncomputable def nuPos (bins : List (ℤ × ℤ × ℤ)) : Measure ℂ :=
  Measure.map (fun s : ℝ => (s : ℂ))
    ((volume.restrict (Icc (1 / 8 : ℝ) 2)).withDensity (fun s => ENNReal.ofReal (posDensity bins s)))

lemma nuPos_univ {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) :
    nuPos bins univ = 1 := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  unfold nuPos
  rw [Measure.map_apply Complex.continuous_ofReal.measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ]
  obtain ⟨M, _, hbd⟩ := posDensity_le_of hord
  have hint : IntegrableOn (posDensity bins) (Icc (1 / 8 : ℝ) 2) volume :=
    (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono'
      (measurable_posDensity bins).aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (posDensity_nonneg_of hord s)]; exact hbd s)
  rw [setLIntegral_univ, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s => posDensity_nonneg_of hord s)]
  have h1 := integral_posDensity_mul (pos_bins_toR hbins) (g := fun _ => (1 : ℝ)) (integrableOn_const (hs := measure_Icc_lt_top.ne))
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1
  have hval : (bins.map fun bk => (toR bk.2.2 / (toR bk.2.1 - toR bk.1)) * (toR bk.2.1 - toR bk.1)).sum =
      (bins.map fun bk => toR bk.2.2).sum := by
    congr 1; refine List.map_congr_left fun bk hbk => ?_
    have had := (pos_bins_toR hbins bk hbk).2.1
    exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr had))
  rw [h1, hval, sum_toR_map, hsum, show toR S = 1 by unfold toR S; norm_num, ENNReal.ofReal_one]

lemma nuPos_noAtoms (bins : List (ℤ × ℤ × ℤ)) : NullSingletonClass (nuPos bins) := by
  refine ⟨fun w => ?_⟩
  unfold nuPos
  rw [Measure.map_apply Complex.continuous_ofReal.measurable (measurableSet_singleton w),
    withDensity_apply _ (Complex.continuous_ofReal.measurable (measurableSet_singleton w))]
  have hsub : ((fun s : ℝ => (s : ℂ)) ⁻¹' {w}).Subsingleton := fun x hx y hy =>
    Complex.ofReal_injective (hx.trans hy.symm)
  have hmeas0 : volume.restrict (Icc (1 / 8 : ℝ) 2) ((fun s : ℝ => (s : ℂ)) ⁻¹' {w}) = 0 := by
    rw [Measure.restrict_apply (Complex.continuous_ofReal.measurable (measurableSet_singleton w))]
    exact (hsub.anti inter_subset_left).countable.measure_zero volume
  exact setLIntegral_measure_zero _ _ hmeas0

lemma nuPos_supp (bins : List (ℤ × ℤ × ℤ)) :
    nuPos bins (Metric.closedBall (0 : ℂ) 2)ᶜ = 0 := by
  unfold nuPos
  rw [Measure.map_apply Complex.continuous_ofReal.measurable Metric.isClosed_closedBall.measurableSet.compl,
    withDensity_apply _ (Complex.continuous_ofReal.measurable Metric.isClosed_closedBall.measurableSet.compl)]
  have hempty : ((fun s : ℝ => (s : ℂ)) ⁻¹' (Metric.closedBall (0 : ℂ) 2)ᶜ) ∩ Icc (1 / 8 : ℝ) 2 = ∅ := by
    ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs, mem_Icc, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hnot hs1 hs2
    exact hnot (by rw [abs_of_pos (by linarith)]; exact hs2)
  have hmeas0 : volume.restrict (Icc (1 / 8 : ℝ) 2) ((fun s : ℝ => (s : ℂ)) ⁻¹' (Metric.closedBall (0 : ℂ) 2)ᶜ) = 0 := by
    rw [Measure.restrict_apply (Complex.continuous_ofReal.measurable Metric.isClosed_closedBall.measurableSet.compl),
      hempty, measure_empty]
  exact setLIntegral_measure_zero _ _ hmeas0

lemma nuPos_pot_integrable {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2) (w : ℂ) :
    Integrable (fun v : ℂ => Real.log ‖w - v‖) (nuPos bins) := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  unfold nuPos
  have hmeas : AEStronglyMeasurable (fun v : ℂ => Real.log ‖w - v‖)
      (Measure.map (fun s : ℝ => (s : ℂ))
        ((volume.restrict (Icc (1 / 8 : ℝ) 2)).withDensity (fun s => ENNReal.ofReal (posDensity bins s)))) :=
    (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
  rw [integrable_map_measure hmeas Complex.continuous_ofReal.measurable.aemeasurable]
  rw [integrable_withDensity_iff_integrable_smul₀' (measurable_posDensity bins).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨M, _, hbd⟩ := posDensity_le_of hord
  have hint_log : IntegrableOn (fun s : ℝ => Real.log ‖w - (s : ℂ)‖) (Icc (1 / 8 : ℝ) 2) volume :=
    integrableOn_contour_log_one (fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal
      (fun s t => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]) (1 / 8) 2 (by norm_num) w
  refine (hint_log.norm.const_mul M).mono' ?_ ?_
  · exact ((measurable_posDensity bins).ennreal_ofReal.ennreal_toReal.mul
      (Real.measurable_log.comp (continuous_const.sub Complex.continuous_ofReal).norm.measurable)).aestronglyMeasurable
  · filter_upwards with s
    simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (posDensity_nonneg_of hord s),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (posDensity_nonneg_of hord s)]
    exact mul_le_mul_of_nonneg_right (hbd s) (abs_nonneg _)

/-- Exact identity `logPotential (nuPos bins) (u : ℂ) = posPotential bins u`. -/
lemma logPotential_nuPos {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2) (u : ℝ) :
    logPotential (nuPos bins) (u : ℂ) = posPotential bins u := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  unfold nuPos
  rw [logPotential_map_withDensity_eq_contourLogPotential _ Complex.continuous_ofReal
    (posDensity bins) (measurable_posDensity bins) (1 / 8) 2 (fun s _ => posDensity_nonneg_of hord s)]
  unfold contourLogPotential posPotential
  have hint_log : IntegrableOn (fun s : ℝ => Real.log ‖(u : ℂ) - (s : ℂ)‖) (Icc (1 / 8 : ℝ) 2) volume :=
    integrableOn_contour_log_one (fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal
      (fun s t => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]) (1 / 8) 2 (by norm_num) (u : ℂ)
  have hcomm : ∫ s in Icc (1 / 8 : ℝ) 2, Real.log ‖(u : ℂ) - (s : ℂ)‖ * posDensity bins s = ∫ s in Icc (1 / 8 : ℝ) 2, posDensity bins s * Real.log ‖(u : ℂ) - (s : ℂ)‖ := setIntegral_congr_fun measurableSet_Icc fun s _ => mul_comm _ _
  rw [hcomm, integral_posDensity_mul (pos_bins_toR hbins) hint_log]
  congr 1; refine List.map_congr_left fun bk hbk => ?_
  have had := (pos_bins_toR hbins bk hbk).2.1
  have heq : (fun s : ℝ => Real.log ‖(u : ℂ) - (s : ℂ)‖) = fun s => Real.log |u - s| := by
    ext s; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq, ← U_seg_eq_integral had u]; ring

lemma continuous_posPotential (bins : List (ℤ × ℤ × ℤ)) : Continuous (posPotential bins) := by
  unfold posPotential
  induction bins with
  | nil => simp; exact continuous_const
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (continuous_const.mul (continuous_U_seg _ _)).add ih

lemma nuPos_integrable_prod {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) ((nuPos bins).prod (nuPos bins)) := by
  haveI : IsProbabilityMeasure (nuPos bins) := ⟨nuPos_univ hbins hsum⟩
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) ((nuPos bins).prod (nuPos bins)) :=
    (Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun w => nuPos_pot_integrable hbins w, ?_⟩
  obtain ⟨B_low, hB_low⟩ := (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (continuous_posPotential bins).continuousOn
  have hbd : ∀ w : ℂ, w.re ∈ Icc (1 / 8 : ℝ) 2 → w.im = 0 →
      ∫ v, ‖Real.log ‖w - v‖‖ ∂(nuPos bins) ≤ 2 * Real.log 4 + B_low := by
    intro w hre him
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
    have hw_norm : ‖w‖ ≤ 2 := by rw [hw_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hre.1])]; exact hre.2
    have hae : ∀ᵐ v ∂(nuPos bins), v ∈ Metric.closedBall (0 : ℂ) 2 := by rw [ae_iff]; exact nuPos_supp bins
    have hle_ae : ∀ᵐ v ∂(nuPos bins), ‖Real.log ‖w - v‖‖ ≤ 2 * Real.log 4 - Real.log ‖w - v‖ := by
      filter_upwards [hae] with v hv
      rw [Real.norm_eq_abs]
      have hv_norm : ‖v‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hwv : ‖w - v‖ ≤ 4 := le_trans (norm_sub_le w v) (by linarith)
      have h1 : Real.log ‖w - v‖ ≤ Real.log 4 := by
        by_cases h0 : ‖w - v‖ = 0
        · rw [h0, Real.log_zero]; exact Real.log_nonneg (by norm_num)
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hwv
      rcases le_total 0 (Real.log ‖w - v‖) with hnn | hnp
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_nonpos hnp]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hsub_int : Integrable (fun v : ℂ => 2 * Real.log 4 - Real.log ‖w - v‖) (nuPos bins) :=
      (integrable_const _).sub (nuPos_pot_integrable hbins w)
    have hstep := integral_mono_ae (nuPos_pot_integrable hbins w).norm hsub_int hle_ae
    rw [integral_sub (integrable_const _) (nuPos_pot_integrable hbins w), integral_const, probReal_univ, one_smul] at hstep
    have hpot_eq : ∫ v, Real.log ‖w - v‖ ∂(nuPos bins) = posPotential bins w.re := by
      rw [hw_eq]; exact logPotential_nuPos hbins w.re
    rw [hpot_eq] at hstep
    have hlow : -B_low ≤ posPotential bins w.re := by
      have := hB_low w.re hre; rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).1]
    linarith
  refine (integrable_const (2 * Real.log 4 + B_low)).mono' (hmeas.norm.integral_prod_right') ?_
  have hae_w : ∀ᵐ w ∂(nuPos bins), w.re ∈ Icc (1 / 8 : ℝ) 2 ∧ w.im = 0 := by
    rw [ae_iff]; unfold nuPos
    have hms : MeasurableSet {w : ℂ | ¬(w.re ∈ Icc (1 / 8 : ℝ) 2 ∧ w.im = 0)} :=
      ((isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_singleton.preimage Complex.continuous_im)).measurableSet.compl
    rw [Measure.map_apply Complex.continuous_ofReal.measurable hms,
      withDensity_apply _ (Complex.continuous_ofReal.measurable hms)]
    have hempty : ((fun s : ℝ => (s : ℂ)) ⁻¹' {w : ℂ | ¬(w.re ∈ Icc (1 / 8 : ℝ) 2 ∧ w.im = 0)}) ∩ Icc (1 / 8 : ℝ) 2 = ∅ := by
      ext s; simp
    have hmeas0 : volume.restrict (Icc (1 / 8 : ℝ) 2)
        ((fun s : ℝ => (s : ℂ)) ⁻¹' {w : ℂ | ¬(w.re ∈ Icc (1 / 8 : ℝ) 2 ∧ w.im = 0)}) = 0 := by
      rw [Measure.restrict_apply (Complex.continuous_ofReal.measurable hms), hempty, measure_empty]
    exact setLIntegral_measure_zero _ _ hmeas0
  filter_upwards [hae_w] with w ⟨hre, him⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hbd w hre him

/-- Exact identity `logEnergy (nuPos bins) = posEnergy bins`. -/
lemma logEnergy_nuPos {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) :
    logEnergy (nuPos bins) = posEnergy bins := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  haveI : IsProbabilityMeasure (nuPos bins) := ⟨nuPos_univ hbins hsum⟩
  have hint := nuPos_integrable_prod hbins hsum
  unfold logEnergy logMutualEnergy
  rw [MeasureTheory.integral_prod _ hint]
  have hmeas_pot : AEStronglyMeasurable (fun w : ℂ => ∫ v, Real.log ‖w - v‖ ∂(nuPos bins)) (nuPos bins) :=
    hint.integral_prod_left.aestronglyMeasurable
  have hmap_eq : ∫ w, (∫ v, Real.log ‖w - v‖ ∂(nuPos bins)) ∂(nuPos bins) =
      ∫ s in Icc (1 / 8 : ℝ) 2, (ENNReal.ofReal (posDensity bins s)).toReal • ∫ v, Real.log ‖(s : ℂ) - v‖ ∂(nuPos bins) := by
    conv_lhs => arg 1; unfold nuPos
    rw [integral_map Complex.continuous_ofReal.measurable.aemeasurable hmeas_pot,
      integral_withDensity_eq_integral_toReal_smul (measurable_posDensity bins).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [hmap_eq]
  have hrew : ∫ s in Icc (1 / 8 : ℝ) 2,
      (ENNReal.ofReal (posDensity bins s)).toReal • ∫ v, Real.log ‖(s : ℂ) - v‖ ∂(nuPos bins) =
      ∫ s in Icc (1 / 8 : ℝ) 2, posDensity bins s * posPotential bins s := by
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    rw [ENNReal.toReal_ofReal (posDensity_nonneg_of hord s), smul_eq_mul]
    congr 1; exact logPotential_nuPos hbins s
  rw [hrew, integral_posDensity_mul (pos_bins_toR hbins) (continuous_posPotential bins).continuousOn.integrableOn_Icc]
  unfold posEnergy
  congr 1; refine List.map_congr_left fun b1 hb1 => ?_
  have had1 := (pos_bins_toR hbins b1 hb1).2.1
  have hinner : ∀ l₂ : List (ℤ × ℤ × ℤ),
      (∀ b2 ∈ l₂, toR b2.1 < toR b2.2.1) →
      (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) *
        ∫ s in toR b1.1..toR b1.2.1, posPotential l₂ s =
      (l₂.map fun b2 => posBinMutualEnergy b1 b2).sum := by
    intro l₂ hl₂
    induction l₂ with
    | nil => simp [posPotential]
    | cons b2 tl2 ih2 =>
      simp only [posPotential, List.map_cons, List.sum_cons]
      have had2 := hl₂ b2 (List.mem_cons_self ..)
      have hc1 : IntervalIntegrable (fun s => toR b2.2.2 * U_seg (toR b2.1) (toR b2.2.1) s) volume (toR b1.1) (toR b1.2.1) :=
        (continuous_const.mul (continuous_U_seg _ _)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (posPotential tl2) volume (toR b1.1) (toR b1.2.1) :=
        (continuous_posPotential tl2).intervalIntegrable _ _
      change (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) * ∫ s in toR b1.1..toR b1.2.1, (toR b2.2.2 * U_seg (toR b2.1) (toR b2.2.1) s + posPotential tl2 s) = _
      rw [intervalIntegral.integral_add hc1 hc2, mul_add, ih2 (fun b h => hl₂ b (List.mem_cons_of_mem _ h))]
      congr 1
      rw [intervalIntegral.integral_const_mul]
      unfold posBinMutualEnergy
      have hm := mutual_energy_eq had1 had2
      have hda1 : toR b1.2.1 - toR b1.1 ≠ 0 := ne_of_gt (sub_pos.mpr had1)
      have hda2 : toR b2.2.1 - toR b2.1 ≠ 0 := ne_of_gt (sub_pos.mpr had2)
      field_simp [hda1, hda2] at hm ⊢
      linear_combination toR b1.2.2 * toR b2.2.2 * hm
  exact hinner bins fun b2 hb2 => (pos_bins_toR hbins b2 hb2).2.1

lemma nuPos_log_lipschitz {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2) :
    ∃ C_ν : ℝ, 0 < C_ν ∧
      ∀ w w' : ℂ, ‖w - w'‖ ≤ 1 / 2 →
        |logPotential (nuPos bins) w - logPotential (nuPos bins) w'| ≤
          C_ν * ‖w - w'‖ * (1 + |Real.log ‖w - w'‖|) := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  obtain ⟨M, hM, hbd⟩ := posDensity_le_of hord
  obtain ⟨C_ν, hC_ν, hlip⟩ := lemma_6_2_gamma_plus (posDensity bins) (measurable_posDensity bins).aestronglyMeasurable
    (1 / 8) 2 M (by norm_num) hM (fun s _ => posDensity_nonneg_of hord s) (fun s _ => hbd s)
  refine ⟨C_ν, hC_ν, fun w w' hww' => ?_⟩
  have h1 := logPotential_map_withDensity_eq_contourLogPotential (fun s : ℝ => (s : ℂ))
    Complex.continuous_ofReal (posDensity bins) (measurable_posDensity bins) (1 / 8) 2
    (fun s _ => posDensity_nonneg_of hord s) w
  have h2 := logPotential_map_withDensity_eq_contourLogPotential (fun s : ℝ => (s : ℂ))
    Complex.continuous_ofReal (posDensity bins) (measurable_posDensity bins) (1 / 8) 2
    (fun s _ => posDensity_nonneg_of hord s) w'
  unfold nuPos; rw [h1, h2]; exact hlip w w' hww'

/-! ### Part 2: Negative-Regime Measure `nuNeg` -/

/-- Symmetric density on `[-1, 1]` associated to `bins` on `[0, 1]`. -/
noncomputable def negDensity (bins : List (ℤ × ℤ × ℤ)) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * posDensity bins |s|

lemma measurable_negDensity (bins : List (ℤ × ℤ × ℤ)) : Measurable (negDensity bins) :=
  measurable_const.mul ((measurable_posDensity bins).comp continuous_abs.measurable)

lemma negDensity_nonneg_of {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2) (s : ℝ) :
    0 ≤ negDensity bins s :=
  mul_nonneg (by norm_num) (posDensity_nonneg_of hbins |s|)

/-- Probability measure on `ℂ` supported on `gammaMinusPt κ '' [-1, 1]` with density `negDensity bins`. -/
noncomputable def nuNeg (κ : ℝ) (bins : List (ℤ × ℤ × ℤ)) : Measure ℂ :=
  Measure.map (gammaMinusPt κ)
    ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun s => ENNReal.ofReal (negDensity bins s)))

lemma continuous_gammaMinusPt (κ : ℝ) : Continuous (gammaMinusPt κ) := by
  unfold gammaMinusPt; fun_prop

lemma norm_gammaMinusPt_sub_ge (κ s t : ℝ) : |s - t| ≤ ‖gammaMinusPt κ s - gammaMinusPt κ t‖ := by
  have him : (gammaMinusPt κ s - gammaMinusPt κ t).im = s - t := by simp [gammaMinusPt]
  rw [← him]; exact Complex.abs_im_le_norm _

lemma nuNeg_univ (κ : ℝ) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) :
    nuNeg κ bins univ = 1 := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  unfold nuNeg
  rw [Measure.map_apply (continuous_gammaMinusPt κ).measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ]
  obtain ⟨M, _, hbd⟩ := posDensity_le_of hord
  have hint : IntegrableOn (negDensity bins) (Icc (-1 : ℝ) 1) volume :=
    (integrableOn_const (C := (1 / 2 : ℝ) * M) (hs := measure_Icc_lt_top.ne)).mono'
      (measurable_negDensity bins).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (negDensity_nonneg_of hord s)]
        unfold negDensity; linarith [hbd |s|])
  rw [setLIntegral_univ, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s => negDensity_nonneg_of hord s)]
  have heven : ∫ s in Icc (-1 : ℝ) 1, negDensity bins s = ∫ s in Icc (0 : ℝ) 1, posDensity bins s := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1)))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))))
    rw [← hsplit]
    have hneg_part : ∫ s in (-1 : ℝ)..(0 : ℝ), negDensity bins s = ∫ s in (0 : ℝ)..(1 : ℝ), negDensity bins s := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) (f := negDensity bins)
      simp only [neg_zero] at h; rw [← h]
      exact intervalIntegral.integral_congr fun s _ => by simp [negDensity]
    rw [hneg_part, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    have h2 : (∫ s in Icc (0 : ℝ) 1, negDensity bins s) + (∫ s in Icc (0 : ℝ) 1, negDensity bins s) =
        ∫ s in Icc (0 : ℝ) 1, (negDensity bins s + negDensity bins s) :=
      (integral_add (hint.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))
        (hint.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))).symm
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    unfold negDensity; rw [abs_of_nonneg hs.1]; ring
  rw [heven]
  have h1 := integral_posDensity_mul (neg_bins_toR hbins) (g := fun _ => (1 : ℝ)) (integrableOn_const (hs := measure_Icc_lt_top.ne))
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul] at h1
  have hval : (bins.map fun bk => (toR bk.2.2 / (toR bk.2.1 - toR bk.1)) * (toR bk.2.1 - toR bk.1)).sum =
      (bins.map fun bk => toR bk.2.2).sum := by
    congr 1; refine List.map_congr_left fun bk hbk => ?_
    exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (neg_bins_toR hbins bk hbk).2.1))
  rw [h1, hval, sum_toR_map, hsum, show toR S = 1 by unfold toR S; norm_num, ENNReal.ofReal_one]

lemma nuNeg_noAtoms (κ : ℝ) (bins : List (ℤ × ℤ × ℤ)) : NullSingletonClass (nuNeg κ bins) := by
  refine ⟨fun w => ?_⟩
  unfold nuNeg
  rw [Measure.map_apply (continuous_gammaMinusPt κ).measurable (measurableSet_singleton w),
    withDensity_apply _ ((continuous_gammaMinusPt κ).measurable (measurableSet_singleton w))]
  have hsub : (gammaMinusPt κ ⁻¹' {w}).Subsingleton := fun x hx y hy => by
    have h := congrArg Complex.im (hx.trans hy.symm); simpa [gammaMinusPt] using h
  have hmeas0 : volume.restrict (Icc (-1 : ℝ) 1) (gammaMinusPt κ ⁻¹' {w}) = 0 := by
    rw [Measure.restrict_apply ((continuous_gammaMinusPt κ).measurable (measurableSet_singleton w))]
    exact (hsub.anti inter_subset_left).countable.measure_zero volume
  exact setLIntegral_measure_zero _ _ hmeas0

lemma nuNeg_supp {κ : ℝ} (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) (bins : List (ℤ × ℤ × ℤ)) :
    nuNeg κ bins (Metric.closedBall (0 : ℂ) 2)ᶜ = 0 := by
  unfold nuNeg
  rw [Measure.map_apply (continuous_gammaMinusPt κ).measurable Metric.isClosed_closedBall.measurableSet.compl,
    withDensity_apply _ ((continuous_gammaMinusPt κ).measurable Metric.isClosed_closedBall.measurableSet.compl)]
  have hempty : (gammaMinusPt κ ⁻¹' (Metric.closedBall (0 : ℂ) 2)ᶜ) ∩ Icc (-1 : ℝ) 1 = ∅ := by
    ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      mem_Icc, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hnot hs1 hs2
    have habs : |s| ≤ 1 := abs_le.mpr ⟨hs1, hs2⟩
    have hle : ‖gammaMinusPt κ s‖ ≤ 2 := by
      unfold gammaMinusPt
      calc ‖((1 / 8 + κ * |s| : ℝ) : ℂ) + (s : ℂ) * I‖
          ≤ ‖((1 / 8 + κ * |s| : ℝ) : ℂ)‖ + ‖(s : ℂ) * I‖ := norm_add_le _ _
        _ = (1 / 8 + κ * |s|) + |s| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by nlinarith [abs_nonneg s])]
        _ ≤ 2 := by nlinarith [abs_nonneg s]
    exact hnot hle
  have hmeas0 : volume.restrict (Icc (-1 : ℝ) 1) (gammaMinusPt κ ⁻¹' (Metric.closedBall (0 : ℂ) 2)ᶜ) = 0 := by
    rw [Measure.restrict_apply ((continuous_gammaMinusPt κ).measurable Metric.isClosed_closedBall.measurableSet.compl),
      hempty, measure_empty]
  exact setLIntegral_measure_zero _ _ hmeas0

lemma nuNeg_pot_integrable (κ : ℝ) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2) (w : ℂ) :
    Integrable (fun v : ℂ => Real.log ‖w - v‖) (nuNeg κ bins) := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  unfold nuNeg
  have hmeas : AEStronglyMeasurable (fun v : ℂ => Real.log ‖w - v‖)
      (Measure.map (gammaMinusPt κ)
        ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity (fun s => ENNReal.ofReal (negDensity bins s)))) :=
    (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
  rw [integrable_map_measure hmeas (continuous_gammaMinusPt κ).measurable.aemeasurable]
  rw [integrable_withDensity_iff_integrable_smul₀' (measurable_negDensity bins).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨M, _, hbd⟩ := posDensity_le_of hord
  have hint_log : IntegrableOn (fun s : ℝ => Real.log ‖w - gammaMinusPt κ s‖) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_contour_log_one (gammaMinusPt κ) (continuous_gammaMinusPt κ) (norm_gammaMinusPt_sub_ge κ) (-1) 1 (by norm_num) w
  refine (hint_log.norm.const_mul ((1 / 2 : ℝ) * M)).mono' ?_ ?_
  · exact ((measurable_negDensity bins).ennreal_ofReal.ennreal_toReal.mul
      (Real.measurable_log.comp (continuous_const.sub (continuous_gammaMinusPt κ)).norm.measurable)).aestronglyMeasurable
  · filter_upwards with s
    simp only [Function.comp_apply, smul_eq_mul, ENNReal.toReal_ofReal (negDensity_nonneg_of hord s),
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (negDensity_nonneg_of hord s)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    unfold negDensity; linarith [hbd |s|]

/-- Exact identity `logPotential (nuNeg κ bins) (gammaMinusPt κ y) = negPotential κ bins (gammaMinusPt κ y)`. -/
lemma logPotential_nuNeg {κ : ℝ} {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) (y : ℝ) :
    logPotential (nuNeg κ bins) (gammaMinusPt κ y) = negPotential κ bins (gammaMinusPt κ y) := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  unfold nuNeg
  rw [logPotential_map_withDensity_eq_contourLogPotential _ (continuous_gammaMinusPt κ)
    (negDensity bins) (measurable_negDensity bins) (-1) 1 (fun s _ => negDensity_nonneg_of hord s)]
  unfold contourLogPotential
  set f : ℝ → ℝ := fun s => negDensity bins s * Real.log ‖gammaMinusPt κ y - gammaMinusPt κ s‖
  have hint_log : IntegrableOn (fun s : ℝ => Real.log ‖gammaMinusPt κ y - gammaMinusPt κ s‖) (Icc (-1 : ℝ) 1) volume :=
    integrableOn_contour_log_one (gammaMinusPt κ) (continuous_gammaMinusPt κ) (norm_gammaMinusPt_sub_ge κ) (-1) 1 (by norm_num) (gammaMinusPt κ y)
  have hint_f : IntegrableOn f (Icc (-1 : ℝ) 1) volume := by
    obtain ⟨M, _, hbd⟩ := posDensity_le_of hord
    refine (hint_log.norm.const_mul ((1 / 2 : ℝ) * M)).mono'
      ((measurable_negDensity bins).mul (Real.measurable_log.comp (continuous_const.sub (continuous_gammaMinusPt κ)).norm.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negDensity_nonneg_of hord s)]
        exact mul_le_mul_of_nonneg_right (by unfold negDensity; linarith [hbd |s|]) (abs_nonneg _))
  -- Split `[-1, 1]` into `[-1, 0]` and `[0, 1]`, flip `[-1, 0]` to `[0, 1]`
  have hsplit : ∫ s in Icc (-1 : ℝ) 1, f s =
      (∫ s in Icc (0 : ℝ) 1, f s) + (∫ s in Icc (0 : ℝ) 1, f (-s)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint_f.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1)))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint_f.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))))
    rw [← h1]
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ)) (f := f)
    simp only [neg_zero] at hneg
    rw [← hneg, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, add_comm]
  have hcomm_f : ∫ s in Icc (-1 : ℝ) 1, Real.log ‖gammaMinusPt κ y - gammaMinusPt κ s‖ * negDensity bins s = ∫ s in Icc (-1 : ℝ) 1, f s := setIntegral_congr_fun measurableSet_Icc fun s _ => mul_comm _ _
  rw [hcomm_f, hsplit]
  -- By conjugation symmetry `gammaMinusPt κ (-y) = conj (gammaMinusPt κ y)`, we can replace `y` with `|y|`!
  have hconj : ∀ a b : ℝ, ‖gammaMinusPt κ (-a) - gammaMinusPt κ (-b)‖ = ‖gammaMinusPt κ a - gammaMinusPt κ b‖ := by
    intro a b
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp [gammaMinusPt]; ring
  have hsame : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖ = Real.sqrt (1 + κ ^ 2) * abs (|y| - s) := by
    intro s hs
    have h1 : ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖ ^ 2 = (1 + κ ^ 2) * (|y| - s) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [gammaMinusPt, abs_of_nonneg hs.1, abs_abs]; ring
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h1, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hopp : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖gammaMinusPt κ |y| - gammaMinusPt κ (-s)‖ ^ 2 = D_conj κ |y| s := by
    intro s hs
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [gammaMinusPt, D_conj, abs_of_nonneg hs.1]
    ring
  have hpair_eq : (∫ s in Icc (0 : ℝ) 1, f s) + (∫ s in Icc (0 : ℝ) 1, f (-s)) =
      (1 / 2 : ℝ) * (∫ s in Icc (0 : ℝ) 1, posDensity bins s * Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖) +
      (1 / 2 : ℝ) * (∫ s in Icc (0 : ℝ) 1, posDensity bins s * Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ (-s)‖) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [f, negDensity, abs_of_nonneg hs.1]; ring
      · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [f, negDensity, abs_neg, abs_of_nonneg hs.1]; ring
    · rw [abs_of_nonpos hy, add_comm, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [f, negDensity, abs_neg, abs_of_nonneg hs.1]
        have := hconj (-y) s; rw [neg_neg] at this; rw [← this]; ring
      · refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        simp only [f, negDensity, abs_of_nonneg hs.1]
        have := hconj (-y) (-s); rw [neg_neg, neg_neg] at this; rw [← this]; ring
  rw [hpair_eq]
  -- Evaluate the two `[0, 1]` integrals using `integral_posDensity_mul`!
  have hint_same : IntegrableOn (fun s : ℝ => Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖) (Icc (0 : ℝ) 1) volume :=
    (integrableOn_contour_log_one (gammaMinusPt κ) (continuous_gammaMinusPt κ) (norm_gammaMinusPt_sub_ge κ) (-1) 1 (by norm_num) (gammaMinusPt κ |y|)).mono_set
      (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hint_opp : IntegrableOn (fun s : ℝ => Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ (-s)‖) (Icc (0 : ℝ) 1) volume := by
    have h := (integrableOn_contour_log_one (gammaMinusPt κ) (continuous_gammaMinusPt κ) (norm_gammaMinusPt_sub_ge κ) (-1) 1 (by norm_num) (gammaMinusPt κ |y|)).mono_set
      (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1))
    have hcomp := h.comp_neg
    have hpre : -Icc (-1 : ℝ) 0 = Icc (0 : ℝ) 1 := by
      ext s; simp only [Set.mem_neg, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre] at hcomp; exact hcomp
  rw [integral_posDensity_mul (neg_bins_toR hbins) hint_same,
    integral_posDensity_mul (neg_bins_toR hbins) hint_opp]
  -- Term 1: `(1/2) log(1 + κ^2) + posPotential bins |y|`
  have hterm1 : (bins.map fun bk => (toR bk.2.2 / (toR bk.2.1 - toR bk.1)) *
      ∫ s in toR bk.1..toR bk.2.1, Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖).sum =
      (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) * (bins.map fun bk => toR bk.2.2).sum + posPotential bins |y| := by
    unfold posPotential
    have hgen : ∀ l : List (ℤ × ℤ × ℤ),
        (∀ bk ∈ l, (0 : ℝ) ≤ toR bk.1 ∧ toR bk.1 < toR bk.2.1 ∧ toR bk.2.1 ≤ 1 ∧ 0 ≤ bk.2.2) →
        (l.map fun bk => (toR bk.2.2 / (toR bk.2.1 - toR bk.1)) *
          ∫ s in toR bk.1..toR bk.2.1, Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖).sum =
        (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) * (l.map fun bk => toR bk.2.2).sum +
          (l.map fun bk => toR bk.2.2 * U_seg (toR bk.1) (toR bk.2.1) |y|).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hhd := hl hd (List.mem_cons_self ..)
        rw [ih fun b h => hl b (List.mem_cons_of_mem _ h)]
        have hseg : ∫ s in toR hd.1..toR hd.2.1, Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖ =
            (toR hd.2.1 - toR hd.1) * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + U_seg (toR hd.1) (toR hd.2.1) |y|) := by
          have hcongr : ∫ s in toR hd.1..toR hd.2.1, Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ s‖ =
              ∫ s in toR hd.1..toR hd.2.1, ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + Real.log (abs (|y| - s))) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hae : ∀ᵐ s ∂volume, s ≠ |y| := by
              rw [ae_iff]; simpa using measure_singleton (μ := volume) |y|
            filter_upwards [hae] with s hsy hs
            rw [uIoc_of_le (le_of_lt hhd.2.1)] at hs
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hhd.1 (le_of_lt hs.1), le_trans hs.2 hhd.2.2.1⟩
            rw [hsame s hs01, Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
              (ne_of_gt (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsy)))), Real.log_sqrt (by positivity)]
            ring
          rw [hcongr]
          have hint_abs : IntervalIntegrable (fun s : ℝ => Real.log (abs (|y| - s))) volume (toR hd.1) (toR hd.2.1) := by
            have h := integrableOn_contour_log_one (fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal
              (fun s t => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]) (toR hd.1) (toR hd.2.1) (le_of_lt hhd.2.1) ((|y| : ℝ) : ℂ)
            refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hhd.2.1)).mpr ?_
            exact (h.mono_set Ioc_subset_Icc_self).congr_fun (fun s _ => by dsimp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]) measurableSet_Ioc
          have huseg := U_seg_eq_integral hhd.2.1 |y|
          have hda0 : toR hd.2.1 - toR hd.1 ≠ 0 := ne_of_gt (sub_pos.mpr hhd.2.1)
          have hint_eq : ∫ v in toR hd.1..toR hd.2.1, Real.log (abs (|y| - v)) = (toR hd.2.1 - toR hd.1) * U_seg (toR hd.1) (toR hd.2.1) |y| := by
            rw [← huseg]; field_simp [hda0]
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_abs,
            intervalIntegral.integral_const, smul_eq_mul, hint_eq]
          ring
        rw [hseg]
        have hda : toR hd.2.1 - toR hd.1 ≠ 0 := ne_of_gt (sub_pos.mpr hhd.2.1)
        field_simp [hda]; ring
    exact hgen bins (neg_bins_toR hbins)
  -- Term 2: `negConjPotential κ bins |y|`
  have hterm2 : (bins.map fun bk => (toR bk.2.2 / (toR bk.2.1 - toR bk.1)) *
      ∫ s in toR bk.1..toR bk.2.1, Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ (-s)‖).sum =
      negConjPotential κ bins |y| := by
    unfold negConjPotential U_conj_seg
    congr 1; refine List.map_congr_left fun bk hbk => ?_
    have hbk' := neg_bins_toR hbins bk hbk
    have hcongr : ∫ s in toR bk.1..toR bk.2.1, Real.log ‖gammaMinusPt κ |y| - gammaMinusPt κ (-s)‖ =
        ∫ s in toR bk.1..toR bk.2.1, (1 / 2 : ℝ) * Real.log (D_conj κ |y| s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (le_of_lt hbk'.2.1)] at hs
      have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hbk'.1 hs.1, le_trans hs.2 hbk'.2.2.1⟩
      have hsq := hopp s hs01
      have hlog : Real.log (‖gammaMinusPt κ |y| - gammaMinusPt κ (-s)‖ ^ 2) = Real.log (D_conj κ |y| s) :=
        congrArg Real.log hsq
      rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    rw [hcongr]; ring
  rw [hterm1, hterm2]
  unfold negPotential
  have him : (gammaMinusPt κ y).im = y := by simp [gammaMinusPt]
  rw [him]
  rw [sum_toR_map, hsum, show toR S = 1 by unfold toR S; norm_num]; ring

lemma nuNeg_log_lipschitz (κ : ℝ) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2) :
    ∃ C_ν : ℝ, 0 < C_ν ∧
      ∀ w w' : ℂ, ‖w - w'‖ ≤ 1 / 2 →
        |logPotential (nuNeg κ bins) w - logPotential (nuNeg κ bins) w'| ≤
          C_ν * ‖w - w'‖ * (1 + |Real.log ‖w - w'‖|) := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  obtain ⟨M, hM, hbd⟩ := posDensity_le_of hord
  obtain ⟨C_ν, hC_ν, hlip⟩ := lemma_6_2_gamma_minus κ (negDensity bins) (measurable_negDensity bins).aestronglyMeasurable
    (-1) 1 ((1 / 2 : ℝ) * M) (by norm_num) (by positivity)
    (fun s _ => negDensity_nonneg_of hord s) (fun s _ => by unfold negDensity; linarith [hbd |s|])
  refine ⟨C_ν, hC_ν, fun w w' hww' => ?_⟩
  have h1 := logPotential_map_withDensity_eq_contourLogPotential (gammaMinusPt κ)
    (continuous_gammaMinusPt κ) (negDensity bins) (measurable_negDensity bins) (-1) 1
    (fun s _ => negDensity_nonneg_of hord s) w
  have h2 := logPotential_map_withDensity_eq_contourLogPotential (gammaMinusPt κ)
    (continuous_gammaMinusPt κ) (negDensity bins) (measurable_negDensity bins) (-1) 1
    (fun s _ => negDensity_nonneg_of hord s) w'
  unfold nuNeg; rw [h1, h2]; exact hlip w w' hww'

lemma continuous_logPotential_nuNeg (κ : ℝ) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2) :
    Continuous (logPotential (nuNeg κ bins)) := by
  obtain ⟨C_ν, hC_ν, hlip⟩ := nuNeg_log_lipschitz κ hbins
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  have htend : Tendsto (fun r : ℝ => C_ν * r * (1 + |Real.log r|)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    have h1 : Tendsto (fun r : ℝ => C_ν * r - C_ν * (r * Real.log r)) (𝓝[>] 0) (𝓝 (C_ν * 0 - C_ν * 0)) :=
      (((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))).sub (hmul.const_mul C_ν)
    simp only [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hr.1) (by linarith [hr.2]))]; ring
  obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  refine ⟨min δ (1 / 2), lt_min hδ0 (by norm_num), fun w' hw' => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hw'
  by_cases hww' : w' = w
  · subst hww'; simp [hε]
  · have hpos : 0 < ‖w' - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hww')
    have hle1 : ‖w' - w‖ ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hw' (min_le_right _ _))
    have hltδ : ‖w' - w‖ < δ := lt_of_lt_of_le hw' (min_le_left _ _)
    have h1 := hlip w' w hle1
    have h2 := hδ (mem_Ioi.mpr hpos) (by simpa [Real.dist_eq, abs_of_pos hpos] using hltδ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith

lemma nuNeg_integrable_prod {κ : ℝ} (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) ((nuNeg κ bins).prod (nuNeg κ bins)) := by
  haveI : IsProbabilityMeasure (nuNeg κ bins) := ⟨nuNeg_univ κ hbins hsum⟩
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) ((nuNeg κ bins).prod (nuNeg κ bins)) :=
    (Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun w => nuNeg_pot_integrable κ hbins w, ?_⟩
  obtain ⟨B_low, hB_low⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (continuous_logPotential_nuNeg κ hbins).continuousOn
  have hbd : ∀ w ∈ Metric.closedBall (0 : ℂ) 2,
      ∫ v, ‖Real.log ‖w - v‖‖ ∂(nuNeg κ bins) ≤ 2 * Real.log 4 + B_low := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hae : ∀ᵐ v ∂(nuNeg κ bins), v ∈ Metric.closedBall (0 : ℂ) 2 := by rw [ae_iff]; exact nuNeg_supp hκ0 hκhalf bins
    have hle_ae : ∀ᵐ v ∂(nuNeg κ bins), ‖Real.log ‖w - v‖‖ ≤ 2 * Real.log 4 - Real.log ‖w - v‖ := by
      filter_upwards [hae] with v hv
      rw [Real.norm_eq_abs]
      have hv_norm : ‖v‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
      have hwv : ‖w - v‖ ≤ 4 := le_trans (norm_sub_le w v) (by linarith)
      have h1 : Real.log ‖w - v‖ ≤ Real.log 4 := by
        by_cases h0 : ‖w - v‖ = 0
        · rw [h0, Real.log_zero]; exact Real.log_nonneg (by norm_num)
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hwv
      rcases le_total 0 (Real.log ‖w - v‖) with hnn | hnp
      · rw [abs_of_nonneg hnn]; linarith
      · rw [abs_of_nonpos hnp]; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hsub_int : Integrable (fun v : ℂ => 2 * Real.log 4 - Real.log ‖w - v‖) (nuNeg κ bins) :=
      (integrable_const _).sub (nuNeg_pot_integrable κ hbins w)
    have hstep := integral_mono_ae (nuNeg_pot_integrable κ hbins w).norm hsub_int hle_ae
    rw [integral_sub (integrable_const _) (nuNeg_pot_integrable κ hbins w), integral_const, probReal_univ, one_smul] at hstep
    have hpot_eq : ∫ v, Real.log ‖w - v‖ ∂(nuNeg κ bins) = logPotential (nuNeg κ bins) w := rfl
    rw [hpot_eq] at hstep
    have hlow : -B_low ≤ logPotential (nuNeg κ bins) w := by
      have := hB_low w hw; rw [Real.norm_eq_abs] at this; linarith [(abs_le.mp this).1]
    linarith
  refine (integrable_const (2 * Real.log 4 + B_low)).mono' (hmeas.norm.integral_prod_right') ?_
  filter_upwards [show ∀ᵐ w ∂(nuNeg κ bins), w ∈ Metric.closedBall (0 : ℂ) 2 by
    rw [ae_iff]; exact nuNeg_supp hκ0 hκhalf bins] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hbd w hw

/-- Exact identity `logEnergy (nuNeg κ bins) = negEnergy κ bins`. -/
lemma logEnergy_nuNeg {κ : ℝ} (hκ0 : 0 ≤ κ) (hκhalf : κ ≤ 1 / 2) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) :
    logEnergy (nuNeg κ bins) = negEnergy κ bins := by
  have hord : ∀ bk ∈ bins, bk.1 < bk.2.1 ∧ 0 ≤ bk.2.2 := fun bk hbk => ⟨(hbins bk hbk).2.1, (hbins bk hbk).2.2.2⟩
  haveI : IsProbabilityMeasure (nuNeg κ bins) := ⟨nuNeg_univ κ hbins hsum⟩
  have hint := nuNeg_integrable_prod hκ0 hκhalf hbins hsum
  unfold logEnergy logMutualEnergy
  rw [MeasureTheory.integral_prod _ hint]
  have hmeas_pot : AEStronglyMeasurable (fun w : ℂ => ∫ v, Real.log ‖w - v‖ ∂(nuNeg κ bins)) (nuNeg κ bins) :=
    hint.integral_prod_left.aestronglyMeasurable
  have hmap_eq : ∫ w, (∫ v, Real.log ‖w - v‖ ∂(nuNeg κ bins)) ∂(nuNeg κ bins) =
      ∫ s in Icc (-1 : ℝ) 1, (ENNReal.ofReal (negDensity bins s)).toReal • ∫ v, Real.log ‖gammaMinusPt κ s - v‖ ∂(nuNeg κ bins) := by
    conv_lhs => arg 1; unfold nuNeg
    rw [integral_map (continuous_gammaMinusPt κ).measurable.aemeasurable hmeas_pot,
      integral_withDensity_eq_integral_toReal_smul (measurable_negDensity bins).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [hmap_eq]
  have hrew : ∫ s in Icc (-1 : ℝ) 1,
      (ENNReal.ofReal (negDensity bins s)).toReal • ∫ v, Real.log ‖gammaMinusPt κ s - v‖ ∂(nuNeg κ bins) =
      ∫ s in Icc (-1 : ℝ) 1, negDensity bins s * negPotential κ bins (gammaMinusPt κ s) := by
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    rw [ENNReal.toReal_ofReal (negDensity_nonneg_of hord s), smul_eq_mul]
    congr 1; exact logPotential_nuNeg hbins hsum s
  rw [hrew]
  -- Continuity of `s ↦ negPotential κ bins (gammaMinusPt κ s)` follows from `continuous_logPotential_nuNeg`!
  have hcont_np : Continuous (fun s : ℝ => negPotential κ bins (gammaMinusPt κ s)) := by
    have heq : (fun s : ℝ => negPotential κ bins (gammaMinusPt κ s)) =
        fun s => logPotential (nuNeg κ bins) (gammaMinusPt κ s) := by
      ext s; exact (logPotential_nuNeg hbins hsum s).symm
    rw [heq]; exact (continuous_logPotential_nuNeg κ hbins).comp (continuous_gammaMinusPt κ)
  -- By evenness of both `negDensity` and `negPotential ∘ gammaMinusPt`, `∫_{-1}^1 = ∫_0^1 posDensity * negPotential`
  have hint_prod : IntegrableOn (fun s : ℝ => negDensity bins s * negPotential κ bins (gammaMinusPt κ s)) (Icc (-1 : ℝ) 1) volume := by
    obtain ⟨M, _, hbd⟩ := posDensity_le_of hord
    refine (hcont_np.continuousOn.integrableOn_Icc.norm.const_mul ((1 / 2 : ℝ) * M)).mono'
      ((measurable_negDensity bins).mul hcont_np.measurable).aestronglyMeasurable
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negDensity_nonneg_of hord s)]
        exact mul_le_mul_of_nonneg_right (by unfold negDensity; linarith [hbd |s|]) (abs_nonneg _))
  have heven : ∫ s in Icc (-1 : ℝ) 1, negDensity bins s * negPotential κ bins (gammaMinusPt κ s) =
      ∫ s in Icc (0 : ℝ) 1, posDensity bins s * negPotential κ bins (gammaMinusPt κ s) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint_prod.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1)))))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
        (hint_prod.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))))
    rw [← hsplit]
    have hneg_part : ∫ s in (-1 : ℝ)..(0 : ℝ), negDensity bins s * negPotential κ bins (gammaMinusPt κ s) =
        ∫ s in (0 : ℝ)..(1 : ℝ), negDensity bins s * negPotential κ bins (gammaMinusPt κ s) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun s => negDensity bins s * negPotential κ bins (gammaMinusPt κ s))
      simp only [neg_zero] at h; rw [← h]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp [negDensity, negPotential, gammaMinusPt]
    rw [hneg_part, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
    have h2 := (integral_add (hint_prod.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))
      (hint_prod.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0)))).symm
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    unfold negDensity; rw [abs_of_nonneg hs.1]; ring
  rw [heven, integral_posDensity_mul (neg_bins_toR hbins) hcont_np.continuousOn.integrableOn_Icc]
  -- Expand each bin integral of `negPotential κ bins (gammaMinusPt κ s)` on `[toR b1.1, toR b1.2.1] ⊆ [0, 1]`
  have hcont_conj : ContinuousOn (negConjPotential κ bins) (Ici (0 : ℝ)) := by
    have hc : Continuous (fun y : ℝ => 2 * negPotential κ bins (gammaMinusPt κ y) - (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) - posPotential bins |y|) :=
      ((continuous_const.mul hcont_np).sub continuous_const).sub ((continuous_posPotential bins).comp continuous_abs)
    refine hc.continuousOn.congr fun y hy => ?_
    unfold negPotential; simp only [gammaMinusPt_im, abs_of_nonneg (mem_Ici.mp hy)]; ring
  have hbin_split : ∀ b1 ∈ bins,
      (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) *
        ∫ s in toR b1.1..toR b1.2.1, negPotential κ bins (gammaMinusPt κ s) =
      (1 / 2 : ℝ) * (toR b1.2.2 * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) +
        (bins.map fun b2 => posBinMutualEnergy b1 b2).sum +
        toR b1.2.2 * ((1 / (toR b1.2.1 - toR b1.1)) *
          ∫ y in toR b1.1..toR b1.2.1, negConjPotential κ bins y)) := by
    intro b1 hb1
    have hb1' := neg_bins_toR hbins b1 hb1
    have had1 : toR b1.1 < toR b1.2.1 := hb1'.2.1
    have hcongr : ∫ s in toR b1.1..toR b1.2.1, negPotential κ bins (gammaMinusPt κ s) =
        ∫ s in toR b1.1..toR b1.2.1,
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + posPotential bins s + negConjPotential κ bins s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (le_of_lt had1)] at hs
      have hs0 : 0 ≤ s := le_trans hb1'.1 hs.1
      unfold negPotential; simp only [gammaMinusPt_im, abs_of_nonneg hs0]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hc_pos : IntervalIntegrable (posPotential bins) volume (toR b1.1) (toR b1.2.1) :=
      (continuous_posPotential bins).intervalIntegrable _ _
    have hc_conj : IntervalIntegrable (negConjPotential κ bins) volume (toR b1.1) (toR b1.2.1) :=
      (hcont_conj.mono (by rw [uIcc_of_le (le_of_lt had1)]; exact fun s hs => mem_Ici.mpr (le_trans hb1'.1 hs.1))).intervalIntegrable
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add hc_pos) hc_conj,
      intervalIntegral.integral_add intervalIntegrable_const hc_pos,
      intervalIntegral.integral_const, smul_eq_mul]
    have hpos_inner : (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) *
        ∫ s in toR b1.1..toR b1.2.1, posPotential bins s =
        (bins.map fun b2 => posBinMutualEnergy b1 b2).sum := by
      have hgen : ∀ l₂ : List (ℤ × ℤ × ℤ), (∀ b2 ∈ l₂, toR b2.1 < toR b2.2.1) →
          (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) *
            ∫ s in toR b1.1..toR b1.2.1, posPotential l₂ s =
          (l₂.map fun b2 => posBinMutualEnergy b1 b2).sum := by
        intro l₂ hl₂; induction l₂ with
        | nil => simp [posPotential]
        | cons b2 tl2 ih2 =>
          simp only [posPotential, List.map_cons, List.sum_cons]
          have had2 := hl₂ b2 (List.mem_cons_self ..)
          have hc1 : IntervalIntegrable (fun s => toR b2.2.2 * U_seg (toR b2.1) (toR b2.2.1) s) volume (toR b1.1) (toR b1.2.1) :=
            (continuous_const.mul (continuous_U_seg _ _)).intervalIntegrable _ _
          have hc2 : IntervalIntegrable (posPotential tl2) volume (toR b1.1) (toR b1.2.1) :=
            (continuous_posPotential tl2).intervalIntegrable _ _
          change (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) * ∫ s in toR b1.1..toR b1.2.1, (toR b2.2.2 * U_seg (toR b2.1) (toR b2.2.1) s + posPotential tl2 s) = _
          rw [intervalIntegral.integral_add hc1 hc2, mul_add, ih2 (fun b h => hl₂ b (List.mem_cons_of_mem _ h))]
          congr 1
          rw [intervalIntegral.integral_const_mul]
          unfold posBinMutualEnergy
          have hm := mutual_energy_eq had1 had2
          have hda1 : toR b1.2.1 - toR b1.1 ≠ 0 := ne_of_gt (sub_pos.mpr had1)
          have hda2 : toR b2.2.1 - toR b2.1 ≠ 0 := ne_of_gt (sub_pos.mpr had2)
          field_simp [hda1, hda2] at hm ⊢
          linear_combination toR b1.2.2 * toR b2.2.2 * hm
      exact hgen bins fun b2 hb2 => (neg_bins_toR hbins b2 hb2).2.1
    have hda : toR b1.2.1 - toR b1.1 ≠ 0 := ne_of_gt (sub_pos.mpr had1)
    have h1 : (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) *
        ((1 / 2 : ℝ) * ((toR b1.2.1 - toR b1.1) * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) +
          (∫ s in toR b1.1..toR b1.2.1, posPotential bins s) +
          ∫ s in toR b1.1..toR b1.2.1, negConjPotential κ bins s)) =
        (1 / 2 : ℝ) * (toR b1.2.2 * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) +
          (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) * (∫ s in toR b1.1..toR b1.2.1, posPotential bins s) +
          toR b1.2.2 * ((1 / (toR b1.2.1 - toR b1.1)) *
            ∫ y in toR b1.1..toR b1.2.1, negConjPotential κ bins y)) := by
      field_simp [hda]
    rw [h1, hpos_inner]
  have hsum_map : (bins.map fun b1 => (toR b1.2.2 / (toR b1.2.1 - toR b1.1)) *
      ∫ s in toR b1.1..toR b1.2.1, negPotential κ bins (gammaMinusPt κ s)).sum =
      (1 / 2 : ℝ) * ((bins.map fun b1 => toR b1.2.2).sum * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) +
        posEnergy bins + negConjEnergy κ bins) := by
    rw [List.map_congr_left hbin_split]
    unfold posEnergy negConjEnergy
    have hlin : ∀ l : List (ℤ × ℤ × ℤ),
        (l.map fun b1 => (1 / 2 : ℝ) * (toR b1.2.2 * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) +
          (bins.map fun b2 => posBinMutualEnergy b1 b2).sum +
          toR b1.2.2 * ((1 / (toR b1.2.1 - toR b1.1)) *
            ∫ y in toR b1.1..toR b1.2.1, negConjPotential κ bins y))).sum =
        (1 / 2 : ℝ) * ((l.map fun b1 => toR b1.2.2).sum * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) +
          (l.map fun b1 => (bins.map fun b2 => posBinMutualEnergy b1 b2).sum).sum +
          (l.map fun b1 => toR b1.2.2 * ((1 / (toR b1.2.1 - toR b1.1)) *
            ∫ y in toR b1.1..toR b1.2.1, negConjPotential κ bins y)).sum) := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    exact hlin bins
  rw [hsum_map, sum_toR_map, hsum, show toR S = 1 by unfold toR S; norm_num]
  unfold negEnergy; ring

end LinearIndependenceLog2Pi2

