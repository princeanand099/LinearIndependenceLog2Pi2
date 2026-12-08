import LinearIndependenceLog2Pi2.RectResidue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 2 (Part B): Bent-Contour Integral Representations (Proposition 2.4)

Formalizes Proposition 2.4 of *The Linear Independence of `1`, `log 2`, and `π²`*:
* `prop_2_4_contour_pos`: For `z ≥ 3` and `a + b log(1 - 1/z) + d dilog(1/z) = 0`,
  `Lq q z a b d P` equals the hairpin integral along `γ_+`, packaged on `Fin 3 × ℝ`
  for direct application of `heine_det_norm_le`.
* `prop_2_4_contour_neg`: For `z ≤ -1` (including `z = -1`) and `a + b log(1 - 1/z) + d dilog(1/z) = 0`,
  `Lq q z a b d P` equals the bent-contour integral along `γ_-`, packaged on `ℝ`
  for direct application of `heine_det_norm_le`.
-/

set_option maxHeartbeats 1200000

namespace LinearIndependenceLog2Pi2

open scoped BigOperators Topology
open Complex Polynomial MeasureTheory Filter Set

/-! ### Part 1: Definitions of Contours, Weights, and Polynomial Growth Bounds -/

/-- Base real coordinate `x₀ = B + 1/2` of the contours `γ_+` and `γ_-`. -/
noncomputable def x0 (q : ℕ) : ℝ := (paramB q : ℝ) + 1 / 2

/-- Positive-regime contour weight `W_q^+(t)` (with general real parameter `w > 1`). -/
noncomputable def WposW (q : ℕ) (b d : ℤ) (w : ℝ) (t : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * I)) * RqC q t * Complex.exp (-t * (Real.log w : ℂ)) *
    ((-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
        ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)) -
      (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2))

/-- Negative-regime contour weight `W_q^-(t)` (with general real parameter `x ≥ 1`). -/
noncomputable def WnegX (q : ℕ) (b d : ℤ) (x : ℝ) (t : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * I)) * RqC q t * Complex.exp (-t * (Real.log x : ℂ)) *
    ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
    ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
      (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))

/-- Hairpin contour integral `∫_{γ_+} F(t) dt` (positively oriented around `[B+1, ∞)`). -/
noncomputable def hairpinInt (q : ℕ) (F : ℂ → ℂ) : ℂ :=
  (∫ x in Ioi (x0 q), F ((x : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I)) -
  (∫ x in Ioi (x0 q), F ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)) -
  I * (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + (y : ℂ) * I))

/-- Bent contour point `x₀ + κ|y| + iy`. -/
noncomputable def gammaNegPt (q : ℕ) (κ y : ℝ) : ℂ :=
  ((x0 q + κ * |y| : ℝ) : ℂ) + (y : ℂ) * I

/-- Bent contour tangent derivative (oriented from `+∞` down to `-∞`). -/
noncomputable def gammaNegDeriv (κ y : ℝ) : ℂ :=
  -(if 0 ≤ y then (κ : ℂ) + I else -(κ : ℂ) + I)

/-- Bent contour integral `∫_{γ_-} F(t) dt` (positively oriented around `[B+1, ∞)`). -/
noncomputable def bentInt (q : ℕ) (κ : ℝ) (F : ℂ → ℂ) : ℂ :=
  ∫ y : ℝ, F (gammaNegPt q κ y) * gammaNegDeriv κ y

/-- Polynomial bound for `‖evalC P t‖`. -/
lemma norm_evalC_le (P : Polynomial ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖evalC P t‖ ≤ C * (1 + ‖t‖) ^ P.natDegree := by
  refine ⟨∑ r ∈ Finset.range (P.natDegree + 1), ‖(P.coeff r : ℂ)‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
  rw [evalC_eq_sum]
  calc ‖∑ r ∈ Finset.range (P.natDegree + 1), (P.coeff r : ℂ) * t ^ r‖
      ≤ ∑ r ∈ Finset.range (P.natDegree + 1), ‖(P.coeff r : ℂ) * t ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (P.natDegree + 1), ‖(P.coeff r : ℂ)‖ * (1 + ‖t‖) ^ P.natDegree := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [norm_mul, norm_pow]
        have hr_le : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : ‖t‖ ^ r ≤ (1 + ‖t‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) (by linarith) r
        have h2 : (1 + ‖t‖) ^ r ≤ (1 + ‖t‖) ^ P.natDegree :=
          pow_le_pow_right₀ (by linarith [norm_nonneg t]) hr_le
        exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (norm_nonneg _)
    _ = (∑ r ∈ Finset.range (P.natDegree + 1), ‖(P.coeff r : ℂ)‖) * (1 + ‖t‖) ^ P.natDegree := by
        rw [Finset.sum_mul]

/-- Polynomial bound for `‖evalC P t * RqC q t‖` on `{Re t ≥ 1/4}`. -/
lemma norm_mul_RqC_le (q : ℕ) (P : Polynomial ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, (1 / 4 : ℝ) ≤ t.re →
      ‖evalC P t * RqC q t‖ ≤ C * (1 + ‖t‖) ^ (quotPoly q P).natDegree := by
  obtain ⟨C1, hC1, hQ⟩ := norm_evalC_le (quotPoly q P)
  set C2 : ℝ := 4 * ∑ k ∈ Finset.range (paramA q + 1),
    ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)‖
  have hC2 : 0 ≤ C2 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C1 + C2, by linarith, fun t ht => ?_⟩
  have hne : ∀ k ∈ Finset.range (paramA q + 1), t + (k : ℂ) ≠ 0 := fun k _ h0 => by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [partial_frac_RqC q P hne]
  have hpow_ge : (1 : ℝ) ≤ (1 + ‖t‖) ^ (quotPoly q P).natDegree :=
    one_le_pow₀ (by linarith [norm_nonneg t])
  calc ‖evalC (quotPoly q P) t + ∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ))‖
      ≤ ‖evalC (quotPoly q P) t‖ +
          ∑ k ∈ Finset.range (paramA q + 1),
            ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ))‖ :=
        le_trans (norm_add_le _ _) (add_le_add (le_refl _) (norm_sum_le _ _))
    _ ≤ C1 * (1 + ‖t‖) ^ (quotPoly q P).natDegree + C2 := by
        refine add_le_add (hQ t) ?_
        unfold C2; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_div]
        have hden : (1 / 4 : ℝ) ≤ ‖t + (k : ℂ)‖ := by
          calc (1 / 4 : ℝ) ≤ t.re + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
            _ = (t + (k : ℂ)).re := by simp
            _ ≤ |(t + (k : ℂ)).re| := le_abs_self _
            _ ≤ ‖t + (k : ℂ)‖ := Complex.abs_re_le_norm _
        have h1 : ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)‖ / ‖t + (k : ℂ)‖ ≤
            ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)‖ / (1 / 4) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
        linarith
    _ ≤ (C1 + C2) * (1 + ‖t‖) ^ (quotPoly q P).natDegree := by nlinarith

/-- Polynomial bound for `‖deriv (evalC P * RqC q) t‖` on `{Re t ≥ 1/4}`. -/
lemma norm_deriv_mul_RqC_le (q : ℕ) (P : Polynomial ℚ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, (1 / 4 : ℝ) ≤ t.re →
      ‖deriv (fun z => evalC P z * RqC q z) t‖ ≤ C * (1 + ‖t‖) ^ (quotPoly q P).natDegree := by
  obtain ⟨C1, hC1, hQ⟩ := norm_evalC_le (quotPoly q P).derivative
  set C2 : ℝ := 16 * ∑ k ∈ Finset.range (paramA q + 1),
    ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)‖
  have hC2 : 0 ≤ C2 := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨C1 + C2, by linarith, fun t ht => ?_⟩
  have hne : ∀ k ∈ Finset.range (paramA q + 1), t + (k : ℂ) ≠ 0 := fun k _ h0 => by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [(hasDerivAt_mul_RqC q P hne).deriv]
  have hpow_ge : (1 : ℝ) ≤ (1 + ‖t‖) ^ (quotPoly q P).natDegree :=
    one_le_pow₀ (by linarith [norm_nonneg t])
  have hdeg : (quotPoly q P).derivative.natDegree ≤ (quotPoly q P).natDegree :=
    le_trans (Polynomial.natDegree_derivative_le _) (Nat.sub_le _ _)
  have hpow_le : (1 + ‖t‖) ^ (quotPoly q P).derivative.natDegree ≤ (1 + ‖t‖) ^ (quotPoly q P).natDegree :=
    pow_le_pow_right₀ (by linarith [norm_nonneg t]) hdeg
  calc ‖evalC (quotPoly q P).derivative t - ∑ k ∈ Finset.range (paramA q + 1),
          (cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ)) ^ 2‖
      ≤ ‖evalC (quotPoly q P).derivative t‖ +
          ∑ k ∈ Finset.range (paramA q + 1),
            ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ) / (t + (k : ℂ)) ^ 2‖ :=
        le_trans (norm_sub_le _ _) (add_le_add (le_refl _) (norm_sum_le _ _))
    _ ≤ C1 * (1 + ‖t‖) ^ (quotPoly q P).natDegree + C2 := by
        refine add_le_add (le_trans (hQ t) (mul_le_mul_of_nonneg_left hpow_le hC1)) ?_
        unfold C2; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_div, norm_pow]
        have hden : (1 / 16 : ℝ) ≤ ‖t + (k : ℂ)‖ ^ 2 := by
          have h1 : (1 / 4 : ℝ) ≤ ‖t + (k : ℂ)‖ := by
            calc (1 / 4 : ℝ) ≤ t.re + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
              _ = (t + (k : ℂ)).re := by simp
              _ ≤ |(t + (k : ℂ)).re| := le_abs_self _
              _ ≤ ‖t + (k : ℂ)‖ := Complex.abs_re_le_norm _
          nlinarith
        have h1 : ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)‖ / ‖t + (k : ℂ)‖ ^ 2 ≤
            ‖(cCoeff q k : ℂ) * ((P.eval (-(k : ℚ)) : ℚ) : ℂ)‖ / (1 / 16) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
        linarith
    _ ≤ (C1 + C2) * (1 + ‖t‖) ^ (quotPoly q P).natDegree := by nlinarith

/-- Elementary integrability: `(1 + |x|)^D * exp(-α * x)` is integrable on `Ioi a` for `α > 0`. -/
lemma integrableOn_poly_exp_Ioi (D : ℕ) {α : ℝ} (hα : 0 < α) (a : ℝ) :
    IntegrableOn (fun x : ℝ => (1 + |x|) ^ D * Real.exp (-(α * x))) (Ioi a) volume := by
  have htend : Tendsto (fun x : ℝ => (1 + |x|) ^ D * Real.exp (-(α / 2 * x))) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
    have h2 : Tendsto (fun x : ℝ => (α / 2 * (1 + x)) ^ D * Real.exp (-(α / 2 * (1 + x)))) atTop (nhds 0) :=
      h1.comp ((tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop (by positivity))
    have h3 : Tendsto (fun x : ℝ => (1 + x) ^ D * Real.exp (-(α / 2 * x))) atTop (nhds 0) := by
      have hscale : (α / 2) ^ D * Real.exp (-(α / 2)) ≠ 0 := by positivity
      have h4 := h2.const_mul (((α / 2) ^ D * Real.exp (-(α / 2)))⁻¹)
      rw [mul_zero] at h4
      refine h4.congr fun x => ?_
      rw [mul_pow, show -(α / 2 * (1 + x)) = -(α / 2) + -(α / 2 * x) by ring, Real.exp_add]
      field_simp [hscale]
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [abs_of_nonneg hx]
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  set M0 : ℝ := max a M
  have hsplit : Ioi a = Ioc a M0 ∪ Ioi M0 := (Ioc_union_Ioi_eq_Ioi (le_max_left a M)).symm
  rw [hsplit, integrableOn_union]
  constructor
  · exact ((continuous_const.add continuous_abs).pow D |>.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-(α / 2 * x))) (Ioi M0) volume := by
      have h := integrableOn_exp_mul_Ioi (a := -(α / 2)) (by linarith) M0
      simpa [neg_mul] using h
    refine hint_exp.mono'
      (((continuous_const.add continuous_abs).pow D |>.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxM : M ≤ x := le_trans (le_max_right a M) (le_of_lt hx)
    have hlt := le_of_lt (hM x hxM)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsplit_e : Real.exp (-(α * x)) = Real.exp (-(α / 2 * x)) * Real.exp (-(α / 2 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_e, ← mul_assoc]
    exact mul_le_of_le_one_left (le_of_lt (Real.exp_pos _)) hlt

/-- Elementary integrability: `(1 + |y|)^D * exp(-α * |y|)` is integrable on `ℝ` for `α > 0`. -/
lemma integrable_poly_exp_abs (D : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : ℝ => (1 + |y|) ^ D * Real.exp (-(α * |y|))) volume := by
  have hpos : IntegrableOn (fun y : ℝ => (1 + |y|) ^ D * Real.exp (-(α * |y|))) (Ioi 0) volume := by
    refine (integrableOn_poly_exp_Ioi D hα 0).congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.mp hy)]
  have hneg : IntegrableOn (fun y : ℝ => (1 + |y|) ^ D * Real.exp (-(α * |y|))) (Iio 0) volume := by
    have hcomp := (integrableOn_poly_exp_Ioi D hα 0).comp_neg
    have hpre : -Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext y; simp [Set.mem_neg]
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun y hy => ?_) measurableSet_Iio
    simp only [Function.comp_apply, abs_neg, abs_of_neg (mem_Iio.mp hy)]
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = (Ioi 0 ∪ Iio 0) ∪ {0} := by
    ext y; simp only [mem_univ, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, true_iff]; rcases lt_trichotomy y 0 with h | h | h <;> simp [h]
  rw [huniv, integrableOn_union]
  refine ⟨hpos.union hneg, ?_⟩
  show Integrable _ (volume.restrict {0})
  rw [Measure.restrict_eq_zero.mpr (by simp)]; exact integrable_zero_measure

lemma norm_exp_neg_mul_log {w : ℝ} (t : ℂ) :
    ‖Complex.exp (-t * (Real.log w : ℂ))‖ = Real.exp (-(t.re * Real.log w)) := by
  rw [Complex.norm_exp]
  simp [mul_re]

lemma exp_neg_nat_mul_log {w : ℝ} (hw : 0 < w) (k : ℕ) :
    Complex.exp (-((k : ℕ) : ℂ) * (Real.log w : ℂ)) = (w : ℂ) ^ (-(k : ℤ)) := by
  rw [show -((k : ℕ) : ℂ) * (Real.log w : ℂ) = (((Real.log w * -(k : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hw, Real.rpow_neg (le_of_lt hw),
    Real.rpow_natCast, zpow_neg, zpow_natCast]
  push_cast; rfl

private lemma intervalIntegrable_rect_bdry {f : ℂ → ℂ} {k h : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f ((Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h) \ {(k : ℂ)})) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-h : ℝ) : ℂ) * I)) volume (k - 1 / 2) (k + 1 / 2) ∧
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (h : ℂ) * I)) volume (k - 1 / 2) (k + 1 / 2) ∧
    IntervalIntegrable (fun y : ℝ => f (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) volume (-h) h ∧
    IntervalIntegrable (fun y : ℝ => f (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) volume (-h) h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable (hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_)
    intro x hx; rw [uIcc_of_le (by linarith)] at hx
    refine ⟨⟨by simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; exact hx, by simp [mem_Icc]; linarith⟩,
            fun h0 => by simp only [mem_singleton_iff] at h0; have := congrArg Complex.im h0; simp at this; linarith⟩
  · refine ContinuousOn.intervalIntegrable (hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_)
    intro x hx; rw [uIcc_of_le (by linarith)] at hx
    refine ⟨⟨by simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]; exact hx, by simp [mem_Icc]; linarith⟩,
            fun h0 => by simp only [mem_singleton_iff] at h0; have := congrArg Complex.im h0; simp at this; linarith⟩
  · refine ContinuousOn.intervalIntegrable (hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_)
    intro y hy; rw [uIcc_of_le (by linarith)] at hy
    refine ⟨⟨by simp [mem_Icc]; linarith, by simp [mem_Icc]; exact hy⟩,
            fun h0 => by simp only [mem_singleton_iff] at h0; have := congrArg Complex.re h0; simp at this⟩
  · refine ContinuousOn.intervalIntegrable (hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_)
    intro y hy; rw [uIcc_of_le (by linarith)] at hy
    refine ⟨⟨by simp [mem_Icc]; linarith, by simp [mem_Icc]; exact hy⟩,
            fun h0 => by simp only [mem_singleton_iff] at h0; have := congrArg Complex.re h0; simp at this⟩

private lemma hasDerivAt_mul_RqC_exp {q : ℕ} {P : Polynomial ℚ} {w : ℝ} {t : ℂ} (ht : 0 < t.re) :
    HasDerivAt (fun z => evalC P z * RqC q z * Complex.exp (-z * (Real.log w : ℂ)))
      ((deriv (fun z => evalC P z * RqC q z) t - (Real.log w : ℂ) * (evalC P t * RqC q t)) *
        Complex.exp (-t * (Real.log w : ℂ))) t := by
  have hne : ∀ k ∈ Finset.range (paramA q + 1), t + (k : ℂ) ≠ 0 := fun k _ h0 => by
    have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hd1 := hasDerivAt_mul_RqC q P hne
  have hd1' : HasDerivAt (fun z => evalC P z * RqC q z) (deriv (fun z => evalC P z * RqC q z) t) t := by
    rw [hd1.deriv]; exact hd1
  have hd_lin : HasDerivAt (fun z : ℂ => -z * (Real.log w : ℂ)) (-(Real.log w : ℂ)) t := by
    simpa using (hasDerivAt_id t).neg.mul_const (Real.log w : ℂ)
  have hd2 : HasDerivAt (fun z : ℂ => Complex.exp (-z * (Real.log w : ℂ)))
      (Complex.exp (-t * (Real.log w : ℂ)) * (-(Real.log w : ℂ))) t := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-t * (Real.log w : ℂ))).comp t hd_lin
  convert hd1'.mul hd2 using 1
  ring

/-! ### Part 2: Hairpin Contour Representation for `WposW` and `WnegX` (`|w| > 1`) -/

/-- Integrability of `evalC P * WposW` along the horizontal legs `Im t = ±1/2`, `Re t ≥ x0 q`. -/
lemma integrableOn_WposW_horiz (q : ℕ) (b d : ℤ) {w : ℝ} (hw : 1 < w) (P : Polynomial ℚ)
    {y : ℝ} (hy : |y| = 1 / 2) :
    IntegrableOn (fun x : ℝ => evalC P ((x : ℂ) + (y : ℂ) * I) * WposW q b d w ((x : ℂ) + (y : ℂ) * I))
      (Ioi (x0 q)) volume := by
  have hlogw : 0 < Real.log w := Real.log_pos hw
  obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
  set D := (quotPoly q P).natDegree
  set K : ℝ := (1 / (2 * Real.pi)) * CP * ((|((b : ℝ))| + |((d : ℝ))| * Real.log w) * (Real.pi * 2) +
    |((d : ℝ))| * Real.pi ^ 2) * (2 : ℝ) ^ D
  have hint_dom : IntegrableOn (fun x : ℝ => K * ((1 + |x|) ^ D * Real.exp (-(Real.log w * x))))
      (Ioi (x0 q)) volume :=
    (integrableOn_poly_exp_Ioi D hlogw (x0 q)).const_mul K
  have hcont : ContinuousOn (fun x : ℝ => evalC P ((x : ℂ) + (y : ℂ) * I) * WposW q b d w ((x : ℂ) + (y : ℂ) * I))
      (Ioi (x0 q)) := by
    intro x hx
    have hx0 : (0 : ℝ) < ((x : ℂ) + (y : ℂ) * I).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      have : (1 / 2 : ℝ) ≤ x0 q := by unfold x0; linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
      linarith [mem_Ioi.mp hx]
    have hsn : Complex.sin ((Real.pi : ℂ) * ((x : ℂ) + (y : ℂ) * I)) ≠ 0 := by
      have hge := (trig_bounds_gamma_plus_horiz (x := x) hy).1
      exact fun h0 => by rw [h0, norm_zero] at hge; linarith
    have hne : ∀ k ∈ Finset.range (paramA q + 1), ((x : ℂ) + (y : ℂ) * I) + (k : ℂ) ≠ 0 := fun k _ h0 => by
      have hre := congrArg Complex.re h0; simp at hre hx0; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : ContinuousAt (fun z : ℂ => evalC P z * RqC q z) ((x : ℂ) + (y : ℂ) * I) :=
      (hasDerivAt_mul_RqC q P hne).continuousAt
    have h2 : ContinuousAt (fun z : ℂ => (1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-z * (Real.log w : ℂ)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)) -
          (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * z) ^ 2))) ((x : ℂ) + (y : ℂ) * I) := by
      refine (continuousAt_const.mul (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt).mul ?_
      refine (continuousAt_const.mul ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
        (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn)).sub ?_
      exact continuousAt_const.mul (continuousAt_const.div
        (((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousAt) (pow_ne_zero 2 hsn))
    have hprod : ContinuousAt (fun z : ℂ => evalC P z * WposW q b d w z) ((x : ℂ) + (y : ℂ) * I) := by
      have heq : (fun z => evalC P z * WposW q b d w z) = fun z =>
          (evalC P z * RqC q z) * ((1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-z * (Real.log w : ℂ)) *
          ((-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)) -
            (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * z) ^ 2))) := by
        ext z; unfold WposW; ring
      rw [heq]; exact h1.mul h2
    exact (hprod.comp (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (by fun_prop)).continuousWithinAt
  refine hint_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  set t : ℂ := (x : ℂ) + (y : ℂ) * I
  have htre : t.re = x := by simp [t]
  have hre_ge : (1 / 4 : ℝ) ≤ t.re := by
    rw [htre]; have : (1 / 2 : ℝ) ≤ x0 q := by unfold x0; linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
    linarith [mem_Ioi.mp hx]
  have htrig := trig_bounds_gamma_plus_horiz (x := x) hy
  have hnorm_t : 1 + ‖t‖ ≤ 2 * (1 + |x|) := by
    have h1 : ‖t‖ ≤ |x| + |y| := by
      calc ‖t‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = |x| + |y| := by simp [Complex.norm_real]
    rw [hy] at h1; linarith [abs_nonneg x]
  have hpow_le : (1 + ‖t‖) ^ D ≤ (2 : ℝ) ^ D * (1 + |x|) ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
  have hrew : evalC P t * WposW q b d w t =
      (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log w : ℂ)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
            ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
          (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) := by
    unfold WposW; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log, htre]
  have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpref]
  have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
        ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
      (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ ≤
      (|(b : ℝ)| + |(d : ℝ)| * Real.log w) * (Real.pi * 2) + |(d : ℝ)| * Real.pi ^ 2 := by
    calc _ ≤ ‖(-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
              ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ +
            ‖(d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ := norm_sub_le _ _
      _ ≤ (|(b : ℝ)| + |(d : ℝ)| * Real.log w) * (Real.pi * 2) + |(d : ℝ)| * Real.pi ^ 2 := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left htrig.2 (le_of_lt Real.pi_pos))
              (by positivity) (by positivity)
            calc ‖-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)‖
                ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log w : ℂ)‖ := norm_sub_le _ _
              _ = |(b : ℝ)| + |(d : ℝ)| * Real.log w := by
                  rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogw]
          · rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos Real.pi_pos]
            have hsin2 : (1 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 := by nlinarith [htrig.1]
            exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hsin2) (abs_nonneg _)
  have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
  have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(x * Real.log w)) *
      ‖(-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
        ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
      (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ ≤
      (1 / (2 * Real.pi)) * (CP * ((2 : ℝ) ^ D * (1 + |x|) ^ D)) * Real.exp (-(x * Real.log w)) *
      ((|(b : ℝ)| + |(d : ℝ)| * Real.log w) * (Real.pi * 2) + |(d : ℝ)| * Real.pi ^ 2) := by
    gcongr
  refine le_trans hcomb ?_
  rw [mul_comm x (Real.log w)]
  unfold K; apply le_of_eq; ring

/-- For `w > 1`, `hairpinInt q (evalC P * WposW q b d w) = (SwExpanded q b d w P : ℂ)`. -/
theorem hairpinInt_WposW_eq_Sw (q : ℕ) (b d : ℤ) {w : ℝ} (hw : 1 < w) (P : Polynomial ℚ) :
    hairpinInt q (fun t => evalC P t * WposW q b d w t) = (SwExpanded q b d w P : ℂ) := by
  have hw0 : 0 < w := lt_trans zero_lt_one hw
  have hlogw : 0 < Real.log w := Real.log_pos hw
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  set F : ℂ → ℂ := fun t => evalC P t * WposW q b d w t
  set g : ℂ → ℂ := fun t => evalC P t * RqC q t * Complex.exp (-t * (Real.log w : ℂ))
  -- Residue on `[k-1/2, k+1/2] × [-1/2, 1/2]` for `k ≥ B + 1`
  have hrect_k : ∀ k : ℕ, paramB q + 1 ≤ k →
      rectInt F ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2) =
        (-(b : ℂ) * (evalC P (k : ℂ) * RqC q (k : ℂ)) -
          (d : ℂ) * deriv (fun z => evalC P z * RqC q z) (k : ℂ)) * (w : ℂ) ^ (-(k : ℤ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have hg_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-(1 / 2 : ℝ)) (1 / 2),
        DifferentiableAt ℂ g z := fun z hz =>
      (hasDerivAt_mul_RqC_exp (lt_of_lt_of_le hk_pos hz.1.1)).differentiableAt
    have hcot := rectInt_pi_cot (g := g) (k : ℤ) (h := 1 / 2) (by norm_num) (by simpa [neg_div] using hg_diff)
    have hsin2 := rectInt_pi_sq_div_sin_sq (g := g) (k : ℤ) (h := 1 / 2) (by norm_num) (by simpa [neg_div] using hg_diff)
    set α₁ : ℂ := (1 / (2 * (Real.pi : ℂ) * I)) * (-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ))
    set α₂ : ℂ := (1 / (2 * (Real.pi : ℂ) * I)) * (d : ℂ)
    have hF_eq : F = fun t =>
        α₁ * (g t * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
        α₂ * (g t * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) := by
      ext t; unfold F WposW g α₁ α₂; ring
    have hint1 := intervalIntegrable_rect_bdry (k := (k : ℝ)) (h := 1 / 2) (by norm_num)
      (f := fun z => α₁ * (g z * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))))
      fun z ⟨hzR, hzk⟩ => by
        have hsn := sin_pi_ne_zero_on_rect (k := (k : ℤ)) ⟨by simpa using hzR.1, mem_univ _⟩ (by simpa using hzk)
        exact (continuousAt_const.mul ((hg_diff z hzR).continuousAt.mul
          ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
            (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn))).continuousWithinAt
    have hint2 := intervalIntegrable_rect_bdry (k := (k : ℝ)) (h := 1 / 2) (by norm_num)
      (f := fun z => α₂ * (g z * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * z) ^ 2)))
      fun z ⟨hzR, hzk⟩ => by
        have hsn := sin_pi_ne_zero_on_rect (k := (k : ℤ)) ⟨by simpa using hzR.1, mem_univ _⟩ (by simpa using hzk)
        exact (continuousAt_const.mul ((hg_diff z hzR).continuousAt.mul
          (continuousAt_const.div ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousAt
            (pow_ne_zero 2 hsn)))).continuousWithinAt
    rw [hF_eq, rectInt_sub hint1.1 hint1.2.1 hint1.2.2.1 hint1.2.2.2
      hint2.1 hint2.2.1 hint2.2.2.1 hint2.2.2.2,
      rectInt_const_mul, rectInt_const_mul]
    simp only [Int.cast_natCast] at hcot hsin2
    rw [hcot, hsin2]
    have hgk_deriv : deriv g (k : ℂ) =
        (deriv (fun z => evalC P z * RqC q z) (k : ℂ) - (Real.log w : ℂ) * (evalC P (k : ℂ) * RqC q (k : ℂ))) *
          Complex.exp (-((k : ℕ) : ℂ) * (Real.log w : ℂ)) :=
      (hasDerivAt_mul_RqC_exp (show (0 : ℝ) < ((k : ℂ)).re by simp; linarith)).deriv
    rw [hgk_deriv]
    unfold g α₁ α₂
    rw [exp_neg_nat_mul_log hw0 k]
    field_simp [hpi_ne, I_ne_zero]
    ring
  -- Telescope from `B + 1` to `N` and let `N → ∞`
  have hint_bot := integrableOn_WposW_horiz q b d hw P (y := -(1 / 2)) (by norm_num)
  have hint_top := integrableOn_WposW_horiz q b d hw P (y := 1 / 2) (by norm_num)
  have htel : ∀ N : ℕ, paramB q + 1 ≤ N →
      rectInt F (x0 q) ((N : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2) =
        ∑ n ∈ Finset.range N,
          (-(b : ℂ) * (evalC P ((n + 1 : ℕ) : ℂ) * RqC q ((n + 1 : ℕ) : ℂ)) -
            (d : ℂ) * deriv (fun z => evalC P z * RqC q z) ((n + 1 : ℕ) : ℂ)) * (w : ℂ) ^ (-(n + 1 : ℤ)) := by
    intro N hBN
    have hx0_eq : x0 q = ((paramB q + 1 : ℕ) : ℝ) - 1 / 2 := by unfold x0; push_cast; ring
    rw [hx0_eq, rectInt_telescope (paramB q + 1) N hBN
      (fun k hk => by
        have hkB : paramB q + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hint_bot.mono_set ?_)
        intro x hx
        have : x0 q ≤ (k : ℝ) - 1 / 2 := by
          unfold x0; have : (paramB q + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkB
          linarith
        exact mem_Ioi.mpr (lt_of_le_of_lt this hx.1))
      (fun k hk => by
        have hkB : paramB q + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hint_top.mono_set ?_)
        intro x hx
        have : x0 q ≤ (k : ℝ) - 1 / 2 := by
          unfold x0; have : (paramB q + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkB
          linarith
        exact mem_Ioi.mpr (lt_of_le_of_lt this hx.1))]
    rw [Finset.sum_congr rfl fun k hk => hrect_k k (Finset.mem_Icc.mp hk).1]
    -- Re-index `k = n + 1` and add zero terms for `1 ≤ k ≤ B`
    have hbij : ∑ n ∈ Finset.range N,
        (-(b : ℂ) * (evalC P ((n + 1 : ℕ) : ℂ) * RqC q ((n + 1 : ℕ) : ℂ)) -
          (d : ℂ) * deriv (fun z => evalC P z * RqC q z) ((n + 1 : ℕ) : ℂ)) * (w : ℂ) ^ (-(n + 1 : ℤ)) =
        ∑ k ∈ Finset.Icc 1 N,
          (-(b : ℂ) * (evalC P (k : ℂ) * RqC q (k : ℂ)) -
            (d : ℂ) * deriv (fun z => evalC P z * RqC q z) (k : ℂ)) * (w : ℂ) ^ (-(k : ℤ)) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ c _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _; simp
    rw [hbij]
    refine Finset.sum_subset (fun k hk => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
      fun k hk hnot => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkB : k ≤ paramB q := by
      simp only [Finset.mem_Icc] at hk hnot; omega
    have hz := mul_RqC_double_zero (q := q) (k := k) P hk1 hkB
    rw [hz.1, hz.2]; simp
  -- Limit of RHS as `N → ∞` is `(SwExpanded q b d w P : ℂ)`
  have hRHS : Tendsto (fun N : ℕ => rectInt F (x0 q) ((N : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2))
      atTop (𝓝 (SwExpanded q b d w P : ℂ)) := by
    have hsum := (hasSum_Sw q b d (by rw [abs_of_pos hw0]; exact hw) P).tendsto_sum_nat
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (paramB q + 1)] with N hN
    exact (htel N hN).symm
  -- Limit of LHS as `N → ∞` is `hairpinInt q F`
  have hbot_tend : Tendsto (fun N : ℕ => ∫ x in (x0 q)..((N : ℝ) + 1 / 2), F ((x : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I))
      atTop (𝓝 (∫ x in Ioi (x0 q), F ((x : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral_Ioi (x0 q) hint_bot tendsto_id).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htop_tend : Tendsto (fun N : ℕ => ∫ x in (x0 q)..((N : ℝ) + 1 / 2), F ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I))
      atTop (𝓝 (∫ x in Ioi (x0 q), F ((x : ℂ) + ((1 / 2 : ℝ) : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral_Ioi (x0 q) hint_top tendsto_id).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Right vertical edge vanishes as `N → ∞`
  have hright_tend : Tendsto (fun N : ℕ => I * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      F (((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
    set D := (quotPoly q P).natDegree
    set K : ℝ := (1 / (2 * Real.pi)) * CP * ((|(b : ℝ)| + |(d : ℝ)| * Real.log w) * Real.pi +
      |(d : ℝ)| * (4 * Real.pi ^ 2)) * (3 : ℝ) ^ D
    have hK_nn : 0 ≤ K := by positivity
    have hdom : Tendsto (fun N : ℕ => K * ((1 + (N : ℝ)) ^ D * Real.exp (-(Real.log w * (N : ℝ))))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
      have h2 : Tendsto (fun x : ℝ => (Real.log w * (1 + x)) ^ D * Real.exp (-(Real.log w * (1 + x)))) atTop (nhds 0) :=
        h1.comp ((tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop hlogw)
      have hscale : (Real.log w) ^ D * Real.exp (-(Real.log w)) ≠ 0 := by positivity
      have h3 : Tendsto (fun x : ℝ => (1 + x) ^ D * Real.exp (-(Real.log w * x))) atTop (nhds 0) := by
        have h4 := h2.const_mul (((Real.log w) ^ D * Real.exp (-(Real.log w)))⁻¹)
        rw [mul_zero] at h4
        refine h4.congr fun x => ?_
        rw [mul_pow, show -(Real.log w * (1 + x)) = -(Real.log w) + -(Real.log w * x) by ring, Real.exp_add]
        field_simp [hscale]
      have h5 := (h3.comp tendsto_natCast_atTop_atTop).const_mul K
      simpa using h5
    refine squeeze_zero_norm (a := fun N : ℕ => K * ((1 + (N : ℝ)) ^ D * Real.exp (-(Real.log w * (N : ℝ))))) (fun N => ?_) hdom
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd_y : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ‖F (((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I)‖ ≤
          K * ((1 + (N : ℝ)) ^ D * Real.exp (-(Real.log w * (N : ℝ)))) := by
      intro y hy
      rw [uIoc_of_le (by norm_num)] at hy
      set t : ℂ := ((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I
      have htre : t.re = (N : ℝ) + 1 / 2 := by simp [t]
      have hre_ge : (1 / 4 : ℝ) ≤ t.re := by rw [htre]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have htrig := trig_bounds_vertical (N : ℤ) y
      have hsin_ge : (1 / 2 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
        have h1 : (1 / 2 : ℝ) * 1 ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by norm_num)
        have h2 := htrig.2.1; simp only [Int.cast_natCast] at h2; exact le_trans (by linarith) h2
      have hcot_le : ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 1 := by
        simpa [t] using htrig.2.2
      have hnorm_t : 1 + ‖t‖ ≤ 3 * (1 + (N : ℝ)) := by
        have h1 : ‖t‖ ≤ |(N : ℝ) + 1 / 2| + |y| := by
          have ht_eq : t = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by simp [t]
          calc ‖t‖ ≤ ‖(((N : ℝ) + 1 / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := by rw [ht_eq]; exact norm_add_le _ _
            _ = |(N : ℝ) + 1 / 2| + |y| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : |(N : ℝ) + 1 / 2| = (N : ℝ) + 1 / 2 := abs_of_pos (by positivity)
        have h3 : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        linarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow_le : (1 + ‖t‖) ^ D ≤ (3 : ℝ) ^ D * (1 + (N : ℝ)) ^ D := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
      have hexp_le : Real.exp (-(t.re * Real.log w)) ≤ Real.exp (-(Real.log w * (N : ℝ))) := by
        rw [htre]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hrew : F t = (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log w : ℂ)) *
          ((-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
              ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
            (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) := by
        unfold F WposW; ring
      rw [hrew, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
      have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hpref]
      have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
            ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
          (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ ≤
          (|(b : ℝ)| + |(d : ℝ)| * Real.log w) * Real.pi + |(d : ℝ)| * (4 * Real.pi ^ 2) := by
        calc _ ≤ ‖(-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
                  ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ +
                ‖(d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ := norm_sub_le _ _
          _ ≤ (|(b : ℝ)| + |(d : ℝ)| * Real.log w) * Real.pi + |(d : ℝ)| * (4 * Real.pi ^ 2) := by
              refine add_le_add ?_ ?_
              · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
                have h1 : Real.pi * ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi := by
                  nlinarith [Real.pi_pos]
                refine mul_le_mul ?_ h1 (by positivity) (by positivity)
                calc ‖-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)‖
                    ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log w : ℂ)‖ := norm_sub_le _ _
                  _ = |(b : ℝ)| + |(d : ℝ)| * Real.log w := by
                      rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogw]
              · rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos]
                have hsin2 : (1 / 4 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 := by nlinarith
                have hdiv : Real.pi ^ 2 / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 ≤ 4 * Real.pi ^ 2 := by
                  calc Real.pi ^ 2 / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2
                      ≤ Real.pi ^ 2 / (1 / 4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsin2
                    _ = 4 * Real.pi ^ 2 := by ring
                exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
      have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
      have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(t.re * Real.log w)) *
          ‖(-(b : ℂ) - (d : ℂ) * (Real.log w : ℂ)) *
            ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
          (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ ≤
          (1 / (2 * Real.pi)) * (CP * ((3 : ℝ) ^ D * (1 + (N : ℝ)) ^ D)) * Real.exp (-(Real.log w * (N : ℝ))) *
          ((|(b : ℝ)| + |(d : ℝ)| * Real.log w) * Real.pi + |(d : ℝ)| * (4 * Real.pi ^ 2)) := by
        gcongr
      refine le_trans hcomb ?_
      unfold K; apply le_of_eq; ring
    have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
    have hsub : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [hsub, mul_one] at hlen
    exact hlen
  have hLHS : Tendsto (fun N : ℕ => rectInt F (x0 q) ((N : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2))
      atTop (𝓝 (hairpinInt q F)) := by
    have h12 : (-(1 / 2 : ℝ) : ℝ) = (-1 / 2 : ℝ) := by norm_num
    have h := ((hbot_tend.sub htop_tend).add hright_tend).sub
      (tendsto_const_nhds (x := I * ∫ y in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + (y : ℂ) * I)))
    rw [add_zero] at h
    convert h using 1
    · ext N; unfold rectInt; rw [h12]
    · congr 1; unfold hairpinInt; rw [h12]
  exact tendsto_nhds_unique hLHS hRHS

/-- Integrability of `evalC P * WnegX` along the horizontal legs `Im t = ±1/2`, `Re t ≥ x0 q` for `x > 1`. -/
lemma integrableOn_WnegX_horiz (q : ℕ) (b d : ℤ) {x : ℝ} (hx : 1 < x) (P : Polynomial ℚ)
    {y : ℝ} (hy : |y| = 1 / 2) :
    IntegrableOn (fun u : ℝ => evalC P ((u : ℂ) + (y : ℂ) * I) * WnegX q b d x ((u : ℂ) + (y : ℂ) * I))
      (Ioi (x0 q)) volume := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
  set D := (quotPoly q P).natDegree
  set K : ℝ := (1 / (2 * Real.pi)) * CP * Real.pi *
    ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2)) * (2 : ℝ) ^ D
  have hint_dom : IntegrableOn (fun u : ℝ => K * ((1 + |u|) ^ D * Real.exp (-(Real.log x * u))))
      (Ioi (x0 q)) volume :=
    (integrableOn_poly_exp_Ioi D hlogx (x0 q)).const_mul K
  have hcont : ContinuousOn (fun u : ℝ => evalC P ((u : ℂ) + (y : ℂ) * I) * WnegX q b d x ((u : ℂ) + (y : ℂ) * I))
      (Ioi (x0 q)) := by
    intro u hu
    have hu0 : (0 : ℝ) < ((u : ℂ) + (y : ℂ) * I).re := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      have : (1 / 2 : ℝ) ≤ x0 q := by unfold x0; linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
      linarith [mem_Ioi.mp hu]
    have hsn : Complex.sin ((Real.pi : ℂ) * ((u : ℂ) + (y : ℂ) * I)) ≠ 0 := by
      have hge := (trig_bounds_gamma_plus_horiz (x := u) hy).1
      exact fun h0 => by rw [h0, norm_zero] at hge; linarith
    have hne : ∀ k ∈ Finset.range (paramA q + 1), ((u : ℂ) + (y : ℂ) * I) + (k : ℂ) ≠ 0 := fun k _ h0 => by
      have hre := congrArg Complex.re h0; simp at hre hu0; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : ContinuousAt (fun z : ℂ => evalC P z * RqC q z) ((u : ℂ) + (y : ℂ) * I) :=
      (hasDerivAt_mul_RqC q P hne).continuousAt
    have h2 : ContinuousAt (fun z : ℂ => (1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-z * (Real.log x : ℂ)) *
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))))
        ((u : ℂ) + (y : ℂ) * I) := by
      refine ((continuousAt_const.mul (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt).mul
        (continuousAt_const.div (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn)).mul ?_
      exact continuousAt_const.sub (continuousAt_const.mul
        ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
          (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn))
    have hprod : ContinuousAt (fun z : ℂ => evalC P z * WnegX q b d x z) ((u : ℂ) + (y : ℂ) * I) := by
      have heq : (fun z => evalC P z * WnegX q b d x z) = fun z =>
          (evalC P z * RqC q z) * ((1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-z * (Real.log x : ℂ)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
          ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)))) := by
        ext z; unfold WnegX; ring
      rw [heq]; exact h1.mul h2
    exact (hprod.comp (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I) (by fun_prop)).continuousWithinAt
  refine hint_dom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  set t : ℂ := (u : ℂ) + (y : ℂ) * I
  have htre : t.re = u := by simp [t]
  have hre_ge : (1 / 4 : ℝ) ≤ t.re := by
    rw [htre]; have : (1 / 2 : ℝ) ≤ x0 q := by unfold x0; linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
    linarith [mem_Ioi.mp hu]
  have htrig := trig_bounds_gamma_plus_horiz (x := u) hy
  have hnorm_t : 1 + ‖t‖ ≤ 2 * (1 + |u|) := by
    have h1 : ‖t‖ ≤ |u| + |y| := by
      calc ‖t‖ ≤ ‖(u : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = |u| + |y| := by simp [Complex.norm_real]
    rw [hy] at h1; linarith [abs_nonneg u]
  have hpow_le : (1 + ‖t‖) ^ D ≤ (2 : ℝ) ^ D * (1 + |u|) ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
  have hrew : evalC P t * WnegX q b d x t =
      (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log x : ℂ)) *
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))) := by
    unfold WnegX; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log, htre]
  have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpref]
  have hsin_le : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact div_le_self (le_of_lt Real.pi_pos) htrig.1
  have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
      (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
      (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2) := by
    calc _ ≤ ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖ +
            ‖(d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ :=
          norm_sub_le _ _
      _ ≤ (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2) := by
          refine add_le_add ?_ ?_
          · calc ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖
                ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log x : ℂ)‖ := norm_sub_le _ _
              _ = |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
                  rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx]
          · rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos Real.pi_pos]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrig.2 (le_of_lt Real.pi_pos)) (abs_nonneg _)
  have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
  have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(u * Real.log x)) *
      ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ *
      ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
        (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
      (1 / (2 * Real.pi)) * (CP * ((2 : ℝ) ^ D * (1 + |u|) ^ D)) * Real.exp (-(u * Real.log x)) *
      Real.pi * ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2)) := by
    gcongr
  refine le_trans hcomb ?_
  rw [mul_comm u (Real.log x)]
  unfold K; apply le_of_eq; ring

/-- For `x > 1`, `hairpinInt q (evalC P * WnegX q b d x) = (SwExpanded q b d (-x) P : ℂ)`. -/
theorem hairpinInt_WnegX_eq_Sw (q : ℕ) (b d : ℤ) {x : ℝ} (hx : 1 < x) (P : Polynomial ℚ) :
    hairpinInt q (fun t => evalC P t * WnegX q b d x t) = (SwExpanded q b d (-x) P : ℂ) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  set F : ℂ → ℂ := fun t => evalC P t * WnegX q b d x t
  set g : ℂ → ℂ := fun t => evalC P t * RqC q t * Complex.exp (-t * (Real.log x : ℂ))
  have hrect_k : ∀ k : ℕ, paramB q + 1 ≤ k →
      rectInt F ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2) =
        (-(b : ℂ) * (evalC P (k : ℂ) * RqC q (k : ℂ)) -
          (d : ℂ) * deriv (fun z => evalC P z * RqC q z) (k : ℂ)) * ((-x : ℝ) : ℂ) ^ (-(k : ℤ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have hg_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-(1 / 2 : ℝ)) (1 / 2),
        DifferentiableAt ℂ g z := fun z hz =>
      (hasDerivAt_mul_RqC_exp (lt_of_lt_of_le hk_pos hz.1.1)).differentiableAt
    have hsin1 := rectInt_pi_div_sin (g := g) (k : ℤ) (h := 1 / 2) (by norm_num) (by simpa using hg_diff)
    have hcos2 := rectInt_pi_sq_cos_div_sin_sq (g := g) (k : ℤ) (h := 1 / 2) (by norm_num) (by simpa using hg_diff)
    set α₁ : ℂ := (1 / (2 * (Real.pi : ℂ) * I)) * (-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ))
    set α₂ : ℂ := (1 / (2 * (Real.pi : ℂ) * I)) * (d : ℂ)
    have hF_eq : F = fun t =>
        α₁ * (g t * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t))) -
        α₂ * (g t * ((Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) := by
      ext t; unfold F WnegX g α₁ α₂; ring
    have hint1 := intervalIntegrable_rect_bdry (k := (k : ℝ)) (h := 1 / 2) (by norm_num)
      (f := fun z => α₁ * (g z * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))))
      fun z ⟨hzR, hzk⟩ => by
        have hsn := sin_pi_ne_zero_on_rect (k := (k : ℤ)) ⟨by simpa using hzR.1, mem_univ _⟩ (by simpa using hzk)
        exact (continuousAt_const.mul ((hg_diff z hzR).continuousAt.mul
          (continuousAt_const.div (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn))).continuousWithinAt
    have hint2 := intervalIntegrable_rect_bdry (k := (k : ℝ)) (h := 1 / 2) (by norm_num)
      (f := fun z => α₂ * (g z * ((Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z) ^ 2)))
      fun z ⟨hzR, hzk⟩ => by
        have hsn := sin_pi_ne_zero_on_rect (k := (k : ℤ)) ⟨by simpa using hzR.1, mem_univ _⟩ (by simpa using hzk)
        exact (continuousAt_const.mul ((hg_diff z hzR).continuousAt.mul
          ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
            ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousAt
            (pow_ne_zero 2 hsn)))).continuousWithinAt
    rw [hF_eq, rectInt_sub hint1.1 hint1.2.1 hint1.2.2.1 hint1.2.2.2
      hint2.1 hint2.2.1 hint2.2.2.1 hint2.2.2.2,
      rectInt_const_mul, rectInt_const_mul]
    simp only [Int.cast_natCast] at hsin1 hcos2
    rw [hsin1, hcos2]
    have hgk_deriv : deriv g (k : ℂ) =
        (deriv (fun z => evalC P z * RqC q z) (k : ℂ) - (Real.log x : ℂ) * (evalC P (k : ℂ) * RqC q (k : ℂ))) *
          Complex.exp (-((k : ℕ) : ℂ) * (Real.log x : ℂ)) :=
      (hasDerivAt_mul_RqC_exp (show (0 : ℝ) < ((k : ℂ)).re by simp; linarith)).deriv
    rw [hgk_deriv]
    unfold g α₁ α₂
    rw [exp_neg_nat_mul_log hx0 k]
    have hneg_pow : (-1 : ℂ) ^ (k : ℤ) * (x : ℂ) ^ (-(k : ℤ)) = ((-x : ℝ) : ℂ) ^ (-(k : ℤ)) := by
      have h1 : (-1 : ℂ) ^ (k : ℤ) = (-1 : ℂ) ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        have : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact eq_inv_of_mul_eq_one_right (by simpa [sq] using this)
      rw [h1, ← mul_zpow]
      push_cast; ring_nf
    field_simp [hpi_ne, I_ne_zero]
    rw [← hneg_pow]; ring
  have hint_bot := integrableOn_WnegX_horiz q b d hx P (y := -(1 / 2)) (by norm_num)
  have hint_top := integrableOn_WnegX_horiz q b d hx P (y := 1 / 2) (by norm_num)
  have htel : ∀ N : ℕ, paramB q + 1 ≤ N →
      rectInt F (x0 q) ((N : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2) =
        ∑ n ∈ Finset.range N,
          (-(b : ℂ) * (evalC P ((n + 1 : ℕ) : ℂ) * RqC q ((n + 1 : ℕ) : ℂ)) -
            (d : ℂ) * deriv (fun z => evalC P z * RqC q z) ((n + 1 : ℕ) : ℂ)) * ((-x : ℝ) : ℂ) ^ (-(n + 1 : ℤ)) := by
    intro N hBN
    have hx0_eq : x0 q = ((paramB q + 1 : ℕ) : ℝ) - 1 / 2 := by unfold x0; push_cast; ring
    rw [hx0_eq, rectInt_telescope (paramB q + 1) N hBN
      (fun k hk => by
        have hkB : paramB q + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hint_bot.mono_set ?_)
        intro u hu
        have : x0 q ≤ (k : ℝ) - 1 / 2 := by
          unfold x0; have : (paramB q + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkB
          linarith
        exact mem_Ioi.mpr (lt_of_le_of_lt this hu.1))
      (fun k hk => by
        have hkB : paramB q + 1 ≤ k := (Finset.mem_Icc.mp hk).1
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hint_top.mono_set ?_)
        intro u hu
        have : x0 q ≤ (k : ℝ) - 1 / 2 := by
          unfold x0; have : (paramB q + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkB
          linarith
        exact mem_Ioi.mpr (lt_of_le_of_lt this hu.1))]
    rw [Finset.sum_congr rfl fun k hk => hrect_k k (Finset.mem_Icc.mp hk).1]
    have hbij : ∑ n ∈ Finset.range N,
        (-(b : ℂ) * (evalC P ((n + 1 : ℕ) : ℂ) * RqC q ((n + 1 : ℕ) : ℂ)) -
          (d : ℂ) * deriv (fun z => evalC P z * RqC q z) ((n + 1 : ℕ) : ℂ)) * ((-x : ℝ) : ℂ) ^ (-(n + 1 : ℤ)) =
        ∑ k ∈ Finset.Icc 1 N,
          (-(b : ℂ) * (evalC P (k : ℂ) * RqC q (k : ℂ)) -
            (d : ℂ) * deriv (fun z => evalC P z * RqC q z) (k : ℂ)) * ((-x : ℝ) : ℂ) ^ (-(k : ℤ)) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ c _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _; simp
    rw [hbij]
    refine Finset.sum_subset (fun k hk => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
      fun k hk hnot => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkB : k ≤ paramB q := by simp only [Finset.mem_Icc] at hk hnot; omega
    have hz := mul_RqC_double_zero (q := q) (k := k) P hk1 hkB
    rw [hz.1, hz.2]; simp
  have hRHS : Tendsto (fun N : ℕ => rectInt F (x0 q) ((N : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2))
      atTop (𝓝 (SwExpanded q b d (-x) P : ℂ)) := by
    have hsum := (hasSum_Sw q b d (by rw [abs_neg, abs_of_pos hx0]; exact hx) P).tendsto_sum_nat
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (paramB q + 1)] with N hN
    exact (htel N hN).symm
  have hbot_tend : Tendsto (fun N : ℕ => ∫ u in (x0 q)..((N : ℝ) + 1 / 2), F ((u : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I))
      atTop (𝓝 (∫ u in Ioi (x0 q), F ((u : ℂ) + ((-(1 / 2) : ℝ) : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral_Ioi (x0 q) hint_bot tendsto_id).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htop_tend : Tendsto (fun N : ℕ => ∫ u in (x0 q)..((N : ℝ) + 1 / 2), F ((u : ℂ) + ((1 / 2 : ℝ) : ℂ) * I))
      atTop (𝓝 (∫ u in Ioi (x0 q), F ((u : ℂ) + ((1 / 2 : ℝ) : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral_Ioi (x0 q) hint_top tendsto_id).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hright_tend : Tendsto (fun N : ℕ => I * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      F (((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I)) atTop (𝓝 0) := by
    obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
    set D := (quotPoly q P).natDegree
    set K : ℝ := (1 / (2 * Real.pi)) * CP * (2 * Real.pi) *
      ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * Real.pi) * (3 : ℝ) ^ D
    have hdom : Tendsto (fun N : ℕ => K * ((1 + (N : ℝ)) ^ D * Real.exp (-(Real.log x * (N : ℝ))))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
      have h2 : Tendsto (fun u : ℝ => (Real.log x * (1 + u)) ^ D * Real.exp (-(Real.log x * (1 + u)))) atTop (nhds 0) :=
        h1.comp ((tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop hlogx)
      have hscale : (Real.log x) ^ D * Real.exp (-(Real.log x)) ≠ 0 := by positivity
      have h3 : Tendsto (fun u : ℝ => (1 + u) ^ D * Real.exp (-(Real.log x * u))) atTop (nhds 0) := by
        have h4 := h2.const_mul (((Real.log x) ^ D * Real.exp (-(Real.log x)))⁻¹)
        rw [mul_zero] at h4
        refine h4.congr fun u => ?_
        rw [mul_pow, show -(Real.log x * (1 + u)) = -(Real.log x) + -(Real.log x * u) by ring, Real.exp_add]
        field_simp [hscale]
      simpa using (h3.comp tendsto_natCast_atTop_atTop).const_mul K
    refine squeeze_zero_norm (a := fun N : ℕ => K * ((1 + (N : ℝ)) ^ D * Real.exp (-(Real.log x * (N : ℝ))))) (fun N => ?_) hdom
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd_y : ∀ y ∈ uIoc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        ‖F (((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I)‖ ≤
          K * ((1 + (N : ℝ)) ^ D * Real.exp (-(Real.log x * (N : ℝ)))) := by
      intro y hy
      rw [uIoc_of_le (by norm_num)] at hy
      set t : ℂ := ((N : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I
      have htre : t.re = (N : ℝ) + 1 / 2 := by simp [t]
      have hre_ge : (1 / 4 : ℝ) ≤ t.re := by rw [htre]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have htrig := trig_bounds_vertical (N : ℤ) y
      have hsin_ge : (1 / 2 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
        have h1 : (1 / 2 : ℝ) * 1 ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by norm_num)
        have h2 := htrig.2.1; simp only [Int.cast_natCast] at h2; exact le_trans (by linarith) h2
      have hcot_le : ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 1 := by
        simpa [t] using htrig.2.2
      have hnorm_t : 1 + ‖t‖ ≤ 3 * (1 + (N : ℝ)) := by
        have h1 : ‖t‖ ≤ |(N : ℝ) + 1 / 2| + |y| := by
          have ht_eq : t = (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by simp [t]
          calc ‖t‖ ≤ ‖(((N : ℝ) + 1 / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := by rw [ht_eq]; exact norm_add_le _ _
            _ = |(N : ℝ) + 1 / 2| + |y| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : |(N : ℝ) + 1 / 2| = (N : ℝ) + 1 / 2 := abs_of_pos (by positivity)
        have h3 : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        linarith [Nat.cast_nonneg (α := ℝ) N]
      have hpow_le : (1 + ‖t‖) ^ D ≤ (3 : ℝ) ^ D * (1 + (N : ℝ)) ^ D := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
      have hexp_le : Real.exp (-(t.re * Real.log x)) ≤ Real.exp (-(Real.log x * (N : ℝ))) := by
        rw [htre]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hrew : F t = (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log x : ℂ)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
          ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))) := by
        unfold F WnegX; ring
      rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
      have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hpref]
      have hsin_le : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 2 * Real.pi := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi / (1 / 2) :=
              div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hsin_ge
          _ = 2 * Real.pi := by ring
      have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
          (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * Real.pi := by
        calc _ ≤ ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖ +
                ‖(d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ :=
              norm_sub_le _ _
          _ ≤ (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * Real.pi := by
              refine add_le_add ?_ ?_
              · calc ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖
                    ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log x : ℂ)‖ := norm_sub_le _ _
                  _ = |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
                      rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx]
              · rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos Real.pi_pos]
                have h1 : Real.pi * ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi := by
                  nlinarith [Real.pi_pos]
                exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
      have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(t.re * Real.log x)) *
          ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ *
          ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
          (1 / (2 * Real.pi)) * (CP * ((3 : ℝ) ^ D * (1 + (N : ℝ)) ^ D)) * Real.exp (-(Real.log x * (N : ℝ))) *
          (2 * Real.pi) * ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * Real.pi) := by
        gcongr
      refine le_trans hcomb ?_
      unfold K; apply le_of_eq; ring
    have hlen := intervalIntegral.norm_integral_le_of_norm_le_const hbd_y
    have hsub : |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 := by norm_num
    rw [hsub, mul_one] at hlen
    exact hlen
  have hLHS : Tendsto (fun N : ℕ => rectInt F (x0 q) ((N : ℝ) + 1 / 2) (-(1 / 2)) (1 / 2))
      atTop (𝓝 (hairpinInt q F)) := by
    have h12 : (-(1 / 2 : ℝ) : ℝ) = (-1 / 2 : ℝ) := by norm_num
    have h := ((hbot_tend.sub htop_tend).add hright_tend).sub
      (tendsto_const_nhds (x := I * ∫ y in (-(1 / 2) : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + (y : ℂ) * I)))
    rw [add_zero] at h
    convert h using 1
    · ext N; unfold rectInt; rw [h12]
    · congr 1; unfold hairpinInt; rw [h12]
  exact tendsto_nhds_unique hLHS hRHS

/-! ### Part 3: Antiderivative Contour Deformation `γ_+ → γ_-` and `x → 1⁺` Limit -/

/-- Uniform bound on `‖evalC P t * WnegX q b d x t‖` and `‖deriv (evalC P * WnegX q b d x) t‖`
on horizontal half-lines `{Re t ≥ 1/4, |Im t| ∈ [δ, M]}` for `x > 1`. -/
private lemma WnegX_strip_bounds (q : ℕ) (b d : ℤ) {x : ℝ} (hx : 1 < x) (P : Polynomial ℚ)
    {δ M : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, (1 / 4 : ℝ) ≤ t.re → δ ≤ |t.im| → |t.im| ≤ M →
      ‖evalC P t * WnegX q b d x t‖ ≤ C * (1 + ‖t‖) ^ (quotPoly q P).natDegree * Real.exp (-(t.re * Real.log x)) ∧
      ‖deriv (fun z => evalC P z * WnegX q b d x z) t‖ ≤
        C * (1 + ‖t‖) ^ (quotPoly q P).natDegree * Real.exp (-(t.re * Real.log x)) := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
  obtain ⟨CP', hCP', hP'_bd⟩ := norm_deriv_mul_RqC_le q P
  set D := (quotPoly q P).natDegree
  set s0 : ℝ := Real.sinh (Real.pi * δ)
  have hs0 : 0 < s0 := by
    unfold s0; rw [Real.sinh_eq]
    have h1 : Real.exp (-(Real.pi * δ)) < Real.exp (Real.pi * δ) :=
      Real.exp_lt_exp.mpr (by have := Real.pi_pos; nlinarith)
    linarith
  set chM : ℝ := Real.cosh (Real.pi * max M δ)
  have hchM : 0 < chM := Real.cosh_pos _
  -- Bound for `F` and `F'` in terms of `s0, chM, CP, CP', b, d, log x`
  set A1 : ℝ := (1 / (2 * Real.pi)) * (Real.pi / s0) * ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * chM / s0))
  set A2 : ℝ := (1 / (2 * Real.pi)) * ((Real.pi ^ 2 * chM / s0 ^ 2) *
    ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * chM / s0)) +
    (Real.pi / s0) * (|(d : ℝ)| * (Real.pi ^ 2 / s0 ^ 2)))
  refine ⟨max (CP * A1) ((CP' + CP * Real.log x) * A1 + CP * A2), by positivity, fun t hre hlo hhi => ?_⟩
  have hsin_ge : s0 ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
    have h1 := norm_sin_pi_ge_abs_sinh t
    have h2 : |Real.sinh (Real.pi * t.im)| = Real.sinh (Real.pi * |t.im|) := by
      rcases le_total 0 t.im with hy | hy
      · rw [abs_of_nonneg hy, abs_of_nonneg]
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -(Real.pi * t.im) ≤ Real.pi * t.im by have := Real.pi_pos; nlinarith)]
      · rw [abs_of_nonpos hy, abs_of_nonpos]
        · rw [mul_neg, Real.sinh_neg]
        · rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show Real.pi * t.im ≤ -(Real.pi * t.im) by have := Real.pi_pos; nlinarith)]
    have h3 : Real.sinh (Real.pi * δ) ≤ Real.sinh (Real.pi * |t.im|) := by
      have hle : Real.pi * δ ≤ Real.pi * |t.im| := mul_le_mul_of_nonneg_left hlo (le_of_lt Real.pi_pos)
      rw [Real.sinh_eq, Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr hle, Real.exp_le_exp.mpr (neg_le_neg hle)]
    linarith
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * t) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hsin_ge; linarith
  have hcos_le : ‖Complex.cos ((Real.pi : ℂ) * t)‖ ≤ chM := by
    have h1 := norm_cos_pi_le_cosh t
    have h2 : Real.cosh (Real.pi * t.im) = Real.cosh (Real.pi * |t.im|) := by
      rcases le_total 0 t.im with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, Real.cosh_neg]
    have h3 : Real.cosh (Real.pi * |t.im|) ≤ chM := by
      unfold chM
      have hle : Real.pi * |t.im| ≤ Real.pi * max M δ :=
        mul_le_mul_of_nonneg_left (le_trans hhi (le_max_left _ _)) (le_of_lt Real.pi_pos)
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1' : Real.exp (Real.pi * |t.im|) ≤ Real.exp (Real.pi * max M δ) := Real.exp_le_exp.mpr hle
      have h2' : Real.exp (-(Real.pi * |t.im|)) - Real.exp (-(Real.pi * max M δ)) ≤
          Real.exp (Real.pi * max M δ) - Real.exp (Real.pi * |t.im|) := by
        have hmul : Real.exp (Real.pi * |t.im|) * Real.exp (Real.pi * max M δ) ≥ 1 := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by positivity)
        have hpos1 : 0 < Real.exp (Real.pi * |t.im|) := Real.exp_pos _
        have hpos2 : 0 < Real.exp (Real.pi * max M δ) := Real.exp_pos _
        rw [Real.exp_neg, Real.exp_neg]
        nlinarith [mul_inv_cancel₀ (ne_of_gt hpos1), mul_inv_cancel₀ (ne_of_gt hpos2)]
      linarith
    linarith
  have hpi_sin : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi / s0 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) hs0 hsin_ge
  have hcot_le : ‖(Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi * chM / s0 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcos_le (le_of_lt Real.pi_pos)) hs0 hsin_ge
  set β : ℂ := (-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ))
  have hβ_le : ‖β‖ ≤ |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
    calc ‖β‖ ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log x : ℂ)‖ := norm_sub_le _ _
      _ = |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
          rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx]
  set φ : ℂ → ℂ := fun z =>
    (1 / (2 * (Real.pi : ℂ) * I)) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
      (β - (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)))
  have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hφ_le : ‖φ t‖ ≤ A1 := by
    unfold φ A1
    rw [norm_mul, norm_mul, hpref]
    have hbr : ‖β - (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ ≤
        (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * chM / s0) := by
      calc _ ≤ ‖β‖ + ‖(d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ :=
            norm_sub_le _ _
        _ ≤ _ := add_le_add hβ_le (by rw [norm_mul, Complex.norm_intCast]; exact mul_le_mul_of_nonneg_left hcot_le (abs_nonneg _))
    gcongr
  have hrew : (fun z => evalC P z * WnegX q b d x z) =
      fun z => (evalC P z * RqC q z * Complex.exp (-z * (Real.log x : ℂ))) * φ z := by
    ext z; unfold WnegX φ β; ring
  constructor
  · rw [congrFun hrew t, norm_mul, norm_mul, norm_exp_neg_mul_log]
    have h1 := hP_bd t hre
    calc ‖evalC P t * RqC q t‖ * Real.exp (-(t.re * Real.log x)) * ‖φ t‖
        ≤ (CP * (1 + ‖t‖) ^ D) * Real.exp (-(t.re * Real.log x)) * A1 := by gcongr
      _ = (CP * A1) * (1 + ‖t‖) ^ D * Real.exp (-(t.re * Real.log x)) := by ring
      _ ≤ max (CP * A1) ((CP' + CP * Real.log x) * A1 + CP * A2) * (1 + ‖t‖) ^ D * Real.exp (-(t.re * Real.log x)) := by
          gcongr; exact le_max_left _ _
  · -- Compute `deriv φ t` explicitly
    have hd_sin : HasDerivAt (fun z => Complex.sin ((Real.pi : ℂ) * z))
        (Complex.cos ((Real.pi : ℂ) * t) * (Real.pi : ℂ)) t := by
      have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi : ℂ)
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((Real.pi : ℂ) * t)).comp t h1
    have hd_cos : HasDerivAt (fun z => Complex.cos ((Real.pi : ℂ) * z))
        (-Complex.sin ((Real.pi : ℂ) * t) * (Real.pi : ℂ)) t := by
      have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi : ℂ)
      simpa [Function.comp_def] using (Complex.hasDerivAt_cos ((Real.pi : ℂ) * t)).comp t h1
    have hd_csc : HasDerivAt (fun z => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))
        (-((Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) t := by
      have h := (hasDerivAt_const t (Real.pi : ℂ)).div hd_sin hsin_ne
      convert h using 1; ring
    have hd_cot : HasDerivAt (fun z => (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))
        (-((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) t := by
      have h := (hd_cos.const_mul (Real.pi : ℂ)).div hd_sin hsin_ne
      convert h using 1
      have hpyth := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * t)
      field_simp [hsin_ne]
      rw [← hpyth]; ring
    have hd_φ : HasDerivAt φ
        ((1 / (2 * (Real.pi : ℂ) * I)) *
          (-((Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) ^ 2) *
              (β - (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) +
            ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
              ((d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)))) t := by
      have h1 := hd_csc.const_mul (1 / (2 * (Real.pi : ℂ) * I))
      have h2 := (hasDerivAt_const t β).sub (hd_cot.const_mul (d : ℂ))
      have hφ_eq : φ = fun z => ((1 / (2 * (Real.pi : ℂ) * I)) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))) *
          (β - (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))) := rfl
      rw [hφ_eq]; convert h1.mul h2 using 1; simp only [Pi.sub_apply]; ring
    have hφ'_le : ‖deriv φ t‖ ≤ A2 := by
      rw [hd_φ.deriv, norm_mul, hpref]
      unfold A2
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
      · rw [norm_mul, norm_neg, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have h1 : Real.pi ^ 2 * ‖Complex.cos ((Real.pi : ℂ) * t)‖ / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 ≤
            Real.pi ^ 2 * chM / s0 ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcos_le (by positivity))
            (by positivity) (pow_le_pow_left₀ (le_of_lt hs0) hsin_ge 2)
        have hbr : ‖β - (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ ≤
            (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * chM / s0) := by
          calc _ ≤ ‖β‖ + ‖(d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ :=
                norm_sub_le _ _
            _ ≤ _ := add_le_add hβ_le (by rw [norm_mul, Complex.norm_intCast]; exact mul_le_mul_of_nonneg_left hcot_le (abs_nonneg _))
        exact mul_le_mul h1 hbr (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        refine mul_le_mul hpi_sin ?_ (norm_nonneg _) (by positivity)
        rw [norm_mul, Complex.norm_intCast, norm_div, norm_pow, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have h2 : Real.pi ^ 2 / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 ≤ Real.pi ^ 2 / s0 ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (le_of_lt hs0) hsin_ge 2)
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hd_g := hasDerivAt_mul_RqC_exp (q := q) (P := P) (w := x) (by linarith : 0 < t.re)
    have hd_φ' : HasDerivAt φ (deriv φ t) t := by rw [hd_φ.deriv]; exact hd_φ
    have hd_tot := hd_g.mul hd_φ'
    rw [hrew, show (fun z => evalC P z * RqC q z * Complex.exp (-z * (Real.log x : ℂ)) * φ z) = (fun z => evalC P z * RqC q z * Complex.exp (-z * (Real.log x : ℂ))) * φ from rfl, hd_tot.deriv]
    refine le_trans (norm_add_le _ _) ?_
    have hdg_le : ‖deriv (fun z => evalC P z * RqC q z) t - (Real.log x : ℂ) * (evalC P t * RqC q t)‖ ≤
        (CP' + CP * Real.log x) * (1 + ‖t‖) ^ D := by
      calc _ ≤ ‖deriv (fun z => evalC P z * RqC q z) t‖ + ‖(Real.log x : ℂ) * (evalC P t * RqC q t)‖ := norm_sub_le _ _
        _ ≤ CP' * (1 + ‖t‖) ^ D + Real.log x * (CP * (1 + ‖t‖) ^ D) := by
            refine add_le_add (hP'_bd t hre) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx]
            exact mul_le_mul_of_nonneg_left (hP_bd t hre) (le_of_lt hlogx)
        _ = (CP' + CP * Real.log x) * (1 + ‖t‖) ^ D := by ring
    have h1 := hP_bd t hre
    have hterm1 : ‖(deriv (fun z => evalC P z * RqC q z) t - (Real.log x : ℂ) * (evalC P t * RqC q t)) *
          Complex.exp (-t * (Real.log x : ℂ)) * φ t‖ ≤
        ((CP' + CP * Real.log x) * (1 + ‖t‖) ^ D) * Real.exp (-(t.re * Real.log x)) * A1 := by
      rw [norm_mul, norm_mul, norm_exp_neg_mul_log]; gcongr
    have hterm2 : ‖evalC P t * RqC q t * Complex.exp (-t * (Real.log x : ℂ)) * deriv φ t‖ ≤
        (CP * (1 + ‖t‖) ^ D) * Real.exp (-(t.re * Real.log x)) * A2 := by
      rw [norm_mul, norm_mul, norm_exp_neg_mul_log]; gcongr
    refine le_trans (add_le_add hterm1 hterm2) ?_
    have heq : ((CP' + CP * Real.log x) * (1 + ‖t‖) ^ D) * Real.exp (-(t.re * Real.log x)) * A1 +
        (CP * (1 + ‖t‖) ^ D) * Real.exp (-(t.re * Real.log x)) * A2 =
        ((CP' + CP * Real.log x) * A1 + CP * A2) * (1 + ‖t‖) ^ D * Real.exp (-(t.re * Real.log x)) := by ring
    rw [heq]
    gcongr; exact le_max_right _ _

/-- Antiderivative `G(z) = -∫_{s > 0} F(z + s) ds` satisfies `G'(z) = F(z)` on `{Re z ≥ 1/2, Im z ≠ 0}`. -/
private lemma hasDerivAt_antideriv_WnegX (q : ℕ) (b d : ℤ) {x : ℝ} (hx : 1 < x) (P : Polynomial ℚ)
    {z₀ : ℂ} (hre : (1 / 2 : ℝ) ≤ z₀.re) (him : z₀.im ≠ 0) :
    let F : ℂ → ℂ := fun t => evalC P t * WnegX q b d x t
    HasDerivAt (fun z => -∫ s in Ioi (0 : ℝ), F (z + (s : ℂ))) (F z₀) z₀ := by
  intro F
  have hlogx : 0 < Real.log x := Real.log_pos hx
  set r : ℝ := min (|z₀.im| / 2) (1 / 4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  set δ : ℝ := |z₀.im| / 2
  set M : ℝ := |z₀.im| + r
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC, hbd⟩ := WnegX_strip_bounds q b d hx P (δ := δ) (M := M) hδ
  set D := (quotPoly q P).natDegree
  -- For `z ∈ ball z₀ r` and `s > 0`, `z + s` lies in the strip `{Re ≥ 1/4, |Im| ∈ [δ, M]}`
  have hmem_strip : ∀ z ∈ Metric.ball z₀ r, ∀ s : ℝ, 0 ≤ s →
      (1 / 4 : ℝ) ≤ (z + (s : ℂ)).re ∧ δ ≤ |(z + (s : ℂ)).im| ∧ |(z + (s : ℂ)).im| ≤ M := by
    intro z hz s hs
    have hdist : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hre_diff : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - z₀)) hdist
    have him_diff : |z.im - z₀.im| < r := lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - z₀)) hdist
    have hr1 : r ≤ 1 / 4 := min_le_right _ _
    have hr2 : r ≤ |z₀.im| / 2 := min_le_left _ _
    refine ⟨?_, ?_, ?_⟩
    · simp only [add_re, ofReal_re]
      linarith [(abs_lt.mp hre_diff).1]
    · simp only [add_im, ofReal_im, add_zero]
      have htri : |z₀.im| - |z.im - z₀.im| ≤ |z.im| := by
        have := abs_sub_abs_le_abs_sub z₀.im z.im
        rw [abs_sub_comm] at this; linarith
      unfold δ; linarith
    · simp only [add_im, ofReal_im, add_zero]
      have htri : |z.im| ≤ |z₀.im| + |z.im - z₀.im| := by
        have := abs_sub_abs_le_abs_sub z.im z₀.im; linarith
      unfold M; linarith
  -- Differentiability of `F` on the open strip `{Re > 1/8, Im ≠ 0}`
  have hF_diff : ∀ w : ℂ, (1 / 4 : ℝ) ≤ w.re → w.im ≠ 0 → DifferentiableAt ℂ F w := by
    intro w hwr hwi
    have hsn : Complex.sin ((Real.pi : ℂ) * w) ≠ 0 := by
      have hge := norm_sin_pi_ge_abs_sinh w
      intro h0; rw [h0, norm_zero] at hge
      have hsh : Real.sinh (Real.pi * w.im) = 0 := abs_eq_zero.mp (le_antisymm hge (abs_nonneg _))
      rw [Real.sinh_eq] at hsh
      have : Real.pi * w.im = -(Real.pi * w.im) := Real.exp_injective (by linarith)
      exact hwi ((mul_eq_zero.mp (by linarith : Real.pi * w.im = 0)).resolve_left (ne_of_gt Real.pi_pos))
    have hne : ∀ k ∈ Finset.range (paramA q + 1), w + (k : ℂ) ≠ 0 := fun k _ h0 => by
      have hre0 := congrArg Complex.re h0; simp at hre0; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : DifferentiableAt ℂ (fun z => evalC P z * RqC q z) w := (hasDerivAt_mul_RqC q P hne).differentiableAt
    have h2 : DifferentiableAt ℂ (fun z => Complex.exp (-z * (Real.log x : ℂ))) w :=
      Complex.differentiable_exp.comp (differentiable_neg.mul (differentiable_const _)) w
    have h3 : DifferentiableAt ℂ (fun z => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) w :=
      (differentiableAt_const _).div (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) w) hsn
    have h4 : DifferentiableAt ℂ (fun z => (-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
        (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))) w :=
      (differentiableAt_const _).sub (((Complex.differentiable_cos.comp
        (differentiable_const _ |>.mul differentiable_id) w).const_mul _).div
        (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) w) hsn |>.const_mul _)
    have heq : F = fun z => (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P z * RqC q z) *
        Complex.exp (-z * (Real.log x : ℂ)) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z))) := by
      ext z; unfold F WnegX; ring
    rw [heq]
    exact (((h1.const_mul _).mul h2).mul h3).mul h4
  -- Domination bound on `Ioi 0`
  set K_dom : ℝ := C * (1 + ‖z₀‖ + r) ^ D * Real.exp (-(1 / 4 * Real.log x))
  set bound : ℝ → ℝ := fun s => K_dom * ((1 + |s|) ^ D * Real.exp (-(Real.log x * s)))
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (integrableOn_poly_exp_Ioi D hlogx 0).const_mul K_dom
  have hnorm_bound : ∀ z ∈ Metric.ball z₀ r, ∀ s : ℝ, 0 ≤ s →
      ‖F (z + (s : ℂ))‖ ≤ bound s ∧ ‖deriv F (z + (s : ℂ))‖ ≤ bound s := by
    intro z hz s hs
    have hst := hmem_strip z hz s hs
    have h1 := hbd (z + (s : ℂ)) hst.1 hst.2.1 hst.2.2
    have hnorm_zs : 1 + ‖z + (s : ℂ)‖ ≤ (1 + ‖z₀‖ + r) * (1 + |s|) := by
      have hz_le : ‖z‖ ≤ ‖z₀‖ + r := by
        have hdist : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have := norm_sub_norm_le z z₀; linarith
      have hzs : ‖z + (s : ℂ)‖ ≤ ‖z‖ + |s| := by
        calc ‖z + (s : ℂ)‖ ≤ ‖z‖ + ‖(s : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + |s| := by simp [Complex.norm_real]
      have h0 : 0 ≤ ‖z₀‖ + r := by positivity
      nlinarith [abs_nonneg s]
    have hpow : (1 + ‖z + (s : ℂ)‖) ^ D ≤ (1 + ‖z₀‖ + r) ^ D * (1 + |s|) ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg (z + (s : ℂ))]) hnorm_zs D
    have hexp : Real.exp (-((z + (s : ℂ)).re * Real.log x)) ≤
        Real.exp (-(1 / 4 * Real.log x)) * Real.exp (-(Real.log x * s)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hzre : (1 / 4 : ℝ) ≤ z.re := by
        have hre_diff : |z.re - z₀.re| < r :=
          lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - z₀)) (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
        have hr1 : r ≤ 1 / 4 := min_le_right _ _
        linarith [(abs_lt.mp hre_diff).1]
      simp only [add_re, ofReal_re]; nlinarith
    have hstep : C * (1 + ‖z + (s : ℂ)‖) ^ D * Real.exp (-((z + (s : ℂ)).re * Real.log x)) ≤ bound s := by
      unfold bound K_dom
      calc C * (1 + ‖z + (s : ℂ)‖) ^ D * Real.exp (-((z + (s : ℂ)).re * Real.log x))
          ≤ C * ((1 + ‖z₀‖ + r) ^ D * (1 + |s|) ^ D) *
              (Real.exp (-(1 / 4 * Real.log x)) * Real.exp (-(Real.log x * s))) := by gcongr
        _ = C * (1 + ‖z₀‖ + r) ^ D * Real.exp (-(1 / 4 * Real.log x)) *
              ((1 + |s|) ^ D * Real.exp (-(Real.log x * s))) := by ring
    exact ⟨le_trans h1.1 hstep, le_trans h1.2 hstep⟩
  -- Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun s : ℝ => F (z + (s : ℂ))) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    have hcont : ContinuousOn (fun s : ℝ => F (z + (s : ℂ))) (Ioi 0) := fun s hs => by
      have hst := hmem_strip z hz s (le_of_lt hs)
      have him_ne : (z + (s : ℂ)).im ≠ 0 := fun h0 => by rw [h0, abs_zero] at hst; linarith [hst.2.1]
      exact ((hF_diff _ hst.1 him_ne).continuousAt.comp (f := fun t : ℝ => z + (t : ℂ)) (by fun_prop)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : Integrable (fun s : ℝ => F (z₀ + (s : ℂ))) (volume.restrict (Ioi 0)) := by
    refine hbound_int.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (hnorm_bound z₀ (Metric.mem_ball_self hr) s (le_of_lt hs)).1
  have hF'_meas : AEStronglyMeasurable (fun s : ℝ => deriv F (z₀ + (s : ℂ))) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun s : ℝ => deriv F (z₀ + (s : ℂ))) (Ioi 0) := fun s hs => by
      have hst := hmem_strip z₀ (Metric.mem_ball_self hr) s (le_of_lt hs)
      have him_ne : (z₀ + (s : ℂ)).im ≠ 0 := fun h0 => by rw [h0, abs_zero] at hst; linarith [hst.2.1]
      -- `F` is holomorphic on a neighborhood of `z₀ + s`, hence `deriv F` is continuous at `z₀ + s`
      have hnhds : ∀ᶠ w in 𝓝 (z₀ + (s : ℂ)), DifferentiableAt ℂ F w := by
        have hopen : {w : ℂ | (1 / 4 : ℝ) < w.re ∧ w.im ≠ 0} ∈ 𝓝 (z₀ + (s : ℂ)) := by
          refine ((isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_ne.preimage Complex.continuous_im)).mem_nhds ?_
          exact ⟨by show (1 / 4 : ℝ) < (z₀ + (s : ℂ)).re; simp; linarith [mem_Ioi.mp hs], him_ne⟩
        filter_upwards [hopen] with w hw
        exact hF_diff w (le_of_lt hw.1) hw.2
      have han := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (hnhds.filter_mono nhdsWithin_le_nhds) hnhds.self_of_nhds.continuousAt
      exact (han.deriv.continuousAt.comp (f := fun t : ℝ => z₀ + (t : ℂ)) (by fun_prop)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hF_meas hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
      exact (hnorm_bound z hz s (le_of_lt hs)).2)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
      have hst := hmem_strip z hz s (le_of_lt hs)
      have him_ne : (z + (s : ℂ)).im ≠ 0 := fun h0 => by rw [h0, abs_zero] at hst; linarith [hst.2.1]
      simpa [Function.comp_def] using (hF_diff _ hst.1 him_ne).hasDerivAt.comp z ((hasDerivAt_id z).add_const (s : ℂ)))
  -- Evaluate `∫ s in Ioi 0, deriv F (z₀ + s) = -F z₀` by improper FTC
  have hftc : ∫ s in Ioi (0 : ℝ), deriv F (z₀ + (s : ℂ)) = -F z₀ := by
    have hcont_at : ContinuousAt (fun s : ℝ => F (z₀ + (s : ℂ))) 0 := by
      have hst := hmem_strip z₀ (Metric.mem_ball_self hr) 0 (le_refl _)
      have him_ne : (z₀ + ((0 : ℝ) : ℂ)).im ≠ 0 := by simpa using him
      exact (hF_diff _ hst.1 him_ne).continuousAt.comp (f := fun t : ℝ => z₀ + (t : ℂ)) (by fun_prop)
    have hderiv_s : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => F (z₀ + (t : ℂ))) (deriv F (z₀ + (s : ℂ))) s := by
      intro s hs
      have hst := hmem_strip z₀ (Metric.mem_ball_self hr) s (le_of_lt hs)
      have him_ne : (z₀ + (s : ℂ)).im ≠ 0 := fun h0 => by rw [h0, abs_zero] at hst; linarith [hst.2.1]
      have h1 : HasDerivAt (fun t : ℝ => z₀ + (t : ℂ)) 1 s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_add z₀
      simpa [Function.comp_def, smul_eq_mul, one_mul] using (hF_diff _ hst.1 him_ne).hasDerivAt.scomp s h1
    have htend0 : Tendsto (fun s : ℝ => F (z₀ + (s : ℂ))) atTop (𝓝 0) := by
      have hdom0 : Tendsto bound atTop (𝓝 0) := by
        unfold bound
        have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
        have h2 : Tendsto (fun s : ℝ => (Real.log x * (1 + s)) ^ D * Real.exp (-(Real.log x * (1 + s)))) atTop (nhds 0) :=
          h1.comp ((tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop hlogx)
        have hscale : (Real.log x) ^ D * Real.exp (-(Real.log x)) ≠ 0 := by positivity
        have h3 : Tendsto (fun s : ℝ => (1 + s) ^ D * Real.exp (-(Real.log x * s))) atTop (nhds 0) := by
          have h4 := h2.const_mul (((Real.log x) ^ D * Real.exp (-(Real.log x)))⁻¹)
          rw [mul_zero] at h4
          refine h4.congr fun s => ?_
          rw [mul_pow, show -(Real.log x * (1 + s)) = -(Real.log x) + -(Real.log x * s) by ring, Real.exp_add]
          field_simp [hscale]
        have h3' : Tendsto (fun s : ℝ => (1 + |s|) ^ D * Real.exp (-(Real.log x * s))) atTop (nhds 0) :=
          h3.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs; rw [abs_of_nonneg hs])
        have h5 := h3'.const_mul K_dom; rw [mul_zero] at h5; exact h5
      refine squeeze_zero_norm' (a := bound) ?_ hdom0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact (hnorm_bound z₀ (Metric.mem_ball_self hr) s hs).1
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto hcont_at.continuousWithinAt hderiv_s hparam.1 htend0
    simpa using hres
  have hneg := hparam.2.neg
  rw [hftc, neg_neg] at hneg
  exact hneg

/-- Integrability of `evalC P * WnegX` along the bent contour `γ_-` for ALL `x ≥ 1` (including `x = 1`!). -/
lemma integrable_WnegX_bent (q : ℕ) (b d : ℤ) {x κ : ℝ} (hx : 1 ≤ x) (hκ0 : 0 < κ) (P : Polynomial ℚ) :
    Integrable (fun y : ℝ => evalC P (gammaNegPt q κ y) * WnegX q b d x (gammaNegPt q κ y) * gammaNegDeriv κ y) volume := by
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
  obtain ⟨K₀, hK₀, htrig⟩ := trig_bounds_gamma_minus hκ0
  set D := (quotPoly q P).natDegree
  set M_pt : ℝ := max (1 + x0 q) (κ + 1)
  set K : ℝ := (1 / (2 * Real.pi)) * CP * K₀ * ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * K₀)) *
    (κ + 1) * M_pt ^ D
  have hint_dom : Integrable (fun y : ℝ => K * ((1 + |y|) ^ D * Real.exp (-(Real.pi * |y|)))) volume :=
    (integrable_poly_exp_abs D Real.pi_pos).const_mul K
  have hmeas : AEStronglyMeasurable (fun y : ℝ => evalC P (gammaNegPt q κ y) * WnegX q b d x (gammaNegPt q κ y) * gammaNegDeriv κ y) volume := by
    have hcont_F : Continuous (fun y : ℝ => evalC P (gammaNegPt q κ y) * WnegX q b d x (gammaNegPt q κ y)) := by
      have hcont_pt : Continuous (gammaNegPt q κ) := by
        unfold gammaNegPt; fun_prop
      have hsn : ∀ y : ℝ, Complex.sin ((Real.pi : ℂ) * gammaNegPt q κ y) ≠ 0 := fun y h0 => by
        have h1 := (htrig (paramB q : ℤ) y).1
        have hpt : gammaNegPt q κ y = (((paramB q : ℤ) : ℝ) + 1 / 2 + κ * |y| : ℝ) + (y : ℂ) * I := by
          unfold gammaNegPt x0; simp
        rw [← hpt, h0, div_zero, norm_zero] at h1
        -- Even simpler: `‖π / 0‖ = 0`, wait `div_zero` gives `0 ≤ K₀ exp(...)` which isn't a contradiction!
        -- Use `norm_sin_pi_ge` directly:
        exact absurd h0 (by
          -- Wait: at `y = 0`, `Re = B + 1/2`, `sin(π(B + 1/2)) = ±1 ≠ 0`; at `y ≠ 0`, `sinh(π y) ≠ 0`!
          by_cases hy0 : y = 0
          · subst hy0
            have hvt := (trig_bounds_vertical (paramB q : ℤ) 0).1
            have heq : gammaNegPt q κ 0 = (((paramB q : ℤ) : ℝ) + 1 / 2 : ℝ) + ((0 : ℝ) : ℂ) * I := by
              unfold gammaNegPt x0; simp
            rw [heq]; intro hzero; rw [hzero, norm_zero] at hvt
            linarith [Real.cosh_pos (Real.pi * 0)]
          · have hge := norm_sin_pi_ge_abs_sinh (gammaNegPt q κ y)
            intro hzero; rw [hzero, norm_zero] at hge
            have hsh : Real.sinh (Real.pi * y) = 0 := by
              have : (gammaNegPt q κ y).im = y := by simp [gammaNegPt]
              rw [this] at hge
              exact abs_eq_zero.mp (le_antisymm hge (abs_nonneg _))
            rw [Real.sinh_eq] at hsh
            have : Real.pi * y = -(Real.pi * y) := Real.exp_injective (by linarith)
            exact hy0 ((mul_eq_zero.mp (by linarith : Real.pi * y = 0)).resolve_left (ne_of_gt Real.pi_pos)))
      have hne : ∀ y : ℝ, ∀ k ∈ Finset.range (paramA q + 1), gammaNegPt q κ y + (k : ℂ) ≠ 0 := fun y k _ h0 => by
        have hre := congrArg Complex.re h0
        simp only [gammaNegPt, x0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_zero, add_zero, natCast_re, zero_re] at hre
        have : 0 ≤ κ * |y| := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) (paramB q), Nat.cast_nonneg (α := ℝ) k]
      have h1 : Continuous (fun y : ℝ => evalC P (gammaNegPt q κ y) * RqC q (gammaNegPt q κ y)) :=
        continuous_iff_continuousAt.mpr fun y => (hasDerivAt_mul_RqC q P (hne y)).continuousAt.comp hcont_pt.continuousAt
      have heq : (fun y => evalC P (gammaNegPt q κ y) * WnegX q b d x (gammaNegPt q κ y)) =
          fun y => (evalC P (gammaNegPt q κ y) * RqC q (gammaNegPt q κ y)) *
            ((1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-gammaNegPt q κ y * (Real.log x : ℂ)) *
            ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * gammaNegPt q κ y)) *
            ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
              (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * gammaNegPt q κ y) /
                Complex.sin ((Real.pi : ℂ) * gammaNegPt q κ y)))) := by
        ext y; unfold WnegX; ring
      rw [heq]
      refine h1.mul (((continuous_const.mul (Complex.continuous_exp.comp (hcont_pt.neg.mul continuous_const))).mul
        (continuous_const.div (Complex.continuous_sin.comp (continuous_const.mul hcont_pt)) hsn)).mul ?_)
      exact continuous_const.sub (continuous_const.mul
        ((continuous_const.mul (Complex.continuous_cos.comp (continuous_const.mul hcont_pt))).div
          (Complex.continuous_sin.comp (continuous_const.mul hcont_pt)) hsn))
    have hmeas_d : Measurable (gammaNegDeriv κ) := by
      unfold gammaNegDeriv
      exact (Measurable.ite (measurableSet_Ici : MeasurableSet {y : ℝ | 0 ≤ y}) measurable_const measurable_const).neg
    exact hcont_F.aestronglyMeasurable.mul hmeas_d.aestronglyMeasurable
  refine hint_dom.mono' hmeas (Eventually.of_forall fun y => ?_)
  set t := gammaNegPt q κ y
  have htre : t.re = x0 q + κ * |y| := by simp [t, gammaNegPt]
  have hre_ge : (1 / 4 : ℝ) ≤ t.re := by
    rw [htre]; unfold x0; have : 0 ≤ κ * |y| := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
  have hexp_le : Real.exp (-(t.re * Real.log x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have htr := htrig (paramB q : ℤ) y
  have hpt : t = (((paramB q : ℤ) : ℝ) + 1 / 2 + κ * |y| : ℝ) + (y : ℂ) * I := by
    simp [t, gammaNegPt, x0]
  rw [← hpt] at htr
  have hnorm_t : 1 + ‖t‖ ≤ M_pt * (1 + |y|) := by
    have h1 : ‖t‖ ≤ x0 q + κ * |y| + |y| := by
      calc ‖t‖ ≤ ‖((x0 q + κ * |y| : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = abs (x0 q + κ * |y|) + |y| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        _ = x0 q + κ * |y| + |y| := by
            rw [abs_of_pos]; unfold x0; have : 0 ≤ κ * |y| := by positivity
            linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
    have hM1 : 1 + x0 q ≤ M_pt := le_max_left _ _
    have hM2 : κ + 1 ≤ M_pt := le_max_right _ _
    nlinarith [abs_nonneg y]
  have hpow_le : (1 + ‖t‖) ^ D ≤ M_pt ^ D * (1 + |y|) ^ D := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
  have hderiv_le : ‖gammaNegDeriv κ y‖ ≤ κ + 1 := by
    unfold gammaNegDeriv; rw [norm_neg]
    split_ifs
    · calc ‖(κ : ℂ) + I‖ ≤ ‖(κ : ℂ)‖ + ‖I‖ := norm_add_le _ _
        _ = κ + 1 := by simp [Complex.norm_real, abs_of_pos hκ0]
    · calc ‖-(κ : ℂ) + I‖ ≤ ‖-(κ : ℂ)‖ + ‖I‖ := norm_add_le _ _
        _ = κ + 1 := by simp [Complex.norm_real, abs_of_pos hκ0]
  have hrew : evalC P t * WnegX q b d x t * gammaNegDeriv κ y =
      (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log x : ℂ)) *
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))) *
        gammaNegDeriv κ y := by
    unfold WnegX; ring
  rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
  have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpref]
  have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
      (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
      (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * K₀) := by
    calc _ ≤ ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖ +
            ‖(d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ :=
          norm_sub_le _ _
      _ ≤ _ := add_le_add
          (by calc ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖
                ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log x : ℂ)‖ := norm_sub_le _ _
              _ = |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
                  rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogx])
          (by rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos Real.pi_pos]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr.2 (le_of_lt Real.pi_pos)) (abs_nonneg _))
  have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
  have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(t.re * Real.log x)) *
      ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ *
      ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
        (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ *
      ‖gammaNegDeriv κ y‖ ≤
      (1 / (2 * Real.pi)) * (CP * (M_pt ^ D * (1 + |y|) ^ D)) * 1 *
      (K₀ * Real.exp (-(Real.pi * |y|))) *
      ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * K₀)) * (κ + 1) := by
    gcongr
    exact htr.1
  refine le_trans hcomb ?_
  unfold K; apply le_of_eq; ring

/-- Helper: `G(x₀ + κ Y + sgn * i Y) → 0` as `Y → ∞` for `x > 1`, `κ > 0`, `sgn ∈ {1, -1}`. -/
private lemma tendsto_antideriv_atTop (q : ℕ) (b d : ℤ) {x κ : ℝ} (hx : 1 < x) (hκ0 : 0 < κ)
    (P : Polynomial ℚ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    let F : ℂ → ℂ := fun t => evalC P t * WnegX q b d x t
    Tendsto (fun Y : ℝ => -∫ s in Ioi (0 : ℝ), F (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)))
      atTop (𝓝 0) := by
  intro F
  have hlogx : 0 < Real.log x := Real.log_pos hx
  obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
  set D := (quotPoly q P).natDegree
  -- For `Y ≥ 1`, `|Im| = Y ≥ 1`, so `‖sin(π t)‖ ≥ sinh(π Y) ≥ (1/3) exp(π Y)` and `‖cot(π t)‖ ≤ 2`,
  -- while `‖exp(-t log x)‖ = exp(-(x0 + κ Y + s) log x) ≤ exp(-(κ Y + s) log x)`.
  set M_pt : ℝ := max (1 + x0 q) (κ + 1)
  set K : ℝ := (1 / (2 * Real.pi)) * CP * (2 * Real.pi) *
    ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2)) * (2 * M_pt) ^ D
  have hint_s : IntegrableOn (fun s : ℝ => (1 + |s|) ^ D * Real.exp (-(Real.log x * s))) (Ioi 0) volume :=
    integrableOn_poly_exp_Ioi D hlogx 0
  set I_s : ℝ := ∫ s in Ioi (0 : ℝ), (1 + |s|) ^ D * Real.exp (-(Real.log x * s))
  have hdom : Tendsto (fun Y : ℝ => (K * I_s) * ((1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D
    have hα : 0 < κ * Real.log x := by positivity
    have h2 : Tendsto (fun Y : ℝ => (κ * Real.log x * (1 + Y)) ^ D * Real.exp (-(κ * Real.log x * (1 + Y)))) atTop (nhds 0) :=
      h1.comp ((tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop hα)
    have hscale : (κ * Real.log x) ^ D * Real.exp (-(κ * Real.log x)) ≠ 0 := by positivity
    have h3 : Tendsto (fun Y : ℝ => (1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y))) atTop (nhds 0) := by
      have h4 := h2.const_mul (((κ * Real.log x) ^ D * Real.exp (-(κ * Real.log x)))⁻¹)
      rw [mul_zero] at h4
      refine h4.congr fun Y => ?_
      have hp : (κ * Real.log x * (1 + Y)) ^ D = (κ * Real.log x) ^ D * (1 + Y) ^ D := mul_pow _ _ D
      have he : Real.exp (-(κ * Real.log x * (1 + Y))) = Real.exp (-(κ * Real.log x)) * Real.exp (-(κ * Real.log x * Y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hp, he]
      have hne1 : (κ * Real.log x) ^ D ≠ 0 := by positivity
      have hne2 : Real.exp (-(κ * Real.log x)) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    have h5 := h3.const_mul (K * I_s); rw [mul_zero] at h5; exact h5
  refine squeeze_zero_norm' (a := fun Y : ℝ => (K * I_s) * ((1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y)))) ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY1
  rw [norm_neg]
  have hbd_s : ∀ s ∈ Ioi (0 : ℝ),
      ‖F (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ))‖ ≤
        (K * ((1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y)))) *
          ((1 + |s|) ^ D * Real.exp (-(Real.log x * s))) := by
    intro s hs
    set t : ℂ := ((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)
    have htre : t.re = x0 q + κ * Y + s := by simp [t]
    have htim : |t.im| = Y := by
      have : t.im = sgn * Y := by simp [t]
      rw [this, abs_mul, hsgn, one_mul, abs_of_pos (by linarith)]
    have hre_ge : (1 / 4 : ℝ) ≤ t.re := by
      rw [htre]; unfold x0; have : 0 ≤ κ * Y := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) (paramB q), mem_Ioi.mp hs]
    have hsinh_ge : (1 : ℝ) ≤ |Real.sinh (Real.pi * t.im)| := by
      have habs : |Real.sinh (Real.pi * t.im)| = Real.sinh (Real.pi * Y) := by
        rw [← htim]
        rcases le_total 0 t.im with hy | hy
        · rw [abs_of_nonneg hy, abs_of_nonneg]
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -(Real.pi * t.im) ≤ Real.pi * t.im by have := Real.pi_pos; nlinarith)]
        · rw [abs_of_nonpos hy, abs_of_nonpos]
          · rw [mul_neg, Real.sinh_neg]
          · rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show Real.pi * t.im ≤ -(Real.pi * t.im) by have := Real.pi_pos; nlinarith)]
      rw [habs, Real.sinh_eq]
      have hpy : (3 : ℝ) ≤ Real.pi * Y := by nlinarith [Real.pi_gt_three]
      have hexp : (4 : ℝ) ≤ Real.exp (Real.pi * Y) := by linarith [Real.add_one_le_exp (Real.pi * Y)]
      have hexp_neg : Real.exp (-(Real.pi * Y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsin_ge : (1 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ :=
      le_trans hsinh_ge (norm_sin_pi_ge_abs_sinh t)
    have hcot_le : ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 2 := by
      rw [norm_div]
      have hcos := norm_cos_pi_le_cosh t
      have hch_le : Real.cosh (Real.pi * t.im) ≤ 2 * |Real.sinh (Real.pi * t.im)| := by
        have hch2 : Real.cosh (Real.pi * t.im) ^ 2 = 1 + |Real.sinh (Real.pi * t.im)| ^ 2 := by
          rw [sq_abs]; have := Real.cosh_sq_sub_sinh_sq (Real.pi * t.im); linarith
        nlinarith [Real.cosh_pos (Real.pi * t.im)]
      rw [div_le_iff₀ (by linarith)]
      linarith [norm_sin_pi_ge_abs_sinh t]
    have hnorm_t : 1 + ‖t‖ ≤ (2 * M_pt) * (1 + Y) * (1 + |s|) := by
      have h1 : ‖t‖ ≤ (x0 q + κ * Y + s) + Y := by
        have hre_p : 0 < x0 q + κ * Y + s := by
          unfold x0; have : 0 ≤ κ * Y := by positivity
          linarith [Nat.cast_nonneg (α := ℝ) (paramB q), mem_Ioi.mp hs]
        calc ‖t‖ ≤ ‖((x0 q + κ * Y + s : ℝ) : ℂ)‖ + ‖((sgn * Y : ℝ) : ℂ) * I‖ := by
              have heq : t = ((x0 q + κ * Y + s : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I := by
                simp only [t]; push_cast; ring
              rw [heq]; exact norm_add_le _ _
          _ = (x0 q + κ * Y + s) + Y := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hre_p, abs_mul, hsgn, one_mul, abs_of_pos (by linarith : 0 < Y)]
      have hM1 : 1 + x0 q ≤ M_pt := le_max_left _ _
      have hM2 : κ + 1 ≤ M_pt := le_max_right _ _
      have hM_ge : 1 ≤ M_pt := by
        have : (0 : ℝ) ≤ x0 q := by unfold x0; linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
        linarith
      have h2 : 1 + (x0 q + κ * Y + s + Y) ≤ M_pt * (1 + Y) + |s| := by
        rw [abs_of_pos (mem_Ioi.mp hs)]; nlinarith
      have hMY : 1 ≤ M_pt * (1 + Y) := by nlinarith [hM_ge, hY1]
      have h3 : M_pt * (1 + Y) + |s| ≤ (2 * M_pt) * (1 + Y) * (1 + |s|) := by nlinarith [abs_nonneg s, hMY]
      linarith
    have hpow_le : (1 + ‖t‖) ^ D ≤ (2 * M_pt) ^ D * (1 + Y) ^ D * (1 + |s|) ^ D := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
    have hexp_le : Real.exp (-(t.re * Real.log x)) ≤
        Real.exp (-(κ * Real.log x * Y)) * Real.exp (-(Real.log x * s)) := by
      rw [← Real.exp_add, htre]; apply Real.exp_le_exp.mpr
      have : 0 ≤ x0 q * Real.log x := by
        unfold x0; have : 0 ≤ (paramB q : ℝ) + 1 / 2 := by positivity
        positivity
      nlinarith
    have hrew : F t = (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log x : ℂ)) *
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))) := by
      unfold F WnegX; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
    have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hpref]
    have hsin_le : ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 2 * Real.pi := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have : Real.pi / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ≤ Real.pi := div_le_self (le_of_lt Real.pi_pos) hsin_ge
      linarith [Real.pi_pos]
    have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
        (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
        (|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2) := by
      calc _ ≤ ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖ +
              ‖(d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ :=
            norm_sub_le _ _
        _ ≤ _ := add_le_add
            (by calc ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖
                  ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log x : ℂ)‖ := norm_sub_le _ _
                _ = |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
                    rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx])
            (by rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos Real.pi_pos]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcot_le (le_of_lt Real.pi_pos)) (abs_nonneg _))
    have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
    have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(t.re * Real.log x)) *
        ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ *
        ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
        (1 / (2 * Real.pi)) * (CP * ((2 * M_pt) ^ D * (1 + Y) ^ D * (1 + |s|) ^ D)) *
        (Real.exp (-(κ * Real.log x * Y)) * Real.exp (-(Real.log x * s))) *
        (2 * Real.pi) * ((|(b : ℝ)| + |(d : ℝ)| * Real.log x) + |(d : ℝ)| * (Real.pi * 2)) := by
      gcongr
    refine le_trans hcomb ?_
    unfold K; apply le_of_eq; ring
  have hint_rhs : IntegrableOn (fun s : ℝ => (K * ((1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y)))) *
      ((1 + |s|) ^ D * Real.exp (-(Real.log x * s)))) (Ioi 0) volume :=
    hint_s.const_mul _
  calc ‖∫ s in Ioi (0 : ℝ), F (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ))‖
      ≤ ∫ s in Ioi (0 : ℝ), ‖F (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (0 : ℝ), (K * ((1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y)))) *
          ((1 + |s|) ^ D * Real.exp (-(Real.log x * s))) := by
        refine setIntegral_mono_on ?_ hint_rhs measurableSet_Ioi hbd_s
        -- Integrability of `‖F(...)‖` follows from `hint_rhs` + continuity on `Ioi 0`
        refine (hint_rhs.mono' ?_ (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; simpa using hbd_s s hs)).norm
        have hcont_s : ContinuousOn (fun s : ℝ => F (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ))) (Ioi 0) := by
          intro s hs
          have hre_p : (1 / 2 : ℝ) ≤ (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)).re := by
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
            unfold x0; have : 0 ≤ κ * Y := by positivity
            linarith [Nat.cast_nonneg (α := ℝ) (paramB q), mem_Ioi.mp hs]
          have him_ne : (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)).im ≠ 0 := by
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
            intro h0; have := congrArg abs h0; rw [abs_mul, hsgn, one_mul, abs_zero, abs_of_pos (by linarith)] at this; linarith
          have hsn : Complex.sin ((Real.pi : ℂ) * (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ))) ≠ 0 := by
            have hge := norm_sin_pi_ge_abs_sinh (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ))
            intro h0; rw [h0, norm_zero] at hge
            have hsh := abs_eq_zero.mp (le_antisymm hge (abs_nonneg _))
            rw [Real.sinh_eq] at hsh
            have : Real.pi * (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)).im = 0 := by
              have heq_e : Real.exp (Real.pi * (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)).im) = Real.exp (-(Real.pi * (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)).im)) := by linarith
              have := Real.exp_injective heq_e; linarith
            exact him_ne ((mul_eq_zero.mp this).resolve_left (ne_of_gt Real.pi_pos))
          have hne : ∀ k ∈ Finset.range (paramA q + 1),
              (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)) + (k : ℂ) ≠ 0 := fun k _ h0 => by
            have hre0 := congrArg Complex.re h0; rw [add_re, natCast_re, zero_re] at hre0
            linarith [hre_p, Nat.cast_nonneg (α := ℝ) k]
          have h1 : ContinuousAt (fun z : ℂ => evalC P z * RqC q z) _ := (hasDerivAt_mul_RqC q P hne).continuousAt
          have h2 : ContinuousAt F (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (s : ℂ)) := by
            have heq : F = fun z => (evalC P z * RqC q z) *
                ((1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-z * (Real.log x : ℂ)) *
                ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) *
                ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
                  (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * z) / Complex.sin ((Real.pi : ℂ) * z)))) := by
              ext z; unfold F WnegX; ring
            rw [heq]
            refine h1.mul (((continuousAt_const.mul (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt).mul
              (continuousAt_const.div (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn)).mul ?_)
            exact continuousAt_const.sub (continuousAt_const.mul
              ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
                (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn))
          exact (h2.comp (f := fun t : ℝ => ((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I + (t : ℂ)) (by fun_prop)).continuousWithinAt
        exact hcont_s.aestronglyMeasurable measurableSet_Ioi
    _ = (K * I_s) * ((1 + Y) ^ D * Real.exp (-(κ * Real.log x * Y))) := by
        rw [MeasureTheory.integral_const_mul]; unfold I_s; ring

/-- Half-plane contour deformation: for `x > 1`, `κ > 0`, and `sgn ∈ {1, -1}`:
`∫_{u > 0} F(x0 + κ u + sgn * i u) * (κ + sgn * i) du = (∫_{u > x0} F(u + sgn * (1/2) i) du) + sgn * i * (∫_{y ∈ [0, 1/2]} F(x0 + sgn * y i) dy)`. -/
private lemma half_plane_deform (q : ℕ) (b d : ℤ) {x κ : ℝ} (hx : 1 < x) (hκ0 : 0 < κ)
    (P : Polynomial ℚ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    let F : ℂ → ℂ := fun t => evalC P t * WnegX q b d x t
    ∫ u in Ioi (0 : ℝ), F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I) =
      (∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) +
        (sgn : ℂ) * I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + ((sgn * y : ℝ) : ℂ) * I)) := by
  intro F
  set G : ℂ → ℂ := fun z => -∫ s in Ioi (0 : ℝ), F (z + (s : ℂ))
  have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
  -- Continuity of `F` on the compact rectangle `[x0 q, x0 q + 1/4] × [-1/2, 1/2]` (no integers!)
  have hF_cont_box : ContinuousOn F (Icc (x0 q) (x0 q + 1 / 4) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro z hz
    have hsn : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      have hz_rect : z ∈ Icc (((paramB q + 1 : ℤ) : ℝ) - 1 / 2) (((paramB q + 1 : ℤ) : ℝ) + 1 / 2) ×ℂ univ := by
        refine ⟨⟨?_, ?_⟩, mem_univ _⟩
        · have := hz.1.1; unfold x0 at this; push_cast; linarith
        · have := hz.1.2; unfold x0 at this; push_cast; linarith
      have hne : z ≠ ((paramB q + 1 : ℤ) : ℂ) := fun h0 => by
        have hre := congrArg Complex.re h0
        have := hz.1.2; unfold x0 at this; simp at hre; push_cast at hre; linarith
      exact sin_pi_ne_zero_on_rect hz_rect hne
    have hne : ∀ k ∈ Finset.range (paramA q + 1), z + (k : ℂ) ≠ 0 := fun k _ h0 => by
      have hre := congrArg Complex.re h0; simp at hre
      have := hz.1.1; unfold x0 at this
      linarith [Nat.cast_nonneg (α := ℝ) (paramB q), Nat.cast_nonneg (α := ℝ) k]
    have h1 : ContinuousAt (fun w : ℂ => evalC P w * RqC q w) z := (hasDerivAt_mul_RqC q P hne).continuousAt
    have heq : F = fun w => (evalC P w * RqC q w) *
        ((1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-w * (Real.log x : ℂ)) *
        ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) *
        ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * w) / Complex.sin ((Real.pi : ℂ) * w)))) := by
      ext w; unfold F WnegX; ring
    rw [heq]
    exact (h1.mul (((continuousAt_const.mul (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt).mul
      (continuousAt_const.div (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn)).mul
      (continuousAt_const.sub (continuousAt_const.mul
        ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
          (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn))))).continuousWithinAt
  -- Step 1: For any `0 < ε ≤ min (1 / 4) (1 / (4 * κ))` and `ε < Y`:
  -- `∫ u in ε..Y, F(x0 + κ u + sgn * i u) * (κ + sgn * i) = G(x0 + κ Y + sgn * i Y) - G(x0 + κ ε + sgn * i ε)`
  -- and `G(x0 + sgn * (1/2) i) - G(x0 + κ ε + sgn * i ε) = ∫ s in 0..1, F(seg ε s) * ((1/2 - ε) * sgn * i - κ ε)`.
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε ≤ min (1 / 4) (1 / (4 * κ)) →
      ∫ u in Ioi ε, F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I) =
        (∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) +
          ∫ s in (0 : ℝ)..(1 : ℝ),
            F (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) *
            (((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)) := by
    intro ε hε0 hε_le
    -- Integrability along the bent ray on `Ioi 0`
    have hint_ray : IntegrableOn (fun u : ℝ => F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I))
        (Ioi 0) volume := by
      have hbent := integrable_WnegX_bent q b d (le_of_lt hx) hκ0 P
      rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
      · refine (hbent.integrableOn (s := Ioi 0)).neg.congr_fun (fun u hu => ?_) measurableSet_Ioi
        simp only [Pi.neg_apply, gammaNegPt, gammaNegDeriv, abs_of_pos (mem_Ioi.mp hu),
          le_of_lt (mem_Ioi.mp hu), ↓reduceIte, one_mul, mul_neg, neg_neg, Complex.ofReal_one]
        rfl
      · have hneg := (hbent.integrableOn (s := Iio 0)).comp_neg
        have hpre : -Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext u; simp [Set.mem_neg]
        rw [hpre] at hneg
        refine hneg.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hneg_u : ¬(0 ≤ -u) := by linarith [mem_Ioi.mp hu]
        simp only [Function.comp_apply, gammaNegPt, gammaNegDeriv, abs_neg, abs_of_pos (mem_Ioi.mp hu),
          hneg_u, ↓reduceIte, neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_one]
        ring
    have hint_ray_eps : IntegrableOn (fun u : ℝ => F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I))
        (Ioi ε) volume :=
      hint_ray.mono_set (Ioi_subset_Ioi (le_of_lt hε0))
    -- 1D FTC along `[ε, Y]`
    have hftc_Y : ∀ Y : ℝ, ε ≤ Y →
        ∫ u in ε..Y, F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I) =
          G (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I) -
            G (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) := by
      intro Y hεY
      have hd : ∀ u ∈ uIcc ε Y,
          HasDerivAt (fun t : ℝ => G (((x0 q + κ * t : ℝ) : ℂ) + ((sgn * t : ℝ) : ℂ) * I))
            (F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I)) u := by
        intro u hu
        rw [uIcc_of_le hεY] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
        have hre : (1 / 2 : ℝ) ≤ (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I).re := by
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
          unfold x0; have : 0 ≤ κ * u := by positivity
          linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
        have him : (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I).im ≠ 0 := by
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
          exact mul_ne_zero hsgn_ne (ne_of_gt hu0)
        have hG := hasDerivAt_antideriv_WnegX q b d hx P hre him
        have hpath : HasDerivAt (fun t : ℝ => ((x0 q + κ * t : ℝ) : ℂ) + ((sgn * t : ℝ) : ℂ) * I)
            ((κ : ℂ) + (sgn : ℂ) * I) u := by
          have h1 : HasDerivAt (fun t : ℝ => (x0 q : ℂ) + (κ : ℂ) * (t : ℂ)) (κ : ℂ) u := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (κ : ℂ)).const_add (x0 q : ℂ)
          have h2 : HasDerivAt (fun t : ℝ => (sgn : ℂ) * (t : ℂ) * I) ((sgn : ℂ) * I) u := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (sgn : ℂ)).mul_const I
          have hfun : (fun t : ℝ => ((x0 q + κ * t : ℝ) : ℂ) + ((sgn * t : ℝ) : ℂ) * I) =
              fun t : ℝ => ((x0 q : ℂ) + (κ : ℂ) * (t : ℂ)) + ((sgn : ℂ) * (t : ℂ) * I) := by
            ext t; push_cast; ring
          rw [hfun]; exact h1.add h2
        simpa [Function.comp_def] using hG.comp u hpath
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hεY).mpr (hint_ray_eps.mono_set (fun u hu => mem_Ioi.mpr hu.1))
    -- Let `Y → ∞`
    have hlim_ray : ∫ u in Ioi ε, F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I) =
        -G (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) := by
      have h1 := intervalIntegral_tendsto_integral_Ioi ε hint_ray_eps tendsto_id
      have h2 : Tendsto (fun Y : ℝ => G (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I) -
            G (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I))
          atTop (𝓝 (0 - G (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I))) :=
        (tendsto_antideriv_atTop q b d hx hκ0 P sgn hsgn).sub tendsto_const_nhds
      rw [zero_sub] at h2
      have h1' : Tendsto (fun Y : ℝ => G (((x0 q + κ * Y : ℝ) : ℂ) + ((sgn * Y : ℝ) : ℂ) * I) -
            G (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I))
          atTop (𝓝 (∫ u in Ioi ε, F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I))) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop ε] with Y hY
        exact hftc_Y Y hY
      exact tendsto_nhds_unique h1' h2
    -- 1D FTC along the connecting segment `s ∈ [0, 1]`
    set p0 : ℂ := ((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I
    set p1 : ℂ := (x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I
    have hseg_ftc : ∫ s in (0 : ℝ)..(1 : ℝ), F (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1) * (p1 - p0) =
        G p1 - G p0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => G (((1 - t : ℝ) : ℂ) * p0 + (t : ℂ) * p1))
            (F (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1) * (p1 - p0)) s := by
        intro s hs
        rw [uIcc_of_le (by norm_num)] at hs
        have hre : (1 / 2 : ℝ) ≤ (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).re := by
          have : (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).re = x0 q + (1 - s) * (κ * ε) := by
            simp only [p0, p1, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, mul_one, mul_zero, add_zero]
            ring
          rw [this]; unfold x0
          have : 0 ≤ (1 - s) * (κ * ε) := mul_nonneg (by linarith [hs.2]) (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
        have him : (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).im ≠ 0 := by
          have : (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).im = sgn * ((1 - s) * ε + s * (1 / 2)) := by
            simp only [p0, p1, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, mul_one, mul_zero, zero_add]
            ring
          rw [this]
          have hpos : 0 < (1 - s) * ε + s * (1 / 2) := by
            have hε4 : ε ≤ 1 / 4 := le_trans hε_le (min_le_left _ _)
            nlinarith [hs.1, hs.2]
          exact mul_ne_zero hsgn_ne (ne_of_gt hpos)
        have hG := hasDerivAt_antideriv_WnegX q b d hx P hre him
        have hpath : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * p0 + (t : ℂ) * p1) (p1 - p0) s := by
          have h1 : HasDerivAt (fun t : ℝ => p0 + (t : ℂ) * (p1 - p0)) (p1 - p0) s := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (p1 - p0)).const_add p0
          convert h1 using 1; ext t; push_cast; ring
        simpa [Function.comp_def] using hG.comp s hpath
      have hres : ∫ s in (0 : ℝ)..(1 : ℝ), F (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1) * (p1 - p0) =
          G (((1 - (1 : ℝ) : ℝ) : ℂ) * p0 + ((1 : ℝ) : ℂ) * p1) - G (((1 - (0 : ℝ) : ℝ) : ℂ) * p0 + ((0 : ℝ) : ℂ) * p1) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_
        refine ContinuousOn.intervalIntegrable ?_
        refine (hF_cont_box.comp (by fun_prop : Continuous (fun s : ℝ => ((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1)).continuousOn ?_).mul continuousOn_const
        intro s hs
        rw [uIcc_of_le (by norm_num)] at hs
        have hke : κ * ε ≤ 1 / 4 := by
          have h1 : ε ≤ 1 / (4 * κ) := le_trans hε_le (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ0)
          have heq : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp [ne_of_gt hκ0]
          linarith
        have hε4 : ε ≤ 1 / 4 := le_trans hε_le (min_le_left _ _)
        refine ⟨?_, ?_⟩
        · show (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).re ∈ Icc (x0 q) (x0 q + 1 / 4)
          have : (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).re = x0 q + (1 - s) * (κ * ε) := by
            simp only [p0, p1, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, mul_one, mul_zero, add_zero]
            ring
          rw [this]; have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          have h1s' : 1 - s ≤ 1 := by linarith [hs.1]
          have hke0 : 0 ≤ κ * ε := by nlinarith [hε0, hκ0]
          exact ⟨by nlinarith, by nlinarith⟩
        · show (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).im ∈ Icc (-1 / 2 : ℝ) (1 / 2)
          have : (((1 - s : ℝ) : ℂ) * p0 + (s : ℂ) * p1).im = sgn * ((1 - s) * ε + s * (1 / 2)) := by
            simp only [p0, p1, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, mul_one, mul_zero, zero_add]
            ring
          rw [this]
          have hval0 : 0 ≤ (1 - s) * ε + s * (1 / 2) := by nlinarith [hs.1, hs.2]
          have hval1 : (1 - s) * ε + s * (1 / 2) ≤ 1 / 2 := by nlinarith [hs.1, hs.2]
          have habs : |sgn * ((1 - s) * ε + s * (1 / 2))| ≤ 1 / 2 := by
            rw [abs_mul, hsgn, one_mul, abs_of_nonneg hval0]; exact hval1
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      simpa using hres
    -- Shift `-G p1 = ∫ u in Ioi (x0 q), F (u + sgn*(1/2)*I)`
    have hGp1 : -G p1 = ∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) := by
      unfold G; rw [neg_neg]
      -- Direct translation via `integral_indicator` + `integral_add_left_eq_self`
      have htr : ∫ s in Ioi (0 : ℝ), F (p1 + (s : ℂ)) =
          ∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have h := MeasureTheory.integral_add_left_eq_self (μ := volume)
          (fun u : ℝ => (Ioi (x0 q)).indicator (fun v : ℝ => F ((v : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) u) (x0 q)
        rw [← h]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
        by_cases hs : 0 < s
        · have hs' : x0 q < x0 q + s := by linarith
          simp only [indicator_of_mem (mem_Ioi.mpr hs), indicator_of_mem (mem_Ioi.mpr hs'), p1]
          congr 1; push_cast; ring
        · have hs' : ¬(x0 q < x0 q + s) := by linarith
          simp only [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs),
            indicator_of_notMem (show x0 q + s ∉ Ioi (x0 q) from hs')]
      exact htr
    rw [hlim_ray]
    linear_combination -hseg_ftc + hGp1
  -- Step 2: Let `ε → 0⁺` in `hstep_eps`!
  have hLHS_tend : Tendsto (fun ε : ℝ =>
      ∫ u in Ioi ε, F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I))) := by
    set g_ray : ℝ → ℂ := fun u => F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I)
    have hint_ray : IntegrableOn g_ray (Ioi 0) volume := by
      have hbent := integrable_WnegX_bent q b d (le_of_lt hx) hκ0 P
      rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
      · refine (hbent.integrableOn (s := Ioi 0)).neg.congr_fun (fun u hu => ?_) measurableSet_Ioi
        simp only [Pi.neg_apply, g_ray, gammaNegPt, gammaNegDeriv, abs_of_pos (mem_Ioi.mp hu),
          le_of_lt (mem_Ioi.mp hu), ↓reduceIte, one_mul, mul_neg, neg_neg, Complex.ofReal_one]
        rfl
      · have hneg := (hbent.integrableOn (s := Iio 0)).comp_neg
        have hpre : -Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext u; simp [Set.mem_neg]
        rw [hpre] at hneg
        refine hneg.congr_fun (fun u hu => ?_) measurableSet_Ioi
        have hneg_u : ¬(0 ≤ -u) := by linarith [mem_Ioi.mp hu]
        simp only [Function.comp_apply, g_ray, gammaNegPt, gammaNegDeriv, abs_neg, abs_of_pos (mem_Ioi.mp hu),
          hneg_u, ↓reduceIte, neg_mul, one_mul, Complex.ofReal_neg, Complex.ofReal_one]
        ring
    -- Use dominated convergence on `Ioi 0` with indicator `Ioi ε`
    have hrew : ∀ ε : ℝ, 0 < ε → ∫ u in Ioi ε, g_ray u = ∫ u in Ioi (0 : ℝ), (Ioi ε).indicator g_ray u := by
      intro ε hε
      rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hε))]
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := fun ε u => (Ioi ε).indicator g_ray u) (fun u => ‖g_ray u‖)
      (by filter_upwards [self_mem_nhdsWithin] with ε _; exact hint_ray.aestronglyMeasurable.indicator measurableSet_Ioi)
      (by filter_upwards [self_mem_nhdsWithin] with ε _; filter_upwards with u; exact norm_indicator_le_norm_self _ _)
      hint_ray.norm
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp hu)] with ε hε
        exact (indicator_of_mem (mem_Ioi.mpr hε.2) g_ray).symm)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hrew ε hε).symm
  -- Limit of the `[0, 1]` segment integral as `ε → 0⁺`
  have hseg_tend : Tendsto (fun ε : ℝ =>
      ∫ s in (0 : ℝ)..(1 : ℝ),
        F (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
          (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) *
        (((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)))
      (𝓝[>] 0)
      (𝓝 ((sgn : ℂ) * I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + ((sgn * y : ℝ) : ℂ) * I)))) := by
    -- Bounded on compact box `K_box`
    have hcomp_box : IsCompact (Icc (x0 q) (x0 q + 1 / 4) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2)) :=
      isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨B_F, hB_F⟩ := hcomp_box.exists_bound_of_continuousOn hF_cont_box
    set ε₀ : ℝ := min (1 / 4) (1 / (4 * κ))
    have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
    have hlim_01 : Tendsto (fun ε : ℝ =>
        ∫ s in Ioc (0 : ℝ) 1,
          F (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
            (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) *
          (((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)))
        (𝓝[>] 0)
        (𝓝 (∫ s in Ioc (0 : ℝ) 1, F ((x0 q : ℂ) + ((sgn * (s / 2) : ℝ) : ℂ) * I) * ((sgn : ℂ) * (1 / 2 : ℂ) * I))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => max B_F 0 * 2) ?_ ?_ (integrableOn_const (by simp)) ?_
      · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine (hF_cont_box.comp (by fun_prop) fun s hs => ?_).mul continuousOn_const
        have hke : κ * ε ≤ 1 / 4 := by
          have h1 : ε ≤ 1 / (4 * κ) := le_trans (le_of_lt hε.2) (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ0)
          have heq : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp [ne_of_gt hκ0]
          linarith
        have hε4 : ε ≤ 1 / 4 := le_trans (le_of_lt hε.2) (min_le_left _ _)
        refine ⟨?_, ?_⟩
        · show (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).re ∈ Icc (x0 q) (x0 q + 1 / 4)
          have : (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).re = x0 q + (1 - s) * (κ * ε) := by
            simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, mul_one, mul_zero, add_zero]; ring
          rw [this]; have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          have h1s' : 1 - s ≤ 1 := by linarith [hs.1]
          have hke0 : 0 ≤ κ * ε := by nlinarith [hε.1, hκ0]
          exact ⟨by nlinarith, by nlinarith⟩
        · show (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).im ∈ Icc (-1 / 2 : ℝ) (1 / 2)
          have : (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).im = sgn * ((1 - s) * ε + s * (1 / 2)) := by
            simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, mul_one, mul_zero, zero_add]; ring
          rw [this]
          have hval0 : 0 ≤ (1 - s) * ε + s * (1 / 2) := by nlinarith [hs.1, hs.2, hε.1]
          have hval1 : (1 - s) * ε + s * (1 / 2) ≤ 1 / 2 := by nlinarith [hs.1, hs.2, hε.1]
          have habs : |sgn * ((1 - s) * ε + s * (1 / 2))| ≤ 1 / 2 := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hval0]; exact hval1
          exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hke : κ * ε ≤ 1 / 4 := by
          have h1 : ε ≤ 1 / (4 * κ) := le_trans (le_of_lt hε.2) (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ0)
          have heq : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp [ne_of_gt hκ0]
          linarith
        have hε4 : ε ≤ 1 / 4 := le_trans (le_of_lt hε.2) (min_le_left _ _)
        have hmem : ((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
            (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) ∈
            Icc (x0 q) (x0 q + 1 / 4) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2) := by
          refine ⟨?_, ?_⟩
          · show (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).re ∈ Icc (x0 q) (x0 q + 1 / 4)
            have : (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).re = x0 q + (1 - s) * (κ * ε) := by
              simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, mul_one, mul_zero, add_zero]; ring
            rw [this]
            have h1s : 0 ≤ 1 - s := by linarith [hs.2]
            have h1s' : 1 - s ≤ 1 := by linarith [hs.1]
            have hke0 : 0 ≤ κ * ε := by nlinarith [hε.1, hκ0]
            exact ⟨by nlinarith, by nlinarith⟩
          · show (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).im ∈ Icc (-1 / 2 : ℝ) (1 / 2)
            have : (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).im = sgn * ((1 - s) * ε + s * (1 / 2)) := by
              simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, mul_one, mul_zero, zero_add]; ring
            rw [this]
            have hval0 : 0 ≤ (1 - s) * ε + s * (1 / 2) := by nlinarith [hs.1, hs.2, hε.1]
            have hval1 : (1 - s) * ε + s * (1 / 2) ≤ 1 / 2 := by nlinarith [hs.1, hs.2, hε.1]
            have habs : |sgn * ((1 - s) * ε + s * (1 / 2))| ≤ 1 / 2 := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hval0]; exact hval1
            exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        rw [norm_mul]
        have hdiff : ‖((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)‖ ≤ 2 := by
          have heq : ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) =
              ((-(κ * ε) : ℝ) : ℂ) + ((sgn * (1 / 2 - ε) : ℝ) : ℂ) * I := by push_cast; ring
          rw [heq]
          calc ‖((-(κ * ε) : ℝ) : ℂ) + ((sgn * (1 / 2 - ε) : ℝ) : ℂ) * I‖
              ≤ ‖((-(κ * ε) : ℝ) : ℂ)‖ + ‖((sgn * (1 / 2 - ε) : ℝ) : ℂ) * I‖ := norm_add_le _ _
            _ = κ * ε + (1 / 2 - ε) := by
                simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_neg, abs_mul, hsgn, one_mul]
                rw [abs_of_pos hκ0, abs_of_pos hε.1, abs_of_pos (by linarith [hε4])]
            _ ≤ 2 := by linarith [hε.1]
        exact mul_le_mul (le_trans (hB_F _ hmem) (le_max_left _ _)) hdiff (norm_nonneg _) (le_max_right _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hpt_lim : Tendsto (fun ε : ℝ =>
            ((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I))
            (𝓝[>] 0) (𝓝 ((x0 q : ℂ) + ((sgn * (s / 2) : ℝ) : ℂ) * I)) := by
          have hc : Continuous (fun ε : ℝ =>
              ((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) := by fun_prop
          have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          convert h using 2; push_cast; ring
        have hpt_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            ((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
              (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) ∈
              Icc (x0 q) (x0 q + 1 / 4) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2) := by
          filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
          have hke : κ * ε ≤ 1 / 4 := by
            have h1 : ε ≤ 1 / (4 * κ) := le_trans (le_of_lt hε.2) (min_le_right _ _)
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ0)
            have heq : κ * (1 / (4 * κ)) = 1 / 4 := by field_simp [ne_of_gt hκ0]
            linarith
          have hε4 : ε ≤ 1 / 4 := le_trans (le_of_lt hε.2) (min_le_left _ _)
          refine ⟨?_, ?_⟩
          · show (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).re ∈ Icc (x0 q) (x0 q + 1 / 4)
            have : (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).re = x0 q + (1 - s) * (κ * ε) := by
              simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, I_re, I_im, mul_one, mul_zero, add_zero]; ring
            rw [this]
            have h1s : 0 ≤ 1 - s := by linarith [hs.2]
            have h1s' : 1 - s ≤ 1 := by linarith [hs.1]
            have hke0 : 0 ≤ κ * ε := by nlinarith [hε.1, hκ0]
            exact ⟨by nlinarith, by nlinarith⟩
          · show (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).im ∈ Icc (-1 / 2 : ℝ) (1 / 2)
            have : (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
                (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)).im = sgn * ((1 - s) * ε + s * (1 / 2)) := by
              simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_re, I_im, mul_one, mul_zero, zero_add]; ring
            rw [this]
            have hval0 : 0 ≤ (1 - s) * ε + s * (1 / 2) := by nlinarith [hs.1, hs.2, hε.1]
            have hval1 : (1 - s) * ε + s * (1 / 2) ≤ 1 / 2 := by nlinarith [hs.1, hs.2, hε.1]
            have habs : |sgn * ((1 - s) * ε + s * (1 / 2))| ≤ 1 / 2 := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hval0]; exact hval1
            exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
        have hlim0_mem : (x0 q : ℂ) + ((sgn * (s / 2) : ℝ) : ℂ) * I ∈
            Icc (x0 q) (x0 q + 1 / 4) ×ℂ Icc (-1 / 2 : ℝ) (1 / 2) := by
          refine ⟨by simp only [mem_preimage, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, mem_Icc]; constructor <;> linarith, by
            simp only [mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, mem_Icc]
            have habs : |sgn * (s / 2)| ≤ 1 / 2 := by
              rw [abs_mul, hsgn, one_mul, abs_of_pos (by linarith [hs.1])]; linarith [hs.2]
            exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩⟩
        have hF_lim := (hF_cont_box _ hlim0_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim hpt_mem)
        have hdiff_lim : Tendsto (fun ε : ℝ =>
            ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I))
            (𝓝[>] 0) (𝓝 ((sgn : ℂ) * (1 / 2 : ℂ) * I)) := by
          have hc : Continuous (fun ε : ℝ =>
              ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)) := by fun_prop
          have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          convert h using 2; push_cast; ring
        exact hF_lim.mul hdiff_lim
    -- Change of variable `y = s / 2` in the limit integral
    have hchvar : ∫ s in Ioc (0 : ℝ) 1, F ((x0 q : ℂ) + ((sgn * (s / 2) : ℝ) : ℂ) * I) * ((sgn : ℂ) * (1 / 2 : ℂ) * I) =
        (sgn : ℂ) * I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + ((sgn * y : ℝ) : ℂ) * I)) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun y : ℝ => F ((x0 q : ℂ) + ((sgn * y : ℝ) : ℂ) * I)) (c := (1 / 2 : ℝ))
      have h2 : ∫ s in (0 : ℝ)..(1 : ℝ), F ((x0 q : ℂ) + ((sgn * (s / 2) : ℝ) : ℂ) * I) * ((sgn : ℂ) * (1 / 2 : ℂ) * I) =
          ((sgn : ℂ) * I) * ((1 / 2 : ℂ) * ∫ s in (0 : ℝ)..(1 : ℝ), F ((x0 q : ℂ) + ((sgn * ((1 / 2) * s) : ℝ) : ℂ) * I)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have : s / 2 = 1 / 2 * s := by ring
        rw [this]; ring
      rw [h2]
      have h3 : (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..(1 : ℝ), F ((x0 q : ℂ) + ((sgn * ((1 / 2) * s) : ℝ) : ℂ) * I) =
          ∫ y in (0 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + ((sgn * y : ℝ) : ℂ) * I) := by
        have h1' := h1 (by norm_num : (1 / 2 : ℝ) ≠ 0)
        simp only [Complex.real_smul, inv_div, div_one, mul_zero, mul_one, Complex.ofReal_ofNat] at h1'
        rw [h1']; ring
      rw [h3]
    rw [← hchvar]
    refine hlim_01.congr fun ε => ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hRHS_tend : Tendsto (fun ε : ℝ =>
      (∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) +
        ∫ s in (0 : ℝ)..(1 : ℝ),
          F (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
            (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) *
          (((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)))
      (𝓝[>] 0)
      (𝓝 ((∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) +
        (sgn : ℂ) * I * (∫ y in (0 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + ((sgn * y : ℝ) : ℂ) * I)))) :=
    tendsto_const_nhds.add hseg_tend
  have hLHS_tend' : Tendsto (fun ε : ℝ =>
      (∫ u in Ioi (x0 q), F ((u : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) +
        ∫ s in (0 : ℝ)..(1 : ℝ),
          F (((1 - s : ℝ) : ℂ) * (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I) +
            (s : ℂ) * ((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I)) *
          (((x0 q : ℂ) + ((sgn * (1 / 2) : ℝ) : ℂ) * I) - (((x0 q + κ * ε : ℝ) : ℂ) + ((sgn * ε : ℝ) : ℂ) * I)))
      (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), F (((x0 q + κ * u : ℝ) : ℂ) + ((sgn * u : ℝ) : ℂ) * I) * ((κ : ℂ) + (sgn : ℂ) * I))) := by
    refine hLHS_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : (0 : ℝ) < 1 / (4 * κ)))] with ε hε
    exact hstep_eps ε hε.1 (le_of_lt hε.2)
  exact tendsto_nhds_unique hLHS_tend' hRHS_tend

/-- For `x > 1` and `κ > 0`, `bentInt q κ (evalC P * WnegX q b d x) = (SwExpanded q b d (-x) P : ℂ)`. -/
theorem bentInt_WnegX_eq_Sw (q : ℕ) (b d : ℤ) {x κ : ℝ} (hx : 1 < x) (hκ0 : 0 < κ) (P : Polynomial ℚ) :
    bentInt q κ (fun t => evalC P t * WnegX q b d x t) = (SwExpanded q b d (-x) P : ℂ) := by
  set F : ℂ → ℂ := fun t => evalC P t * WnegX q b d x t
  have hup := half_plane_deform q b d hx hκ0 P 1 (by norm_num)
  have hlo := half_plane_deform q b d hx hκ0 P (-1) (by norm_num)
  simp only [one_mul, Complex.ofReal_one, neg_mul, Complex.ofReal_neg] at hup hlo
  have hbent_int := integrable_WnegX_bent q b d (le_of_lt hx) hκ0 P
  -- Split `bentInt = ∫_{Ioi 0} + ∫_{Iio 0}`
  have hsplit : bentInt q κ F =
      (∫ y in Ioi (0 : ℝ), F (gammaNegPt q κ y) * gammaNegDeriv κ y) +
      (∫ y in Iio (0 : ℝ), F (gammaNegPt q κ y) * gammaNegDeriv κ y) := by
    unfold bentInt
    rw [← setIntegral_univ]
    have huniv : (univ : Set ℝ) = (Ioi 0 ∪ Iio 0) ∪ {0} := by
      ext y; simp only [mem_univ, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff, true_iff]; rcases lt_trichotomy y 0 with h | h | h <;> simp [h]
    have hzero : ∫ y in ({0} : Set ℝ), F (gammaNegPt q κ y) * gammaNegDeriv κ y = 0 :=
      MeasureTheory.setIntegral_measure_zero _ (by simp)
    rw [huniv, setIntegral_union (by rw [disjoint_singleton_right]; simp) (measurableSet_singleton 0)
      (hbent_int.integrableOn) (hbent_int.integrableOn),
      hzero, add_zero,
      setIntegral_union (Set.disjoint_left.mpr fun y h1 h2 => by linarith [mem_Ioi.mp h1, mem_Iio.mp h2]) measurableSet_Iio
        hbent_int.integrableOn hbent_int.integrableOn]
  have hpos_eq : ∫ y in Ioi (0 : ℝ), F (gammaNegPt q κ y) * gammaNegDeriv κ y =
      -(∫ u in Ioi (0 : ℝ), F (((x0 q + κ * u : ℝ) : ℂ) + (u : ℂ) * I) * ((κ : ℂ) + I)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [gammaNegPt, gammaNegDeriv, abs_of_pos (mem_Ioi.mp hu), le_of_lt (mem_Ioi.mp hu), ↓reduceIte]
    ring
  have hneg_eq : ∫ y in Iio (0 : ℝ), F (gammaNegPt q κ y) * gammaNegDeriv κ y =
      ∫ u in Ioi (0 : ℝ), F (((x0 q + κ * u : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I) * ((κ : ℂ) + -1 * I) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
    rw [← MeasureTheory.integral_neg_eq_self]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : 0 < u
    · have hu' : -u < 0 := by linarith
      have hnot : ¬(0 ≤ -u) := by linarith
      simp only [indicator_of_mem (mem_Iio.mpr hu'), indicator_of_mem (mem_Ioi.mpr hu),
        gammaNegPt, gammaNegDeriv, abs_neg, abs_of_pos hu, hnot, ↓reduceIte]
      ring
    · have hu' : ¬(-u < 0) := by linarith
      simp only [indicator_of_notMem (show -u ∉ Iio (0 : ℝ) from hu'),
        indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
  -- Also convert `∫ y in 0..(1/2), F (x0 - y I)` to `∫ y in (-1/2)..0, F (x0 + y I)`
  have hflip : ∫ y in (0 : ℝ)..(1 / 2 : ℝ), F ((x0 q : ℂ) + ((-y : ℝ) : ℂ) * I) =
      ∫ y in (-1 / 2 : ℝ)..(0 : ℝ), F ((x0 q : ℂ) + (y : ℂ) * I) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (f := fun y : ℝ => F ((x0 q : ℂ) + (y : ℂ) * I))
    have h12 : (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) := by norm_num
    rw [h12] at h; simpa using h
  -- Combine vertical integrals `[(-1/2), 0]` and `[0, 1/2]`
  have hvert_cont : ContinuousOn (fun y : ℝ => F ((x0 q : ℂ) + (y : ℂ) * I)) (Icc (-1 / 2) (1 / 2)) := by
    intro y hy
    have hsn : Complex.sin ((Real.pi : ℂ) * ((x0 q : ℂ) + (y : ℂ) * I)) ≠ 0 := by
      have hvt := (trig_bounds_vertical (paramB q : ℤ) y).1
      have heq : (x0 q : ℂ) + (y : ℂ) * I = (((paramB q : ℤ) : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I := by
        unfold x0; simp
      rw [heq]; intro h0; rw [h0, norm_zero] at hvt; linarith [Real.cosh_pos (Real.pi * y)]
    have hne : ∀ k ∈ Finset.range (paramA q + 1), ((x0 q : ℂ) + (y : ℂ) * I) + (k : ℂ) ≠ 0 := fun k _ h0 => by
      have hre := congrArg Complex.re h0; simp [x0] at hre
      linarith [Nat.cast_nonneg (α := ℝ) (paramB q), Nat.cast_nonneg (α := ℝ) k]
    have h1 : ContinuousAt (fun w : ℂ => evalC P w * RqC q w) _ := (hasDerivAt_mul_RqC q P hne).continuousAt
    have h2 : ContinuousAt F ((x0 q : ℂ) + (y : ℂ) * I) := by
      have heq : F = fun w => (evalC P w * RqC q w) *
          ((1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-w * (Real.log x : ℂ)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * w)) *
          ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * w) / Complex.sin ((Real.pi : ℂ) * w)))) := by
        ext w; unfold F WnegX; ring
      rw [heq]
      exact h1.mul (((continuousAt_const.mul (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt).mul
        (continuousAt_const.div (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn)).mul
        (continuousAt_const.sub (continuousAt_const.mul
          ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
            (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn))))
    exact (h2.comp (f := fun s : ℝ => (x0 q : ℂ) + (s : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hv1 : IntervalIntegrable (fun y : ℝ => F ((x0 q : ℂ) + (y : ℂ) * I)) volume (-1 / 2) 0 :=
    (hvert_cont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_right (by norm_num))).intervalIntegrable
  have hv2 : IntervalIntegrable (fun y : ℝ => F ((x0 q : ℂ) + (y : ℂ) * I)) volume 0 (1 / 2) :=
    (hvert_cont.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc_left (by norm_num))).intervalIntegrable
  have hvert_comb := intervalIntegral.integral_add_adjacent_intervals hv1 hv2
  simp only [Complex.ofReal_neg, neg_mul, one_mul] at hneg_eq
  simp only [Complex.ofReal_neg, neg_mul] at hflip
  rw [hsplit, hpos_eq, hneg_eq, hup, hlo, hflip]
  rw [← hairpinInt_WnegX_eq_Sw q b d hx P]
  unfold hairpinInt
  rw [← hvert_comb]
  have h12 : (((-1 / 2 : ℝ) : ℂ) * I) = -(((1 / 2 : ℝ) : ℂ) * I) := by push_cast; ring
  simp only [h12, F]; ring

/-- Boundary limit `x → 1⁺` via dominated convergence:
`bentInt q κ (evalC P * WnegX q b d 1) = (SwExpanded q b d (-1) P : ℂ)`. -/
theorem bentInt_WnegX_one_eq_Sw (q : ℕ) (b d : ℤ) {κ : ℝ} (hκ0 : 0 < κ) (P : Polynomial ℚ) :
    bentInt q κ (fun t => evalC P t * WnegX q b d 1 t) = (SwExpanded q b d (-1) P : ℂ) := by
  obtain ⟨CP, hCP, hP_bd⟩ := norm_mul_RqC_le q P
  obtain ⟨K₀, hK₀, htrig⟩ := trig_bounds_gamma_minus hκ0
  set D := (quotPoly q P).natDegree
  set M_pt : ℝ := max (1 + x0 q) (κ + 1)
  set K : ℝ := (1 / (2 * Real.pi)) * CP * K₀ * ((|(b : ℝ)| + |(d : ℝ)| * Real.log 2) + |(d : ℝ)| * (Real.pi * K₀)) *
    (κ + 1) * M_pt ^ D
  have hint_dom : Integrable (fun y : ℝ => K * ((1 + |y|) ^ D * Real.exp (-(Real.pi * |y|)))) volume :=
    (integrable_poly_exp_abs D Real.pi_pos).const_mul K
  have hLHS : Tendsto (fun x : ℝ => bentInt q κ (fun t => evalC P t * WnegX q b d x t))
      (𝓝[>] 1) (𝓝 (bentInt q κ (fun t => evalC P t * WnegX q b d 1 t))) := by
    unfold bentInt
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y => K * ((1 + |y|) ^ D * Real.exp (-(Real.pi * |y|)))) ?_ ?_ hint_dom ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (integrable_WnegX_bent q b d (le_of_lt hx) hκ0 P).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
      filter_upwards with y
      have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (le_of_lt hx.1)
      have hlogx2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith [hx.1]) (le_of_lt hx.2)
      set t := gammaNegPt q κ y
      have htre : t.re = x0 q + κ * |y| := by simp [t, gammaNegPt]
      have hre_ge : (1 / 4 : ℝ) ≤ t.re := by
        rw [htre]; unfold x0; have : 0 ≤ κ * |y| := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
      have hexp_le : Real.exp (-(t.re * Real.log x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have htr := htrig (paramB q : ℤ) y
      have hpt : t = (((paramB q : ℤ) : ℝ) + 1 / 2 + κ * |y| : ℝ) + (y : ℂ) * I := by
        simp [t, gammaNegPt, x0]
      rw [← hpt] at htr
      have hnorm_t : 1 + ‖t‖ ≤ M_pt * (1 + |y|) := by
        have h1 : ‖t‖ ≤ x0 q + κ * |y| + |y| := by
          calc ‖t‖ ≤ ‖((x0 q + κ * |y| : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
            _ = abs (x0 q + κ * |y|) + |y| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            _ = x0 q + κ * |y| + |y| := by
                rw [abs_of_pos]; unfold x0; have : 0 ≤ κ * |y| := by positivity
                linarith [Nat.cast_nonneg (α := ℝ) (paramB q)]
        have hM1 : 1 + x0 q ≤ M_pt := le_max_left _ _
        have hM2 : κ + 1 ≤ M_pt := le_max_right _ _
        nlinarith [abs_nonneg y]
      have hpow_le : (1 + ‖t‖) ^ D ≤ M_pt ^ D * (1 + |y|) ^ D := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [norm_nonneg t]) hnorm_t D
      have hderiv_le : ‖gammaNegDeriv κ y‖ ≤ κ + 1 := by
        unfold gammaNegDeriv; rw [norm_neg]; split_ifs
        · calc ‖(κ : ℂ) + I‖ ≤ ‖(κ : ℂ)‖ + ‖I‖ := norm_add_le _ _
            _ = κ + 1 := by simp [Complex.norm_real, abs_of_pos hκ0]
        · calc ‖-(κ : ℂ) + I‖ ≤ ‖-(κ : ℂ)‖ + ‖I‖ := norm_add_le _ _
            _ = κ + 1 := by simp [Complex.norm_real, abs_of_pos hκ0]
      have hrew : evalC P t * WnegX q b d x t * gammaNegDeriv κ y =
          (1 / (2 * (Real.pi : ℂ) * I)) * (evalC P t * RqC q t) * Complex.exp (-t * (Real.log x : ℂ)) *
            ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) *
            ((-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
              (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))) *
            gammaNegDeriv κ y := by
        unfold WnegX; ring
      rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
      have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hpref]
      have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
          (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ ≤
          (|(b : ℝ)| + |(d : ℝ)| * Real.log 2) + |(d : ℝ)| * (Real.pi * K₀) := by
        calc _ ≤ ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖ +
                ‖(d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ :=
              norm_sub_le _ _
          _ ≤ (|(b : ℝ)| + |(d : ℝ)| * Real.log 2) + |(d : ℝ)| * (Real.pi * K₀) := by
              refine add_le_add ?_ ?_
              · calc ‖-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)‖
                    ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log x : ℂ)‖ := norm_sub_le _ _
                  _ = |(b : ℝ)| + |(d : ℝ)| * Real.log x := by
                      rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogx0]
                  _ ≤ |(b : ℝ)| + |(d : ℝ)| * Real.log 2 := by gcongr
              · rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_pos Real.pi_pos]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr.2 (le_of_lt Real.pi_pos)) (abs_nonneg _)
      have h1 := le_trans (hP_bd t hre_ge) (mul_le_mul_of_nonneg_left hpow_le hCP)
      have hcomb : (1 / (2 * Real.pi)) * ‖evalC P t * RqC q t‖ * Real.exp (-(t.re * Real.log x)) *
          ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ *
          ‖(-(b : ℂ) - (d : ℂ) * (Real.log x : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ *
          ‖gammaNegDeriv κ y‖ ≤
          (1 / (2 * Real.pi)) * (CP * (M_pt ^ D * (1 + |y|) ^ D)) * 1 *
          (K₀ * Real.exp (-(Real.pi * |y|))) *
          ((|(b : ℝ)| + |(d : ℝ)| * Real.log 2) + |(d : ℝ)| * (Real.pi * K₀)) * (κ + 1) := by
        gcongr
        exact htr.1
      refine le_trans hcomb ?_
      unfold K; apply le_of_eq; ring
    · filter_upwards with y
      have hlog : Tendsto (fun x : ℝ => (Real.log x : ℂ)) (𝓝[>] 1) (𝓝 (Real.log 1 : ℂ)) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuousAt_log (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds))
      unfold WnegX
      refine (Tendsto.mul ?_ tendsto_const_nhds)
      refine Tendsto.mul tendsto_const_nhds ?_
      refine Tendsto.mul (Tendsto.mul (Tendsto.mul tendsto_const_nhds
        (Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlog))) tendsto_const_nhds) ?_
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hlog)).sub tendsto_const_nhds
  have hRHS : Tendsto (fun x : ℝ => (SwExpanded q b d (-x) P : ℂ)) (𝓝[>] 1) (𝓝 (SwExpanded q b d (-1) P : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_SwExpanded_neg_one q b d P)
  have hLHS' : Tendsto (fun x : ℝ => (SwExpanded q b d (-x) P : ℂ))
      (𝓝[>] 1) (𝓝 (bentInt q κ (fun t => evalC P t * WnegX q b d 1 t))) := by
    refine hLHS.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact bentInt_WnegX_eq_Sw q b d hx hκ0 P
  exact tendsto_nhds_unique hLHS' hRHS

/-! ### Part 4: Heine-Ready Packaging of Proposition 2.4 -/

/-- Hairpin contour parametrization `γ_+ : Fin 3 × ℝ → ℂ` (for Heine's determinant identity). -/
noncomputable def gammaPosParam (q : ℕ) : Fin 3 × ℝ → ℂ
  | (⟨0, _⟩, s) => (s : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I
  | (⟨1, _⟩, s) => (s : ℂ) + ((1 / 2 : ℝ) : ℂ) * I
  | (⟨2, _⟩, s) => (x0 q : ℂ) + (s : ℂ) * I

/-- Hairpin contour weight `w_+ : Fin 3 × ℝ → ℂ` absorbing orientation signs. -/
noncomputable def weightPosParam (q : ℕ) (z b d : ℤ) : Fin 3 × ℝ → ℂ
  | (⟨0, _⟩, s) => WposW q b d (z : ℝ) ((s : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I)
  | (⟨1, _⟩, s) => -WposW q b d (z : ℝ) ((s : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)
  | (⟨2, _⟩, s) => -I * WposW q b d (z : ℝ) ((x0 q : ℂ) + (s : ℂ) * I)

/-- Measure on `Fin 3 × ℝ` corresponding to the 3 legs of `γ_+`:
legs 0, 1 on `Ioi (x0 q)` and leg 2 on `Ioc (-1/2) (1/2)`. -/
noncomputable def muPos (q : ℕ) : Measure (Fin 3 × ℝ) :=
  Measure.map (Prod.mk (0 : Fin 3)) (volume.restrict (Ioi (x0 q))) +
  Measure.map (Prod.mk (1 : Fin 3)) (volume.restrict (Ioi (x0 q))) +
  Measure.map (Prod.mk (2 : Fin 3)) (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))

private lemma measurableEmbedding_prodMk_fin3 (i : Fin 3) :
    MeasurableEmbedding (Prod.mk i : ℝ → Fin 3 × ℝ) where
  injective := fun _ _ h => (Prod.mk.inj h).2
  measurable := measurable_const.prodMk measurable_id
  measurableSet_image' := fun s hs => by
    have heq : Prod.mk i '' s = ({i} : Set (Fin 3)) ×ˢ s := by
      ext ⟨j, y⟩; simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]
      exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1.symm, h2 ▸ ha⟩, fun ⟨h1, hy⟩ => ⟨y, hy, h1.symm, rfl⟩⟩
    rw [heq]; exact (measurableSet_singleton i).prod hs

instance instSigmaFinite_muPos (q : ℕ) : SigmaFinite (muPos q) := by
  unfold muPos
  have h0 : SigmaFinite (Measure.map (Prod.mk (0 : Fin 3)) (volume.restrict (Ioi (x0 q)))) :=
    (measurableEmbedding_prodMk_fin3 0).sigmaFinite_map
  have h1 : SigmaFinite (Measure.map (Prod.mk (1 : Fin 3)) (volume.restrict (Ioi (x0 q)))) :=
    (measurableEmbedding_prodMk_fin3 1).sigmaFinite_map
  have h2 : SigmaFinite (Measure.map (Prod.mk (2 : Fin 3)) (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))) :=
    (measurableEmbedding_prodMk_fin3 2).sigmaFinite_map
  infer_instance

/-- **Proposition 2.4(1) (Positive Regime `z ≥ 3`)**:
Under `a + b log(1 - 1/z) + d dilog(1/z) = 0`, for every `m : ℕ`,
`(Lq q z a b d (X ^ m) : ℂ) = ∫ s, (gammaPosParam q s) ^ m * weightPosParam q z b d s ∂(muPos q)`. -/
theorem prop_2_4_contour_pos (q : ℕ) {z a b d : ℤ} (hz : 3 ≤ z)
    (hrel : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) + (d : ℝ) * dilog (1 / (z : ℝ)) = 0)
    (m : ℕ) :
    Integrable (fun s => (gammaPosParam q s) ^ m * weightPosParam q z b d s) (muPos q) ∧
    (Lq q z a b d (Polynomial.X ^ m) : ℂ) =
      ∫ s, (gammaPosParam q s) ^ m * weightPosParam q z b d s ∂(muPos q) := by
  have hz_gt : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (show (1 : ℤ) < z by omega)
  have hleg0 : IntegrableOn (fun s : ℝ => ((s : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I) ^ m *
      WposW q b d (z : ℝ) ((s : ℂ) + ((-1 / 2 : ℝ) : ℂ) * I)) (Ioi (x0 q)) volume := by
    simpa [evalC_pow, evalC_X] using integrableOn_WposW_horiz q b d hz_gt (Polynomial.X ^ m) (y := -1 / 2) (by norm_num)
  have hleg1 : IntegrableOn (fun s : ℝ => ((s : ℂ) + ((1 / 2 : ℝ) : ℂ) * I) ^ m *
      (-WposW q b d (z : ℝ) ((s : ℂ) + ((1 / 2 : ℝ) : ℂ) * I))) (Ioi (x0 q)) volume := by
    have h := integrableOn_WposW_horiz q b d hz_gt (Polynomial.X ^ m) (y := 1 / 2) (by norm_num)
    simpa [evalC_pow, evalC_X, mul_neg] using h.neg
  have hleg2 : IntegrableOn (fun s : ℝ => ((x0 q : ℂ) + (s : ℂ) * I) ^ m *
      (-I * WposW q b d (z : ℝ) ((x0 q : ℂ) + (s : ℂ) * I))) (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) volume := by
    have hcont : ContinuousOn (fun s : ℝ => ((x0 q : ℂ) + (s : ℂ) * I) ^ m *
        (-I * WposW q b d (z : ℝ) ((x0 q : ℂ) + (s : ℂ) * I))) (Icc (-1 / 2) (1 / 2)) := by
      intro s _
      have hsn : Complex.sin ((Real.pi : ℂ) * ((x0 q : ℂ) + (s : ℂ) * I)) ≠ 0 := by
        have hvt := (trig_bounds_vertical (paramB q : ℤ) s).1
        have heq : (x0 q : ℂ) + (s : ℂ) * I = (((paramB q : ℤ) : ℝ) + 1 / 2 : ℝ) + (s : ℂ) * I := by
          unfold x0; simp
        rw [heq]; intro h0; rw [h0, norm_zero] at hvt; linarith [Real.cosh_pos (Real.pi * s)]
      have hne : ∀ k ∈ Finset.range (paramA q + 1), ((x0 q : ℂ) + (s : ℂ) * I) + (k : ℂ) ≠ 0 := fun k _ h0 => by
        have hre := congrArg Complex.re h0; simp [x0] at hre
        linarith [Nat.cast_nonneg (α := ℝ) (paramB q), Nat.cast_nonneg (α := ℝ) k]
      have h1 : ContinuousAt (fun w : ℂ => evalC (Polynomial.X ^ m) w * RqC q w) ((x0 q : ℂ) + (s : ℂ) * I) :=
        (hasDerivAt_mul_RqC q (Polynomial.X ^ m) hne).continuousAt
      have heq : (fun w : ℂ => w ^ m * (-I * WposW q b d (z : ℝ) w)) = fun w =>
          (evalC (Polynomial.X ^ m) w * RqC q w) *
            (-I * (1 / (2 * (Real.pi : ℂ) * I)) * Complex.exp (-w * (Real.log (z : ℝ) : ℂ)) *
            ((-(b : ℂ) - (d : ℂ) * (Real.log (z : ℝ) : ℂ)) *
                ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * w) / Complex.sin ((Real.pi : ℂ) * w)) -
              (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * w) ^ 2))) := by
        ext w; unfold WposW; simp [evalC_pow, evalC_X]; ring
      have h2 : ContinuousAt (fun w : ℂ => w ^ m * (-I * WposW q b d (z : ℝ) w)) ((x0 q : ℂ) + (s : ℂ) * I) := by
        rw [heq]
        refine h1.mul ((continuousAt_const.mul (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).continuousAt).mul ?_)
        refine (continuousAt_const.mul ((continuousAt_const.mul (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).div
          (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsn)).sub ?_
        exact continuousAt_const.mul (continuousAt_const.div
          (((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousAt) (pow_ne_zero 2 hsn))
      exact (h2.comp (f := fun s : ℝ => (x0 q : ℂ) + (s : ℂ) * I) (by fun_prop)).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  set g : Fin 3 × ℝ → ℂ := fun s => (gammaPosParam q s) ^ m * weightPosParam q z b d s
  have hemb0 : MeasurableEmbedding (Prod.mk (0 : Fin 3) : ℝ → Fin 3 × ℝ) :=
    measurableEmbedding_prodMk_fin3 0
  have hemb1 : MeasurableEmbedding (Prod.mk (1 : Fin 3) : ℝ → Fin 3 × ℝ) :=
    measurableEmbedding_prodMk_fin3 1
  have hemb2 : MeasurableEmbedding (Prod.mk (2 : Fin 3) : ℝ → Fin 3 × ℝ) :=
    measurableEmbedding_prodMk_fin3 2
  have hint0 : Integrable g (Measure.map (Prod.mk (0 : Fin 3)) (volume.restrict (Ioi (x0 q)))) :=
    hemb0.integrable_map_iff.mpr hleg0
  have hint1 : Integrable g (Measure.map (Prod.mk (1 : Fin 3)) (volume.restrict (Ioi (x0 q)))) :=
    hemb1.integrable_map_iff.mpr hleg1
  have hint2 : Integrable g (Measure.map (Prod.mk (2 : Fin 3)) (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))) :=
    hemb2.integrable_map_iff.mpr hleg2
  have hint : Integrable g (muPos q) := by
    unfold muPos
    exact (hint0.add_measure hint1).add_measure hint2
  refine ⟨hint, ?_⟩
  have hsum_int : ∫ s, g s ∂(muPos q) =
      (∫ s, g ((0 : Fin 3), s) ∂(volume.restrict (Ioi (x0 q)))) +
      (∫ s, g ((1 : Fin 3), s) ∂(volume.restrict (Ioi (x0 q)))) +
      (∫ s, g ((2 : Fin 3), s) ∂(volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))) := by
    unfold muPos
    rw [integral_add_measure (hint0.add_measure hint1) hint2, integral_add_measure hint0 hint1,
      hemb0.integral_map, hemb1.integral_map, hemb2.integral_map]
  rw [hsum_int]
  have hhp := hairpinInt_WposW_eq_Sw q b d hz_gt (Polynomial.X ^ m)
  rw [SwExpanded_eq_Lq q z a b d (Polynomial.X ^ m) hrel, Complex.ofReal_ratCast] at hhp
  rw [← hhp]
  unfold hairpinInt g gammaPosParam weightPosParam
  simp only [evalC_pow, evalC_X, mul_neg, integral_neg, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have h2 : ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((x0 q : ℂ) + (y : ℂ) * I) ^ m * (-I * WposW q b d (z : ℝ) ((x0 q : ℂ) + (y : ℂ) * I)) =
      -I * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((x0 q : ℂ) + (y : ℂ) * I) ^ m * WposW q b d (z : ℝ) ((x0 q : ℂ) + (y : ℂ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => by ring
  rw [h2]; ring

/-- **Proposition 2.4(2) (Negative Regime `z ≤ -1`, including `z = -1`)**:
Under `a + b log(1 - 1/z) + d dilog(1/z) = 0`, for every `κ > 0` and every `m : ℕ`,
`(Lq q z a b d (X ^ m) : ℂ) = ∫ y : ℝ, (gammaNegPt q κ y) ^ m * (WnegX q b d |z| (gammaNegPt q κ y) * gammaNegDeriv κ y)`. -/
theorem prop_2_4_contour_neg (q : ℕ) {z a b d : ℤ} (hz : z ≤ -1) {κ : ℝ} (hκ0 : 0 < κ)
    (hrel : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) + (d : ℝ) * dilog (1 / (z : ℝ)) = 0)
    (m : ℕ) :
    Integrable (fun y : ℝ => (gammaNegPt q κ y) ^ m * (WnegX q b d |(z : ℝ)| (gammaNegPt q κ y) * gammaNegDeriv κ y)) volume ∧
    (Lq q z a b d (Polynomial.X ^ m) : ℂ) =
      ∫ y : ℝ, (gammaNegPt q κ y) ^ m * (WnegX q b d |(z : ℝ)| (gammaNegPt q κ y) * gammaNegDeriv κ y) := by
  have hz_abs : |(z : ℝ)| = -(z : ℝ) := abs_of_neg (by exact_mod_cast (show z < 0 by omega))
  have hx_ge : (1 : ℝ) ≤ |(z : ℝ)| := by rw [hz_abs]; exact_mod_cast (show (1 : ℤ) ≤ -z by omega)
  have hint : Integrable (fun y : ℝ => (gammaNegPt q κ y) ^ m *
      (WnegX q b d |(z : ℝ)| (gammaNegPt q κ y) * gammaNegDeriv κ y)) volume := by
    have h := integrable_WnegX_bent q b d hx_ge hκ0 (Polynomial.X ^ m)
    simpa [evalC_pow, evalC_X, mul_assoc] using h
  refine ⟨hint, ?_⟩
  have hsw : bentInt q κ (fun t => evalC (Polynomial.X ^ m) t * WnegX q b d |(z : ℝ)| t) =
      (SwExpanded q b d (z : ℝ) (Polynomial.X ^ m) : ℂ) := by
    by_cases hz1 : z = -1
    · subst hz1
      have habs1 : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
      rw [habs1]
      simpa using bentInt_WnegX_one_eq_Sw q b d hκ0 (Polynomial.X ^ m)
    · have hx_gt : (1 : ℝ) < |(z : ℝ)| := by rw [hz_abs]; exact_mod_cast (show (1 : ℤ) < -z by omega)
      have h := bentInt_WnegX_eq_Sw q b d hx_gt hκ0 (Polynomial.X ^ m)
      have hneg_abs : -|(z : ℝ)| = (z : ℝ) := by rw [hz_abs, neg_neg]
      rwa [hneg_abs] at h
  rw [SwExpanded_eq_Lq q z a b d (Polynomial.X ^ m) hrel, Complex.ofReal_ratCast] at hsw
  rw [← hsw]
  unfold bentInt
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [evalC_pow, evalC_X, mul_assoc]

end LinearIndependenceLog2Pi2
