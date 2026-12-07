import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import LinearIndependenceLog2Pi2.ExactOddIntegral

namespace LinearIndependenceLog2Pi2

open Complex Filter Topology MeasureTheory intervalIntegral
open scoped Real

/-!
# Prime Number Theorem and Weighted Prime Summation (Lemma 5.1)

This file gives a self-contained, zero-axiom proof of the Prime Number Theorem in Chebyshev's
form `Chebyshev.theta x / x → 1` via Newman's analytic Tauberian theorem (Zagier's 1997 proof),
and deduces Lemma 5.1 (`pnt_weighted_sum`) and its specialization `pnt_phiOdd_asymptotic` to the
odd-prime density `phiOdd` from `ExactOddIntegral.lean`.
-/

/-! ## Section 1: Primitives on Open Rectangles and Cauchy's Formula on a Truncated Disk -/

section TruncatedDiskCauchy

/-- Open axis-aligned rectangle `(x₁, x₂) × (y₁, y₂)` in `ℂ`. -/
private def openRect (x₁ x₂ y₁ y₂ : ℝ) : Set ℂ :=
  {z : ℂ | x₁ < z.re ∧ z.re < x₂ ∧ y₁ < z.im ∧ z.im < y₂}

private lemma isOpen_openRect (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (openRect x₁ x₂ y₁ y₂) := by
  have h1 : IsOpen {z : ℂ | x₁ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < x₂} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | y₁ < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {z : ℂ | z.im < y₂} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma rectangle_subset_openRect {x₁ x₂ y₁ y₂ : ℝ} {z w : ℂ}
    (hz : z ∈ openRect x₁ x₂ y₁ y₂) (hw : w ∈ openRect x₁ x₂ y₁ y₂) :
    Complex.Rectangle z w ⊆ openRect x₁ x₂ y₁ y₂ := by
  intro p hp
  rcases hp with ⟨hre, him⟩
  simp only [Set.mem_preimage, Set.mem_uIcc] at hre him
  rcases hz with ⟨hz1, hz2, hz3, hz4⟩
  rcases hw with ⟨hw1, hw2, hw3, hw4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hre with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rcases hre with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  · rcases him with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · rcases him with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

/-- Every holomorphic function on an open rectangle has a global primitive on that rectangle. -/
private lemma differentiableOn_openRect_isExactOn {x₁ x₂ y₁ y₂ : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openRect x₁ x₂ y₁ y₂))
    (z₀ : ℂ) (hz₀ : z₀ ∈ openRect x₁ x₂ y₁ y₂) :
    Complex.IsExactOn f (openRect x₁ x₂ y₁ y₂) := by
  refine ⟨fun w => Complex.wedgeIntegral z₀ w f, fun z hz => ?_⟩
  have hopen := isOpen_openRect x₁ x₂ y₁ y₂
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  have hcons : Complex.IsConservativeOn f (openRect x₁ x₂ y₁ y₂) := hf.isConservativeOn
  have hderiv_local : HasDerivAt (fun w => Complex.wedgeIntegral z w f) (f z) z :=
    (hcons.mono hball).hasDerivAt_wedgeIntegral (hf.continuousOn.mono hball) (Metric.mem_ball_self hr)
  have hadd : ∀ w ∈ openRect x₁ x₂ y₁ y₂,
      Complex.wedgeIntegral z₀ w f = Complex.wedgeIntegral z₀ z f + Complex.wedgeIntegral z w f := by
    intro w hw
    have hp1 : (z.re : ℂ) + (z₀.im : ℂ) * I ∈ openRect x₁ x₂ y₁ y₂ := by
      simp [openRect, hz.1, hz.2.1, hz₀.2.2.1, hz₀.2.2.2]
    have hp2 : (w.re : ℂ) + (z.im : ℂ) * I ∈ openRect x₁ x₂ y₁ y₂ := by
      simp [openRect, hw.1, hw.2.1, hz.2.2.1, hz.2.2.2]
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((z.re : ℂ) + (z₀.im : ℂ) * I) ((w.re : ℂ) + (z.im : ℂ) * I)
      (hf.mono (rectangle_subset_openRect hp1 hp2))
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add] at hrect
    have hcont_h : ∀ y, y₁ < y → y < y₂ → ∀ a b, x₁ < a → a < x₂ → x₁ < b → b < x₂ →
        IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b := by
      intro y hy1 hy2 a b ha1 ha2 hb1 hb2
      apply ContinuousOn.intervalIntegrable
      refine hf.continuousOn.comp (by fun_prop) ?_
      intro x hx
      simp only [Set.mem_uIcc] at hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      · rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      · rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
      · exact hy1
      · exact hy2
    have hcont_v : ∀ x, x₁ < x → x < x₂ → ∀ a b, y₁ < a → a < y₂ → y₁ < b → b < y₂ →
        IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + (y : ℂ) * I)) volume a b := by
      intro x hx1 hx2 a b ha1 ha2 hb1 hb2
      apply ContinuousOn.intervalIntegrable
      refine hf.continuousOn.comp (by fun_prop) ?_
      intro y hy
      simp only [Set.mem_uIcc] at hy
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      · exact hx1
      · exact hx2
      · rcases hy with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      · rcases hy with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    have hh1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_h z₀.im hz₀.2.2.1 hz₀.2.2.2 z₀.re z.re hz₀.1 hz₀.2.1 hz.1 hz.2.1)
      (hcont_h z₀.im hz₀.2.2.1 hz₀.2.2.2 z.re w.re hz.1 hz.2.1 hw.1 hw.2.1)
    have hv1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_v w.re hw.1 hw.2.1 z₀.im z.im hz₀.2.2.1 hz₀.2.2.2 hz.2.2.1 hz.2.2.2)
      (hcont_v w.re hw.1 hw.2.1 z.im w.im hz.2.2.1 hz.2.2.2 hw.2.2.1 hw.2.2.2)
    simp only [Complex.wedgeIntegral, smul_eq_mul] at hrect ⊢
    linear_combination -hh1 - I * hv1 + hrect
  have hev : (fun w => Complex.wedgeIntegral z₀ w f) =ᶠ[𝓝 z]
      (fun w => Complex.wedgeIntegral z₀ z f + Complex.wedgeIntegral z w f) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hadd w hw
  exact (hderiv_local.const_add _).congr_of_eventuallyEq hev

/-- Circular-arc parametrization `θ ↦ R * exp(i θ)` and its derivative. -/
private noncomputable def arcParam (R : ℝ) (θ : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp ((θ : ℂ) * I)

private lemma arcParam_re (R θ : ℝ) : (arcParam R θ).re = R * Real.cos θ := by
  simp [arcParam, Complex.exp_ofReal_mul_I_re]

private lemma arcParam_im (R θ : ℝ) : (arcParam R θ).im = R * Real.sin θ := by
  simp [arcParam, Complex.exp_ofReal_mul_I_im]

private lemma hasDerivAt_arcParam (R θ : ℝ) :
    HasDerivAt (arcParam R) (I * arcParam R θ) θ := by
  unfold arcParam
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const I
  have h2 := h1.cexp
  have h3 := h2.const_mul (R : ℂ)
  convert h3 using 1
  ring

private lemma continuous_arcParam (R : ℝ) : Continuous (arcParam R) := by
  unfold arcParam; fun_prop

/-- Vertical-segment parametrization `y ↦ -δ + i y` and its derivative. -/
private noncomputable def vertParam (δ : ℝ) (y : ℝ) : ℂ :=
  -(δ : ℂ) + (y : ℂ) * I

private lemma vertParam_re (δ y : ℝ) : (vertParam δ y).re = -δ := by
  simp [vertParam]

private lemma vertParam_im (δ y : ℝ) : (vertParam δ y).im = y := by
  simp [vertParam]

private lemma hasDerivAt_vertParam (δ y : ℝ) :
    HasDerivAt (vertParam δ) I y := by
  unfold vertParam
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
  simpa using h1.const_add (-(δ : ℂ))

private lemma continuous_vertParam (δ : ℝ) : Continuous (vertParam δ) := by
  unfold vertParam; fun_prop

/-- Contour integral of `f` along the boundary of the truncated disk `{|z| ≤ R, Re(z) ≥ -δ}`
oriented counterclockwise, where `θ₀ = arccos (-δ / R)` and `y₀ = R * sin θ₀`. -/
private noncomputable def truncDiskIntegral (R δ : ℝ) (f : ℂ → ℂ) : ℂ :=
  let θ₀ := Real.arccos (-δ / R)
  let y₀ := R * Real.sin θ₀
  (∫ θ in (-θ₀)..θ₀, f (arcParam R θ) * (I * arcParam R θ)) +
  (∫ y in y₀..(-y₀), f (vertParam δ y) * I)

private lemma arcParam_endpoints {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    let θ₀ := Real.arccos (-δ / R)
    let y₀ := R * Real.sin θ₀
    arcParam R θ₀ = vertParam δ y₀ ∧ arcParam R (-θ₀) = vertParam δ (-y₀) := by
  have hR : 0 < R := lt_trans hδ hδR
  have hle1 : -δ / R ≤ 1 := by rw [div_le_one hR]; linarith
  have hge1 : -1 ≤ -δ / R := by rw [le_div_iff₀ hR]; linarith
  have hcos : Real.cos (Real.arccos (-δ / R)) = -δ / R := Real.cos_arccos hge1 hle1
  constructor
  · apply Complex.ext
    · rw [arcParam_re, vertParam_re, hcos]; field_simp [ne_of_gt hR]
    · rw [arcParam_im, vertParam_im]
  · apply Complex.ext
    · rw [arcParam_re, vertParam_re, Real.cos_neg, hcos]; field_simp [ne_of_gt hR]
    · rw [arcParam_im, vertParam_im, Real.sin_neg]; ring

private lemma arcParam_mem_openRect {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    {θ : ℝ} (hθ : θ ∈ Set.uIcc (-Real.arccos (-δ / R)) (Real.arccos (-δ / R))) :
    arcParam R θ ∈ openRect (-2 * δ) (2 * R) (-2 * R) (2 * R) := by
  have hR : 0 < R := lt_trans hδ hδR
  set θ₀ := Real.arccos (-δ / R)
  have hle1 : -δ / R ≤ 1 := by rw [div_le_one hR]; linarith
  have hge1 : -1 ≤ -δ / R := by rw [le_div_iff₀ hR]; linarith
  have hθ₀_pos : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hθ₀_le_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi _
  have hcos_θ₀ : Real.cos θ₀ = -δ / R := Real.cos_arccos hge1 hle1
  rw [Set.uIcc_of_le (by linarith)] at hθ
  have hcos_ge : -δ / R ≤ Real.cos θ := by
    have habs : |θ| ≤ θ₀ := abs_le.mpr hθ
    have h1 : Real.cos θ₀ ≤ Real.cos |θ| :=
      Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, le_trans habs hθ₀_le_pi⟩
        ⟨hθ₀_pos, hθ₀_le_pi⟩ habs
    rw [Real.cos_abs, hcos_θ₀] at h1
    exact h1
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin_abs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hre1 : -δ ≤ R * Real.cos θ := by
    have := mul_le_mul_of_nonneg_left hcos_ge (le_of_lt hR)
    field_simp [ne_of_gt hR] at this
    linarith
  have hsin_lo : -1 ≤ Real.sin θ := (abs_le.mp hsin_abs).1
  have hsin_hi : Real.sin θ ≤ 1 := (abs_le.mp hsin_abs).2
  change -2 * δ < (arcParam R θ).re ∧ (arcParam R θ).re < 2 * R ∧
    -2 * R < (arcParam R θ).im ∧ (arcParam R θ).im < 2 * R
  rw [arcParam_re, arcParam_im]
  refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma vertParam_mem_openRect {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R)
    {y : ℝ} (hy : y ∈ Set.uIcc (R * Real.sin (Real.arccos (-δ / R)))
      (-(R * Real.sin (Real.arccos (-δ / R))))) :
    vertParam δ y ∈ openRect (-2 * δ) (2 * R) (-2 * R) (2 * R) := by
  have hR : 0 < R := lt_trans hδ hδR
  set θ₀ := Real.arccos (-δ / R)
  have hsin_nn : 0 ≤ Real.sin θ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hsin_le : Real.sin θ₀ ≤ 1 := Real.sin_le_one _
  have hy₀_nn : 0 ≤ R * Real.sin θ₀ := mul_nonneg (le_of_lt hR) hsin_nn
  have hy₀_le : R * Real.sin θ₀ ≤ R := by nlinarith
  rw [Set.uIcc_of_ge (by linarith)] at hy
  rcases hy with ⟨hy1, hy2⟩
  change -2 * δ < (vertParam δ y).re ∧ (vertParam δ y).re < 2 * R ∧
    -2 * R < (vertParam δ y).im ∧ (vertParam δ y).im < 2 * R
  rw [vertParam_re, vertParam_im]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Cauchy's theorem on the truncated disk `{|z| ≤ R, Re(z) ≥ -δ}` for a function holomorphic
on the enclosing open rectangle `(-2δ, 2R) × (-2R, 2R)`. -/
private lemma truncDiskIntegral_eq_zero {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openRect (-2 * δ) (2 * R) (-2 * R) (2 * R))) :
    truncDiskIntegral R δ f = 0 := by
  have hR : 0 < R := lt_trans hδ hδR
  have hz₀ : (0 : ℂ) ∈ openRect (-2 * δ) (2 * R) (-2 * R) (2 * R) := by
    simp [openRect]; constructor <;> linarith
  obtain ⟨P, hP⟩ := differentiableOn_openRect_isExactOn hf 0 hz₀
  set θ₀ := Real.arccos (-δ / R)
  set y₀ := R * Real.sin θ₀
  have hFTC_arc : (∫ θ in (-θ₀)..θ₀, f (arcParam R θ) * (I * arcParam R θ)) =
      P (arcParam R θ₀) - P (arcParam R (-θ₀)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => P (arcParam R θ))
    · intro θ hθ
      exact (hP _ (arcParam_mem_openRect hδ hδR hθ)).comp θ (hasDerivAt_arcParam R θ)
    · apply ContinuousOn.intervalIntegrable
      have hf_cont : ContinuousOn (fun θ => f (arcParam R θ)) (Set.uIcc (-θ₀) θ₀) :=
        hf.continuousOn.comp (continuous_arcParam R).continuousOn
          (fun θ hθ => arcParam_mem_openRect hδ hδR hθ)
      exact hf_cont.mul (continuous_const.mul (continuous_arcParam R)).continuousOn
  have hFTC_vert : (∫ y in y₀..(-y₀), f (vertParam δ y) * I) =
      P (vertParam δ (-y₀)) - P (vertParam δ y₀) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => P (vertParam δ y))
    · intro y hy
      exact (hP _ (vertParam_mem_openRect hδ hδR hy)).comp y (hasDerivAt_vertParam δ y)
    · apply ContinuousOn.intervalIntegrable
      have hf_cont : ContinuousOn (fun y => f (vertParam δ y)) (Set.uIcc y₀ (-y₀)) :=
        hf.continuousOn.comp (continuous_vertParam δ).continuousOn
          (fun y hy => vertParam_mem_openRect hδ hδR hy)
      exact hf_cont.mul continuousOn_const
  obtain ⟨hend1, hend2⟩ := arcParam_endpoints hδ hδR
  unfold truncDiskIntegral
  dsimp only
  rw [hFTC_arc, hFTC_vert, hend1, hend2]
  ring

/-- The contour integral of `1 / z` around the truncated disk `{|z| ≤ R, Re(z) ≥ -δ}` is `2πi`. -/
private lemma truncDiskIntegral_inv {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) :
    truncDiskIntegral R δ (fun z => z⁻¹) = 2 * (Real.pi : ℂ) * I := by
  have hR : 0 < R := lt_trans hδ hδR
  set θ₀ := Real.arccos (-δ / R)
  set y₀ := R * Real.sin θ₀
  have hle1 : -δ / R ≤ 1 := by rw [div_le_one hR]; linarith
  have hge1 : -1 ≤ -δ / R := by rw [le_div_iff₀ hR]; linarith
  have hcos_θ₀ : Real.cos θ₀ = -δ / R := Real.cos_arccos hge1 hle1
  have hθ₀_gt : Real.pi / 2 < θ₀ := by
    have hneg : -δ / R < 0 := div_neg_of_neg_of_pos (by linarith) hR
    have : Real.arccos 0 < Real.arccos (-δ / R) :=
      Real.strictAntiOn_arccos ⟨hge1, hle1⟩ ⟨by norm_num, by norm_num⟩ hneg
    rwa [Real.arccos_zero] at this
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    have hgt : -1 < -δ / R := by rw [lt_div_iff₀ hR]; linarith
    have : Real.arccos (-δ / R) < Real.arccos (-1) :=
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨hge1, hle1⟩ hgt
    rwa [Real.arccos_neg_one] at this
  have harc : (∫ θ in (-θ₀)..θ₀, (arcParam R θ)⁻¹ * (I * arcParam R θ)) = 2 * (θ₀ : ℂ) * I := by
    have hne : ∀ θ : ℝ, arcParam R θ ≠ 0 := fun θ =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)) (Complex.exp_ne_zero _)
    have hcongr : ∀ θ, (arcParam R θ)⁻¹ * (I * arcParam R θ) = I := fun θ => by
      rw [← mul_assoc, mul_comm _ I, mul_assoc, inv_mul_cancel₀ (hne θ), mul_one]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  have hvert : (∫ y in y₀..(-y₀), (vertParam δ y)⁻¹ * I) = 2 * ((Real.pi - θ₀ : ℝ) : ℂ) * I := by
    have hFTC : (∫ y in y₀..(-y₀), (vertParam δ y)⁻¹ * I) =
        Complex.log (-vertParam δ (-y₀)) - Complex.log (-vertParam δ y₀) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Complex.log (-vertParam δ y))
      · intro y _
        have hpos : 0 < (-vertParam δ y).re := by
          simp [vertParam, hδ]
        have hslit : -vertParam δ y ∈ Complex.slitPlane := Or.inl hpos
        have h1 : HasDerivAt (fun t : ℝ => -vertParam δ t) (-I) y :=
          (hasDerivAt_vertParam δ y).neg
        have hlog : HasDerivAt Complex.log ((-vertParam δ y)⁻¹) (-vertParam δ y) :=
          Complex.hasDerivAt_log hslit
        have hc := ((hlog.hasFDerivAt.restrictScalars ℝ).comp y h1.hasFDerivAt).hasDerivAt
        change HasDerivAt (fun t : ℝ => Complex.log (-vertParam δ t)) _ y at hc
        convert hc using 1
        simp [inv_neg, mul_comm]
      · apply ContinuousOn.intervalIntegrable
        have hne : ∀ y : ℝ, vertParam δ y ≠ 0 := fun y hy => by
          have := congr_arg Complex.re hy
          simp [vertParam] at this
          linarith
        exact ((continuous_vertParam δ).continuousOn.inv₀ (fun y _ => hne y)).mul continuousOn_const
    rw [hFTC]
    set φ : ℝ := Real.pi - θ₀
    have hφ_pos : 0 < φ := by linarith
    have hφ_lt : φ < Real.pi / 2 := by linarith
    have hexpR : Complex.exp (Real.log R : ℂ) = (R : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hR]
    have hpos_val : -vertParam δ (-y₀) = Complex.exp ((Real.log R : ℂ) + (φ : ℂ) * I) := by
      rw [Complex.exp_add, hexpR]
      apply Complex.ext
      · simp only [Complex.neg_re, vertParam_re, neg_neg, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
          sub_zero, φ, Real.cos_pi_sub, hcos_θ₀]
        field_simp [ne_of_gt hR]
      · simp only [Complex.neg_im, vertParam_im, neg_neg, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
          add_zero, φ, Real.sin_pi_sub, y₀]
    have hneg_val : -vertParam δ y₀ = Complex.exp ((Real.log R : ℂ) + ((-φ : ℝ) : ℂ) * I) := by
      rw [Complex.exp_add, hexpR]
      apply Complex.ext
      · simp only [Complex.neg_re, vertParam_re, neg_neg, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
          sub_zero, Real.cos_neg, φ, Real.cos_pi_sub, hcos_θ₀]
        field_simp [ne_of_gt hR]
      · simp only [Complex.neg_im, vertParam_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
          add_zero, Real.sin_neg, φ, Real.sin_pi_sub, y₀]
        ring
    have hlog1 : Complex.log (-vertParam δ (-y₀)) = (Real.log R : ℂ) + (φ : ℂ) * I := by
      rw [hpos_val]
      apply Complex.log_exp
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        linarith [Real.pi_pos]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        linarith [Real.pi_pos]
    have hlog2 : Complex.log (-vertParam δ y₀) = (Real.log R : ℂ) + ((-φ : ℝ) : ℂ) * I := by
      rw [hneg_val]
      apply Complex.log_exp
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        linarith [Real.pi_pos]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        linarith [Real.pi_pos]
    rw [hlog1, hlog2]
    push_cast
    ring
  unfold truncDiskIntegral
  dsimp only
  rw [harc, hvert]
  push_cast
  ring

/-- Cauchy's integral formula at `0` on the truncated disk `{|z| ≤ R, Re(z) ≥ -δ}`:
`∫_γ (f z / z) dz = 2πi f(0)`. -/
private lemma truncDiskIntegral_div_eq {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (openRect (-2 * δ) (2 * R) (-2 * R) (2 * R))) :
    truncDiskIntegral R δ (fun z => f z / z) = 2 * (Real.pi : ℂ) * I * f 0 := by
  have hR : 0 < R := lt_trans hδ hδR
  have hopen := isOpen_openRect (-2 * δ) (2 * R) (-2 * R) (2 * R)
  have hz₀ : (0 : ℂ) ∈ openRect (-2 * δ) (2 * R) (-2 * R) (2 * R) := by
    simp [openRect]; constructor <;> linarith
  have hdslope : DifferentiableOn ℂ (dslope f 0) (openRect (-2 * δ) (2 * R) (-2 * R) (2 * R)) :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds hz₀)).mpr hf
  have hzero := truncDiskIntegral_eq_zero hδ hδR hdslope
  have hinv := truncDiskIntegral_inv hδ hδR
  set θ₀ := Real.arccos (-δ / R)
  set y₀ := R * Real.sin θ₀
  have harc_ne : ∀ θ : ℝ, arcParam R θ ≠ 0 := fun θ =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)) (Complex.exp_ne_zero _)
  have hvert_ne : ∀ y : ℝ, vertParam δ y ≠ 0 := fun y hy => by
    have := congr_arg Complex.re hy
    simp [vertParam] at this
    linarith
  have hdslope_arc : ∀ θ, dslope f 0 (arcParam R θ) * (I * arcParam R θ) =
      (f (arcParam R θ) / arcParam R θ) * (I * arcParam R θ) -
        f 0 * ((arcParam R θ)⁻¹ * (I * arcParam R θ)) := by
    intro θ
    rw [dslope_of_ne _ (harc_ne θ), slope_def_field, sub_zero]
    ring
  have hdslope_vert : ∀ y, dslope f 0 (vertParam δ y) * I =
      (f (vertParam δ y) / vertParam δ y) * I -
        f 0 * ((vertParam δ y)⁻¹ * I) := by
    intro y
    rw [dslope_of_ne _ (hvert_ne y), slope_def_field, sub_zero]
    ring
  have hint_arc_f : IntervalIntegrable
      (fun θ => (f (arcParam R θ) / arcParam R θ) * (I * arcParam R θ)) volume (-θ₀) θ₀ := by
    apply ContinuousOn.intervalIntegrable
    have hfc : ContinuousOn (fun θ => f (arcParam R θ)) (Set.uIcc (-θ₀) θ₀) :=
      hf.continuousOn.comp (continuous_arcParam R).continuousOn
        (fun θ hθ => arcParam_mem_openRect hδ hδR hθ)
    exact (hfc.div (continuous_arcParam R).continuousOn (fun θ _ => harc_ne θ)).mul
      (continuous_const.mul (continuous_arcParam R)).continuousOn
  have hint_arc_inv : IntervalIntegrable
      (fun θ => f 0 * ((arcParam R θ)⁻¹ * (I * arcParam R θ))) volume (-θ₀) θ₀ := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul
      (((continuous_arcParam R).continuousOn.inv₀ (fun θ _ => harc_ne θ)).mul
        (continuous_const.mul (continuous_arcParam R)).continuousOn)
  have hint_vert_f : IntervalIntegrable
      (fun y => (f (vertParam δ y) / vertParam δ y) * I) volume y₀ (-y₀) := by
    apply ContinuousOn.intervalIntegrable
    have hfc : ContinuousOn (fun y => f (vertParam δ y)) (Set.uIcc y₀ (-y₀)) :=
      hf.continuousOn.comp (continuous_vertParam δ).continuousOn
        (fun y hy => vertParam_mem_openRect hδ hδR hy)
    exact (hfc.div (continuous_vertParam δ).continuousOn (fun y _ => hvert_ne y)).mul
      continuousOn_const
  have hint_vert_inv : IntervalIntegrable
      (fun y => f 0 * ((vertParam δ y)⁻¹ * I)) volume y₀ (-y₀) := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul
      (((continuous_vertParam δ).continuousOn.inv₀ (fun y _ => hvert_ne y)).mul continuousOn_const)
  unfold truncDiskIntegral at hzero hinv ⊢
  dsimp only at hzero hinv ⊢
  simp_rw [hdslope_arc, hdslope_vert] at hzero
  rw [intervalIntegral.integral_sub hint_arc_f hint_arc_inv,
    intervalIntegral.integral_sub hint_vert_f hint_vert_inv,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
  linear_combination hzero + f 0 * hinv

end TruncatedDiskCauchy

/-! ## Section 2: Newman's Analytic Tauberian Theorem (Zagier 1997) -/

section NewmanTauberian

/-- Finite Laplace transform `g_T(z) = ∫_0^T f(t) e^{-z t} dt`. -/
private noncomputable def finLaplace (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))

private lemma finLaplace_zero (f : ℝ → ℝ) (T : ℝ) :
    finLaplace f T 0 = ∫ t in (0 : ℝ)..T, (f t : ℂ) := by
  simp [finLaplace]

private lemma differentiable_finLaplace {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : Measurable f) (hf_bdd : ∀ t, 0 ≤ t → |f t| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (finLaplace f T) := by
  intro z₀
  set B : ℝ := M * T * Real.exp ((‖z₀‖ + 1) * T)
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ))) (volume.restrict (Set.uIoc 0 T)) := by
    intro z
    exact ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (by fun_prop)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun t : ℝ => (f t : ℂ) * (-(t : ℂ) * Complex.exp (-z₀ * (t : ℂ))))
      (volume.restrict (Set.uIoc 0 T)) := by
    exact ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (by fun_prop)).aestronglyMeasurable
  have hint_F : IntervalIntegrable (fun t : ℝ => (f t : ℂ) * Complex.exp (-z₀ * (t : ℂ)))
      volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hmeas' : AEStronglyMeasurable
        (fun t : ℝ => (f t : ℂ) * Complex.exp (-z₀ * (t : ℂ))) (volume.restrict (Set.Ioc 0 T)) := by
      simpa [Set.uIoc_of_le hT] using hmeas_F z₀
    refine Integrable.mono' (integrableOn_const (C := M * Real.exp (‖z₀‖ * T))
      (hs := measure_Ioc_lt_top.ne)) hmeas' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht.1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [h1]
      have h2 : -z₀.re ≤ ‖z₀‖ := by
        have := neg_le_abs z₀.re
        have := Complex.abs_re_le_norm z₀
        linarith
      calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht0
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z₀)
    exact mul_le_mul (hf_bdd t ht0) (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hM
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z₀ 1)
    (F := fun z t => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t => (f t : ℂ) * (-(t : ℂ) * Complex.exp (-z * (t : ℂ))))
    (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas_F)
    hint_F
    hmeas_F'
    (by
      filter_upwards with t ht z hz
      rw [Set.uIoc_of_le hT] at ht
      have ht0 : 0 ≤ t := le_of_lt ht.1
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
        have h2 := norm_sub_norm_le z z₀
        linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [h1]
        have h2 : -z.re ≤ ‖z‖ := by
          have := neg_le_abs z.re
          have := Complex.abs_re_le_norm z
          linarith
        calc -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right h2 ht0
          _ ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right hz_norm ht0
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      have h1 : |f t| * (t * Real.exp (-z * (t : ℂ)).re) ≤
          M * (T * Real.exp ((‖z₀‖ + 1) * T)) := by
        refine mul_le_mul (hf_bdd t ht0) ?_ (by positivity) hM
        exact mul_le_mul ht.2 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hT
      simpa [B, mul_assoc] using h1)
    intervalIntegrable_const
    (by
      filter_upwards with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
          (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ))) z := h1.cexp
      have h3 := h2.const_mul (f t : ℂ)
      convert h3 using 1
      ring)
  exact hres.2.differentiableAt

private lemma norm_finLaplace_le_of_re_neg {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ t, 0 ≤ t → |f t| ≤ M) {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖finLaplace f T z‖ ≤ M * Real.exp (-z.re * T) / (-z.re) := by
  have hpos : 0 < -z.re := by linarith
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      ‖(f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤ M * Real.exp (-z.re * t) := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bdd t (le_of_lt ht.1)) (Real.exp_nonneg _)
  have hint : IntervalIntegrable (fun t : ℝ => M * Real.exp (-z.re * t)) volume 0 T :=
    (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have h1 : ‖finLaplace f T z‖ ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) :=
    intervalIntegral.norm_integral_le_of_norm_le hT (Filter.Eventually.of_forall hbound) hint
  have h2 : ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) =
      M * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    rw [intervalIntegral.integral_const_mul]
    have hFTC : ∫ t in (0 : ℝ)..T, Real.exp (-z.re * t) =
        Real.exp (-z.re * T) / (-z.re) - Real.exp (-z.re * 0) / (-z.re) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Real.exp (-z.re * t) / (-z.re))
      · intro t _
        have hd : HasDerivAt (fun s : ℝ => Real.exp (-z.re * s))
            (Real.exp (-z.re * t) * (-z.re)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-z.re)).exp
        convert hd.div_const (-z.re) using 1
        rw [mul_div_cancel_right₀ _ (ne_of_gt hpos)]
      · exact Continuous.intervalIntegrable (by fun_prop) 0 T
    rw [hFTC, mul_zero, Real.exp_zero]
    ring
  calc ‖finLaplace f T z‖
      ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-z.re * t) := h1
    _ = M * (Real.exp (-z.re * T) - 1) / (-z.re) := h2
    _ ≤ M * Real.exp (-z.re * T) / (-z.re) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hpos)
        nlinarith

private lemma norm_sub_finLaplace_le_of_re_pos {f : ℝ → ℝ} {M : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, 0 ≤ t → |f t| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) - finLaplace f T z‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
  have hint_exp : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul M
  have hint_full : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * (t : ℂ)))
      (Set.Ioi 0) volume := by
    refine hint_exp.mono'
      (((Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bdd t (le_of_lt ht)) (Real.exp_nonneg _)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      finLaplace f T z + ∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint_full.mono_set Set.Ioc_subset_Ioi_self)
      (hint_full.mono_set (Set.Ioi_subset_Ioi hT))]
    unfold finLaplace
    rw [intervalIntegral.integral_of_le hT]
  rw [hsplit, add_sub_cancel_left]
  have hint_tail_exp : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) T).const_mul M
  calc ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in Set.Ioi T, ‖(f t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi T, M * Real.exp (-z.re * t) := by
        apply MeasureTheory.setIntegral_mono_on
          ((hint_full.mono_set (Set.Ioi_subset_Ioi hT)).norm) hint_tail_exp measurableSet_Ioi
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bdd t (le_trans hT (le_of_lt ht))) (Real.exp_nonneg _)
    _ = M * Real.exp (-z.re * T) / z.re := by
        rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -z.re < 0) T]
        ring

/-- On the circle `|z| = R`, `‖1 + (arcParam R θ)^2 / R^2‖ = 2 * |cos θ|`. -/
private lemma norm_one_add_arcParam_sq_div {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖(1 : ℂ) + (arcParam R θ) ^ 2 / (R : ℂ) ^ 2‖ = 2 * |Real.cos θ| := by
  have h1 : (1 : ℂ) + (arcParam R θ) ^ 2 / (R : ℂ) ^ 2 =
      Complex.exp ((θ : ℂ) * I) * (2 * (Real.cos θ : ℂ)) := by
    unfold arcParam
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
    have hsq : ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2 / (R : ℂ) ^ 2 =
        Complex.exp ((θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) := by
      field_simp [hRne]
    rw [hsq, Complex.ofReal_cos, Complex.cos, neg_mul]
    have hneg : Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination -hneg
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

/-- **Newman's Analytic Tauberian Theorem (Zagier 1997).**
If `f : ℝ → ℝ` is measurable and uniformly bounded on `[0, ∞)`, and its Laplace transform
`∫_{t > 0} f(t) e^{-z t} dt` extends holomorphically to an open set `U` containing `{z | 0 ≤ z.re}`,
then `∫_0^T f(t) dt → G(0)` as `T → ∞`. -/
private theorem newman_analytic_tauberian
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : Measurable f)
    (hf_bdd : ∀ t, 0 ≤ t → |f t| ≤ M)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hG_diff : DifferentiableOn ℂ G U)
    (hG_laplace : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (nhds (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max 1 (4 * M / ε + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
  have h2MR : 2 * M / R < ε / 2 := by
    have hR_ge : 4 * M / ε + 1 ≤ R := le_max_right _ _
    have h4M : 4 * M / ε < R := by linarith
    rw [div_lt_iff₀ hε] at h4M
    rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  set K : Set ℂ := Set.Icc (0 : ℝ) (2 * R) ×ℂ Set.Icc (-2 * R) (2 * R)
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ U := fun z hz => hU_sub hz.1.1
  obtain ⟨r₀, hr₀, hthick⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
  set δ : ℝ := min (r₀ / 4) (R / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδR : δ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hrect_sub : openRect (-2 * δ) (2 * R) (-2 * R) (2 * R) ⊆ U := by
    intro z hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨((max 0 z.re : ℝ) : ℂ) + (z.im : ℂ) * I, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      · exact le_max_left _ _
      · exact max_le (by linarith) (le_of_lt hz.2.1)
      · exact le_of_lt hz.2.2.1
      · exact le_of_lt hz.2.2.2
    · rw [Complex.dist_eq]
      have hdiff : z - (((max 0 z.re : ℝ) : ℂ) + (z.im : ℂ) * I) = ((z.re - max 0 z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have hδr : 2 * δ ≤ r₀ / 2 := by have := min_le_left (r₀ / 4) (R / 2); linarith
      rcases le_or_gt 0 z.re with hzr | hzr
      · rw [max_eq_right hzr, sub_self, abs_zero]; exact hr₀
      · rw [max_eq_left (le_of_lt hzr), sub_zero, abs_of_neg hzr]
        linarith [hz.1]
  have hG_rect : DifferentiableOn ℂ G (openRect (-2 * δ) (2 * R) (-2 * R) (2 * R)) :=
    hG_diff.mono hrect_sub
  set θ₀ : ℝ := Real.arccos (-δ / R)
  set y₀ : ℝ := R * Real.sin θ₀
  have hle1 : -δ / R ≤ 1 := by rw [div_le_one hR_pos]; linarith
  have hge1 : -1 ≤ -δ / R := by rw [le_div_iff₀ hR_pos]; linarith
  have hθ₀_gt : Real.pi / 2 < θ₀ := by
    have hneg : -δ / R < 0 := div_neg_of_neg_of_pos (by linarith) hR_pos
    have : Real.arccos 0 < Real.arccos (-δ / R) :=
      Real.strictAntiOn_arccos ⟨hge1, hle1⟩ ⟨by norm_num, by norm_num⟩ hneg
    rwa [Real.arccos_zero] at this
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    have hgt : -1 < -δ / R := by rw [lt_div_iff₀ hR_pos]; linarith
    have : Real.arccos (-δ / R) < Real.arccos (-1) :=
      Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨hge1, hle1⟩ hgt
    rwa [Real.arccos_neg_one] at this
  have hy₀_nn : 0 ≤ y₀ := mul_nonneg (le_of_lt hR_pos)
    (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
  let ker (T : ℝ) (z : ℂ) : ℂ := Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  let I_arc1 (T : ℝ) : ℂ :=
    ∫ θ in (-θ₀)..(-Real.pi / 2), G (arcParam R θ) * ker T (arcParam R θ) * I
  let I_arc2 (T : ℝ) : ℂ :=
    ∫ θ in (Real.pi / 2)..θ₀, G (arcParam R θ) * ker T (arcParam R θ) * I
  let I_vert (T : ℝ) : ℂ :=
    ∫ y in y₀..(-y₀), (G (vertParam δ y) * ker T (vertParam δ y) / vertParam δ y) * I
  have hG_arc_cont : ContinuousOn (fun θ => G (arcParam R θ)) (Set.Icc (-θ₀) θ₀) := by
    refine hG_rect.continuousOn.comp (continuous_arcParam R).continuousOn ?_
    intro θ hθ
    exact arcParam_mem_openRect hδ_pos hδR (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])])
  obtain ⟨C_arc, hC_arc_nn, hC_arc⟩ : ∃ C ≥ 0, ∀ θ ∈ Set.Icc (-θ₀) θ₀, ‖G (arcParam R θ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hG_arc_cont.norm).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun θ hθ => le_trans (hC ⟨θ, hθ, rfl⟩) (le_max_left _ _)⟩
  have hI_arc1_tendsto : Tendsto I_arc1 atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∫ _ in (-θ₀)..(-Real.pi / 2), (0 : ℂ) := by simp
    rw [h0]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * C_arc) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun T => ?_
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
      have hsub : Set.uIoc (-θ₀) (-Real.pi / 2) ⊆ Set.Icc (-θ₀) θ₀ := by
        rw [Set.uIoc_of_le (by linarith)]
        intro θ hθ; exact ⟨le_of_lt hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      refine ((hG_arc_cont.mono hsub).mul ?_).mul continuousOn_const
      exact ((Continuous.cexp (continuous_const.mul (continuous_arcParam R))).mul
        (continuous_const.add (((continuous_arcParam R).pow 2).div_const _))).continuousOn
    · refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun T hT => ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθ_mem : θ ∈ Set.Icc (-θ₀) θ₀ := ⟨le_of_lt hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
      have hcos_nonpos : Real.cos θ ≤ 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2]) (by linarith [hθ.1])
      have hexp_le : ‖Complex.exp ((T : ℂ) * arcParam R θ)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : ((T : ℂ) * arcParam R θ).re = T * (R * Real.cos θ) := by
          simp [arcParam_re]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hR_pos) hcos_nonpos))
      have hker_le : ‖ker T (arcParam R θ)‖ ≤ 2 := by
        simp only [ker, norm_mul, norm_one_add_arcParam_sq_div hR_pos]
        have habs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        nlinarith [norm_nonneg (Complex.exp ((T : ℂ) * arcParam R θ))]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      have hG_le := hC_arc θ hθ_mem
      nlinarith [norm_nonneg (G (arcParam R θ)), norm_nonneg (ker T (arcParam R θ))]
    · have hne : ∀ᵐ θ ∂volume, θ ≠ -Real.pi / 2 := by rw [ae_iff]; simp
      filter_upwards [hne] with θ hθne hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθlt : θ < -Real.pi / 2 := lt_of_le_of_ne hθ.2 hθne
      have hcos_neg : Real.cos θ < 0 := by
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hθ.1])
      have hexp_zero : Tendsto (fun T : ℝ => Complex.exp ((T : ℂ) * arcParam R θ)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun T : ℝ => ‖Complex.exp ((T : ℂ) * arcParam R θ)‖) =
            (fun T : ℝ => Real.exp (R * Real.cos θ * T)) := by
          ext T; rw [Complex.norm_exp]; congr 1
          simp [arcParam_re]; ring
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg hR_pos hcos_neg) tendsto_id)
      have hprod : Tendsto (fun T : ℝ => G (arcParam R θ) *
          (Complex.exp ((T : ℂ) * arcParam R θ) * (1 + (arcParam R θ) ^ 2 / (R : ℂ) ^ 2)) * I)
          atTop (nhds (G (arcParam R θ) * (0 * (1 + (arcParam R θ) ^ 2 / (R : ℂ) ^ 2)) * I)) :=
        ((tendsto_const_nhds.mul (hexp_zero.mul tendsto_const_nhds)).mul tendsto_const_nhds)
      simpa [ker] using hprod
  have hI_arc2_tendsto : Tendsto I_arc2 atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∫ _ in (Real.pi / 2)..θ₀, (0 : ℂ) := by simp
    rw [h0]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * C_arc) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun T => ?_
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_uIoc
      have hsub : Set.uIoc (Real.pi / 2) θ₀ ⊆ Set.Icc (-θ₀) θ₀ := by
        rw [Set.uIoc_of_le (by linarith)]
        intro θ hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      refine ((hG_arc_cont.mono hsub).mul ?_).mul continuousOn_const
      exact ((Continuous.cexp (continuous_const.mul (continuous_arcParam R))).mul
        (continuous_const.add (((continuous_arcParam R).pow 2).div_const _))).continuousOn
    · refine (Filter.eventually_ge_atTop (0 : ℝ)).mono fun T hT => ?_
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hθ_mem : θ ∈ Set.Icc (-θ₀) θ₀ := ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      have hcos_nonpos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hθ.1) (by linarith [hθ.2])
      have hexp_le : ‖Complex.exp ((T : ℂ) * arcParam R θ)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        have hre : ((T : ℂ) * arcParam R θ).re = T * (R * Real.cos θ) := by
          simp [arcParam_re]
        rw [hre]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hR_pos) hcos_nonpos))
      have hker_le : ‖ker T (arcParam R θ)‖ ≤ 2 := by
        simp only [ker, norm_mul, norm_one_add_arcParam_sq_div hR_pos]
        have habs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        nlinarith [norm_nonneg (Complex.exp ((T : ℂ) * arcParam R θ))]
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
      have hG_le := hC_arc θ hθ_mem
      nlinarith [norm_nonneg (G (arcParam R θ)), norm_nonneg (ker T (arcParam R θ))]
    · filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      have hcos_neg : Real.cos θ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2])
      have hexp_zero : Tendsto (fun T : ℝ => Complex.exp ((T : ℂ) * arcParam R θ)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun T : ℝ => ‖Complex.exp ((T : ℂ) * arcParam R θ)‖) =
            (fun T : ℝ => Real.exp (R * Real.cos θ * T)) := by
          ext T; rw [Complex.norm_exp]; congr 1
          simp [arcParam_re]; ring
        rw [hnorm]
        exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (mul_neg_of_pos_of_neg hR_pos hcos_neg) tendsto_id)
      have hprod : Tendsto (fun T : ℝ => G (arcParam R θ) *
          (Complex.exp ((T : ℂ) * arcParam R θ) * (1 + (arcParam R θ) ^ 2 / (R : ℂ) ^ 2)) * I)
          atTop (nhds (G (arcParam R θ) * (0 * (1 + (arcParam R θ) ^ 2 / (R : ℂ) ^ 2)) * I)) :=
        ((tendsto_const_nhds.mul (hexp_zero.mul tendsto_const_nhds)).mul tendsto_const_nhds)
      simpa [ker] using hprod
  have hI_vert_tendsto : Tendsto I_vert atTop (nhds 0) := by
    have hvert_ne : ∀ y : ℝ, vertParam δ y ≠ 0 := fun y hy => by
      have := congr_arg Complex.re hy; simp [vertParam] at this; linarith
    have hcont_v : ContinuousOn
        (fun y => G (vertParam δ y) * (1 + (vertParam δ y) ^ 2 / (R : ℂ) ^ 2) / vertParam δ y)
        (Set.Icc (-y₀) y₀) := by
      have hG_v : ContinuousOn (fun y => G (vertParam δ y)) (Set.Icc (-y₀) y₀) := by
        refine hG_rect.continuousOn.comp (continuous_vertParam δ).continuousOn ?_
        intro y hy
        exact vertParam_mem_openRect hδ_pos hδR (by rwa [Set.uIcc_of_ge (by linarith)])
      exact (hG_v.mul (continuous_const.add
        (((continuous_vertParam δ).pow 2).div_const _)).continuousOn).div
        (continuous_vertParam δ).continuousOn (fun y _ => hvert_ne y)
    obtain ⟨C_v, hC_v_nn, hC_v⟩ : ∃ C ≥ 0, ∀ y ∈ Set.Icc (-y₀) y₀,
        ‖G (vertParam δ y) * (1 + (vertParam δ y) ^ 2 / (R : ℂ) ^ 2) / vertParam δ y‖ ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont_v.norm).bddAbove
      exact ⟨max C 0, le_max_right _ _, fun y hy => le_trans (hC ⟨y, hy, rfl⟩) (le_max_left _ _)⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun T => norm_nonneg _) (fun T => ?_)
      (show Tendsto (fun T : ℝ => C_v * Real.exp (-δ * T) * |(-y₀) - y₀|) atTop (nhds 0) by
        have h1 : Tendsto (fun T : ℝ => Real.exp (-δ * T)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        simpa using (tendsto_const_nhds.mul h1).mul tendsto_const_nhds)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_ge (by linarith)] at hy
    have hy_mem : y ∈ Set.Icc (-y₀) y₀ := ⟨le_of_lt hy.1, hy.2⟩
    have hrearr : (G (vertParam δ y) * ker T (vertParam δ y) / vertParam δ y) * I =
        (G (vertParam δ y) * (1 + (vertParam δ y) ^ 2 / (R : ℂ) ^ 2) / vertParam δ y) *
          Complex.exp ((T : ℂ) * vertParam δ y) * I := by
      simp only [ker]; ring
    rw [hrearr, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
    have hre : ((T : ℂ) * vertParam δ y).re = -δ * T := by
      simp [vertParam_re]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hC_v y hy_mem) (Real.exp_nonneg _)
  have hleft_tendsto : Tendsto (fun T => I_arc1 T + I_arc2 T + I_vert T) atTop (nhds 0) := by
    simpa using (hI_arc1_tendsto.add hI_arc2_tendsto).add hI_vert_tendsto
  have hev_left : ∀ᶠ T in atTop, ‖I_arc1 T + I_arc2 T + I_vert T‖ < 2 * Real.pi * (ε / 2) := by
    have hpos : 0 < 2 * Real.pi * (ε / 2) := by positivity
    exact (tendsto_zero_iff_norm_tendsto_zero.mp hleft_tendsto).eventually (Iio_mem_nhds hpos)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hev_left.and (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨T₀, fun T hT_ge => ?_⟩
  obtain ⟨hleft_lt, hT_nn⟩ := hT₀ T hT_ge
  have hGker_diff : DifferentiableOn ℂ (fun z => G z * ker T z)
      (openRect (-2 * δ) (2 * R) (-2 * R) (2 * R)) := by
    refine hG_rect.mul ?_
    have hk : Differentiable ℂ (ker T) := by unfold ker; fun_prop
    exact hk.differentiableOn
  have htrunc := truncDiskIntegral_div_eq hδ_pos hδR hGker_diff
  have hker0 : ker T 0 = 1 := by simp [ker]
  rw [hker0, mul_one] at htrunc
  have hgker_diff : Differentiable ℂ (fun z => finLaplace f T z * ker T z) :=
    (differentiable_finLaplace hM hf_meas hf_bdd hT_nn).mul (by unfold ker; fun_prop)
  have hcirc := hgker_diff.differentiableOn.circleIntegral_sub_inv_smul
    (c := 0) (R := R) (w := 0) (Metric.mem_ball_self hR_pos)
  simp only [sub_zero, smul_eq_mul, hker0, mul_one] at hcirc
  have hcirc_arc : (∮ z in C(0, R), z⁻¹ * (finLaplace f T z * ker T z)) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) := by
    unfold circleIntegral
    have hfun : (fun θ : ℝ => deriv (circleMap 0 R) θ •
        ((circleMap 0 R θ)⁻¹ * (finLaplace f T (circleMap 0 R θ) * ker T (circleMap 0 R θ)))) =
        (fun θ : ℝ => finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) := by
      ext θ
      have hcm : circleMap 0 R θ = arcParam R θ := by simp [circleMap, arcParam]
      have hne : arcParam R θ ≠ 0 := mul_ne_zero hRne (Complex.exp_ne_zero _)
      rw [deriv_circleMap, hcm, smul_eq_mul]
      field_simp [hne]
    rw [hfun]
    have hper : Function.Periodic
        (fun θ : ℝ => finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) (2 * Real.pi) := by
      intro θ
      have harc_per : arcParam R (θ + 2 * Real.pi) = arcParam R θ := by
        simp [arcParam, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
      dsimp only
      rw [harc_per]
    have hshift := hper.intervalIntegral_add_eq (-Real.pi / 2) 0
    have hadd_eq : (-Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    rw [zero_add, hadd_eq] at hshift
    rw [← hshift]
    have hcont : Continuous (fun θ : ℝ => finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) :=
      (hgker_diff.continuous.comp (continuous_arcParam R)).mul continuous_const
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have htrunc_split : truncDiskIntegral R δ (fun z => G z * ker T z / z) =
      I_arc1 T + (∫ θ in (-Real.pi / 2)..(Real.pi / 2), G (arcParam R θ) * ker T (arcParam R θ) * I) +
        I_arc2 T + I_vert T := by
    unfold truncDiskIntegral
    dsimp only
    have harc_simp : ∀ θ, G (arcParam R θ) * ker T (arcParam R θ) / arcParam R θ * (I * arcParam R θ) =
        G (arcParam R θ) * ker T (arcParam R θ) * I := by
      intro θ
      have hne : arcParam R θ ≠ 0 := mul_ne_zero hRne (Complex.exp_ne_zero _)
      field_simp [hne]
    simp_rw [harc_simp]
    have hcont_G : ContinuousOn (fun θ => G (arcParam R θ) * ker T (arcParam R θ) * I)
        (Set.Icc (-θ₀) θ₀) := by
      refine (hG_arc_cont.mul ?_).mul continuousOn_const
      exact ((Continuous.cexp (continuous_const.mul (continuous_arcParam R))).mul
        (continuous_const.add (((continuous_arcParam R).pow 2).div_const _))).continuousOn
    have hint1 : IntervalIntegrable (fun θ => G (arcParam R θ) * ker T (arcParam R θ) * I)
        volume (-θ₀) (-Real.pi / 2) :=
      (hcont_G.mono (by rw [Set.uIcc_of_le (by linarith)]; intro θ hθ; exact ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun θ => G (arcParam R θ) * ker T (arcParam R θ) * I)
        volume (-Real.pi / 2) (Real.pi / 2) :=
      (hcont_G.mono (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; intro θ hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).intervalIntegrable
    have hint3 : IntervalIntegrable (fun θ => G (arcParam R θ) * ker T (arcParam R θ) * I)
        volume (Real.pi / 2) θ₀ :=
      (hcont_G.mono (by rw [Set.uIcc_of_le (by linarith)]; intro θ hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)).intervalIntegrable
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
    rw [← hsp2, ← hsp1]
  have hint_G_right : IntervalIntegrable (fun θ => G (arcParam R θ) * ker T (arcParam R θ) * I)
      volume (-Real.pi / 2) (Real.pi / 2) := by
    have hcont_G : ContinuousOn (fun θ => G (arcParam R θ) * ker T (arcParam R θ) * I)
        (Set.Icc (-θ₀) θ₀) := by
      refine (hG_arc_cont.mul ?_).mul continuousOn_const
      exact ((Continuous.cexp (continuous_const.mul (continuous_arcParam R))).mul
        (continuous_const.add (((continuous_arcParam R).pow 2).div_const _))).continuousOn
    exact (hcont_G.mono (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; intro θ hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).intervalIntegrable
  have hint_g_right : IntervalIntegrable
      (fun θ => finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    ((hgker_diff.continuous.comp (continuous_arcParam R)).mul continuous_const).intervalIntegrable _ _
  have hmain_eq : 2 * (Real.pi : ℂ) * I * (G 0 - finLaplace f T 0) =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (G (arcParam R θ) - finLaplace f T (arcParam R θ)) * ker T (arcParam R θ) * I) -
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) +
      (I_arc1 T + I_arc2 T + I_vert T) := by
    have hsub_int : (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (G (arcParam R θ) - finLaplace f T (arcParam R θ)) * ker T (arcParam R θ) * I) =
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), G (arcParam R θ) * ker T (arcParam R θ) * I) -
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I) := by
      rw [← intervalIntegral.integral_sub hint_G_right hint_g_right]
      congr 1; ext θ; ring
    rw [hsub_int]
    linear_combination -htrunc + htrunc_split + hcirc - hcirc_arc
  have hright_bound : ‖∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (G (arcParam R θ) - finLaplace f T (arcParam R θ)) * ker T (arcParam R θ) * I‖ ≤
      2 * Real.pi * M / R := by
    have hne : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 := by rw [ae_iff]; simp
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (f := fun θ => (G (arcParam R θ) - finLaplace f T (arcParam R θ)) * ker T (arcParam R θ) * I)
      (a := -Real.pi / 2) (b := Real.pi / 2) (C := 2 * M / R) (by
        filter_upwards [hne] with θ hθne hθ
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        have hθlt : θ < Real.pi / 2 := lt_of_le_of_ne hθ.2 hθne
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθlt⟩
        have hre_pos : 0 < (arcParam R θ).re := by
          rw [arcParam_re]; exact mul_pos hR_pos hcos_pos
        have hdiff_le := norm_sub_finLaplace_le_of_re_pos hf_meas hf_bdd hT_nn hre_pos
        rw [← hG_laplace (arcParam R θ) hre_pos] at hdiff_le
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
        simp only [ker, norm_mul, norm_one_add_arcParam_sq_div hR_pos, abs_of_pos hcos_pos,
          Complex.norm_exp]
        have hreT : ((T : ℂ) * arcParam R θ).re = (arcParam R θ).re * T := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
        rw [hreT]
        calc ‖G (arcParam R θ) - finLaplace f T (arcParam R θ)‖ *
              (Real.exp ((arcParam R θ).re * T) * (2 * Real.cos θ))
            ≤ (M * Real.exp (-(arcParam R θ).re * T) / (arcParam R θ).re) *
              (Real.exp ((arcParam R θ).re * T) * (2 * Real.cos θ)) := by
                exact mul_le_mul_of_nonneg_right hdiff_le (by positivity)
          _ = 2 * M / R := by
                rw [arcParam_re]
                have hexp : Real.exp (-(R * Real.cos θ * T)) * Real.exp (R * Real.cos θ * T) = 1 := by
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                have hneR : R ≠ 0 := ne_of_gt hR_pos
                have hneC : Real.cos θ ≠ 0 := ne_of_gt hcos_pos
                rw [neg_mul]
                field_simp [hneR, hneC]
                linear_combination M * hexp)
    have hlen : |Real.pi / 2 - (-Real.pi / 2)| = Real.pi := by
      rw [show Real.pi / 2 - (-Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [hlen] at h1
    linarith [show 2 * M / R * Real.pi = 2 * Real.pi * M / R by ring]
  have hleft_semi_bound : ‖∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
      finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I‖ ≤
      2 * Real.pi * M / R := by
    have hne : ∀ᵐ θ ∂volume, θ ≠ 3 * Real.pi / 2 := by rw [ae_iff]; simp
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (f := fun θ => finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I)
      (a := Real.pi / 2) (b := 3 * Real.pi / 2) (C := 2 * M / R) (by
        filter_upwards [hne] with θ hθne hθ
        rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
        have hθlt : θ < 3 * Real.pi / 2 := lt_of_le_of_ne hθ.2 hθne
        have hcos_neg : Real.cos θ < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθlt])
        have hre_neg : (arcParam R θ).re < 0 := by
          rw [arcParam_re]; exact mul_neg_of_pos_of_neg hR_pos hcos_neg
        have hg_le := norm_finLaplace_le_of_re_neg hM hf_bdd hT_nn hre_neg
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
        simp only [ker, norm_mul, norm_one_add_arcParam_sq_div hR_pos, abs_of_neg hcos_neg,
          Complex.norm_exp]
        have hreT : ((T : ℂ) * arcParam R θ).re = (arcParam R θ).re * T := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
        rw [hreT]
        have hneg_pos : 0 < -Real.cos θ := by linarith
        calc ‖finLaplace f T (arcParam R θ)‖ *
              (Real.exp ((arcParam R θ).re * T) * (2 * -Real.cos θ))
            ≤ (M * Real.exp (-(arcParam R θ).re * T) / -(arcParam R θ).re) *
              (Real.exp ((arcParam R θ).re * T) * (2 * -Real.cos θ)) := by
                exact mul_le_mul_of_nonneg_right hg_le (by positivity)
          _ = 2 * M / R := by
                rw [arcParam_re]
                have hexp : Real.exp (-(R * Real.cos θ * T)) * Real.exp (R * Real.cos θ * T) = 1 := by
                  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                have hneR : R ≠ 0 := ne_of_gt hR_pos
                have hneC : Real.cos θ ≠ 0 := ne_of_lt hcos_neg
                rw [neg_mul]
                field_simp [hneR, hneC]
                linear_combination M * hexp)
    have hlen : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
      rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos]
    rw [hlen] at h1
    linarith [show 2 * M / R * Real.pi = 2 * Real.pi * M / R by ring]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (G 0 - finLaplace f T 0)‖ =
      2 * Real.pi * ‖G 0 - finLaplace f T 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hnorm_rhs : 2 * Real.pi * ‖G 0 - finLaplace f T 0‖ < 2 * Real.pi * ε := by
    rw [← hnorm_lhs, hmain_eq]
    have htri1 := norm_add_le
      ((∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (G (arcParam R θ) - finLaplace f T (arcParam R θ)) * ker T (arcParam R θ) * I) -
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I))
      (I_arc1 T + I_arc2 T + I_vert T)
    have htri2 := norm_sub_le
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (G (arcParam R θ) - finLaplace f T (arcParam R θ)) * ker T (arcParam R θ) * I)
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          finLaplace f T (arcParam R θ) * ker T (arcParam R θ) * I)
    have h2piM : 2 * Real.pi * M / R + 2 * Real.pi * M / R < 2 * Real.pi * (ε / 2) := by
      have : 2 * Real.pi * M / R + 2 * Real.pi * M / R = 2 * Real.pi * (2 * M / R) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left h2MR h2pi_pos
    linarith
  rw [dist_comm, Complex.dist_eq, ← finLaplace_zero f T]
  exact lt_of_mul_lt_mul_left hnorm_rhs (le_of_lt h2pi_pos)

end NewmanTauberian

/-! ## Section 3: Analytic Continuation of `G(z)` and Laplace Transform of `ψ(e^t)e^{-t} - 1` -/

section ZetaLaplace

/-- Regularized zeta function `s ↦ (s - 1) ζ(s)` with the removable singularity at `s = 1` filled
by `1`. -/
private noncomputable def zetaReg (s : ℂ) : ℂ :=
  Function.update (fun w => (w - 1) * riemannZeta w) 1 1 s

private lemma zetaReg_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    zetaReg s = (s - 1) * riemannZeta s := by
  simp [zetaReg, hs]

private lemma zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

private lemma differentiable_zetaReg : Differentiable ℂ zetaReg := by
  rw [← differentiableOn_univ]
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (c := (1 : ℂ)) Filter.univ_mem]
  constructor
  · intro s hs
    have hs1 : s ≠ 1 := hs.2
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs1))
    have hev : zetaReg =ᶠ[𝓝 s] (fun w => (w - 1) * riemannZeta w) := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact zetaReg_of_ne_one hw
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, zetaReg_one]
    refine riemannZeta_residue_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (zetaReg_of_ne_one hw).symm

private lemma zetaReg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaReg s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, zetaReg_one]; exact one_ne_zero
  · rw [zetaReg_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (riemannZeta_ne_zero_of_one_le_re hs)

/-- Analytic continuation of `(-ζ'(z+1)/ζ(z+1))/(z+1) - 1/z` to `{z | z + 1 ≠ 0 ∧ zetaReg (z+1) ≠ 0}`. -/
private noncomputable def G_zeta (z : ℂ) : ℂ :=
  -(1 + deriv zetaReg (z + 1) / zetaReg (z + 1)) / (z + 1)

private def U_zeta : Set ℂ :=
  {z : ℂ | z + 1 ≠ 0 ∧ zetaReg (z + 1) ≠ 0}

private lemma isOpen_U_zeta : IsOpen U_zeta := by
  have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
    isOpen_ne.preimage (continuous_id.add continuous_const)
  have h2 : IsOpen {z : ℂ | zetaReg (z + 1) ≠ 0} :=
    isOpen_ne.preimage (differentiable_zetaReg.continuous.comp (continuous_id.add continuous_const))
  exact h1.inter h2

private lemma re_nonneg_subset_U_zeta : {z : ℂ | 0 ≤ z.re} ⊆ U_zeta := by
  intro z hz
  change 0 ≤ z.re at hz
  have hre : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨?_, zetaReg_ne_zero_of_one_le_re hre⟩
  intro h0
  have := congr_arg Complex.re h0
  simp at this
  linarith

private lemma differentiableOn_G_zeta : DifferentiableOn ℂ G_zeta U_zeta := by
  intro z hz
  have hd_reg : DifferentiableAt ℂ (fun w => zetaReg (w + 1)) z :=
    (differentiable_zetaReg (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
  have hd_dreg : DifferentiableAt ℂ (fun w => deriv zetaReg (w + 1)) z :=
    (differentiable_zetaReg.deriv (z + 1)).comp z (differentiableAt_id.add (differentiableAt_const 1))
  have hnum : DifferentiableAt ℂ (fun w => -(1 + deriv zetaReg (w + 1) / zetaReg (w + 1))) z :=
    ((differentiableAt_const 1).add (hd_dreg.div hd_reg hz.2)).neg
  have hden : DifferentiableAt ℂ (fun w => w + 1) z :=
    differentiableAt_id.add (differentiableAt_const 1)
  exact (hnum.div hden hz.1).differentiableWithinAt

private lemma G_zeta_eq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    G_zeta z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  set s : ℂ := z + 1
  have hs_re : 1 < s.re := by simp [s, hz]
  have hs1 : s ≠ 1 := by
    intro h; have := congr_arg Complex.re h; simp [s] at this; linarith
  have hz0 : z ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hs0 : s ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp [s] at this; linarith
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hs_re)
  have hev : zetaReg =ᶠ[𝓝 s] (fun w => (w - 1) * riemannZeta w) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    exact zetaReg_of_ne_one hw
  have hderiv_s : deriv zetaReg s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h2 : HasDerivAt (fun w : ℂ => riemannZeta w) (deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have hmul := (h1.mul h2).deriv
    change deriv (fun w : ℂ => (w - 1) * riemannZeta w) s = _ at hmul
    rw [hmul, one_mul]
  have hs_sub : s - 1 = z := by simp [s]
  unfold G_zeta
  change -(1 + deriv zetaReg s / zetaReg s) / s = (-deriv riemannZeta s / riemannZeta s) / s - 1 / z
  rw [hderiv_s, zetaReg_of_ne_one hs1, hs_sub]
  field_simp [hs0, hz0, hζne]
  simp only [s]
  ring

/-- `psiDiff t = ψ(e^t) e^{-t} - 1`. -/
private noncomputable def psiDiff (t : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp t) * Real.exp (-t) - 1

private lemma measurable_psiDiff : Measurable psiDiff := by
  unfold psiDiff
  exact ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).mul
    (by fun_prop)).sub measurable_const

private lemma psiDiff_bdd : ∀ t : ℝ, 0 ≤ t → |psiDiff t| ≤ Real.log 4 + 5 := by
  intro t _
  have hnn : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
    mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
  have hle : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤ Real.log 4 + 4 := by
    have h1 := Chebyshev.psi_le_const_mul_self (le_of_lt (Real.exp_pos t))
    calc Chebyshev.psi (Real.exp t) * Real.exp (-t)
        ≤ ((Real.log 4 + 4) * Real.exp t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.log 4 + 4 := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  unfold psiDiff
  constructor <;> linarith

/-- Integral of `e^{-z t}` on `(0, ∞)` is `1 / z` for `0 < z.re`. -/
private lemma integral_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
  have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hval : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) =
      (1 - Complex.exp (-z * (T : ℂ))) / z := by
    intro T
    have hFTC : ∫ t in (0 : ℝ)..T, Complex.exp (-z * (t : ℂ)) =
        (-Complex.exp (-z * (T : ℂ)) / z) - (-Complex.exp (-z * ((0 : ℝ) : ℂ)) / z) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Complex.exp (-z * (t : ℂ)) / z)
      · intro t _
        have h1 : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
        have h2 := (h1.cexp.neg).div_const z
        convert h2 using 1
        field_simp [hz0]
      · exact Continuous.intervalIntegrable (by fun_prop) 0 T
    rw [hFTC, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  have htend2 : Tendsto (fun T : ℝ => (1 - Complex.exp (-z * (T : ℂ))) / z) atTop (nhds (1 / z)) := by
    have hexp : Tendsto (fun T : ℝ => Complex.exp (-z * (T : ℂ))) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun T : ℝ => ‖Complex.exp (-z * (T : ℂ))‖) =
          (fun T : ℝ => Real.exp (-z.re * T)) := by
        ext T; rw [Complex.norm_exp]; congr 1; simp
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    have hsub : Tendsto (fun T : ℝ => (1 : ℂ) - Complex.exp (-z * (T : ℂ))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    simpa [sub_zero] using hsub.div_const z
  simp_rw [hval] at htend1
  exact tendsto_nhds_unique htend1 htend2

/-- Abel summation identity: `L(Λ, s) = s ∫_1^∞ ψ(x) x^{-(s+1)} dx` for `Re(s) > 1`. -/
private lemma LSeries_vonMangoldt_eq_mul_integral_psi {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hint_psi : IntegrableOn (fun x : ℝ => (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => (Real.log 4 + 4) * x ^ (-s.re)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul _
    have hmeas1 : AEStronglyMeasurable (fun x : ℝ => (Chebyshev.psi x : ℂ))
        (volume.restrict (Set.Ioi 1)) :=
      (Complex.continuous_ofReal.measurable.comp Chebyshev.psi_mono.measurable).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-(s + 1)))
        (volume.restrict (Set.Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact (Complex.continuousAt_ofReal_cpow_const x (-(s + 1))
        (Or.inr (ne_of_gt (lt_trans zero_lt_one hx)))).continuousWithinAt
    refine hdom.mono' (hmeas1.mul hmeas2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg x),
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    calc Chebyshev.psi x * x ^ (-s.re - 1)
        ≤ ((Real.log 4 + 4) * x) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (le_of_lt hx_pos))
            (Real.rpow_nonneg (le_of_lt hx_pos) _)
      _ = (Real.log 4 + 4) * (x ^ (1 : ℝ) * x ^ (-s.re - 1)) := by
          rw [Real.rpow_one, mul_assoc]
      _ = (Real.log 4 + 4) * x ^ (-s.re) := by
          rw [← Real.rpow_add hx_pos]; ring_nf
  have hsum_psi : ∀ x : ℝ, 0 ≤ x →
      (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) = (Chebyshev.psi x : ℂ) := by
    intro x _
    rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum]
  have hderiv_cpow : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-(s + 1))) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := -s) (Or.inl (by simp [hx]))
    have h2 := h1.comp_ofReal
    simpa [sub_eq_add_neg, neg_add, add_comm] using h2
  have habel : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 0 m, ((k : ℂ) ^ (-s)) * (ArithmeticFunction.vonMangoldt k : ℂ) =
        (m : ℂ) ^ (-s) * (Chebyshev.psi m : ℂ) +
          s * ∫ x in (1 : ℝ)..(m : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    intro m hm
    have hc0 : (ArithmeticFunction.vonMangoldt 0 : ℂ) = 0 := by simp
    have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) m, DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) ^ (-s)) t := by
      intro t ht
      exact (hderiv_cpow t (lt_of_lt_of_le zero_lt_one ht.1)).differentiableAt
    have hf_int : IntegrableOn (deriv (fun x : ℝ => (x : ℂ) ^ (-s))) (Set.Icc (1 : ℝ) m) volume := by
      have hcongr : Set.EqOn (deriv (fun x : ℝ => (x : ℂ) ^ (-s)))
          (fun x : ℝ => -s * (x : ℂ) ^ (-(s + 1))) (Set.Icc (1 : ℝ) m) := by
        intro x hx; exact (hderiv_cpow x (lt_of_lt_of_le zero_lt_one hx.1)).deriv
      rw [integrableOn_congr_fun hcongr measurableSet_Icc]
      apply ContinuousOn.integrableOn_Icc
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      exact (continuousAt_const.mul
        (Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (ne_of_gt hx_pos)))).continuousWithinAt
    have h := sum_mul_eq_sub_integral_mul₀' (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      hc0 m hf_diff hf_int
    simp only [Complex.ofReal_natCast] at h
    have hsum_m : ∑ k ∈ Finset.Icc 0 m, (ArithmeticFunction.vonMangoldt k : ℂ) =
        (Chebyshev.psi (m : ℝ) : ℂ) := by
      simpa [Nat.floor_natCast] using hsum_psi (m : ℝ) (Nat.cast_nonneg m)
    rw [h, hsum_m]
    have hcongr_int : ∫ t in Set.Ioc (1 : ℝ) m,
        deriv (fun x : ℝ => (x : ℂ) ^ (-s)) t *
          ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) =
        -s * ∫ t in (1 : ℝ)..(m : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      rw [intervalIntegral.integral_of_le (by exact_mod_cast hm)]
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht_pos : 0 < t := lt_trans zero_lt_one ht.1
      rw [(hderiv_cpow t ht_pos).deriv, hsum_psi t (le_of_lt ht_pos)]
      ring
    rw [hcongr_int]
    ring
  have hlhs_tendsto : Tendsto
      (fun m : ℕ => ∑ k ∈ Finset.Icc 0 m, ((k : ℂ) ^ (-s)) * (ArithmeticFunction.vonMangoldt k : ℂ))
      atTop (nhds (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)) := by
    have hhas : HasSum (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)
        (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s) :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
    have hnat := hhas.tendsto_sum_nat
    have hshift : Tendsto
        (fun m : ℕ => ∑ k ∈ Finset.range (m + 1),
          LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s k)
        atTop (nhds (LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)) :=
      hnat.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun m => ?_
    rw [Nat.range_succ_eq_Icc_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk, LSeries.term]
    · simp only [LSeries.term, hk, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  have hbd_tendsto : Tendsto (fun m : ℕ => (m : ℂ) ^ (-s) * (Chebyshev.psi m : ℂ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((Filter.eventually_ge_atTop 1).mono fun m hm => ?_)
      (show Tendsto (fun m : ℕ => (Real.log 4 + 4) * (m : ℝ) ^ (1 - s.re)) atTop (nhds 0) by
        have h1 : Tendsto (fun x : ℝ => x ^ (1 - s.re)) atTop (nhds 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re)) |>.congr (fun x => by ring_nf)
        simpa using (tendsto_const_nhds.mul (h1.comp tendsto_natCast_atTop_atTop)))
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    rw [norm_mul, ← Complex.ofReal_natCast m, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos,
      Complex.neg_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _)]
    calc (m : ℝ) ^ (-s.re) * Chebyshev.psi m
        ≤ (m : ℝ) ^ (-s.re) * ((Real.log 4 + 4) * m) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (le_of_lt hm_pos))
            (Real.rpow_nonneg (le_of_lt hm_pos) _)
      _ = (Real.log 4 + 4) * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-s.re)) := by
          rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 4) * (m : ℝ) ^ (1 - s.re) := by
          rw [← Real.rpow_add hm_pos]; ring_nf
  have hint_tendsto : Tendsto
      (fun m : ℕ => s * ∫ x in (1 : ℝ)..(m : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))
      atTop (nhds (s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))) :=
    tendsto_const_nhds.mul
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hint_psi tendsto_id).comp
        tendsto_natCast_atTop_atTop)
  have hrhs_tendsto : Tendsto
      (fun m : ℕ => (m : ℂ) ^ (-s) * (Chebyshev.psi m : ℂ) +
        s * ∫ x in (1 : ℝ)..(m : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))
      atTop (nhds (s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)))) := by
    simpa using hbd_tendsto.add hint_tendsto
  have hlhs_eq : (fun m : ℕ => ∑ k ∈ Finset.Icc 0 m, ((k : ℂ) ^ (-s)) *
      (ArithmeticFunction.vonMangoldt k : ℂ)) =ᶠ[atTop]
      (fun m : ℕ => (m : ℂ) ^ (-s) * (Chebyshev.psi m : ℂ) +
        s * ∫ x in (1 : ℝ)..(m : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1))) :=
    (Filter.eventually_ge_atTop 1).mono habel
  exact tendsto_nhds_unique (hlhs_tendsto.congr' hlhs_eq) hrhs_tendsto

/-- Change of variables `x = e^t` for the Mellin integral of `ψ`. -/
private lemma integral_psi_cpow_eq_exp {s : ℂ} :
    ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact Real.one_lt_exp_iff.mpr ht
    · intro hx; exact ⟨Real.log x, Real.log_pos hx, Real.exp_log (lt_trans zero_lt_one hx)⟩
  rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [abs_of_pos (Real.exp_pos t), Complex.real_smul, Complex.ofReal_exp]
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  rw [mul_comm (Complex.exp (t : ℂ)), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Laplace transform identity: for `Re(z) > 0`, `G_zeta z = ∫_0^∞ (ψ(e^t)e^{-t} - 1) e^{-z t} dt`. -/
private lemma G_zeta_eq_laplace_psiDiff {z : ℂ} (hz : 0 < z.re) :
    G_zeta z = ∫ t in Set.Ioi (0 : ℝ), (psiDiff t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
  set s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s, hz]
  have hs0 : s ≠ 0 := by intro h; have := congr_arg Complex.re h; simp [s] at this; linarith
  have hG := G_zeta_eq_of_re_pos hz
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hM := LSeries_vonMangoldt_eq_mul_integral_psi hs
  have hsub := integral_psi_cpow_eq_exp (s := s)
  have hpsi_int : (∫ t in Set.Ioi (0 : ℝ),
      (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ))) =
      (-deriv riemannZeta s / riemannZeta s) / s := by
    rw [← hsub, ← hL, hM, mul_div_cancel_left₀ _ hs0]
  have hint1 : IntegrableOn
      (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)))
      (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul (Real.log 4 + 4)).mono'
      (((Complex.continuous_ofReal.measurable.comp
        (Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable)).mul
        (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg _), Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -z.re * t - t := by simp [s]; ring
    rw [hre, sub_eq_add_neg, Real.exp_add]
    have hle := Chebyshev.psi_le_const_mul_self (le_of_lt (Real.exp_pos t))
    calc Chebyshev.psi (Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t))
        ≤ ((Real.log 4 + 4) * Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) * (Real.exp t * Real.exp (-t)) := by ring
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hint2 : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
  have hfun_eq : (fun t : ℝ => (psiDiff t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * (t : ℂ)) -
        Complex.exp (-z * (t : ℂ)) := by
    ext t
    simp only [psiDiff, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg, sub_mul, one_mul, s]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [hfun_eq, MeasureTheory.integral_sub hint1 hint2, hpsi_int, integral_cexp_neg_mul_Ioi hz, hG]

end ZetaLaplace

/-! ## Section 4: The Prime Number Theorem -/

section PrimeNumberTheoremCore

/-- **Prime Number Theorem (Chebyshev `ψ` form):** `ψ(x) / x → 1` as `x → ∞`. -/
theorem chebyshev_psi_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have hnewman : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (psiDiff t : ℂ))
      atTop (nhds (G_zeta 0)) :=
    newman_analytic_tauberian (M := Real.log 4 + 5) (by positivity)
      measurable_psiDiff psiDiff_bdd
      isOpen_U_zeta re_nonneg_subset_U_zeta differentiableOn_G_zeta
      (fun z hz => G_zeta_eq_laplace_psiDiff hz)
  have hreal : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, psiDiff t)
      atTop (nhds (G_zeta 0).re) := by
    have h1 := (Complex.continuous_re.tendsto (G_zeta 0)).comp hnewman
    refine h1.congr fun T => ?_
    simp only [Function.comp_apply, integral_ofReal, Complex.ofReal_re]
  have hint_psiDiff : ∀ a b : ℝ, IntervalIntegrable psiDiff volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have hbdd_ab : ∃ C : ℝ, ∀ t ∈ Set.uIoc a b, |psiDiff t| ≤ C := by
      set M := max (Real.log 4 + 5) (Chebyshev.psi (Real.exp (max a b)) * Real.exp (-(min a b)) + 1)
      refine ⟨M, fun t ht => ?_⟩
      have ht_ge : min a b ≤ t := le_of_lt ht.1
      have ht_le : t ≤ max a b := ht.2
      have hnn : 0 ≤ Chebyshev.psi (Real.exp t) * Real.exp (-t) :=
        mul_nonneg (Chebyshev.psi_nonneg _) (Real.exp_nonneg _)
      have hle : Chebyshev.psi (Real.exp t) * Real.exp (-t) ≤
          Chebyshev.psi (Real.exp (max a b)) * Real.exp (-(min a b)) :=
        mul_le_mul (Chebyshev.psi_mono (Real.exp_le_exp.mpr ht_le))
          (Real.exp_le_exp.mpr (neg_le_neg ht_ge)) (Real.exp_nonneg _) (Chebyshev.psi_nonneg _)
      have hM1 : Real.log 4 + 5 ≤ M := le_max_left _ _
      have hM2 : Chebyshev.psi (Real.exp (max a b)) * Real.exp (-(min a b)) + 1 ≤ M :=
        le_max_right _ _
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      rw [abs_le]
      unfold psiDiff
      constructor <;> linarith
    obtain ⟨C, hC⟩ := hbdd_ab
    refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
      measurable_psiDiff.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa [Real.norm_eq_abs] using hC t ht
  have hcauchy : ∀ η > 0, ∃ T₀ : ℝ, ∀ a b : ℝ, T₀ ≤ a → T₀ ≤ b → |∫ t in a..b, psiDiff t| < η := by
    intro η hη
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hreal (η / 2) (by linarith)
    refine ⟨T₀, fun a b ha hb => ?_⟩
    have hdiff : ∫ t in a..b, psiDiff t =
        (∫ t in (0 : ℝ)..b, psiDiff t) - (∫ t in (0 : ℝ)..a, psiDiff t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_psiDiff 0 a) (hint_psiDiff a b)
      linarith
    rw [hdiff]
    have ha' := hT₀ a ha
    have hb' := hT₀ b hb
    rw [Real.dist_eq] at ha' hb'
    calc |(∫ t in (0 : ℝ)..b, psiDiff t) - (∫ t in (0 : ℝ)..a, psiDiff t)|
        = |((∫ t in (0 : ℝ)..b, psiDiff t) - (G_zeta 0).re) -
            ((∫ t in (0 : ℝ)..a, psiDiff t) - (G_zeta 0).re)| := by ring_nf
      _ ≤ |(∫ t in (0 : ℝ)..b, psiDiff t) - (G_zeta 0).re| +
            |(∫ t in (0 : ℝ)..a, psiDiff t) - (G_zeta 0).re| := abs_sub _ _
      _ < η / 2 + η / 2 := add_lt_add hb' ha'
      _ = η := by ring
  have hexp_tendsto : Tendsto (fun t : ℝ => Chebyshev.psi (Real.exp t) * Real.exp (-t))
      atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' := min (ε / 2) (1 / 4)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    have hε'_lt : 2 * ε' < 1 := by have := min_le_right (ε / 2) (1 / 4); linarith
    set δ₁ := Real.log ((1 + 2 * ε') / (1 + ε'))
    have hδ₁_pos : 0 < δ₁ := Real.log_pos (by
      rw [one_lt_div (by linarith)]; linarith)
    obtain ⟨T₁, hT₁⟩ := hcauchy (ε' * δ₁) (mul_pos hε'_pos hδ₁_pos)
    have hupper : ∀ t ≥ T₁, Chebyshev.psi (Real.exp t) * Real.exp (-t) < 1 + 2 * ε' := by
      intro t ht
      by_contra hge
      push Not at hge
      have hpoint : ∀ s ∈ Set.Icc t (t + δ₁), ε' ≤ psiDiff s := by
        intro s hs
        have hmono : Chebyshev.psi (Real.exp t) ≤ Chebyshev.psi (Real.exp s) :=
          Chebyshev.psi_mono (Real.exp_le_exp.mpr hs.1)
        have hexp_ge : Real.exp (-δ₁) ≤ Real.exp (t - s) :=
          Real.exp_le_exp.mpr (by linarith [hs.2])
        have hexp_δ₁ : Real.exp (-δ₁) = (1 + ε') / (1 + 2 * ε') := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
        have hstep : (1 + 2 * ε') * Real.exp (t - s) ≤ Chebyshev.psi (Real.exp s) * Real.exp (-s) := by
          have h1 : (1 + 2 * ε') * Real.exp t ≤ Chebyshev.psi (Real.exp t) := by
            have := mul_le_mul_of_nonneg_right hge (le_of_lt (Real.exp_pos t))
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
            exact this
          have h2 : (1 + 2 * ε') * Real.exp t * Real.exp (-s) ≤
              Chebyshev.psi (Real.exp s) * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right (le_trans h1 hmono) (Real.exp_nonneg _)
          rwa [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at h2
        have hstep2 : 1 + ε' ≤ (1 + 2 * ε') * Real.exp (t - s) := by
          have := mul_le_mul_of_nonneg_left hexp_ge (by linarith : 0 ≤ 1 + 2 * ε')
          rw [hexp_δ₁, mul_div_cancel₀ _ (by linarith)] at this
          exact this
        unfold psiDiff; linarith
      have hint_ge : ε' * δ₁ ≤ ∫ s in t..(t + δ₁), psiDiff s := by
        have h1 := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hint_psiDiff t (t + δ₁)) hpoint
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith [show (t + δ₁ - t) * ε' = ε' * δ₁ by ring]
      have hc := hT₁ t (t + δ₁) ht (by linarith)
      linarith [le_abs_self (∫ s in t..(t + δ₁), psiDiff s)]
    set δ₂ := Real.log ((1 - ε') / (1 - 2 * ε'))
    have hδ₂_pos : 0 < δ₂ := Real.log_pos (by
      rw [one_lt_div (by linarith)]; linarith)
    obtain ⟨T₂, hT₂⟩ := hcauchy (ε' * δ₂) (mul_pos hε'_pos hδ₂_pos)
    have hlower : ∀ t ≥ T₂ + δ₂, 1 - 2 * ε' < Chebyshev.psi (Real.exp t) * Real.exp (-t) := by
      intro t ht
      by_contra hle
      push Not at hle
      have hpoint : ∀ s ∈ Set.Icc (t - δ₂) t, psiDiff s ≤ -ε' := by
        intro s hs
        have hmono : Chebyshev.psi (Real.exp s) ≤ Chebyshev.psi (Real.exp t) :=
          Chebyshev.psi_mono (Real.exp_le_exp.mpr hs.2)
        have hexp_le : Real.exp (t - s) ≤ Real.exp δ₂ :=
          Real.exp_le_exp.mpr (by linarith [hs.1])
        have hexp_δ₂ : Real.exp δ₂ = (1 - ε') / (1 - 2 * ε') :=
          Real.exp_log (div_pos (by linarith) (by linarith))
        have hstep : Chebyshev.psi (Real.exp s) * Real.exp (-s) ≤ (1 - 2 * ε') * Real.exp (t - s) := by
          have h1 : Chebyshev.psi (Real.exp t) ≤ (1 - 2 * ε') * Real.exp t := by
            have := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos t))
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
            exact this
          have h2 : Chebyshev.psi (Real.exp s) * Real.exp (-s) ≤
              (1 - 2 * ε') * Real.exp t * Real.exp (-s) :=
            mul_le_mul_of_nonneg_right (le_trans hmono h1) (Real.exp_nonneg _)
          rwa [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at h2
        have hstep2 : (1 - 2 * ε') * Real.exp (t - s) ≤ 1 - ε' := by
          have := mul_le_mul_of_nonneg_left hexp_le (by linarith : 0 ≤ 1 - 2 * ε')
          rw [hexp_δ₂, mul_div_cancel₀ _ (by linarith)] at this
          exact this
        unfold psiDiff; linarith
      have hint_le : ∫ s in (t - δ₂)..t, psiDiff s ≤ -(ε' * δ₂) := by
        have h1 := intervalIntegral.integral_mono_on (by linarith) (hint_psiDiff (t - δ₂) t)
          intervalIntegrable_const hpoint
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith [show (t - (t - δ₂)) * (-ε') = -(ε' * δ₂) by ring]
      have hc := hT₂ (t - δ₂) t (by linarith) (by linarith)
      linarith [neg_le_abs (∫ s in (t - δ₂)..t, psiDiff s)]
    refine ⟨max T₁ (T₂ + δ₂), fun t ht => ?_⟩
    have hu := hupper t (le_trans (le_max_left _ _) ht)
    have hl := hlower t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcomp := hexp_tendsto.comp Real.tendsto_log_atTop
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv]

/-- **Prime Number Theorem (Chebyshev `θ` form):** `θ(x) / x → 1` as `x → ∞`. -/
theorem chebyshev_theta_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 0) := by
    refine squeeze_zero'
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx =>
        div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) (le_of_lt hx))
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
      (show Tendsto (fun x : ℝ => C * x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) by
        simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
    calc (Chebyshev.psi x - Chebyshev.theta x) / x
        ≤ (C * Real.sqrt x) / x := div_le_div_of_nonneg_right (hC x) (le_of_lt hx)
      _ = C * x ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub_one (ne_of_gt hx)]
          congr 2; norm_num
  have h := chebyshev_psi_asymptotic.sub hdiff
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  ring

end PrimeNumberTheoremCore

/-! ## Section 5: Lemma 5.1 (Weighted Prime Summation) and Specialization to `phiOdd` -/

section WeightedPrimeSum

/-- Prime set `{p : ℕ | Nat.Prime p ∧ α X < p ≤ β X}` represented as a `Finset ℕ`. -/
private noncomputable def primeRange (α β X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊β * X⌋₊).filter (fun p => Nat.Prime p ∧ α * X < (p : ℝ))

private lemma primeRange_mem_iff {α β X : ℝ} (hα : 0 ≤ α) (hX : 0 < X) {p : ℕ} :
    p ∈ primeRange α β X ↔ Nat.Prime p ∧ α * X < (p : ℝ) ∧ (p : ℝ) ≤ β * X := by
  unfold primeRange
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hp_le⟩, hprime, hgt⟩
    refine ⟨hprime, hgt, ?_⟩
    have hβX : 0 ≤ β * X := by
      have : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have : 0 ≤ α * X := mul_nonneg hα (le_of_lt hX)
      by_contra hneg
      push Not at hneg
      have hfl : ⌊β * X⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_trans hneg zero_lt_one)
      omega
    exact (Nat.le_floor_iff hβX).mp hp_le
  · rintro ⟨hprime, hgt, hle⟩
    have hβX : 0 ≤ β * X := le_trans (le_of_lt (lt_of_le_of_lt (mul_nonneg hα (le_of_lt hX)) hgt)) hle
    exact ⟨⟨hprime.one_lt.le, (Nat.le_floor_iff hβX).mpr hle⟩, hprime, hgt⟩

private lemma primeRange_union_adjacent {a b c X : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hX : 0 < X) :
    Disjoint (primeRange a b X) (primeRange b c X) ∧
      primeRange a c X = primeRange a b X ∪ primeRange b c X := by
  have hb : 0 ≤ b := le_trans ha hab
  constructor
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [primeRange_mem_iff ha hX] at hp1
    rw [primeRange_mem_iff hb hX] at hp2
    linarith
  · ext p
    simp only [Finset.mem_union, primeRange_mem_iff ha hX, primeRange_mem_iff hb hX]
    constructor
    · rintro ⟨hp, ha_lt, hc_le⟩
      rcases le_or_gt (p : ℝ) (b * X) with hle | hgt
      · exact Or.inl ⟨hp, ha_lt, hle⟩
      · exact Or.inr ⟨hp, hgt, hc_le⟩
    · rintro (⟨hp, ha_lt, hb_le⟩ | ⟨hp, hb_lt, hc_le⟩)
      · exact ⟨hp, ha_lt, le_trans hb_le (mul_le_mul_of_nonneg_right hbc (le_of_lt hX))⟩
      · exact ⟨hp, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab (le_of_lt hX)) hb_lt, hc_le⟩

private lemma sum_primeRange_log_eq_theta_sub {α β X : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hX : 0 < X) :
    (∑ p ∈ primeRange α β X, Real.log p) = Chebyshev.theta (β * X) - Chebyshev.theta (α * X) := by
  have hβ : 0 ≤ β := le_trans hα hαβ
  have hθ_eq : ∀ c : ℝ, 0 ≤ c →
      Chebyshev.theta (c * X) = ∑ p ∈ primeRange 0 c X, Real.log p := by
    intro c hc
    rw [Chebyshev.theta_eq_sum_Icc]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    rw [primeRange_mem_iff le_rfl hX]
    simp only [Finset.mem_filter, Finset.mem_Icc, zero_mul]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, by exact_mod_cast hp.pos, (Nat.le_floor_iff (mul_nonneg hc (le_of_lt hX))).mp hle⟩
    · rintro ⟨hp, _, hle⟩
      exact ⟨⟨Nat.zero_le _, (Nat.le_floor_iff (mul_nonneg hc (le_of_lt hX))).mpr hle⟩, hp⟩
  rw [hθ_eq β hβ, hθ_eq α hα]
  obtain ⟨hdisj, hunion⟩ := primeRange_union_adjacent le_rfl hα hαβ hX
  rw [hunion, Finset.sum_union hdisj]
  ring

private lemma tendsto_theta_mul_div {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun X : ℝ => Chebyshev.theta (c * X) / X) atTop (nhds c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Chebyshev.theta_zero]
  · have hcomp := chebyshev_theta_asymptotic.comp (Tendsto.const_mul_atTop hc_pos tendsto_id)
    have hmul : Tendsto (fun X : ℝ => c * (Chebyshev.theta (c * X) / (c * X))) atTop (nhds (c * 1)) :=
      tendsto_const_nhds.mul hcomp
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
    field_simp [ne_of_gt hc_pos, ne_of_gt hX]

/-- Indicator case of Lemma 5.1: `(1/X) ∑_{αX < p ≤ βX} log p → β - α`. -/
private lemma pnt_sum_indicator_Ioc {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    Tendsto (fun X : ℝ => (1 / X) * ∑ p ∈ primeRange α β X, Real.log p)
      atTop (nhds (β - α)) := by
  have hβ : 0 ≤ β := le_trans hα hαβ
  have hsub := (tendsto_theta_mul_div hβ).sub (tendsto_theta_mul_div hα)
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  rw [sum_primeRange_log_eq_theta_sub hα hαβ hX]
  ring

/-- Continuous-function case of Lemma 5.1 on a compact interval `[a, b]` with `0 ≤ a ≤ b`. -/
private lemma pnt_weighted_sum_continuousOn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun X : ℝ => (1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p)
      atTop (nhds (∫ x in a..b, f x)) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [intervalIntegral.integral_same]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
    have hempty : primeRange a a X = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp
      rw [primeRange_mem_iff ha hX] at hp
      linarith
    simp [hempty]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (4 * (b - a))
  have hη_pos : 0 < η := div_pos hε (by linarith)
  have hunif : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif η hη_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    have : 0 < (b - a) / δ := div_pos (by linarith) hδ_pos
    linarith
  have hstep_lt : (b - a) / (N : ℝ) < δ := by
    have hN_r : (0 : ℝ) < N := by exact_mod_cast hN_pos
    rw [div_lt_iff₀ hN_r]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  let grid (k : ℕ) : ℝ := a + (k : ℝ) * ((b - a) / (N : ℝ))
  have hgrid_0 : grid 0 = a := by simp [grid]
  have hgrid_N : grid N = b := by
    simp only [grid]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN_pos
    field_simp [hN_ne]
    ring
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hgrid_le : ∀ k ≤ N, a ≤ grid k ∧ grid k ≤ b := by
    intro k hk
    have hN_r : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hk_r : (k : ℝ) ≤ N := by exact_mod_cast hk
    constructor
    · simp only [grid]
      have hnonneg : 0 ≤ (k : ℝ) * ((b - a) / (N : ℝ)) := by positivity
      linarith
    · simp only [grid]
      have : (k : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hk_r (by positivity)
      rw [mul_div_cancel₀ _ (ne_of_gt hN_r)] at this
      linarith
  have hgrid_mono : ∀ k, grid k ≤ grid (k + 1) := by
    intro k
    simp only [grid, Nat.cast_add, Nat.cast_one]
    have : 0 ≤ (b - a) / (N : ℝ) := by positivity
    linarith
  have hgrid_diff : ∀ k, grid (k + 1) - grid k = (b - a) / (N : ℝ) := by
    intro k; simp only [grid, Nat.cast_add, Nat.cast_one]; ring
  -- Partition the prime sum over [a, b] into the N grid subintervals
  have hsum_split : ∀ (m : ℕ) (X : ℝ), m ≤ N → 0 < X →
      (∑ p ∈ primeRange a (grid m) X, f ((p : ℝ) / X) * Real.log p) =
        ∑ k ∈ Finset.range m,
          ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, f ((p : ℝ) / X) * Real.log p := by
    intro m X hm hX
    induction m with
    | zero =>
      rw [hgrid_0, Finset.range_zero, Finset.sum_empty]
      have hempty : primeRange a a X = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]
        intro hp; rw [primeRange_mem_iff ha hX] at hp; linarith
      simp [hempty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      obtain ⟨hdisj, hunion⟩ := primeRange_union_adjacent ha (hgrid_le m (Nat.le_of_succ_le hm)).1
        (hgrid_mono m) hX
      rw [hunion, Finset.sum_union hdisj]
  -- Partition the integral over [a, b] into the N grid subintervals
  have hint_split : ∀ m ≤ N,
      (∫ x in a..(grid m), f x) = ∑ k ∈ Finset.range m, ∫ x in (grid k)..(grid (k + 1)), f x := by
    intro m hm
    induction m with
    | zero => rw [hgrid_0, intervalIntegral.integral_same, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
      have hint1 : IntervalIntegrable f volume a (grid m) := by
        apply ContinuousOn.intervalIntegrable
        refine hf.mono ?_
        rw [Set.uIcc_of_le (hgrid_le m (Nat.le_of_succ_le hm)).1]
        exact Set.Icc_subset_Icc_right (hgrid_le m (Nat.le_of_succ_le hm)).2
      have hint2 : IntervalIntegrable f volume (grid m) (grid (m + 1)) := by
        apply ContinuousOn.intervalIntegrable
        refine hf.mono ?_
        rw [Set.uIcc_of_le (hgrid_mono m)]
        exact Set.Icc_subset_Icc (hgrid_le m (Nat.le_of_succ_le hm)).1 (hgrid_le (m + 1) hm).2
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  -- Step-function approximation S_approx(X) = (1/X) ∑_k f(grid k) ∑_{p ∈ sub_k} log p
  let S_approx (X : ℝ) : ℝ :=
    ∑ k ∈ Finset.range N, f (grid k) * ((1 / X) * ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, Real.log p)
  let I_approx : ℝ := ∑ k ∈ Finset.range N, f (grid k) * (grid (k + 1) - grid k)
  have hS_tendsto : Tendsto S_approx atTop (nhds I_approx) := by
    refine tendsto_finsetSum (Finset.range N) fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hgk_nn : 0 ≤ grid k := le_trans ha (hgrid_le k (le_of_lt hkN)).1
    exact tendsto_const_nhds.mul (pnt_sum_indicator_Ioc hgk_nn (hgrid_mono k))
  -- |I_approx - ∫_a^b f| ≤ η * (b - a) = ε / 4
  have hI_diff : |I_approx - ∫ x in a..b, f x| ≤ ε / 4 := by
    rw [← hgrid_N, hint_split N le_rfl]
    have hsub_eq : I_approx - ∑ k ∈ Finset.range N, ∫ x in (grid k)..(grid (k + 1)), f x =
        ∑ k ∈ Finset.range N, ∫ x in (grid k)..(grid (k + 1)), (f (grid k) - f x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      have hint_f : IntervalIntegrable f volume (grid k) (grid (k + 1)) := by
        apply ContinuousOn.intervalIntegrable
        refine hf.mono ?_
        rw [Set.uIcc_of_le (hgrid_mono k)]
        exact Set.Icc_subset_Icc (hgrid_le k (le_of_lt hkN)).1 (hgrid_le (k + 1) hkN).2
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_f,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hsub_eq]
    calc |∑ k ∈ Finset.range N, ∫ x in (grid k)..(grid (k + 1)), (f (grid k) - f x)|
        ≤ ∑ k ∈ Finset.range N, |∫ x in (grid k)..(grid (k + 1)), (f (grid k) - f x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, η * (grid (k + 1) - grid k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkN : k < N := Finset.mem_range.mp hk
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
            (a := grid k) (b := grid (k + 1)) (f := fun x => f (grid k) - f x) (fun x hx => ?_)
          · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hgrid_mono k))] at h1
            exact h1
          · rw [Set.uIoc_of_le (hgrid_mono k)] at hx
            have hx_mem : x ∈ Set.Icc a b :=
              ⟨le_trans (hgrid_le k (le_of_lt hkN)).1 (le_of_lt hx.1),
               le_trans hx.2 (hgrid_le (k + 1) hkN).2⟩
            have hgk_mem : grid k ∈ Set.Icc a b := hgrid_le k (le_of_lt hkN)
            have hdist : dist (grid k) x < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith [hx.1])]
              linarith [hx.2, hgrid_diff k]
            have := hδ (grid k) hgk_mem x hx_mem hdist
            rw [Real.dist_eq] at this
            simpa [Real.norm_eq_abs] using le_of_lt this
      _ = η * (b - a) := by
          simp_rw [hgrid_diff, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN_pos
          field_simp [hN_ne]
      _ = ε / 4 := by
          simp only [η]
          field_simp [ne_of_gt (sub_pos.mpr hab_lt)]
  -- Also (1/X) ∑_{aX < p ≤ bX} log p → b - a, so eventually ≤ b - a + 1
  have htot_tendsto := pnt_sum_indicator_Ioc ha hab
  have hev_tot : ∀ᶠ X in atTop, (1 / X) * ∑ p ∈ primeRange a b X, Real.log p ≤ 2 * (b - a) := by
    have hlt : b - a < 2 * (b - a) := by linarith
    exact htot_tendsto.eventually (Iic_mem_nhds hlt)
  have hev_S : ∀ᶠ X in atTop, |S_approx X - I_approx| < ε / 4 := by
    have h1 := Metric.tendsto_atTop.mp hS_tendsto (ε / 4) (by linarith)
    rw [Filter.eventually_atTop]
    obtain ⟨X₀, hX₀⟩ := h1
    exact ⟨X₀, fun X hX => by simpa [Real.dist_eq] using hX₀ X hX⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((hev_tot.and hev_S).and (Filter.eventually_gt_atTop (0 : ℝ)))
  refine ⟨X₀, fun X hX_ge => ?_⟩
  obtain ⟨⟨htot_le, hS_lt⟩, hX_pos⟩ := hX₀ X hX_ge
  -- Bound |(1/X) ∑ f(p/X) log p - S_approx X| ≤ η * (1/X) ∑ log p ≤ η * 2 * (b - a) = ε / 2
  have hmain_diff : |(1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - S_approx X| ≤
      ε / 2 := by
    have hrew : (1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - S_approx X =
        (1 / X) * ∑ k ∈ Finset.range N,
          ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p := by
      have hsp := hsum_split N X le_rfl hX_pos
      rw [hgrid_N] at hsp
      rw [hsp]
      simp only [S_approx, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrew, abs_mul, abs_of_pos (div_pos zero_lt_one hX_pos)]
    have hsum_le : |∑ k ∈ Finset.range N,
        ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p| ≤
        η * ∑ p ∈ primeRange a b X, Real.log p := by
      have h1 : |∑ k ∈ Finset.range N,
          ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p| ≤
          ∑ k ∈ Finset.range N, ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, η * Real.log p := by
        calc |∑ k ∈ Finset.range N,
              ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p|
            ≤ ∑ k ∈ Finset.range N,
              |∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N,
              ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, |(f ((p : ℝ) / X) - f (grid k)) * Real.log p| :=
              Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range N,
              ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, η * Real.log p := by
              refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun p hp => ?_
              have hkN : k < N := Finset.mem_range.mp hk
              have hgk_nn : 0 ≤ grid k := le_trans ha (hgrid_le k (le_of_lt hkN)).1
              rw [primeRange_mem_iff hgk_nn hX_pos] at hp
              have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)
              rw [abs_mul, abs_of_nonneg hlog_nn]
              have hpx_lo : grid k < (p : ℝ) / X := (lt_div_iff₀ hX_pos).mpr hp.2.1
              have hpx_hi : (p : ℝ) / X ≤ grid (k + 1) := (div_le_iff₀ hX_pos).mpr hp.2.2
              have hpx_mem : (p : ℝ) / X ∈ Set.Icc a b :=
                ⟨le_trans (hgrid_le k (le_of_lt hkN)).1 (le_of_lt hpx_lo),
                 le_trans hpx_hi (hgrid_le (k + 1) hkN).2⟩
              have hdist : dist ((p : ℝ) / X) (grid k) < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith)]
                linarith [hgrid_diff k]
              have hfdiff := hδ ((p : ℝ) / X) hpx_mem (grid k) (hgrid_le k (le_of_lt hkN)) hdist
              rw [Real.dist_eq] at hfdiff
              exact mul_le_mul_of_nonneg_right (le_of_lt hfdiff) hlog_nn
      have hlog_split : ∀ m ≤ N,
          (∑ p ∈ primeRange a (grid m) X, Real.log p) =
            ∑ k ∈ Finset.range m, ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, Real.log p := by
        intro m hm
        induction m with
        | zero =>
          rw [hgrid_0, Finset.range_zero, Finset.sum_empty]
          have hempty : primeRange a a X = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]
            intro hp; rw [primeRange_mem_iff ha hX_pos] at hp; linarith
          simp [hempty]
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
          obtain ⟨hdisj, hunion⟩ := primeRange_union_adjacent ha
            (hgrid_le m (Nat.le_of_succ_le hm)).1 (hgrid_mono m) hX_pos
          rw [hunion, Finset.sum_union hdisj]
      have h2 := hlog_split N le_rfl
      rw [hgrid_N] at h2
      rw [h2, Finset.mul_sum]
      calc |∑ k ∈ Finset.range N,
            ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p|
          ≤ ∑ k ∈ Finset.range N, ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, η * Real.log p := h1
        _ = ∑ k ∈ Finset.range N, η * ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, Real.log p := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    calc 1 / X * |∑ k ∈ Finset.range N,
          ∑ p ∈ primeRange (grid k) (grid (k + 1)) X, (f ((p : ℝ) / X) - f (grid k)) * Real.log p|
        ≤ 1 / X * (η * ∑ p ∈ primeRange a b X, Real.log p) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = η * ((1 / X) * ∑ p ∈ primeRange a b X, Real.log p) := by ring
      _ ≤ η * (2 * (b - a)) := mul_le_mul_of_nonneg_left htot_le (le_of_lt hη_pos)
      _ = ε / 2 := by
          simp only [η]
          field_simp [ne_of_gt (sub_pos.mpr hab_lt)]
          norm_num
  rw [Real.dist_eq]
  calc |(1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - ∫ x in a..b, f x|
      = |((1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - S_approx X) +
          (S_approx X - I_approx) + (I_approx - ∫ x in a..b, f x)| := by ring_nf
    _ ≤ |(1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - S_approx X| +
          |S_approx X - I_approx| + |I_approx - ∫ x in a..b, f x| := by
        linarith [abs_add_le
          (((1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - S_approx X) +
            (S_approx X - I_approx))
          (I_approx - ∫ x in a..b, f x),
          abs_add_le
            ((1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p - S_approx X)
            (S_approx X - I_approx)]
    _ < ε / 2 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

/-- Single-piece case of Lemma 5.1: `f` is bounded on `[a, b]` and continuous on `(a, b)`. -/
private lemma pnt_weighted_sum_open_continuous {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hcont : ∀ x ∈ Set.Ioo a b, ContinuousAt f x) :
    IntervalIntegrable f volume a b ∧
    Tendsto (fun X : ℝ => (1 / X) * ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p)
      atTop (nhds (∫ x in a..b, f x)) := by
  have hint_ab : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) := by
      have hcongr : (volume.restrict (Set.Ioo a b)) = (volume.restrict (Set.Ioc a b)) :=
        Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc
      rw [← hcongr]
      exact (ContinuousOn.aestronglyMeasurable
        (fun x hx => (hcont x hx).continuousWithinAt) measurableSet_Ioo)
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa [Real.norm_eq_abs] using hbdd x ⟨le_of_lt hx.1, hx.2⟩
  refine ⟨hint_ab, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [intervalIntegral.integral_same]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
    have hempty : primeRange a a X = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; rw [primeRange_mem_iff ha hX] at hp; linarith
    simp [hempty]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min ((b - a) / 4) (ε / (12 * (M + 1)))
  have hη_pos : 0 < η := lt_min (by linarith) (div_pos hε (by linarith))
  have hη_le1 : η ≤ (b - a) / 4 := min_le_left _ _
  have hη_le2 : η ≤ ε / (12 * (M + 1)) := min_le_right _ _
  have ha1 : a ≤ a + η := by linarith
  have hmid_le : a + η ≤ b - η := by linarith
  have hb1 : b - η ≤ b := by linarith
  have hcont_mid : ContinuousOn f (Set.Icc (a + η) (b - η)) := by
    intro x hx
    exact (hcont x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousWithinAt
  have hmid_tendsto := pnt_weighted_sum_continuousOn (by linarith : 0 ≤ a + η) hmid_le hcont_mid
  have hleft_ind := pnt_sum_indicator_Ioc ha ha1
  have hright_ind := pnt_sum_indicator_Ioc (by linarith : 0 ≤ b - η) hb1
  have hev_mid : ∀ᶠ X in atTop,
      |(1 / X) * ∑ p ∈ primeRange (a + η) (b - η) X, f ((p : ℝ) / X) * Real.log p -
        ∫ x in (a + η)..(b - η), f x| < ε / 3 := by
    obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hmid_tendsto (ε / 3) (by linarith)
    rw [Filter.eventually_atTop]
    exact ⟨X₁, fun X hX => by simpa [Real.dist_eq] using hX₁ X hX⟩
  have hev_left : ∀ᶠ X in atTop,
      (1 / X) * ∑ p ∈ primeRange a (a + η) X, Real.log p < 2 * η := by
    have hlt : (a + η) - a < 2 * η := by linarith
    exact hleft_ind.eventually (Iio_mem_nhds hlt)
  have hev_right : ∀ᶠ X in atTop,
      (1 / X) * ∑ p ∈ primeRange (b - η) b X, Real.log p < 2 * η := by
    have hlt : b - (b - η) < 2 * η := by linarith
    exact hright_ind.eventually (Iio_mem_nhds hlt)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (((hev_mid.and hev_left).and hev_right).and (Filter.eventually_gt_atTop (0 : ℝ)))
  refine ⟨X₀, fun X hX_ge => ?_⟩
  obtain ⟨⟨⟨hmid_lt, hleft_lt⟩, hright_lt⟩, hX_pos⟩ := hX₀ X hX_ge
  -- Split integral into 3 pieces
  have hint_left : IntervalIntegrable f volume a (a + η) :=
    hint_ab.mono_set (by rw [Set.uIcc_of_le ha1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right (by linarith))
  have hint_mid : IntervalIntegrable f volume (a + η) (b - η) :=
    hint_ab.mono_set (by rw [Set.uIcc_of_le hmid_le, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc (by linarith) (by linarith))
  have hint_right : IntervalIntegrable f volume (b - η) b :=
    hint_ab.mono_set (by rw [Set.uIcc_of_le hb1, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left (by linarith))
  have hint_eq : ∫ x in a..b, f x =
      (∫ x in a..(a + η), f x) + (∫ x in (a + η)..(b - η), f x) + (∫ x in (b - η)..b, f x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_left hint_mid
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint_mid) hint_right
    linarith
  -- Split prime sum into 3 pieces
  obtain ⟨hd1, hu1⟩ := primeRange_union_adjacent ha ha1 hmid_le hX_pos
  obtain ⟨hd2, hu2⟩ := primeRange_union_adjacent ha (by linarith : a ≤ b - η) hb1 hX_pos
  have hsum_eq : ∑ p ∈ primeRange a b X, f ((p : ℝ) / X) * Real.log p =
      (∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p) +
      (∑ p ∈ primeRange (a + η) (b - η) X, f ((p : ℝ) / X) * Real.log p) +
      (∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p) := by
    rw [hu2, Finset.sum_union hd2, hu1, Finset.sum_union hd1]
  -- Bound end sums and end integrals
  have hleft_sum_le : |(1 / X) * ∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p| ≤
      2 * M * η := by
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one hX_pos)]
    have h1 : |∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p| ≤
        M * ∑ p ∈ primeRange a (a + η) X, Real.log p := by
      rw [Finset.mul_sum]
      calc |∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p|
          ≤ ∑ p ∈ primeRange a (a + η) X, |f ((p : ℝ) / X) * Real.log p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primeRange a (a + η) X, M * Real.log p := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [primeRange_mem_iff ha hX_pos] at hp
            have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)
            rw [abs_mul, abs_of_nonneg hlog_nn]
            have hpx : (p : ℝ) / X ∈ Set.Icc a b :=
              ⟨le_of_lt ((lt_div_iff₀ hX_pos).mpr hp.2.1),
               le_trans ((div_le_iff₀ hX_pos).mpr hp.2.2) (by linarith)⟩
            exact mul_le_mul_of_nonneg_right (hbdd _ hpx) hlog_nn
    calc 1 / X * |∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p|
        ≤ 1 / X * (M * ∑ p ∈ primeRange a (a + η) X, Real.log p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M * ((1 / X) * ∑ p ∈ primeRange a (a + η) X, Real.log p) := by ring
      _ ≤ M * (2 * η) := mul_le_mul_of_nonneg_left (le_of_lt hleft_lt) hM
      _ = 2 * M * η := by ring
  have hright_sum_le : |(1 / X) * ∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p| ≤
      2 * M * η := by
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one hX_pos)]
    have h1 : |∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p| ≤
        M * ∑ p ∈ primeRange (b - η) b X, Real.log p := by
      rw [Finset.mul_sum]
      calc |∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p|
          ≤ ∑ p ∈ primeRange (b - η) b X, |f ((p : ℝ) / X) * Real.log p| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ primeRange (b - η) b X, M * Real.log p := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [primeRange_mem_iff (by linarith : 0 ≤ b - η) hX_pos] at hp
            have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.1.one_lt.le)
            rw [abs_mul, abs_of_nonneg hlog_nn]
            have hpx : (p : ℝ) / X ∈ Set.Icc a b :=
              ⟨le_trans (by linarith) (le_of_lt ((lt_div_iff₀ hX_pos).mpr hp.2.1)),
               (div_le_iff₀ hX_pos).mpr hp.2.2⟩
            exact mul_le_mul_of_nonneg_right (hbdd _ hpx) hlog_nn
    calc 1 / X * |∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p|
        ≤ 1 / X * (M * ∑ p ∈ primeRange (b - η) b X, Real.log p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M * ((1 / X) * ∑ p ∈ primeRange (b - η) b X, Real.log p) := by ring
      _ ≤ M * (2 * η) := mul_le_mul_of_nonneg_left (le_of_lt hright_lt) hM
      _ = 2 * M * η := by ring
  have hleft_int_le : |∫ x in a..(a + η), f x| ≤ M * η := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := a) (b := a + η) (f := f) (fun x hx => by
        rw [Set.uIoc_of_le ha1] at hx
        simpa [Real.norm_eq_abs] using hbdd x ⟨le_of_lt hx.1, by linarith [hx.2]⟩)
    rw [Real.norm_eq_abs, show a + η - a = η by ring, abs_of_pos hη_pos] at h1
    exact h1
  have hright_int_le : |∫ x in (b - η)..b, f x| ≤ M * η := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := b - η) (b := b) (f := f) (fun x hx => by
        rw [Set.uIoc_of_le hb1] at hx
        simpa [Real.norm_eq_abs] using hbdd x ⟨by linarith [hx.1], hx.2⟩)
    rw [Real.norm_eq_abs, show b - (b - η) = η by ring, abs_of_pos hη_pos] at h1
    exact h1
  have h6Mη : 6 * M * η ≤ ε / 2 := by
    have h1 : 6 * (M + 1) * η ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hη_le2 (by linarith : 0 ≤ 6 * (M + 1))
      have hne : M + 1 ≠ 0 := by linarith
      have heq : 6 * (M + 1) * (ε / (12 * (M + 1))) = ε / 2 := by field_simp [hne]; ring
      linarith
    nlinarith
  rw [Real.dist_eq, hsum_eq, hint_eq]
  have hrew : (1 / X) * ((∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p) +
        (∑ p ∈ primeRange (a + η) (b - η) X, f ((p : ℝ) / X) * Real.log p) +
        (∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p)) -
      ((∫ x in a..(a + η), f x) + (∫ x in (a + η)..(b - η), f x) + (∫ x in (b - η)..b, f x)) =
      ((1 / X) * ∑ p ∈ primeRange (a + η) (b - η) X, f ((p : ℝ) / X) * Real.log p -
        ∫ x in (a + η)..(b - η), f x) +
      ((1 / X) * ∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p -
        ∫ x in a..(a + η), f x) +
      ((1 / X) * ∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p -
        ∫ x in (b - η)..b, f x) := by ring
  rw [hrew]
  have htri := abs_add_le
    (((1 / X) * ∑ p ∈ primeRange (a + η) (b - η) X, f ((p : ℝ) / X) * Real.log p -
        ∫ x in (a + η)..(b - η), f x) +
      ((1 / X) * ∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p -
        ∫ x in a..(a + η), f x))
    ((1 / X) * ∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p -
      ∫ x in (b - η)..b, f x)
  have htri2 := abs_add_le
    ((1 / X) * ∑ p ∈ primeRange (a + η) (b - η) X, f ((p : ℝ) / X) * Real.log p -
      ∫ x in (a + η)..(b - η), f x)
    ((1 / X) * ∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p -
      ∫ x in a..(a + η), f x)
  have hsub1 := abs_sub
    ((1 / X) * ∑ p ∈ primeRange a (a + η) X, f ((p : ℝ) / X) * Real.log p)
    (∫ x in a..(a + η), f x)
  have hsub2 := abs_sub
    ((1 / X) * ∑ p ∈ primeRange (b - η) b X, f ((p : ℝ) / X) * Real.log p)
    (∫ x in (b - η)..b, f x)
  linarith

/-- Induction over a finite set of discontinuities `S` inside `(u, v)`. -/
private lemma pnt_weighted_sum_aux (n : ℕ) :
    ∀ {u v : ℝ} (_hu : 0 ≤ u) (_huv : u ≤ v) {f : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
      (_hbdd : ∀ x ∈ Set.Icc u v, |f x| ≤ M)
      {S : Finset ℝ} (_hcard : (S.filter (fun x => u < x ∧ x < v)).card ≤ n)
      (_hcont : ∀ x ∈ Set.Ioo u v, x ∉ (S : Set ℝ) → ContinuousAt f x),
      IntervalIntegrable f volume u v ∧
      Tendsto (fun X : ℝ => (1 / X) * ∑ p ∈ primeRange u v X, f ((p : ℝ) / X) * Real.log p)
        atTop (nhds (∫ x in u..v, f x)) := by
  induction n with
  | zero =>
    intro u v hu huv f M hM hbdd S hcard hcont
    have hempty : S.filter (fun x => u < x ∧ x < v) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    apply pnt_weighted_sum_open_continuous hu huv hM hbdd
    intro x hx
    apply hcont x hx
    intro hxS
    have : x ∈ S.filter (fun y => u < y ∧ y < v) :=
      Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩
    rw [hempty] at this
    exact Finset.notMem_empty x this
  | succ n ih =>
    intro u v hu huv f M hM hbdd S hcard hcont
    set T := S.filter (fun x => u < x ∧ x < v)
    by_cases hT : T = ∅
    · apply pnt_weighted_sum_open_continuous hu huv hM hbdd
      intro x hx
      apply hcont x hx
      intro hxS
      have : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩
      rw [hT] at this
      exact Finset.notMem_empty x this
    · obtain ⟨c, hcT⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hc_mem := Finset.mem_filter.mp hcT
      have huc : u < c := hc_mem.2.1
      have hcv : c < v := hc_mem.2.2
      have hcard_L : (S.filter (fun x => u < x ∧ x < c)).card ≤ n := by
        have hsub : S.filter (fun x => u < x ∧ x < c) ⊆ T.erase c := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨ne_of_lt hx'.2.2,
            Finset.mem_filter.mpr ⟨hx'.1, hx'.2.1, lt_trans hx'.2.2 hcv⟩⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hcT] at this
        omega
      have hcard_R : (S.filter (fun x => c < x ∧ x < v)).card ≤ n := by
        have hsub : S.filter (fun x => c < x ∧ x < v) ⊆ T.erase c := by
          intro x hx
          have hx' := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨ne_of_gt hx'.2.1,
            Finset.mem_filter.mpr ⟨hx'.1, lt_trans huc hx'.2.1, hx'.2.2⟩⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hcT] at this
        omega
      have hL := ih hu (le_of_lt huc) hM
        (fun x hx => hbdd x ⟨hx.1, le_trans hx.2 (le_of_lt hcv)⟩)
        hcard_L (fun x hx hxS => hcont x ⟨hx.1, lt_trans hx.2 hcv⟩ hxS)
      have hR := ih (by linarith) (le_of_lt hcv) hM
        (fun x hx => hbdd x ⟨le_trans (le_of_lt huc) hx.1, hx.2⟩)
        hcard_R (fun x hx hxS => hcont x ⟨lt_trans huc hx.1, hx.2⟩ hxS)
      refine ⟨hL.1.trans hR.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hL.1 hR.1]
      have hadd := hL.2.add hR.2
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
      obtain ⟨hdisj, hunion⟩ := primeRange_union_adjacent hu (le_of_lt huc) (le_of_lt hcv) hX
      rw [hunion, Finset.sum_union hdisj, mul_add]

/-- **Lemma 5.1 (Weighted Prime Summation).**
For any `0 ≤ u ≤ v` and any function `f : ℝ → ℝ` bounded on `[u, v]` and continuous on `(u, v)`
outside a finite set `S`,
`(1 / X) * ∑_{u X < p ≤ v X} f(p / X) log p → ∫_u^v f(x) dx` as `X → ∞`. -/
theorem pnt_weighted_sum {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) {f : ℝ → ℝ}
    (hbdd : ∃ M, ∀ x ∈ Set.Icc u v, |f x| ≤ M)
    (hS : ∃ S : Finset ℝ, ∀ x ∈ Set.Ioo u v, x ∉ (S : Set ℝ) → ContinuousAt f x) :
    Tendsto
      (fun X : ℝ => (1 / X) * ∑ p ∈ (Finset.Icc 1 ⌊v * X⌋₊).filter
        (fun p => Nat.Prime p ∧ u * X < (p : ℝ)), f ((p : ℝ) / X) * Real.log p)
      atTop (nhds (∫ x in u..v, f x)) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨S, hcont⟩ := hS
  have hM' : ∀ x ∈ Set.Icc u v, |f x| ≤ max M 0 := fun x hx =>
    le_trans (hM x hx) (le_max_left _ _)
  exact (pnt_weighted_sum_aux (S.filter (fun x => u < x ∧ x < v)).card
    hu huv (le_max_right M 0) hM' le_rfl hcont).2

/-! ### Specialization of Lemma 5.1 to `phiOdd` -/

private lemma abs_greedyFold_le :
    ∀ (items : List (ℤ × ℝ)) (rem B : ℝ),
      0 ≤ rem → 0 ≤ B →
      (∀ p ∈ items, 0 ≤ p.2 ∧ |(p.1 : ℝ)| ≤ B) →
      |greedyFold rem items| ≤ rem * B
  | [], rem, B, hrem, hB, _ => by
    simp only [greedyFold, abs_zero]
    exact mul_nonneg hrem hB
  | (v, w) :: rest, rem, B, hrem, hB, hitems => by
    have hvw := hitems (v, w) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.2 ∧ |(p.1 : ℝ)| ≤ B := fun p hp => hitems p (by simp [hp])
    simp only [greedyFold]
    set take := min rem w
    have htake_nn : 0 ≤ take := le_min hrem hvw.1
    have htake_le : take ≤ rem := min_le_left _ _
    have hih := abs_greedyFold_le rest (rem - take) B (by linarith) hB hrest
    calc |(v : ℝ) * take + greedyFold (rem - take) rest|
        ≤ |(v : ℝ) * take| + |greedyFold (rem - take) rest| := abs_add_le _ _
      _ ≤ B * take + (rem - take) * B := by
          rw [abs_mul, abs_of_nonneg htake_nn]
          have : |(v : ℝ)| * take ≤ B * take := mul_le_mul_of_nonneg_right hvw.2 htake_nn
          linarith
      _ = rem * B := by ring

private lemma phiOdd_bdd_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, |phiOdd x| ≤ 1760 := by
  intro x hx
  unfold phiOdd
  split_ifs with hle
  · norm_num
  · push Not at hle
    have hx_pos : 0 < x := by linarith
    have hx_le1 : x ≤ 1 := hx.2
    have huA_le : uA x ≤ 32 := by
      unfold uA; rw [div_le_iff₀ hx_pos]; linarith
    have huA_ge : 1 ≤ uA x := by
      unfold uA; rw [le_div_iff₀ hx_pos]; linarith
    have huC_nn : 0 ≤ uC x := by unfold uC; positivity
    have huC_le : uC x ≤ 20 := by
      unfold uC; rw [div_le_iff₀ (by linarith : 0 < 8 * x)]; linarith
    have hqA_ge : (1 : ℤ) ≤ qA x := Int.le_floor.mpr (by exact_mod_cast huA_ge)
    have hqA_le : qA x ≤ 32 := by
      have : (qA x : ℝ) ≤ uA x := Int.floor_le _
      have : (qA x : ℝ) ≤ 32 := le_trans this huA_le
      exact_mod_cast this
    have hqC_nn : (0 : ℤ) ≤ qC x := Int.floor_nonneg.mpr huC_nn
    have hqC_le : qC x ≤ 20 := by
      have : (qC x : ℝ) ≤ uC x := Int.floor_le _
      have : (qC x : ℝ) ≤ 20 := le_trans this huC_le
      exact_mod_cast this
    have hfC_nn : 0 ≤ fC x := Int.fract_nonneg (uC x)
    have hfC_lt : fC x < 1 := Int.fract_lt_one (uC x)
    have hnorm_le : |normOdd x| ≤ 440 := by
      unfold normOdd
      have hqCr_nn : (0 : ℝ) ≤ (qC x : ℝ) := by exact_mod_cast hqC_nn
      have hqCr_le : (qC x : ℝ) ≤ 20 := by exact_mod_cast hqC_le
      rw [abs_le]
      constructor <;> nlinarith
    have hmw_nn : ∀ v : ℤ, 0 ≤ marginalWeight x v := by
      intro v
      have hfA0 : 0 ≤ fA x := Int.fract_nonneg (uA x)
      have hfA1 : fA x < 1 := Int.fract_lt_one (uA x)
      have hfB0 : 0 ≤ fB x := Int.fract_nonneg (uB x)
      have hfB1 : fB x < 1 := Int.fract_lt_one (uB x)
      have hl1 : 0 ≤ l1 x := le_min hfA0 (by linarith)
      have hl2 : 0 ≤ l2 x := le_max_left _ _
      have hl3 : 0 ≤ l3 x := le_max_left _ _
      have hl4 : 0 ≤ l4 x := by
        unfold l4
        have : max (fA x) (1 - fB x) ≤ 1 := max_le (le_of_lt hfA1) (by linarith)
        linarith
      unfold marginalWeight
      have h1 : 0 ≤ if inFam1 (qA x) v then l1 x else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if inFam2 (qA x) v then l2 x else 0 := by split_ifs <;> linarith
      have h3 : 0 ≤ if inFam3 (qA x) v then l3 x else 0 := by split_ifs <;> linarith
      have h4 : 0 ≤ if inFam4 (qA x) v then l4 x else 0 := by split_ifs <;> linarith
      have h5 : 0 ≤ if v == gOdd x then uC x else 0 := by split_ifs <;> linarith
      linarith
    have hS_le : |S_odd x| ≤ 1320 := by
      unfold S_odd
      have hitems : ∀ p ∈ marginalList x, 0 ≤ p.2 ∧ |(p.1 : ℝ)| ≤ 66 := by
        intro p hp
        unfold marginalList at hp
        rcases List.mem_map.mp hp with ⟨k, hk, rfl⟩
        rw [List.mem_range] at hk
        refine ⟨hmw_nn _, ?_⟩
        have htoNat : (qA x).toNat ≤ 32 := by omega
        have hk_le : k ≤ 68 := by omega
        have hk_r : (k : ℝ) ≤ 68 := by exact_mod_cast hk_le
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        rw [abs_le]
        constructor <;> linarith
      have h1 := abs_greedyFold_le (marginalList x) (uC x) 66 huC_nn (by norm_num) hitems
      nlinarith
    have hlam_le : |lambdaOdd x| ≤ 1760 := by
      unfold lambdaOdd
      rw [abs_mul, abs_of_pos hx_pos]
      have hdiff : |S_odd x - normOdd x| ≤ 1760 := by
        have := abs_sub (S_odd x) (normOdd x)
        linarith
      nlinarith
    rw [abs_le] at hlam_le ⊢
    constructor
    · exact le_min (by norm_num) (by linarith)
    · exact le_trans (min_le_left _ _) (by norm_num)

private lemma continuousAt_greedyFold {x : ℝ} :
    ∀ {n : ℕ} {v : Fin n → ℤ} {w : Fin n → ℝ → ℝ},
      (∀ i, ContinuousAt (w i) x) →
      ∀ {rem : ℝ → ℝ}, ContinuousAt rem x →
      ContinuousAt (fun y => greedyFold (rem y) (List.ofFn fun i => (v i, w i y))) x
  | 0, _, _, _, _, _ => by
    simp only [List.ofFn_zero, greedyFold]
    exact continuousAt_const
  | n + 1, v, w, hw, rem, hrem => by
    simp only [List.ofFn_succ, greedyFold]
    have htake : ContinuousAt (fun y => min (rem y) (w 0 y)) x := hrem.min (hw 0)
    have htail := continuousAt_greedyFold (n := n)
      (v := fun i => v i.succ) (w := fun i y => w i.succ y)
      (fun i => hw i.succ) (rem := fun y => rem y - min (rem y) (w 0 y)) (hrem.sub htake)
    exact (continuousAt_const.mul htake).add htail

private lemma floor_eventuallyEq_of_not_int {g : ℝ → ℝ} {x : ℝ}
    (hg : ContinuousAt g x) (hnot : ∀ k : ℤ, g x ≠ (k : ℝ)) :
    (fun y => ⌊g y⌋) =ᶠ[𝓝 x] fun _ => ⌊g x⌋ := by
  have hgt : (⌊g x⌋ : ℝ) < g x :=
    lt_of_le_of_ne (Int.floor_le (g x)) (Ne.symm (hnot ⌊g x⌋))
  have hlt : g x < (⌊g x⌋ : ℝ) + 1 := Int.lt_floor_add_one (g x)
  have h1 : ∀ᶠ y in 𝓝 x, (⌊g x⌋ : ℝ) < g y := hg.eventually (Ioi_mem_nhds hgt)
  have h2 : ∀ᶠ y in 𝓝 x, g y < (⌊g x⌋ : ℝ) + 1 := hg.eventually (Iio_mem_nhds hlt)
  filter_upwards [h1, h2] with y hy1 hy2
  exact Int.floor_eq_iff.mpr ⟨le_of_lt hy1, hy2⟩

private lemma phiOdd_continuous_off_finset :
    ∃ S : Finset ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ∉ (S : Set ℝ) → ContinuousAt phiOdd x := by
  let S : Finset ℝ :=
    {(1 : ℝ) / 32} ∪
    (Finset.Icc 1 32).image (fun k : ℕ => (1 : ℝ) / k) ∪
    (Finset.Icc 1 4).image (fun k : ℕ => (1 : ℝ) / (8 * k)) ∪
    (Finset.Icc 1 20).image (fun k : ℕ => (5 : ℝ) / (8 * k))
  refine ⟨S, fun x hx hxS => ?_⟩
  have hx_pos : 0 < x := hx.1
  have hx_lt1 : x < 1 := hx.2
  have hx_ne32 : x ≠ 1 / 32 := by
    intro h; apply hxS; rw [h]; simp [S]
  rcases lt_or_gt_of_ne hx_ne32 with hlt32 | hgt32
  · have hev : phiOdd =ᶠ[𝓝 x] fun _ => (5 / 4 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt32] with y hy
      unfold phiOdd
      split_ifs with h
      · rfl
      · exact absurd (le_of_lt (Set.mem_Iio.mp hy)) h
    exact continuousAt_const.congr hev.symm
  · -- x ∈ (1/32, 1) and x ∉ S
    have huA_cont : ContinuousAt uA x := continuousAt_const.div continuousAt_id (ne_of_gt hx_pos)
    have huB_cont : ContinuousAt uB x :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by linarith)
    have huC_cont : ContinuousAt uC x :=
      continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by linarith)
    have huA_not_int : ∀ k : ℤ, uA x ≠ (k : ℝ) := by
      intro k hk
      have hpos : (0 : ℝ) < k := by rw [← hk]; unfold uA; positivity
      have hk_ge1 : 1 ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hpos
        omega
      have hk_le32 : k ≤ 32 := by
        have : (k : ℝ) < 32 := by rw [← hk]; unfold uA; rw [div_lt_iff₀ hx_pos]; linarith
        have : (k : ℝ) ≤ 32 := le_of_lt this
        exact_mod_cast this
      lift k to ℕ using (by omega)
      apply hxS
      have hxk : x = (1 : ℝ) / (k : ℕ) := by
        unfold uA at hk
        have hkne : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        rw [eq_div_iff hkne]
        have := (div_eq_iff (ne_of_gt hx_pos)).mp hk
        push_cast at this
        linarith
      rw [hxk]
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      left; left; right
      exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
    have huB_not_int : ∀ k : ℤ, uB x ≠ (k : ℝ) := by
      intro k hk
      have hpos : (0 : ℝ) < k := by rw [← hk]; unfold uB; positivity
      have hk_ge1 : 1 ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hpos
        omega
      have hk_le4 : k ≤ 4 := by
        have : (k : ℝ) < 4 := by
          rw [← hk]; unfold uB; rw [div_lt_iff₀ (by linarith : 0 < 8 * x)]; linarith
        have : (k : ℝ) ≤ 4 := le_of_lt this
        exact_mod_cast this
      lift k to ℕ using (by omega)
      apply hxS
      have hxk : x = (1 : ℝ) / (8 * (k : ℕ)) := by
        unfold uB at hk
        have hkne : (8 * ((k : ℕ) : ℝ)) ≠ 0 := by
          have : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          positivity
        rw [eq_div_iff hkne]
        have := (div_eq_iff (by linarith : 8 * x ≠ 0)).mp hk
        push_cast at this
        linarith
      rw [hxk]
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      left; right
      exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
    have huC_not_int : ∀ k : ℤ, uC x ≠ (k : ℝ) := by
      intro k hk
      have hpos : (0 : ℝ) < k := by rw [← hk]; unfold uC; positivity
      have hk_ge1 : 1 ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hpos
        omega
      have hk_le20 : k ≤ 20 := by
        have : (k : ℝ) < 20 := by
          rw [← hk]; unfold uC; rw [div_lt_iff₀ (by linarith : 0 < 8 * x)]; linarith
        have : (k : ℝ) ≤ 20 := le_of_lt this
        exact_mod_cast this
      lift k to ℕ using (by omega)
      apply hxS
      have hxk : x = (5 : ℝ) / (8 * (k : ℕ)) := by
        unfold uC at hk
        have hkne : (8 * ((k : ℕ) : ℝ)) ≠ 0 := by
          have : ((k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          positivity
        rw [eq_div_iff hkne]
        have := (div_eq_iff (by linarith : 8 * x ≠ 0)).mp hk
        push_cast at this
        linarith
      rw [hxk]
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      right
      exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
    have hqA_ev : qA =ᶠ[𝓝 x] fun _ => qA x := floor_eventuallyEq_of_not_int huA_cont huA_not_int
    have hqB_ev : qB =ᶠ[𝓝 x] fun _ => qB x := floor_eventuallyEq_of_not_int huB_cont huB_not_int
    have hqC_ev : qC =ᶠ[𝓝 x] fun _ => qC x := floor_eventuallyEq_of_not_int huC_cont huC_not_int
    have hfA_cont : ContinuousAt fA x := by
      refine (huA_cont.sub (continuousAt_const (y := (qA x : ℝ)))).congr ?_
      filter_upwards [hqA_ev] with y hy; simp [fA, hy]
    have hfB_cont : ContinuousAt fB x := by
      refine (huB_cont.sub (continuousAt_const (y := (qB x : ℝ)))).congr ?_
      filter_upwards [hqB_ev] with y hy; simp [fB, hy]
    have hfC_cont : ContinuousAt fC x := by
      refine (huC_cont.sub (continuousAt_const (y := (qC x : ℝ)))).congr ?_
      filter_upwards [hqC_ev] with y hy; simp [fC, hy]
    have hnorm_cont : ContinuousAt normOdd x := by
      refine ((continuousAt_const (y := (qC x : ℝ) * ((qC x : ℝ) - 1))).add
        ((continuousAt_const (y := 2 * (qC x : ℝ))).mul hfC_cont)).congr ?_
      filter_upwards [hqC_ev] with y hy; simp [normOdd, hy]
    have hl1_cont : ContinuousAt l1 x := hfA_cont.min (continuousAt_const.sub hfB_cont)
    have hl2_cont : ContinuousAt l2 x :=
      continuousAt_const.max ((continuousAt_const.sub hfB_cont).sub hfA_cont)
    have hl3_cont : ContinuousAt l3 x :=
      continuousAt_const.max (hfA_cont.sub (continuousAt_const.sub hfB_cont))
    have hl4_cont : ContinuousAt l4 x :=
      continuousAt_const.sub (hfA_cont.max (continuousAt_const.sub hfB_cont))
    have hmw_cont : ∀ v : ℤ, ContinuousAt (fun y => marginalWeight y v) x := by
      intro v
      have hc1 : ContinuousAt (fun y => if inFam1 (qA x) v then l1 y else 0) x := by
        split_ifs <;> [exact hl1_cont; exact continuousAt_const]
      have hc2 : ContinuousAt (fun y => if inFam2 (qA x) v then l2 y else 0) x := by
        split_ifs <;> [exact hl2_cont; exact continuousAt_const]
      have hc3 : ContinuousAt (fun y => if inFam3 (qA x) v then l3 y else 0) x := by
        split_ifs <;> [exact hl3_cont; exact continuousAt_const]
      have hc4 : ContinuousAt (fun y => if inFam4 (qA x) v then l4 y else 0) x := by
        split_ifs <;> [exact hl4_cont; exact continuousAt_const]
      have hc5 : ContinuousAt (fun y => if v == gOdd x then uC y else 0) x := by
        split_ifs <;> [exact huC_cont; exact continuousAt_const]
      refine ((((hc1.add hc2).add hc3).add hc4).add hc5).congr ?_
      filter_upwards [hqA_ev, hqB_ev] with y hyA hyB
      simp [marginalWeight, gOdd, hyA, hyB]
    set N := 2 * (qA x).toNat + 5
    have hS_cont : ContinuousAt S_odd x := by
      have hfold := continuousAt_greedyFold (n := N)
        (v := fun i : Fin N => (i.val : ℤ) - 2)
        (w := fun i y => marginalWeight y ((i.val : ℤ) - 2))
        (fun i => hmw_cont _) huC_cont
      refine hfold.congr ?_
      filter_upwards [hqA_ev] with y hyA
      unfold S_odd marginalList
      rw [hyA]
      congr 1
      rw [List.ofFn_eq_map]
      apply List.ext_getElem (by simp [N])
      intro i h1 h2
      simp
    have hlam_cont : ContinuousAt lambdaOdd x :=
      continuousAt_id.mul (hS_cont.sub hnorm_cont)
    have hphi_cont : ContinuousAt (fun y => min (5 / 4 : ℝ) (-lambdaOdd y)) x :=
      continuousAt_const.min hlam_cont.neg
    refine hphi_cont.congr ?_
    filter_upwards [Ioi_mem_nhds hgt32] with y hy
    unfold phiOdd
    split_ifs with h
    · exact absurd h (not_le.mpr (Set.mem_Ioi.mp hy))
    · rfl

/-- **Corollary of Lemma 5.1 specialized to `phiOdd` (real parameter `X → ∞`).** -/
theorem pnt_phiOdd_asymptotic :
    Tendsto
      (fun X : ℝ => (1 / X) * ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        phiOdd ((p : ℝ) / X) * Real.log p)
      atTop (nhds (I_odd_rat : ℝ)) := by
  have h := pnt_weighted_sum (u := 0) (v := 1) le_rfl zero_le_one
    ⟨1760, phiOdd_bdd_on_Icc⟩ phiOdd_continuous_off_finset
  rw [integral_phiOdd] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X _
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, one_mul, zero_mul]
  constructor
  · rintro ⟨hI, hp, _⟩; exact ⟨hI, hp⟩
  · rintro ⟨hI, hp⟩; exact ⟨hI, hp, by exact_mod_cast hp.pos⟩

/-- **Corollary of Lemma 5.1 specialized to `phiOdd` (natural-number parameter `A → ∞`).** -/
theorem pnt_phiOdd_asymptotic_nat :
    Tendsto
      (fun A : ℕ => (1 / (A : ℝ)) * ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
        phiOdd ((p : ℝ) / (A : ℝ)) * Real.log p)
      atTop (nhds (I_odd_rat : ℝ)) := by
  have h := pnt_phiOdd_asymptotic.comp tendsto_natCast_atTop_atTop
  refine h.congr fun A => ?_
  simp only [Function.comp_apply, Nat.floor_natCast]

/-- **Principal-range `(1/32, 1]` specialization of Lemma 5.1 to `phiOdd`.** -/
theorem pnt_phiOdd_principal_asymptotic :
    Tendsto
      (fun X : ℝ => (1 / X) * ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter
        (fun p => Nat.Prime p ∧ (1 / 32 : ℝ) * X < (p : ℝ)),
        phiOdd ((p : ℝ) / X) * Real.log p)
      atTop (nhds (∫ x in (1 / 32 : ℝ)..1, phiOdd x)) := by
  have h := pnt_weighted_sum (u := 1 / 32) (v := 1) (by norm_num) (by norm_num)
    ⟨1760, fun x hx => phiOdd_bdd_on_Icc x ⟨by linarith [hx.1], hx.2⟩⟩
    (by
      obtain ⟨S, hS⟩ := phiOdd_continuous_off_finset
      exact ⟨S, fun x hx hxS => hS x ⟨by linarith [hx.1], hx.2⟩ hxS⟩)
  simpa only [one_mul] using h

end WeightedPrimeSum

end LinearIndependenceLog2Pi2
