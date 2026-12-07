import LinearIndependenceLog2Pi2.ContourCore
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Elementary Rectangle Residue Theorem and Trigonometric Kernels

Provides a self-contained, zero-axiom rectangle residue engine built on Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`:
* `rectInt_inv_sub`: `∮_{rect [k-1/2, k+1/2] × [-h, h]} 1/(t - k) dt = 2πi`
* `rectInt_inv_sq_sub`: `∮_{rect [k-1/2, k+1/2] × [-h, h]} 1/(t - k)^2 dt = 0`
* `rectInt_residue_simple`, `rectInt_residue_double`, `rectInt_telescope`
* Residue evaluations for the 4 trigonometric kernels `π cot(π t)`, `π²/sin²(π t)`,
  `π/sin(π t)`, and `π² cos(π t)/sin²(π t)`.
-/

set_option maxHeartbeats 800000

namespace LinearIndependenceLog2Pi2

open scoped BigOperators Topology
open Complex MeasureTheory Filter Set

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[a, c] × [b, d]`. -/
noncomputable def rectInt (f : ℂ → ℂ) (a c b d : ℝ) : ℂ :=
  (∫ x : ℝ in a..c, f ((x : ℂ) + (b : ℂ) * I)) -
  (∫ x : ℝ in a..c, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in b..d, f ((c : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in b..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectInt_eq_zero_of_continuousOn_diff_off {f : ℂ → ℂ} {a c b d : ℝ}
    (hac : a ≤ c) (hbd : b ≤ d) (s : Set ℂ) (hs : s.Countable)
    (hcont : ContinuousOn f (Icc a c ×ℂ Icc b d))
    (hdiff : ∀ z ∈ Ioo a c ×ℂ Ioo b d \ s, DifferentiableAt ℂ f z) :
    rectInt f a c b d = 0 := by
  set z₀ : ℂ := (a : ℂ) + (b : ℂ) * I
  set w₀ : ℂ := (c : ℂ) + (d : ℂ) * I
  have hz_re : z₀.re = a := by simp [z₀]
  have hz_im : z₀.im = b := by simp [z₀]
  have hw_re : w₀.re = c := by simp [w₀]
  have hw_im : w₀.im = d := by simp [w₀]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z₀ w₀ s hs
  rw [hz_re, hz_im, hw_re, hw_im, uIcc_of_le hac, uIcc_of_le hbd,
    min_eq_left hac, max_eq_right hac, min_eq_left hbd, max_eq_right hbd] at h
  simpa [rectInt, smul_eq_mul] using h hcont hdiff

lemma rectInt_add {f g : ℂ → ℂ} {a c b d : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (b : ℂ) * I)) volume a c)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a c)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((c : ℂ) + (y : ℂ) * I)) volume b d)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume b d)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (b : ℂ) * I)) volume a c)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * I)) volume a c)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((c : ℂ) + (y : ℂ) * I)) volume b d)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume b d) :
    rectInt (fun t => f t + g t) a c b d = rectInt f a c b d + rectInt g a c b d := by
  unfold rectInt
  rw [intervalIntegral.integral_add hf1 hg1, intervalIntegral.integral_add hf2 hg2,
    intervalIntegral.integral_add hf3 hg3, intervalIntegral.integral_add hf4 hg4]
  ring

lemma rectInt_sub {f g : ℂ → ℂ} {a c b d : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (b : ℂ) * I)) volume a c)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume a c)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((c : ℂ) + (y : ℂ) * I)) volume b d)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume b d)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (b : ℂ) * I)) volume a c)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (d : ℂ) * I)) volume a c)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((c : ℂ) + (y : ℂ) * I)) volume b d)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume b d) :
    rectInt (fun t => f t - g t) a c b d = rectInt f a c b d - rectInt g a c b d := by
  unfold rectInt
  rw [intervalIntegral.integral_sub hf1 hg1, intervalIntegral.integral_sub hf2 hg2,
    intervalIntegral.integral_sub hf3 hg3, intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectInt_const_mul (α : ℂ) (f : ℂ → ℂ) (a c b d : ℝ) :
    rectInt (fun t => α * f t) a c b d = α * rectInt f a c b d := by
  unfold rectInt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma rectInt_congr_boundary {f g : ℂ → ℂ} {a c b d : ℝ}
    (h1 : ∀ x ∈ uIcc a c, f ((x : ℂ) + (b : ℂ) * I) = g ((x : ℂ) + (b : ℂ) * I))
    (h2 : ∀ x ∈ uIcc a c, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (h3 : ∀ y ∈ uIcc b d, f ((c : ℂ) + (y : ℂ) * I) = g ((c : ℂ) + (y : ℂ) * I))
    (h4 : ∀ y ∈ uIcc b d, f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f a c b d = rectInt g a c b d := by
  unfold rectInt
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_congr h3, intervalIntegral.integral_congr h4]

private lemma integral_two_h_div_sq_add_sq {L h : ℝ} (hh : 0 < h) :
    ∫ u : ℝ in (-L)..L, (2 * h) / (u ^ 2 + h ^ 2) = 4 * Real.arctan (L / h) := by
  have hderiv : ∀ u ∈ uIcc (-L) L,
      HasDerivAt (fun x : ℝ => 2 * Real.arctan (x / h)) ((2 * h) / (u ^ 2 + h ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => x / h) (1 / h) u := (hasDerivAt_id u).div_const h
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / h)) (1 / (1 + (u / h) ^ 2) * (1 / h)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (u / h)).comp u h1
    have h3 : HasDerivAt (fun x : ℝ => 2 * Real.arctan (x / h)) (2 * (1 / (1 + (u / h) ^ 2) * (1 / h))) u :=
      h2.const_mul 2
    have hval : 2 * (1 / (1 + (u / h) ^ 2) * (1 / h)) = (2 * h) / (u ^ 2 + h ^ 2) := by
      have hden : u ^ 2 + h ^ 2 ≠ 0 := by positivity
      field_simp [ne_of_gt hh, hden]; ring
    rwa [hval] at h3
  have hcont : Continuous (fun u : ℝ => (2 * h) / (u ^ 2 + h ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun u => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [neg_div, Real.arctan_neg]
  ring

/-- `∮_{rect [k-1/2, k+1/2] × [-h, h]} 1 / (t - k) dt = 2 π i` for any `k : ℝ` and `h > 0`. -/
theorem rectInt_inv_sub (k : ℝ) {h : ℝ} (hh : 0 < h) :
    rectInt (fun t => (t - (k : ℂ))⁻¹) (k - 1 / 2) (k + 1 / 2) (-h) h = 2 * (Real.pi : ℂ) * I := by
  unfold rectInt
  have hbot : ∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), (((x : ℂ) + ((-h : ℝ) : ℂ) * I) - (k : ℂ))⁻¹ =
      ∫ u : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((u : ℂ) - (h : ℂ) * I)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => ((u : ℂ) - (h : ℂ) * I)⁻¹) (-k) (a := k - 1 / 2) (b := k + 1 / 2)
    convert hsub using 1
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp [sub_eq_add_neg]; ring_nf
    · congr 1 <;> ring
  have htop : ∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), (((x : ℂ) + (h : ℂ) * I) - (k : ℂ))⁻¹ =
      ∫ u : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((u : ℂ) + (h : ℂ) * I)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => ((u : ℂ) + (h : ℂ) * I)⁻¹) (-k) (a := k - 1 / 2) (b := k + 1 / 2)
    convert hsub using 1
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp [sub_eq_add_neg]; ring_nf
    · congr 1 <;> ring
  have hne_minus : ∀ u : ℝ, (u : ℂ) - (h : ℂ) * I ≠ 0 := fun u h0 => by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hne_plus : ∀ u : ℝ, (u : ℂ) + (h : ℂ) * I ≠ 0 := fun u h0 => by
    have him := congrArg Complex.im h0; simp at him; linarith
  have hne_right : ∀ y : ℝ, ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
    have hre := congrArg Complex.re h0; simp at hre
  have hne_left : ∀ y : ℝ, ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 0 := fun y h0 => by
    have hre := congrArg Complex.re h0; simp at hre
  have hi1 : IntervalIntegrable (fun u : ℝ => ((u : ℂ) - (h : ℂ) * I)⁻¹) volume (-1 / 2) (1 / 2) :=
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ hne_minus).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ => ((u : ℂ) + (h : ℂ) * I)⁻¹) volume (-1 / 2) (1 / 2) :=
    ((Complex.continuous_ofReal.add continuous_const).inv₀ hne_plus).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun y : ℝ => (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) volume (-h) h := by
    have hcont : Continuous (fun y : ℝ => (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun y h0 => by
        have hre := congrArg Complex.re h0; simp at hre
    exact hcont.intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun y : ℝ => (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) volume (-h) h := by
    have hcont : Continuous (fun y : ℝ => (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun y h0 => by
        have hre := congrArg Complex.re h0; simp at hre
    exact hcont.intervalIntegrable _ _
  have hhoriz : (∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), (((x : ℂ) + ((-h : ℝ) : ℂ) * I) - (k : ℂ))⁻¹) -
      (∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), (((x : ℂ) + (h : ℂ) * I) - (k : ℂ))⁻¹) =
      I * ((4 * Real.arctan ((1 / 2) / h) : ℝ) : ℂ) := by
    rw [hbot, htop, ← intervalIntegral.integral_sub hi1 hi2]
    have hfun : (fun u : ℝ => ((u : ℂ) - (h : ℂ) * I)⁻¹ - ((u : ℂ) + (h : ℂ) * I)⁻¹) =
        fun u : ℝ => I * (((2 * h) / (u ^ 2 + h ^ 2) : ℝ) : ℂ) := by
      ext u
      have hsq : ((u : ℂ) - (h : ℂ) * I) * ((u : ℂ) + (h : ℂ) * I) = ((u ^ 2 + h ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -((h : ℂ) ^ 2) * I_sq
      rw [inv_sub_inv (hne_minus u) (hne_plus u), hsq]
      push_cast; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, integral_two_h_div_sq_add_sq hh]
  have hvert : I * (∫ y : ℝ in (-h)..h, (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) -
      I * (∫ y : ℝ in (-h)..h, (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) =
      I * ((4 * Real.arctan (h / (1 / 2)) : ℝ) : ℂ) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hi3 hi4]
    have hfun : (fun y : ℝ => (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹ -
        (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) =
        fun y : ℝ => (((2 * (1 / 2 : ℝ)) / (y ^ 2 + (1 / 2 : ℝ) ^ 2) : ℝ) : ℂ) := by
      ext y
      have hr : ((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ) = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      have hl : ((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ) = ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [hr, hl, inv_sub_inv (hne_right y) (hne_left y)]
      have hsq : (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) * (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
          -((y ^ 2 + (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination ((y : ℂ) ^ 2) * I_sq
      rw [hsq, show ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) = -1 by push_cast; ring]
      rw [div_neg, neg_div, neg_neg, show (2 * (1 / 2 : ℝ) : ℝ) = 1 by norm_num]
      push_cast; ring
    rw [hfun, intervalIntegral.integral_ofReal, integral_two_h_div_sq_add_sq (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsum : (∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), (((x : ℂ) + ((-h : ℝ) : ℂ) * I) - (k : ℂ))⁻¹) -
      (∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), (((x : ℂ) + (h : ℂ) * I) - (k : ℂ))⁻¹) +
      I * (∫ y : ℝ in (-h)..h, (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) -
      I * (∫ y : ℝ in (-h)..h, (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) =
      I * ((4 * Real.arctan ((1 / 2) / h) : ℝ) : ℂ) + I * ((4 * Real.arctan (h / (1 / 2)) : ℝ) : ℂ) := by
    rw [add_sub_assoc, hhoriz, hvert]
  rw [hsum]
  have hat : Real.arctan ((1 / 2) / h) + Real.arctan (h / (1 / 2)) = Real.pi / 2 := by
    have hinv : h / (1 / 2) = ((1 / 2) / h)⁻¹ := by field_simp [ne_of_gt hh]
    rw [hinv, Real.arctan_inv_of_pos (by positivity)]
    ring
  have hcast : I * ((4 * Real.arctan ((1 / 2) / h) : ℝ) : ℂ) +
      I * ((4 * Real.arctan (h / (1 / 2)) : ℝ) : ℂ) =
      I * ((4 * (Real.arctan ((1 / 2) / h) + Real.arctan (h / (1 / 2))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, hat]
  push_cast; ring

/-- `∮_{rect [k-1/2, k+1/2] × [-h, h]} 1 / (t - k)^2 dt = 0` for any `k : ℝ` and `h > 0`. -/
theorem rectInt_inv_sq_sub (k : ℝ) {h : ℝ} (hh : 0 < h) :
    rectInt (fun t => ((t - (k : ℂ)) ^ 2)⁻¹) (k - 1 / 2) (k + 1 / 2) (-h) h = 0 := by
  unfold rectInt
  have hhoriz : ∀ y : ℝ, y ≠ 0 →
      ∫ x : ℝ in (k - 1 / 2)..(k + 1 / 2), ((((x : ℂ) + (y : ℂ) * I) - (k : ℂ)) ^ 2)⁻¹ =
      -(((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹ -
        (-(((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I - (k : ℂ))⁻¹) := by
    intro y hy
    have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * I) - (k : ℂ) ≠ 0 := fun x h0 => by
      have him := congrArg Complex.im h0; simp at him; exact hy him
    have hd : ∀ x ∈ uIcc (k - 1 / 2) (k + 1 / 2),
        HasDerivAt (fun t : ℝ => -(((t : ℂ) + (y : ℂ) * I) - (k : ℂ))⁻¹)
          ((((x : ℂ) + (y : ℂ) * I) - (k : ℂ)) ^ 2)⁻¹ x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ) + (y : ℂ) * I) - (k : ℂ)) 1 x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)).sub_const (k : ℂ)
      have h2 := (h1.inv (hne x)).neg
      convert h2 using 1
      ring
    have hcont : Continuous (fun x : ℝ => ((((x : ℂ) + (y : ℂ) * I) - (k : ℂ)) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero 2 (hne x)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  have hvert : ∀ x : ℝ, x ≠ k →
      I * (∫ y : ℝ in (-h)..h, ((((x : ℂ) + (y : ℂ) * I) - (k : ℂ)) ^ 2)⁻¹) =
      -(((x : ℂ) + (h : ℂ) * I) - (k : ℂ))⁻¹ -
        (-(((x : ℂ) + ((-h : ℝ) : ℂ) * I) - (k : ℂ))⁻¹) := by
    intro x hx
    have hne : ∀ y : ℝ, ((x : ℂ) + (y : ℂ) * I) - (k : ℂ) ≠ 0 := fun y h0 => by
      have hre := congrArg Complex.re h0; simp at hre; exact hx (by linarith)
    have hd : ∀ y ∈ uIcc (-h) h,
        HasDerivAt (fun t : ℝ => -(((x : ℂ) + (t : ℂ) * I) - (k : ℂ))⁻¹)
          (I * ((((x : ℂ) + (y : ℂ) * I) - (k : ℂ)) ^ 2)⁻¹) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => ((x : ℂ) + (t : ℂ) * I) - (k : ℂ)) I y := by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
        simpa using (h0.const_add (x : ℂ)).sub_const (k : ℂ)
      have h2 := (h1.inv (hne y)).neg
      convert h2 using 1
      ring
    have hcont : Continuous (fun y : ℝ => I * ((((x : ℂ) + (y : ℂ) * I) - (k : ℂ)) ^ 2)⁻¹) :=
      continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y => pow_ne_zero 2 (hne y))
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  rw [hhoriz (-h) (by linarith), hhoriz h (ne_of_gt hh),
    hvert (k + 1 / 2) (by linarith), hvert (k - 1 / 2) (by linarith)]
  ring

/-- Helper: if `f : ℂ → ℂ` is differentiable in a neighborhood of `c`, then `dslope f c` is analytic at `c`. -/
lemma analyticAt_dslope_of_nhds_diff {f : ℂ → ℂ} {c : ℂ}
    (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) : AnalyticAt ℂ (dslope f c) c := by
  have hfc : DifferentiableAt ℂ f c := hf.self_of_nhds
  have hcont : ContinuousAt (dslope f c) c := continuousAt_dslope_same.mpr hfc
  have hdiff : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ (dslope f c) z := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfz hne
    have hne_nhds : {w : ℂ | w ≠ c} ∈ 𝓝 z := isOpen_ne.mem_nhds hne
    have heq : dslope f c =ᶠ[𝓝 z] fun w => (w - c)⁻¹ * (f w - f c) := by
      filter_upwards [hne_nhds] with w hw
      rw [dslope_of_ne _ hw, slope_def_field, div_eq_inv_mul]
    have hd : DifferentiableAt ℂ (fun w => (w - c)⁻¹ * (f w - f c)) z :=
      ((differentiableAt_id.sub (differentiableAt_const c)).inv (sub_ne_zero.mpr hne)).mul
        (hfz.sub (differentiableAt_const _))
    exact hd.congr_of_eventuallyEq heq
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont

/-- Helper: `IntervalIntegrable` on the 4 boundary edges of `R = [k-1/2, k+1/2] × [-h, h]`
for any function continuous on `R \ {k}`. -/
private lemma intervalIntegrable_rect_boundary {f : ℂ → ℂ} {k h : ℝ} (hh : 0 < h)
    (hcont : ContinuousOn f ((Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h) \ {(k : ℂ)})) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-h : ℝ) : ℂ) * I)) volume (k - 1 / 2) (k + 1 / 2) ∧
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (h : ℂ) * I)) volume (k - 1 / 2) (k + 1 / 2) ∧
    IntervalIntegrable (fun y : ℝ => f (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) volume (-h) h ∧
    IntervalIntegrable (fun y : ℝ => f (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) volume (-h) h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.intervalIntegrable (hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_)
    intro x hx; rw [uIcc_of_le (by linarith)] at hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ((x : ℂ) + ((-h : ℝ) : ℂ) * I).re ∈ Icc (k - 1 / 2) (k + 1 / 2); simpa using hx
    · show ((x : ℂ) + ((-h : ℝ) : ℂ) * I).im ∈ Icc (-h) h; simp; linarith
    · intro h0; simp only [mem_singleton_iff] at h0; have := congrArg Complex.im h0; simp at this; linarith
  · refine ContinuousOn.intervalIntegrable (hcont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_)
    intro x hx; rw [uIcc_of_le (by linarith)] at hx
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show ((x : ℂ) + (h : ℂ) * I).re ∈ Icc (k - 1 / 2) (k + 1 / 2); simpa using hx
    · show ((x : ℂ) + (h : ℂ) * I).im ∈ Icc (-h) h; simp; linarith
    · intro h0; simp only [mem_singleton_iff] at h0; have := congrArg Complex.im h0; simp at this; linarith
  · refine ContinuousOn.intervalIntegrable (hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_)
    intro y hy; rw [uIcc_of_le (by linarith)] at hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re ∈ Icc (k - 1 / 2) (k + 1 / 2); simp; linarith
    · show (((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im ∈ Icc (-h) h; simpa using hy
    · intro h0; simp only [mem_singleton_iff] at h0; have := congrArg Complex.re h0; simp at this
  · refine ContinuousOn.intervalIntegrable (hcont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_)
    intro y hy; rw [uIcc_of_le (by linarith)] at hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re ∈ Icc (k - 1 / 2) (k + 1 / 2); simp; linarith
    · show (((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im ∈ Icc (-h) h; simpa using hy
    · intro h0; simp only [mem_singleton_iff] at h0; have := congrArg Complex.re h0; simp at this

/-- **Rectangle Residue Theorem (Simple Pole)**. -/
theorem rectInt_residue_simple {g φ : ℂ → ℂ} {k h : ℝ} {c₁ L : ℂ} (hh : 0 < h)
    (hg_diff : ∀ z ∈ Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h, DifferentiableAt ℂ g z)
    (hφ_diff : ∀ z ∈ Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h, z ≠ (k : ℂ) → DifferentiableAt ℂ φ z)
    (hlim : Tendsto (fun t : ℂ => φ t - c₁ * (t - (k : ℂ))⁻¹) (𝓝[≠] (k : ℂ)) (𝓝 L)) :
    rectInt (fun t => g t * φ t) (k - 1 / 2) (k + 1 / 2) (-h) h =
      2 * (Real.pi : ℂ) * I * c₁ * g (k : ℂ) := by
  set R := Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h
  set F : ℂ → ℂ := fun t =>
    if t = (k : ℂ) then g (k : ℂ) * L + c₁ * deriv g (k : ℂ)
    else g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹
  have hk_mem : (k : ℂ) ∈ R := ⟨by change ((k : ℂ)).re ∈ Icc _ _; simp, by change ((k : ℂ)).im ∈ Icc _ _; simp [hh.le]⟩
  have hF_lim : Tendsto (fun t : ℂ => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹)
      (𝓝[≠] (k : ℂ)) (𝓝 (g (k : ℂ) * L + c₁ * deriv g (k : ℂ))) := by
    have hsplit : ∀ᶠ t in 𝓝[≠] (k : ℂ),
        g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹ =
        g t * (φ t - c₁ * (t - (k : ℂ))⁻¹) + c₁ * ((t - (k : ℂ))⁻¹ * (g t - g (k : ℂ))) := by
      filter_upwards [self_mem_nhdsWithin] with t _; ring
    rw [tendsto_congr' hsplit]
    have h1 := ((hg_diff (k : ℂ) hk_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim
    have h2 : Tendsto (fun t : ℂ => c₁ * ((t - (k : ℂ))⁻¹ * (g t - g (k : ℂ))))
        (𝓝[≠] (k : ℂ)) (𝓝 (c₁ * deriv g (k : ℂ))) := by
      have hsl := hasDerivAt_iff_tendsto_slope.mp (hg_diff (k : ℂ) hk_mem).hasDerivAt
      have h2' : Tendsto (fun t : ℂ => (t - (k : ℂ))⁻¹ * (g t - g (k : ℂ)))
          (𝓝[≠] (k : ℂ)) (𝓝 (deriv g (k : ℂ))) :=
        hsl.congr fun t => by simp [slope_def_field, div_eq_inv_mul]
      exact tendsto_const_nhds.mul h2'
    exact h1.add h2
  have hF_cont : ContinuousOn F R := by
    intro z hz
    by_cases hzk : z = (k : ℂ)
    · subst hzk
      have hF_ev : F =ᶠ[𝓝[≠] (k : ℂ)] fun t => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t ≠ (k : ℂ) := ht
        simp [F, hne]
      have hcont_at : ContinuousAt F (k : ℂ) := by
        rw [continuousAt_iff_punctured_nhds]
        have hFk : F (k : ℂ) = g (k : ℂ) * L + c₁ * deriv g (k : ℂ) := by simp [F]
        rw [hFk]
        exact hF_lim.congr' hF_ev.symm
      exact hcont_at.continuousWithinAt
    · have hF_eq : F =ᶠ[𝓝 z] fun t => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hzk] with t ht; simp [F, ht]
      have hcont_at : ContinuousAt (fun t => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹) z :=
        ((hg_diff z hz).continuousAt.mul (hφ_diff z hz hzk).continuousAt).sub
          (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hzk)))
      exact (hcont_at.congr hF_eq.symm).continuousWithinAt
  have hF_diff : ∀ z ∈ Ioo (k - 1 / 2) (k + 1 / 2) ×ℂ Ioo (-h) h \ {(k : ℂ)}, DifferentiableAt ℂ F z := by
    intro z ⟨hz_open, hzk⟩
    have hzk' : z ≠ (k : ℂ) := by simpa using hzk
    have hzR : z ∈ R := ⟨Ioo_subset_Icc_self hz_open.1, Ioo_subset_Icc_self hz_open.2⟩
    have hF_eq : F =ᶠ[𝓝 z] fun t => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hzk'] with t ht; simp [F, ht]
    have hd1 : DifferentiableAt ℂ (fun t : ℂ => c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹) z :=
      ((differentiableAt_id.sub (differentiableAt_const (k : ℂ))).inv (sub_ne_zero.mpr hzk')).const_mul _
    have hd : DifferentiableAt ℂ (fun t => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹) z :=
      ((hg_diff z hzR).mul (hφ_diff z hzR hzk')).sub hd1
    exact hd.congr_of_eventuallyEq hF_eq
  have hF_zero : rectInt F (k - 1 / 2) (k + 1 / 2) (-h) h = 0 :=
    rectInt_eq_zero_of_continuousOn_diff_off (by linarith) (by linarith) {(k : ℂ)}
      (countable_singleton _) hF_cont hF_diff
  have hcongr : rectInt F (k - 1 / 2) (k + 1 / 2) (-h) h =
      rectInt (fun t => g t * φ t - c₁ * g (k : ℂ) * (t - (k : ℂ))⁻¹) (k - 1 / 2) (k + 1 / 2) (-h) h := by
    refine rectInt_congr_boundary (fun x _ => ?_) (fun x _ => ?_) (fun y _ => ?_) (fun y _ => ?_)
    · have hne : (x : ℂ) + ((-h : ℝ) : ℂ) * I ≠ (k : ℂ) := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
      exact if_neg hne
    · have hne : (x : ℂ) + (h : ℂ) * I ≠ (k : ℂ) := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
      exact if_neg hne
    · have hne : ((k + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ (k : ℂ) := fun h0 => by have := congrArg Complex.re h0; simp at this
      exact if_neg hne
    · have hne : ((k - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I ≠ (k : ℂ) := fun h0 => by have := congrArg Complex.re h0; simp at this
      exact if_neg hne
  have hint_gφ := intervalIntegrable_rect_boundary (k := k) hh (f := fun z => g z * φ z)
    fun z ⟨hzR, hzk⟩ => ((hg_diff z hzR).continuousAt.mul (hφ_diff z hzR (by simpa using hzk)).continuousAt).continuousWithinAt
  have hint_inv := intervalIntegrable_rect_boundary (k := k) hh (f := fun z => c₁ * g (k : ℂ) * (z - (k : ℂ))⁻¹)
    fun z ⟨_, hzk⟩ => (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (by simpa using hzk)))).continuousWithinAt
  rw [hcongr, rectInt_sub hint_gφ.1 hint_gφ.2.1 hint_gφ.2.2.1 hint_gφ.2.2.2
    hint_inv.1 hint_inv.2.1 hint_inv.2.2.1 hint_inv.2.2.2,
    rectInt_const_mul, rectInt_inv_sub k hh] at hF_zero
  linear_combination hF_zero

private lemma taylor_quad_rem {g : ℂ → ℂ} {c : ℂ}
    (hg_nhds : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ g z) :
    ∃ r : ℂ → ℂ, ContinuousAt r c ∧
      ∀ t : ℂ, g t = g c + deriv g c * (t - c) + (t - c) ^ 2 * r t := by
  have hq1_an : AnalyticAt ℂ (dslope g c) c := analyticAt_dslope_of_nhds_diff hg_nhds
  have hq2_an : AnalyticAt ℂ (dslope (dslope g c) c) c :=
    analyticAt_dslope_of_nhds_diff (hq1_an.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  refine ⟨dslope (dslope g c) c, hq2_an.continuousAt, fun t => ?_⟩
  have h1 : g t = g c + (t - c) * dslope g c t := by
    have := sub_smul_dslope g c t; simp only [smul_eq_mul] at this; linear_combination -this
  have h2 : dslope g c t = dslope g c c + (t - c) * dslope (dslope g c) c t := by
    have := sub_smul_dslope (dslope g c) c t; simp only [smul_eq_mul] at this; linear_combination -this
  rw [h1, h2, dslope_same]; ring

/-- **Rectangle Residue Theorem (Double Pole)**. -/
theorem rectInt_residue_double {g φ : ℂ → ℂ} {k h : ℝ} {c₂ L : ℂ} (hh : 0 < h)
    (hg_diff : ∀ z ∈ Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h, DifferentiableAt ℂ g z)
    (hφ_diff : ∀ z ∈ Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h, z ≠ (k : ℂ) → DifferentiableAt ℂ φ z)
    (hlim : Tendsto (fun t : ℂ => φ t - c₂ * ((t - (k : ℂ)) ^ 2)⁻¹) (𝓝[≠] (k : ℂ)) (𝓝 L)) :
    rectInt (fun t => g t * φ t) (k - 1 / 2) (k + 1 / 2) (-h) h =
      2 * (Real.pi : ℂ) * I * c₂ * deriv g (k : ℂ) := by
  set R := Icc (k - 1 / 2) (k + 1 / 2) ×ℂ Icc (-h) h
  have hk_mem : (k : ℂ) ∈ R :=
    ⟨by change ((k : ℂ)).re ∈ Icc _ _; simp, by change ((k : ℂ)).im ∈ Icc _ _; simp [hh.le]⟩
  have hg_nhds : ∀ᶠ z in 𝓝 (k : ℂ), DifferentiableAt ℂ g z := by
    have hopen : Ioo (k - 1 / 2) (k + 1 / 2) ×ℂ Ioo (-h) h ∈ 𝓝 (k : ℂ) :=
      (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
        ⟨by change ((k : ℂ)).re ∈ Ioo _ _; simp, by change ((k : ℂ)).im ∈ Ioo _ _; simp [hh]⟩
    filter_upwards [hopen] with z hz
    exact hg_diff z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  obtain ⟨r, hr_cont, hr_eq⟩ := taylor_quad_rem hg_nhds
  set ψ : ℂ → ℂ := fun t => g t * φ t - c₂ * g (k : ℂ) * ((t - (k : ℂ)) ^ 2)⁻¹
  have hψ_diff : ∀ z ∈ R, z ≠ (k : ℂ) → DifferentiableAt ℂ ψ z := by
    intro z hz hzk
    have hsub_ne : z - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hzk
    have hd1 : DifferentiableAt ℂ (fun t : ℂ => t - (k : ℂ)) z :=
      differentiableAt_id.sub (differentiableAt_const (k : ℂ))
    have hd2 : DifferentiableAt ℂ (fun t : ℂ => (t - (k : ℂ)) ^ 2) z := hd1.pow 2
    have hd3 : DifferentiableAt ℂ (fun t : ℂ => ((t - (k : ℂ)) ^ 2)⁻¹) z := hd2.inv (pow_ne_zero 2 hsub_ne)
    have hd4 : DifferentiableAt ℂ (fun t : ℂ => c₂ * g (k : ℂ) * ((t - (k : ℂ)) ^ 2)⁻¹) z :=
      hd3.const_mul (c₂ * g (k : ℂ))
    exact ((hg_diff z hz).mul (hφ_diff z hz hzk)).sub hd4
  have hψ_lim : Tendsto (fun t : ℂ => ψ t - (c₂ * deriv g (k : ℂ)) * (t - (k : ℂ))⁻¹)
      (𝓝[≠] (k : ℂ)) (𝓝 (g (k : ℂ) * L + c₂ * r (k : ℂ))) := by
    have hsplit : ∀ᶠ t in 𝓝[≠] (k : ℂ),
        ψ t - (c₂ * deriv g (k : ℂ)) * (t - (k : ℂ))⁻¹ =
        g t * (φ t - c₂ * ((t - (k : ℂ)) ^ 2)⁻¹) + c₂ * r t := by
      filter_upwards [self_mem_nhdsWithin] with t hne
      have hsub_ne : t - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      have hsq_ne : (t - (k : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hsub_ne
      have h1 : (t - (k : ℂ)) * ((t - (k : ℂ)) ^ 2)⁻¹ = (t - (k : ℂ))⁻¹ := by
        rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsub_ne, one_mul]
      have h2 : (t - (k : ℂ)) ^ 2 * ((t - (k : ℂ)) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hsq_ne
      have ht := hr_eq t
      calc ψ t - (c₂ * deriv g (k : ℂ)) * (t - (k : ℂ))⁻¹
          = g t * (φ t - c₂ * ((t - (k : ℂ)) ^ 2)⁻¹) +
              c₂ * (g t - g (k : ℂ)) * ((t - (k : ℂ)) ^ 2)⁻¹ - c₂ * deriv g (k : ℂ) * (t - (k : ℂ))⁻¹ := by
            simp only [ψ]; ring
        _ = g t * (φ t - c₂ * ((t - (k : ℂ)) ^ 2)⁻¹) +
              c₂ * (deriv g (k : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 2 * r t) * ((t - (k : ℂ)) ^ 2)⁻¹ -
              c₂ * deriv g (k : ℂ) * (t - (k : ℂ))⁻¹ := by rw [ht]; ring
        _ = g t * (φ t - c₂ * ((t - (k : ℂ)) ^ 2)⁻¹) +
              c₂ * deriv g (k : ℂ) * ((t - (k : ℂ)) * ((t - (k : ℂ)) ^ 2)⁻¹) +
              c₂ * r t * ((t - (k : ℂ)) ^ 2 * ((t - (k : ℂ)) ^ 2)⁻¹) -
              c₂ * deriv g (k : ℂ) * (t - (k : ℂ))⁻¹ := by ring
        _ = g t * (φ t - c₂ * ((t - (k : ℂ)) ^ 2)⁻¹) + c₂ * r t := by rw [h1, h2]; ring
    rw [tendsto_congr' hsplit]
    exact (((hg_diff (k : ℂ) hk_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hlim).add
      (tendsto_const_nhds.mul (hr_cont.tendsto.mono_left nhdsWithin_le_nhds))
  have hsimple := rectInt_residue_simple (g := fun _ => (1 : ℂ)) (φ := ψ) (k := k) (h := h)
    (c₁ := c₂ * deriv g (k : ℂ)) (L := g (k : ℂ) * L + c₂ * r (k : ℂ)) hh
    (fun z _ => differentiableAt_const (1 : ℂ)) hψ_diff hψ_lim
  simp only [one_mul, mul_one] at hsimple
  have hint_gφ := intervalIntegrable_rect_boundary (k := k) hh (f := fun z => g z * φ z)
    fun z ⟨hzR, hzk⟩ => ((hg_diff z hzR).continuousAt.mul (hφ_diff z hzR (by simpa using hzk)).continuousAt).continuousWithinAt
  have hint_sq := intervalIntegrable_rect_boundary (k := k) hh (f := fun z => c₂ * g (k : ℂ) * ((z - (k : ℂ)) ^ 2)⁻¹)
    fun z ⟨_, hzk⟩ => by
      have hsub_ne : z - (k : ℂ) ≠ 0 := sub_ne_zero.mpr (by simpa using hzk)
      have hc1 : ContinuousAt (fun t : ℂ => (t - (k : ℂ)) ^ 2) z := (continuousAt_id.sub continuousAt_const).pow 2
      exact (continuousAt_const.mul (hc1.inv₀ (pow_ne_zero 2 hsub_ne))).continuousWithinAt
  have hsub := rectInt_sub (f := fun t => g t * φ t) (g := fun t => c₂ * g (k : ℂ) * ((t - (k : ℂ)) ^ 2)⁻¹)
    hint_gφ.1 hint_gφ.2.1 hint_gφ.2.2.1 hint_gφ.2.2.2
    hint_sq.1 hint_sq.2.1 hint_sq.2.2.1 hint_sq.2.2.2
  have hm := rectInt_const_mul (c₂ * g (k : ℂ)) (fun t => ((t - (k : ℂ)) ^ 2)⁻¹) (k - 1 / 2) (k + 1 / 2) (-h) h
  have hψ_eq : rectInt ψ (k - 1 / 2) (k + 1 / 2) (-h) h =
      rectInt (fun t => g t * φ t) (k - 1 / 2) (k + 1 / 2) (-h) h := by
    change rectInt (fun t => g t * φ t - c₂ * g (k : ℂ) * ((t - (k : ℂ)) ^ 2)⁻¹) _ _ _ _ = _
    rw [hsub, hm, rectInt_inv_sq_sub k hh, mul_zero, sub_zero]
  rw [← hψ_eq, hsimple]; ring

private lemma intervalIntegrable_Icc_glue {f : ℝ → ℂ} {M : ℕ} :
    ∀ {n : ℕ}, M ≤ n →
    (∀ k ∈ Finset.Icc M n, IntervalIntegrable f volume ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) →
    IntervalIntegrable f volume ((M : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)
  | 0, hMn, h => by
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMn
    subst hM0; exact h 0 (by simp)
  | m + 1, hMn, h => by
    by_cases hMm : M ≤ m
    · have h1 := intervalIntegrable_Icc_glue hMm fun k hk =>
        h k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      have h2 := h (m + 1) (Finset.mem_Icc.mpr ⟨hMn, le_refl _⟩)
      rw [show ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring] at h2
      exact h1.trans h2
    · have hMeq : M = m + 1 := by omega
      subst hMeq; exact h (m + 1) (by simp)

/-- Telescoping rectangle integral across `k = M, M + 1, ..., N`. -/
lemma rectInt_telescope {f : ℂ → ℂ} {b d : ℝ} (M N : ℕ) (hMN : M ≤ N)
    (hbot : ∀ k ∈ Finset.Icc M N, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (b : ℂ) * I)) volume ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2))
    (htop : ∀ k ∈ Finset.Icc M N, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) :
    rectInt f ((M : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) b d =
      ∑ k ∈ Finset.Icc M N, rectInt f ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) b d := by
  induction N with
  | zero =>
    have hM0 : M = 0 := Nat.eq_zero_of_le_zero hMN
    subst hM0; simp
  | succ n ih =>
    by_cases hMn : M ≤ n
    · have hIcc : Finset.Icc M (n + 1) = insert (n + 1) (Finset.Icc M n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc M n := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hbot' : ∀ k ∈ Finset.Icc M n, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (b : ℂ) * I)) volume ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
        fun k hk => hbot k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      have htop' : ∀ k ∈ Finset.Icc M n, IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (d : ℂ) * I)) volume ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) :=
        fun k hk => htop k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      rw [← ih hMn hbot' htop']
      unfold rectInt
      have hmid : ((n + 1 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 := by push_cast; ring
      have hb_l := intervalIntegrable_Icc_glue hMn hbot'
      have ht_l := intervalIntegrable_Icc_glue hMn htop'
      have hb_r := hbot (n + 1) (Finset.mem_Icc.mpr ⟨hMN, le_refl _⟩)
      have ht_r := htop (n + 1) (Finset.mem_Icc.mpr ⟨hMN, le_refl _⟩)
      rw [hmid] at hb_r ht_r ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals hb_l hb_r,
        ← intervalIntegral.integral_add_adjacent_intervals ht_l ht_r]
      ring
    · have hMeq : M = n + 1 := by omega
      subst hMeq; simp

/-! ### Part 2: Principal Parts of the 4 Trigonometric Kernels -/

lemma sin_pi_ne_zero_on_rect {k : ℤ} {t : ℂ}
    (ht : t ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ univ) (hne : t ≠ (k : ℂ)) :
    Complex.sin ((Real.pi : ℂ) * t) ≠ 0 := by
  intro h0
  have hsq := norm_sq_sin ((Real.pi : ℂ) * t)
  rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im, zero_add, add_zero] at hsq
  have h1 : Real.sin (Real.pi * t.re) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * t.re)), sq_nonneg (Real.sinh (Real.pi * t.im))]
  have h2 : Real.sinh (Real.pi * t.im) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * t.re)), sq_nonneg (Real.sinh (Real.pi * t.im))]
  have him0 : t.im = 0 := by
    rw [Real.sinh_eq] at h2
    have hexp : Real.exp (Real.pi * t.im) = Real.exp (-(Real.pi * t.im)) := by linarith
    have heq : Real.pi * t.im = -(Real.pi * t.im) := Real.exp_injective hexp
    have : Real.pi * t.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt Real.pi_pos)
  have hre_k : t.re = (k : ℝ) := by
    have hshift : Real.sin (Real.pi * (t.re - (k : ℝ))) = 0 := by
      have heq : Real.pi * t.re = Real.pi * (t.re - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
      rw [heq, Real.sin_add_int_mul_pi] at h1
      exact (mul_eq_zero.mp h1).resolve_left (zpow_ne_zero _ (by norm_num))
    have hbd1 : -(Real.pi / 2) ≤ Real.pi * (t.re - (k : ℝ)) := by nlinarith [ht.1.1, Real.pi_pos]
    have hbd2 : Real.pi * (t.re - (k : ℝ)) ≤ Real.pi / 2 := by nlinarith [ht.1.2, Real.pi_pos]
    have h0mem : (0 : ℝ) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hinj : Real.pi * (t.re - (k : ℝ)) = 0 :=
      Real.strictMonoOn_sin.injOn ⟨hbd1, hbd2⟩ h0mem (by rw [hshift, Real.sin_zero])
    have : t.re - (k : ℝ) = 0 := (mul_eq_zero.mp hinj).resolve_left (ne_of_gt Real.pi_pos)
    linarith
  exact hne (Complex.ext (by simp [hre_k]) (by simp [him0]))

/-- `sin(π u) = π u + u^3 * s(u)` with `s` continuous at `0`. -/
lemma sin_pi_cubic_rem :
    ∃ s : ℂ → ℂ, ContinuousAt s 0 ∧ ∀ u : ℂ, Complex.sin ((Real.pi : ℂ) * u) = (Real.pi : ℂ) * u + u ^ 3 * s u := by
  set f : ℂ → ℂ := fun u => Complex.sin ((Real.pi : ℂ) * u)
  have hf_diff : ∀ z : ℂ, DifferentiableAt ℂ f z := fun z =>
    Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) z
  have hq1_an : AnalyticAt ℂ (dslope f 0) 0 := analyticAt_dslope_of_nhds_diff (Eventually.of_forall hf_diff)
  have hq1_0 : dslope f 0 0 = (Real.pi : ℂ) := by
    rw [dslope_same]
    have hd : HasDerivAt f (Real.pi : ℂ) 0 := by
      have h1 : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * u) (Real.pi : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
      simpa [f, Function.comp_def] using (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 0)).comp 0 h1
    exact hd.deriv
  have hq1_even : ∀ u : ℂ, dslope f 0 (-u) = dslope f 0 u := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hne : -u ≠ 0 := neg_ne_zero.mpr hu
      simp only [dslope_of_ne _ hne, dslope_of_ne _ hu, slope_def_field, f, sub_zero,
        mul_zero, Complex.sin_zero, mul_neg, Complex.sin_neg]
      field_simp [hu]
  have hq1_d0 : deriv (dslope f 0) 0 = 0 := by
    have h1 := hq1_an.differentiableAt.hasDerivAt
    have h1' : HasDerivAt (dslope f 0) (deriv (dslope f 0) 0) (-0) := by simpa using h1
    have h2 := h1'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have hfun : dslope f 0 ∘ Neg.neg = dslope f 0 := funext hq1_even
    rw [hfun] at h2
    have heq := h1.unique h2
    linear_combination (1 / 2 : ℂ) * heq
  have hq2_an : AnalyticAt ℂ (dslope (dslope f 0) 0) 0 :=
    analyticAt_dslope_of_nhds_diff (hq1_an.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  have hq2_0 : dslope (dslope f 0) 0 0 = 0 := by rw [dslope_same, hq1_d0]
  have hq3_an : AnalyticAt ℂ (dslope (dslope (dslope f 0) 0) 0) 0 :=
    analyticAt_dslope_of_nhds_diff (hq2_an.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  refine ⟨dslope (dslope (dslope f 0) 0) 0, hq3_an.continuousAt, fun u => ?_⟩
  have h1 : f u = u * dslope f 0 u := by
    have := sub_smul_dslope f 0 u; simp only [sub_zero, smul_eq_mul, f, mul_zero, Complex.sin_zero] at this
    linear_combination -this
  have h2 : dslope f 0 u = (Real.pi : ℂ) + u * dslope (dslope f 0) 0 u := by
    have := sub_smul_dslope (dslope f 0) 0 u; simp only [sub_zero, smul_eq_mul, hq1_0] at this
    linear_combination -this
  have h3 : dslope (dslope f 0) 0 u = u * dslope (dslope (dslope f 0) 0) 0 u := by
    have := sub_smul_dslope (dslope (dslope f 0) 0) 0 u; simp only [sub_zero, smul_eq_mul, hq2_0] at this
    linear_combination -this
  change f u = _
  rw [h1, h2, h3]; ring

/-- `cos(π u) = 1 + u^2 * c(u)` with `c` continuous at `0`. -/
lemma cos_pi_quad_rem :
    ∃ c : ℂ → ℂ, ContinuousAt c 0 ∧ ∀ u : ℂ, Complex.cos ((Real.pi : ℂ) * u) = 1 + u ^ 2 * c u := by
  set f : ℂ → ℂ := fun u => Complex.cos ((Real.pi : ℂ) * u)
  have hf_diff : ∀ z : ℂ, DifferentiableAt ℂ f z := fun z =>
    Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id) z
  have hf0 : f 0 = 1 := by simp [f]
  have hf_d0 : deriv f 0 = 0 := by
    have hd : HasDerivAt f 0 0 := by
      have h1 : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * u) (Real.pi : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
      simpa [f, Function.comp_def] using (Complex.hasDerivAt_cos ((Real.pi : ℂ) * 0)).comp 0 h1
    exact hd.deriv
  have hq1_an : AnalyticAt ℂ (dslope f 0) 0 := analyticAt_dslope_of_nhds_diff (Eventually.of_forall hf_diff)
  have hq1_0 : dslope f 0 0 = 0 := by rw [dslope_same, hf_d0]
  have hq2_an : AnalyticAt ℂ (dslope (dslope f 0) 0) 0 :=
    analyticAt_dslope_of_nhds_diff (hq1_an.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  refine ⟨dslope (dslope f 0) 0, hq2_an.continuousAt, fun u => ?_⟩
  have h1 : f u = 1 + u * dslope f 0 u := by
    have := sub_smul_dslope f 0 u; simp only [sub_zero, smul_eq_mul, hf0] at this
    linear_combination -this
  have h2 : dslope f 0 u = u * dslope (dslope f 0) 0 u := by
    have := sub_smul_dslope (dslope f 0) 0 u; simp only [sub_zero, smul_eq_mul, hq1_0] at this
    linear_combination -this
  change f u = _
  rw [h1, h2]; ring

private lemma complex_cos_int_mul_pi (k : ℤ) :
    Complex.cos ((k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k := by
  have h : Complex.cos (((k : ℝ) * Real.pi : ℝ) : ℂ) = ((Real.cos ((k : ℝ) * Real.pi) : ℝ) : ℂ) :=
    (Complex.ofReal_cos _).symm
  rw [Real.cos_int_mul_pi] at h
  simpa using h

private lemma complex_sin_add_int_mul_pi (z : ℂ) (k : ℤ) :
    Complex.sin (z + (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k * Complex.sin z := by
  rw [Complex.sin_add, Complex.sin_int_mul_pi, complex_cos_int_mul_pi]
  ring

private lemma complex_cos_add_int_mul_pi (z : ℂ) (k : ℤ) :
    Complex.cos (z + (k : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ k * Complex.cos z := by
  rw [Complex.cos_add, Complex.sin_int_mul_pi, complex_cos_int_mul_pi]
  ring

private lemma tendsto_sub_k_punctured (k : ℤ) :
    Tendsto (fun t : ℂ => t - (k : ℂ)) (𝓝[≠] (k : ℂ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun t : ℂ => t - (k : ℂ)) (𝓝 (k : ℂ)) (𝓝 ((k : ℂ) - (k : ℂ))) :=
      (continuous_id.sub continuous_const).continuousAt.tendsto
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_ne_zero.mpr ht

private lemma eventually_pi_add_sq_ne_zero {s : ℂ → ℂ} (hs : ContinuousAt s 0) (k : ℤ) :
    ∀ᶠ t in 𝓝[≠] (k : ℂ), (Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ)) ≠ 0 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hden_cont : ContinuousAt (fun u : ℂ => (Real.pi : ℂ) + u ^ 2 * s u) 0 :=
    continuousAt_const.add ((continuousAt_id.pow 2).mul hs)
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), (Real.pi : ℂ) + u ^ 2 * s u ≠ 0 :=
    hden_cont.eventually_ne (by simpa using hpi_ne)
  exact ((tendsto_sub_k_punctured k).mono_right nhdsWithin_le_nhds).eventually hev

/-- Residue of `g(t) * π cot(π t)` on `[k - 1/2, k + 1/2] × [-h, h]` is `2 π i * g(k)`. -/
theorem rectInt_pi_cot {g : ℂ → ℂ} (k : ℤ) {h : ℝ} (hh : 0 < h)
    (hg_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, DifferentiableAt ℂ g z) :
    rectInt (fun t => g t * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))
      ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) (-h) h =
      2 * (Real.pi : ℂ) * I * g (k : ℂ) := by
  obtain ⟨s, hs_cont, hs_eq⟩ := sin_pi_cubic_rem
  obtain ⟨c, hc_cont, hc_eq⟩ := cos_pi_quad_rem
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hφ_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, z ≠ (k : ℂ) →
      DifferentiableAt ℂ (fun t => (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)) z := by
    intro z hz hne
    have hsn : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_ne_zero_on_rect ⟨hz.1, mem_univ _⟩ hne
    exact ((Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id) z).const_mul _).div
      (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) z) hsn
  have hlim : Tendsto (fun t : ℂ =>
      (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) -
        1 * (t - (k : ℂ))⁻¹) (𝓝[≠] (k : ℂ)) (𝓝 0) := by
    have hlim0 : Tendsto (fun u : ℂ =>
        u * ((Real.pi : ℂ) * c u - s u) / ((Real.pi : ℂ) + u ^ 2 * s u)) (𝓝[≠] 0) (𝓝 0) := by
      have hnum : Tendsto (fun u : ℂ => u * ((Real.pi : ℂ) * c u - s u)) (𝓝 0) (𝓝 0) := by
        simpa using (continuousAt_id.tendsto).mul ((tendsto_const_nhds.mul hc_cont.tendsto).sub hs_cont.tendsto)
      have hden : Tendsto (fun u : ℂ => (Real.pi : ℂ) + u ^ 2 * s u) (𝓝 0) (𝓝 (Real.pi : ℂ)) := by
        simpa using tendsto_const_nhds.add (((continuousAt_id.pow 2).tendsto).mul hs_cont.tendsto)
      have hdiv : Tendsto (fun u : ℂ => u * ((Real.pi : ℂ) * c u - s u) / ((Real.pi : ℂ) + u ^ 2 * s u))
          (𝓝 0) (𝓝 (0 / (Real.pi : ℂ))) := hnum.div hden hpi_ne
      rw [zero_div] at hdiv
      exact hdiv.mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun t : ℂ =>
        (t - (k : ℂ)) * ((Real.pi : ℂ) * c (t - (k : ℂ)) - s (t - (k : ℂ))) /
          ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ)))) (𝓝[≠] (k : ℂ)) (𝓝 0) :=
      hlim0.comp (tendsto_sub_k_punctured k)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_pi_add_sq_ne_zero hs_cont k] with t ht hden_ne
    have hu_ne : t - (k : ℂ) ≠ 0 := sub_ne_zero.mpr ht
    have hsplit : (Real.pi : ℂ) * t = (Real.pi : ℂ) * (t - (k : ℂ)) + (k : ℂ) * (Real.pi : ℂ) := by ring
    rw [hsplit, complex_sin_add_int_mul_pi, complex_cos_add_int_mul_pi, hs_eq, hc_eq]
    have hsign_ne : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hsin_ne : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) =
          (t - (k : ℂ)) * ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))) := by ring
      rw [this]; exact mul_ne_zero hu_ne hden_ne
    field_simp [hu_ne, hden_ne, hsign_ne, hsin_ne]
    ring
  simpa using rectInt_residue_simple (k := (k : ℝ)) (c₁ := 1) (L := 0) hh hg_diff hφ_diff hlim

/-- Residue of `g(t) * π² / sin²(π t)` on `[k - 1/2, k + 1/2] × [-h, h]` is `2 π i * g'(k)`. -/
theorem rectInt_pi_sq_div_sin_sq {g : ℂ → ℂ} (k : ℤ) {h : ℝ} (hh : 0 < h)
    (hg_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, DifferentiableAt ℂ g z) :
    rectInt (fun t => g t * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2))
      ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) (-h) h =
      2 * (Real.pi : ℂ) * I * deriv g (k : ℂ) := by
  obtain ⟨s, hs_cont, hs_eq⟩ := sin_pi_cubic_rem
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hφ_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, z ≠ (k : ℂ) →
      DifferentiableAt ℂ (fun t => (Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2) z := by
    intro z hz hne
    have hsn : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_ne_zero_on_rect ⟨hz.1, mem_univ _⟩ hne
    exact (differentiableAt_const _).div
      ((Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) z).pow 2)
      (pow_ne_zero 2 hsn)
  have hlim : Tendsto (fun t : ℂ =>
      (Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2 - 1 * ((t - (k : ℂ)) ^ 2)⁻¹)
      (𝓝[≠] (k : ℂ)) (𝓝 (-(2 * (Real.pi : ℂ) * s 0) / (Real.pi : ℂ) ^ 2)) := by
    have hlim0 : Tendsto (fun u : ℂ =>
        (-(2 * (Real.pi : ℂ) * s u) - u ^ 2 * s u ^ 2) / ((Real.pi : ℂ) + u ^ 2 * s u) ^ 2)
        (𝓝[≠] 0) (𝓝 (-(2 * (Real.pi : ℂ) * s 0) / (Real.pi : ℂ) ^ 2)) := by
      have hnum : Tendsto (fun u : ℂ => -(2 * (Real.pi : ℂ) * s u) - u ^ 2 * s u ^ 2)
          (𝓝 0) (𝓝 (-(2 * (Real.pi : ℂ) * s 0))) := by
        simpa using ((tendsto_const_nhds.mul hs_cont.tendsto).neg).sub
          (((continuousAt_id.pow 2).tendsto).mul (hs_cont.pow 2).tendsto)
      have hden : Tendsto (fun u : ℂ => ((Real.pi : ℂ) + u ^ 2 * s u) ^ 2)
          (𝓝 0) (𝓝 ((Real.pi : ℂ) ^ 2)) := by
        simpa using (tendsto_const_nhds.add (((continuousAt_id.pow 2).tendsto).mul hs_cont.tendsto)).pow 2
      exact (hnum.div hden (pow_ne_zero 2 hpi_ne)).mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun t : ℂ =>
        (-(2 * (Real.pi : ℂ) * s (t - (k : ℂ))) - (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ)) ^ 2) /
          ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))) ^ 2)
        (𝓝[≠] (k : ℂ)) (𝓝 (-(2 * (Real.pi : ℂ) * s 0) / (Real.pi : ℂ) ^ 2)) :=
      hlim0.comp (tendsto_sub_k_punctured k)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_pi_add_sq_ne_zero hs_cont k] with t ht hden_ne
    have hu_ne : t - (k : ℂ) ≠ 0 := sub_ne_zero.mpr ht
    have hsplit : (Real.pi : ℂ) * t = (Real.pi : ℂ) * (t - (k : ℂ)) + (k : ℂ) * (Real.pi : ℂ) := by ring
    rw [hsplit, complex_sin_add_int_mul_pi, hs_eq, mul_pow]
    have hsign_sq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [hsign_sq, one_mul]
    have hsin_ne : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) =
          (t - (k : ℂ)) * ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))) := by ring
      rw [this]; exact mul_ne_zero hu_ne hden_ne
    field_simp [hu_ne, hden_ne, hsin_ne]
    ring
  simpa using rectInt_residue_double (k := (k : ℝ)) (c₂ := 1) hh hg_diff hφ_diff hlim

/-- Residue of `g(t) * π / sin(π t)` on `[k - 1/2, k + 1/2] × [-h, h]` is `2 π i * (-1)^k * g(k)`. -/
theorem rectInt_pi_div_sin {g : ℂ → ℂ} (k : ℤ) {h : ℝ} (hh : 0 < h)
    (hg_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, DifferentiableAt ℂ g z) :
    rectInt (fun t => g t * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)))
      ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) (-h) h =
      2 * (Real.pi : ℂ) * I * (-1 : ℂ) ^ k * g (k : ℂ) := by
  obtain ⟨s, hs_cont, hs_eq⟩ := sin_pi_cubic_rem
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hφ_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, z ≠ (k : ℂ) →
      DifferentiableAt ℂ (fun t => (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)) z := by
    intro z hz hne
    have hsn : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_ne_zero_on_rect ⟨hz.1, mem_univ _⟩ hne
    exact (differentiableAt_const _).div
      (Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) z) hsn
  have hlim : Tendsto (fun t : ℂ =>
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t) - (-1 : ℂ) ^ k * (t - (k : ℂ))⁻¹)
      (𝓝[≠] (k : ℂ)) (𝓝 0) := by
    have hlim0 : Tendsto (fun u : ℂ =>
        (-1 : ℂ) ^ k * (-(u * s u) / ((Real.pi : ℂ) + u ^ 2 * s u))) (𝓝[≠] 0) (𝓝 0) := by
      have hnum : Tendsto (fun u : ℂ => -(u * s u)) (𝓝 0) (𝓝 0) := by
        simpa using ((continuousAt_id.tendsto).mul hs_cont.tendsto).neg
      have hden : Tendsto (fun u : ℂ => (Real.pi : ℂ) + u ^ 2 * s u) (𝓝 0) (𝓝 (Real.pi : ℂ)) := by
        simpa using tendsto_const_nhds.add (((continuousAt_id.pow 2).tendsto).mul hs_cont.tendsto)
      have hdiv : Tendsto (fun u : ℂ => (-1 : ℂ) ^ k * (-(u * s u) / ((Real.pi : ℂ) + u ^ 2 * s u)))
          (𝓝 0) (𝓝 ((-1 : ℂ) ^ k * (0 / (Real.pi : ℂ)))) :=
        tendsto_const_nhds.mul (hnum.div hden hpi_ne)
      rw [zero_div, mul_zero] at hdiv
      exact hdiv.mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun t : ℂ =>
        (-1 : ℂ) ^ k * (-((t - (k : ℂ)) * s (t - (k : ℂ))) /
          ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))))) (𝓝[≠] (k : ℂ)) (𝓝 0) :=
      hlim0.comp (tendsto_sub_k_punctured k)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_pi_add_sq_ne_zero hs_cont k] with t ht hden_ne
    have hu_ne : t - (k : ℂ) ≠ 0 := sub_ne_zero.mpr ht
    have hsplit : (Real.pi : ℂ) * t = (Real.pi : ℂ) * (t - (k : ℂ)) + (k : ℂ) * (Real.pi : ℂ) := by ring
    rw [hsplit, complex_sin_add_int_mul_pi, hs_eq]
    have hsign_sq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    have hsign_ne : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
    have hsin_ne : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) =
          (t - (k : ℂ)) * ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))) := by ring
      rw [this]; exact mul_ne_zero hu_ne hden_ne
    field_simp [hu_ne, hden_ne, hsign_ne, hsin_ne]
    ring_nf; rw [hsign_sq]; ring
  simpa using rectInt_residue_simple (k := (k : ℝ)) (c₁ := (-1 : ℂ) ^ k) (L := 0) hh hg_diff hφ_diff hlim

/-- Residue of `g(t) * π² cos(π t) / sin²(π t)` on `[k - 1/2, k + 1/2] × [-h, h]` is
`2 π i * (-1)^k * g'(k)`. -/
theorem rectInt_pi_sq_cos_div_sin_sq {g : ℂ → ℂ} (k : ℤ) {h : ℝ} (hh : 0 < h)
    (hg_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, DifferentiableAt ℂ g z) :
    rectInt (fun t => g t * ((Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) ^ 2))
      ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) (-h) h =
      2 * (Real.pi : ℂ) * I * (-1 : ℂ) ^ k * deriv g (k : ℂ) := by
  obtain ⟨s, hs_cont, hs_eq⟩ := sin_pi_cubic_rem
  obtain ⟨c, hc_cont, hc_eq⟩ := cos_pi_quad_rem
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hφ_diff : ∀ z ∈ Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ℂ Icc (-h) h, z ≠ (k : ℂ) →
      DifferentiableAt ℂ (fun t => (Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) ^ 2) z := by
    intro z hz hne
    have hsn : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_ne_zero_on_rect ⟨hz.1, mem_univ _⟩ hne
    exact ((Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id) z).const_mul _).div
      ((Complex.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id) z).pow 2)
      (pow_ne_zero 2 hsn)
  have hlim : Tendsto (fun t : ℂ =>
      (Real.pi : ℂ) ^ 2 * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t) ^ 2 -
        (-1 : ℂ) ^ k * ((t - (k : ℂ)) ^ 2)⁻¹)
      (𝓝[≠] (k : ℂ)) (𝓝 ((-1 : ℂ) ^ k * (((Real.pi : ℂ) ^ 2 * c 0 - 2 * (Real.pi : ℂ) * s 0) / (Real.pi : ℂ) ^ 2))) := by
    have hlim0 : Tendsto (fun u : ℂ =>
        (-1 : ℂ) ^ k * (((Real.pi : ℂ) ^ 2 * c u - 2 * (Real.pi : ℂ) * s u - u ^ 2 * s u ^ 2) /
          ((Real.pi : ℂ) + u ^ 2 * s u) ^ 2))
        (𝓝[≠] 0) (𝓝 ((-1 : ℂ) ^ k * (((Real.pi : ℂ) ^ 2 * c 0 - 2 * (Real.pi : ℂ) * s 0) / (Real.pi : ℂ) ^ 2))) := by
      have hnum : Tendsto (fun u : ℂ => (Real.pi : ℂ) ^ 2 * c u - 2 * (Real.pi : ℂ) * s u - u ^ 2 * s u ^ 2)
          (𝓝 0) (𝓝 ((Real.pi : ℂ) ^ 2 * c 0 - 2 * (Real.pi : ℂ) * s 0)) := by
        simpa using ((tendsto_const_nhds.mul hc_cont.tendsto).sub (tendsto_const_nhds.mul hs_cont.tendsto)).sub
          (((continuousAt_id.pow 2).tendsto).mul (hs_cont.pow 2).tendsto)
      have hden : Tendsto (fun u : ℂ => ((Real.pi : ℂ) + u ^ 2 * s u) ^ 2)
          (𝓝 0) (𝓝 ((Real.pi : ℂ) ^ 2)) := by
        simpa using (tendsto_const_nhds.add (((continuousAt_id.pow 2).tendsto).mul hs_cont.tendsto)).pow 2
      exact (tendsto_const_nhds.mul (hnum.div hden (pow_ne_zero 2 hpi_ne))).mono_left nhdsWithin_le_nhds
    have hcomp : Tendsto (fun t : ℂ =>
        (-1 : ℂ) ^ k * (((Real.pi : ℂ) ^ 2 * c (t - (k : ℂ)) - 2 * (Real.pi : ℂ) * s (t - (k : ℂ)) -
          (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ)) ^ 2) /
          ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))) ^ 2))
        (𝓝[≠] (k : ℂ)) (𝓝 ((-1 : ℂ) ^ k * (((Real.pi : ℂ) ^ 2 * c 0 - 2 * (Real.pi : ℂ) * s 0) / (Real.pi : ℂ) ^ 2))) :=
      hlim0.comp (tendsto_sub_k_punctured k)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_pi_add_sq_ne_zero hs_cont k] with t ht hden_ne
    have hu_ne : t - (k : ℂ) ≠ 0 := sub_ne_zero.mpr ht
    have hsplit : (Real.pi : ℂ) * t = (Real.pi : ℂ) * (t - (k : ℂ)) + (k : ℂ) * (Real.pi : ℂ) := by ring
    rw [hsplit, complex_sin_add_int_mul_pi, complex_cos_add_int_mul_pi, hs_eq, hc_eq, mul_pow]
    have hsign_sq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    rw [hsign_sq, one_mul]
    have hsin_ne : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) * (t - (k : ℂ)) + (t - (k : ℂ)) ^ 3 * s (t - (k : ℂ)) =
          (t - (k : ℂ)) * ((Real.pi : ℂ) + (t - (k : ℂ)) ^ 2 * s (t - (k : ℂ))) := by ring
      rw [this]; exact mul_ne_zero hu_ne hden_ne
    field_simp [hu_ne, hden_ne, hsin_ne]
    ring
  simpa using rectInt_residue_double (k := (k : ℝ)) (c₂ := (-1 : ℂ) ^ k) hh hg_diff hφ_diff hlim

end LinearIndependenceLog2Pi2
