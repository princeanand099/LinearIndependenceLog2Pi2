import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Core Analytic Potential-Theory Lemmas (Sections 6–7)

This file formalizes the core analytic potential-theory definitions and lemmas from
Sections 6 and 7 of the manuscript *Linear Independence of $1$, $\log 2$, and $\pi^2$*:

1. The Stirling potential `VR`, and the limiting external fields `Q_plus` and `Q_minus`.
2. **Lemma 7.2(1)**: Closed-form uniform-segment logarithmic potential `U_seg`, its
   unimodality on any closed interval `[L, R]`, and the mutual energy formula via `F_ener`.
3. **Lemma 7.2(2)**: On `[1/8, ∞)`, `VR` has unique critical point `u2 = (15 + √33) / 96`,
   strictly increasing on `[1/8, u2]` and strictly decreasing on `[u2, ∞)`.
4. **Lemma 7.2(3)**: Conjugate-ray squared distance `D_conj` is strictly increasing in
   `y ≥ 0` for `0 < κ < 1` and `s > 0`, together with its closed-form antiderivative `G_conj`.
5. **Lemma 7.1**: Analytic tail bounds on `[10, ∞)` (for `z ≥ 3`) and on `y ≥ 6`
   (for `z = -1, -2`, yielding the `-23.58` and `-26.72` bounds).
6. **Proposition 6.5**: Uniform monotonicity of the Frostman upper bound `E_up` for
   `z ≥ 4` and `z ≤ -2`.
-/

namespace LinearIndependenceLog2Pi2

open Real Complex Set Filter
open scoped Topology

/-! ### Section 1: Core Definitions (`VR`, `Q_plus`, `Q_minus`, `gammaMinusPt`) -/

/-- The Stirling potential
`V_R(u) = -(1/4) log(1/8) + Re(3 u log u - 2(u - 1/8) log(u - 1/8) - (u + 1) log(u + 1))`,
extended continuously to `u = 1/8` via `0 * log 0 = 0`. -/
noncomputable def VR (u : ℂ) : ℝ :=
  -(1 / 4 : ℝ) * Real.log (1 / 8) +
    (3 * u * Complex.log u -
      2 * (u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ)) -
      (u + 1) * Complex.log (u + 1)).re

/-- Limiting external field `Q_z^+(u) = c⁻¹ (V_R(u) - u log z)` on `Γ_+ = [1/8, ∞)`
where `c = 5/8`. -/
noncomputable def Q_plus (z : ℤ) (u : ℝ) : ℝ :=
  (8 / 5 : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ))

/-- Limiting external field `Q_z^-(u) = c⁻¹ (V_R(u) - Re(u) log|z| - π |Im(u)|)` on `Γ_-`
where `c = 5/8`. -/
noncomputable def Q_minus (z : ℤ) (_κ : ℝ) (u : ℂ) : ℝ :=
  (8 / 5 : ℝ) * (VR u - u.re * Real.log |(z : ℝ)| - Real.pi * |u.im|)

/-- Point on the V-shaped contour `Γ_- = {1/8 + κ|y| + i y : y ∈ ℝ}`. -/
noncomputable def gammaMinusPt (κ y : ℝ) : ℂ :=
  ((1 / 8 + κ * |y| : ℝ) : ℂ) + (y : ℂ) * Complex.I

/-- Point on the upper ray of `Γ_-`: `u(y) = 1/8 + κ y + i y` for `y ≥ 0`. -/
noncomputable def uRay (κ y : ℝ) : ℂ :=
  ((1 / 8 + κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I

lemma gammaMinusPt_eq_uRay {κ y : ℝ} (hy : 0 ≤ y) :
    gammaMinusPt κ y = uRay κ y := by
  simp [gammaMinusPt, uRay, abs_of_nonneg hy]

lemma uRay_re (κ y : ℝ) : (uRay κ y).re = 1 / 8 + κ * y := by
  simp [uRay]

lemma uRay_im (κ y : ℝ) : (uRay κ y).im = y := by
  simp [uRay]

lemma gammaMinusPt_re (κ y : ℝ) : (gammaMinusPt κ y).re = 1 / 8 + κ * |y| := by
  simp [gammaMinusPt]

lemma gammaMinusPt_im (κ y : ℝ) : (gammaMinusPt κ y).im = y := by
  simp [gammaMinusPt]

/-- On the real axis, `VR (u : ℂ)` simplifies to a purely real expression. -/
lemma VR_ofReal (u : ℝ) :
    VR (u : ℂ) = -(1 / 4 : ℝ) * Real.log (1 / 8) +
      3 * u * Real.log u -
      2 * (u - 1 / 8) * Real.log (u - 1 / 8) -
      (u + 1) * Real.log (u + 1) := by
  unfold VR
  have h1 : ((u : ℂ) - (1 / 8 : ℂ)) = ((u - 1 / 8 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ((u : ℂ) + 1) = ((u + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, h2]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.log_ofReal_re, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-! ### Section 2: Lemma 7.2(1) — Uniform-Segment Potential, Unimodality, and Mutual Energy -/

/-- Closed-form logarithmic potential of the uniform probability measure on `[a, d]`:
`U_{[a,d]}(u) = ((d - u) log|d - u| - (a - u) log|a - u|) / (d - a) - 1`. -/
noncomputable def U_seg (a d u : ℝ) : ℝ :=
  ((d - u) * Real.log |d - u| - (a - u) * Real.log |a - u|) / (d - a) - 1

/-- Energy antiderivative `F(x) = (x² / 2) (log|x| - 3/2)`. -/
noncomputable def F_ener (x : ℝ) : ℝ :=
  (x ^ 2 / 2) * (Real.log |x| - 3 / 2)

/-- Helper: `x ↦ x * log |x|` is continuous on all of `ℝ`. -/
private lemma continuous_mul_log_abs : Continuous (fun x : ℝ => x * Real.log |x|) := by
  have : (fun x : ℝ => x * Real.log |x|) = fun x : ℝ => x * Real.log x := by
    ext x; rw [Real.log_abs]
  rw [this]
  exact Real.continuous_mul_log

/-- `U_seg a d` is continuous on `ℝ`. -/
lemma continuous_U_seg (a d : ℝ) : Continuous (U_seg a d) := by
  unfold U_seg
  have h1 : Continuous (fun u : ℝ => (d - u) * Real.log |d - u|) :=
    continuous_mul_log_abs.comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun u : ℝ => (a - u) * Real.log |a - u|) :=
    continuous_mul_log_abs.comp (continuous_const.sub continuous_id)
  exact ((h1.sub h2).div_const (d - a)).sub continuous_const

/-- Lemma 7.2(1a): Integral representation of the uniform-segment logarithmic potential. -/
theorem U_seg_eq_integral {a d : ℝ} (had : a < d) (u : ℝ) :
    (1 / (d - a)) * ∫ v in a..d, Real.log |u - v| = U_seg a d u := by
  have hsub : (∫ v in a..d, Real.log |u - v|) = ∫ v in a..d, Real.log (u - v) := by
    congr 1; ext v; exact Real.log_abs (u - v)
  rw [hsub, intervalIntegral.integral_comp_sub_left (fun s => Real.log s) u, integral_log]
  unfold U_seg
  have hda : d - a ≠ 0 := by linarith
  have hlog1 : Real.log (u - d) = Real.log |d - u| := by
    rw [Real.log_abs, ← Real.log_neg_eq_log]; ring_nf
  have hlog2 : Real.log (u - a) = Real.log |a - u| := by
    rw [Real.log_abs, ← Real.log_neg_eq_log]; ring_nf
  rw [hlog1, hlog2]
  field_simp [hda]
  ring

/-- Derivative of `x ↦ x * log |x|` at `x ≠ 0`. -/
private lemma hasDerivAt_mul_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t * Real.log |t|) (Real.log |x| + 1) x := by
  have hEq : (fun t : ℝ => t * Real.log |t|) = fun t : ℝ => t * Real.log t := by
    ext t; rw [Real.log_abs]
  rw [hEq, Real.log_abs]
  have hd : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log hx)
  convert hd using 1
  field_simp [hx]

/-- Derivative of `U_seg a d` away from the endpoints `a` and `d`. -/
lemma hasDerivAt_U_seg {a d u : ℝ} (hua : u ≠ a) (hud : u ≠ d) :
    HasDerivAt (U_seg a d) ((Real.log |u - a| - Real.log |u - d|) / (d - a)) u := by
  unfold U_seg
  have hdu : d - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hud)
  have hau : a - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hua)
  have hsub_d : HasDerivAt (fun t : ℝ => d - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub d
  have hsub_a : HasDerivAt (fun t : ℝ => a - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub a
  have hd1 : HasDerivAt (fun t : ℝ => (d - t) * Real.log |d - t|)
      ((Real.log |d - u| + 1) * (-1)) u :=
    (hasDerivAt_mul_log_abs hdu).comp u hsub_d
  have hd2 : HasDerivAt (fun t : ℝ => (a - t) * Real.log |a - t|)
      ((Real.log |a - u| + 1) * (-1)) u :=
    (hasDerivAt_mul_log_abs hau).comp u hsub_a
  have hd3 := ((hd1.sub hd2).div_const (d - a)).sub_const 1
  convert hd3 using 1
  rw [abs_sub_comm a u, abs_sub_comm d u]
  ring

/-- `U_seg a d` is antitone on `(-∞, (a + d) / 2]`. -/
lemma antitoneOn_U_seg_left {a d : ℝ} (had : a < d) :
    AntitoneOn (U_seg a d) (Iic ((a + d) / 2)) := by
  have hcont := continuous_U_seg a d
  have hanti1 : AntitoneOn (U_seg a d) (Iic a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic a) hcont.continuousOn
    · intro x hx
      rw [interior_Iic, mem_Iio] at hx
      exact (hasDerivAt_U_seg (ne_of_lt hx) (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Iic, mem_Iio] at hx
      rw [(hasDerivAt_U_seg (ne_of_lt hx) (by linarith)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      rw [sub_nonpos]
      apply Real.log_le_log (abs_pos.mpr (by linarith))
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
  have hanti2 : AntitoneOn (U_seg a d) (Icc a ((a + d) / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a ((a + d) / 2)) hcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_U_seg (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_U_seg (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
      rw [sub_nonpos]
      apply Real.log_le_log (abs_pos.mpr (by linarith [hx.1]))
      rw [abs_of_pos (by linarith [hx.1]), abs_of_neg (by linarith [hx.2])]
      linarith [hx.2]
  intro x hx y hy hxy
  by_cases hxa : x ≤ a
  · by_cases hya : y ≤ a
    · exact hanti1 hxa hya hxy
    · push Not at hya
      exact le_trans (hanti2 ⟨le_rfl, by linarith⟩ ⟨hya.le, hy⟩ hya.le)
        (hanti1 hxa Set.self_mem_Iic hxa)
  · push Not at hxa
    exact hanti2 ⟨hxa.le, hx⟩ ⟨by linarith, hy⟩ hxy

/-- `U_seg a d` is monotone on `[(a + d) / 2, ∞)`. -/
lemma monotoneOn_U_seg_right {a d : ℝ} (had : a < d) :
    MonotoneOn (U_seg a d) (Ici ((a + d) / 2)) := by
  have hcont := continuous_U_seg a d
  have hmono1 : MonotoneOn (U_seg a d) (Icc ((a + d) / 2) d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ((a + d) / 2) d) hcont.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_U_seg (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_U_seg (by linarith [hx.1]) (by linarith [hx.2])).deriv]
      apply div_nonneg _ (by linarith)
      rw [sub_nonneg]
      apply Real.log_le_log (abs_pos.mpr (by linarith [hx.2]))
      rw [abs_of_neg (by linarith [hx.2]), abs_of_pos (by linarith [hx.1])]
      linarith [hx.1]
  have hmono2 : MonotoneOn (U_seg a d) (Ici d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici d) hcont.continuousOn
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      exact (hasDerivAt_U_seg (by linarith) (ne_of_gt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_U_seg (by linarith) (ne_of_gt hx)).deriv]
      apply div_nonneg _ (by linarith)
      rw [sub_nonneg]
      apply Real.log_le_log (abs_pos.mpr (by linarith))
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  intro x hx y hy hxy
  by_cases hxd : x ≤ d
  · by_cases hyd : y ≤ d
    · exact hmono1 ⟨hx, hxd⟩ ⟨hy, hyd⟩ hxy
    · push Not at hyd
      exact le_trans (hmono1 ⟨hx, hxd⟩ ⟨by linarith, le_rfl⟩ hxd)
        (hmono2 Set.self_mem_Ici hyd.le hyd.le)
  · push Not at hxd
    exact hmono2 hxd.le (show d ≤ y by linarith) hxy

/-- Lemma 7.2(1b): Unimodality of `U_seg` — on any closed interval `[L, R]`,
`U_seg a d u ≤ max (U_seg a d L) (U_seg a d R)`. -/
theorem U_seg_unimodal {a d : ℝ} (had : a < d) (L R u : ℝ) (hLu : L ≤ u) (huR : u ≤ R) :
    U_seg a d u ≤ max (U_seg a d L) (U_seg a d R) := by
  by_cases hm : u ≤ (a + d) / 2
  · exact le_trans (antitoneOn_U_seg_left had (le_trans hLu hm) hm hLu) (le_max_left _ _)
  · push Not at hm
    exact le_trans (monotoneOn_U_seg_right had hm.le (le_trans hm.le huR) huR) (le_max_right _ _)

/-- Derivative of `F_ener` at every `x ∈ ℝ` (including `x = 0`). -/
lemma hasDerivAt_F_ener (x : ℝ) :
    HasDerivAt F_ener (x * (Real.log |x| - 1)) x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hEq : (fun t : ℝ => t⁻¹ • (F_ener (0 + t) - F_ener 0)) =
        fun t : ℝ => (1 / 2 : ℝ) * (t * Real.log t) - (3 / 4 : ℝ) * t := by
      ext t
      by_cases ht : t = 0
      · simp [ht, F_ener]
      · simp only [zero_add, smul_eq_mul, F_ener, Real.log_abs]
        field_simp [ht]
        ring
    rw [hEq]
    have hlim1 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0
      simp only [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (t * Real.log t) - (3 / 4 : ℝ) * t)
        (𝓝[≠] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * 0 - (3 / 4 : ℝ) * 0)) :=
      (hlim1.const_mul (1 / 2 : ℝ)).sub ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (3 / 4 : ℝ))
    simpa using hlim2
  · have hEq : F_ener = fun t : ℝ => (t ^ 2 / 2) * (Real.log t - 3 / 2) := by
      ext t; simp [F_ener, Real.log_abs]
    rw [hEq, Real.log_abs]
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have := ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      convert this using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => Real.log t - 3 / 2) x⁻¹ x :=
      (Real.hasDerivAt_log hx).sub_const (3 / 2 : ℝ)
    convert h1.mul h2 using 1
    field_simp [hx]
    ring

/-- Lemma 7.2(1c): Closed-form mutual logarithmic energy of uniform measures on `[a₁, d₁]`
and `[a₂, d₂]` via `F_ener`. -/
theorem mutual_energy_eq {a₁ d₁ a₂ d₂ : ℝ} (h₁ : a₁ < d₁) (h₂ : a₂ < d₂) :
    (1 / (d₁ - a₁)) * ∫ u in a₁..d₁, U_seg a₂ d₂ u =
      (F_ener (d₁ - a₂) - F_ener (a₁ - a₂) - F_ener (d₁ - d₂) + F_ener (a₁ - d₂)) /
        ((d₁ - a₁) * (d₂ - a₂)) := by
  have hd1 : d₁ - a₁ ≠ 0 := by linarith
  have hd2 : d₂ - a₂ ≠ 0 := by linarith
  let G : ℝ → ℝ := fun u => (F_ener (u - a₂) - F_ener (u - d₂)) / (d₂ - a₂)
  have hderiv : ∀ u ∈ uIcc a₁ d₁, HasDerivAt G (U_seg a₂ d₂ u) u := by
    intro u _
    have hda : HasDerivAt (fun t : ℝ => F_ener (t - a₂))
        ((u - a₂) * (Real.log |u - a₂| - 1)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_F_ener (u - a₂)).comp u ((hasDerivAt_id u).sub_const a₂)
    have hdd : HasDerivAt (fun t : ℝ => F_ener (t - d₂))
        ((u - d₂) * (Real.log |u - d₂| - 1)) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_F_ener (u - d₂)).comp u ((hasDerivAt_id u).sub_const d₂)
    convert (hda.sub hdd).div_const (d₂ - a₂) using 1
    unfold U_seg
    rw [abs_sub_comm d₂ u, abs_sub_comm a₂ u]
    field_simp [hd2]
    ring
  have hint : IntervalIntegrable (U_seg a₂ d₂) MeasureTheory.volume a₁ d₁ :=
    (continuous_U_seg a₂ d₂).intervalIntegrable a₁ d₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G]
  field_simp [hd1, hd2]
  ring

/-! ### Section 3: Lemma 7.2(2) — Unique Critical Point and Monotonicity of `VR` on `[1/8, ∞)` -/

/-- The unique critical point `u₂ = (15 + √33) / 96` of `VR` on `(1/8, ∞)`. -/
noncomputable def u2 : ℝ :=
  (15 + Real.sqrt 33) / 96

lemma one_eighth_lt_u2 : (1 / 8 : ℝ) < u2 := by
  unfold u2
  have hsq : (5 : ℝ) < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

lemma u2_lt_one : u2 < 1 := by
  unfold u2
  have hsq : Real.sqrt 33 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Continuity of `u ↦ VR (u : ℂ)` on `ℝ`. -/
lemma continuous_VR_ofReal : Continuous (fun u : ℝ => VR (u : ℂ)) := by
  have hEq : (fun u : ℝ => VR (u : ℂ)) = fun u : ℝ =>
      -(1 / 4 : ℝ) * Real.log (1 / 8) +
        3 * (u * Real.log u) -
        2 * ((u - 1 / 8) * Real.log (u - 1 / 8)) -
        ((u + 1) * Real.log (u + 1)) := by
    ext u; rw [VR_ofReal]; ring
  rw [hEq]
  have h1 : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
  have h2 : Continuous (fun u : ℝ => (u - 1 / 8) * Real.log (u - 1 / 8)) :=
    Real.continuous_mul_log.comp (continuous_id.sub continuous_const)
  have h3 : Continuous (fun u : ℝ => (u + 1) * Real.log (u + 1)) :=
    Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  exact ((continuous_const.add (continuous_const.mul h1)).sub (continuous_const.mul h2)).sub h3

/-- Derivative of `u ↦ VR (u : ℂ)` on `(1/8, ∞)`. -/
lemma hasDerivAt_VR_ofReal {u : ℝ} (hu : (1 / 8 : ℝ) < u) :
    HasDerivAt (fun x : ℝ => VR (x : ℂ))
      (Real.log (u ^ 3 / ((u - 1 / 8) ^ 2 * (u + 1)))) u := by
  have hEq : (fun x : ℝ => VR (x : ℂ)) = fun x : ℝ =>
      -(1 / 4 : ℝ) * Real.log (1 / 8) +
        3 * (x * Real.log x) -
        2 * ((x - 1 / 8) * Real.log (x - 1 / 8)) -
        ((x + 1) * Real.log (x + 1)) := by
    ext x; rw [VR_ofReal]; ring
  rw [hEq]
  have hu0 : 0 < u := by linarith
  have hu1 : 0 < u - 1 / 8 := by linarith
  have hu2 : 0 < u + 1 := by linarith
  have hd_id : ∀ {t : ℝ}, t ≠ 0 → HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log t + 1) t := by
    intro t ht
    have h : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht)
    convert h using 1
    field_simp [ht]
  have d1 : HasDerivAt (fun x : ℝ => 3 * (x * Real.log x)) (3 * (Real.log u + 1)) u :=
    (hd_id hu0.ne').const_mul 3
  have d2 : HasDerivAt (fun x : ℝ => 2 * ((x - 1 / 8) * Real.log (x - 1 / 8)))
      (2 * (Real.log (u - 1 / 8) + 1)) u := by
    simpa [Function.comp_def] using
      ((hd_id hu1.ne').comp u ((hasDerivAt_id u).sub_const (1 / 8 : ℝ))).const_mul 2
  have d3 : HasDerivAt (fun x : ℝ => (x + 1) * Real.log (x + 1))
      (Real.log (u + 1) + 1) u := by
    simpa [Function.comp_def] using
      (hd_id hu2.ne').comp u ((hasDerivAt_id u).add_const (1 : ℝ))
  have dAll := ((d1.const_add (-(1 / 4 : ℝ) * Real.log (1 / 8))).sub d2).sub d3
  convert dAll using 1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hu2.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Key polynomial factorization: `(u - 1/8)² (u + 1) - u³ = (3/4) (u - u₁) (u - u₂)`. -/
private lemma VR_poly_factor (u : ℝ) :
    (u - 1 / 8) ^ 2 * (u + 1) - u ^ 3 =
      (3 / 4 : ℝ) * (u - (15 - Real.sqrt 33) / 96) * (u - u2) := by
  unfold u2
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

private lemma root1_lt_one_eighth : (15 - Real.sqrt 33) / 96 < (1 / 8 : ℝ) := by
  have hsq : (5 : ℝ) < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Sign of `VR'` on `(1/8, u2)`: strictly positive. -/
lemma VR_deriv_pos {u : ℝ} (h1 : (1 / 8 : ℝ) < u) (h2 : u < u2) :
    0 < Real.log (u ^ 3 / ((u - 1 / 8) ^ 2 * (u + 1))) := by
  apply Real.log_pos
  have hden : 0 < (u - 1 / 8) ^ 2 * (u + 1) := by
    have : 0 < u - 1 / 8 := by linarith
    have : 0 < u + 1 := by linarith
    positivity
  rw [one_lt_div hden]
  have hfac := VR_poly_factor u
  have hr1 : 0 < u - (15 - Real.sqrt 33) / 96 := by linarith [root1_lt_one_eighth]
  have hr2 : u - u2 < 0 := by linarith
  have hneg : (3 / 4 : ℝ) * (u - (15 - Real.sqrt 33) / 96) * (u - u2) < 0 := by nlinarith
  linarith

/-- Sign of `VR'` on `(u2, ∞)`: strictly negative. -/
lemma VR_deriv_neg {u : ℝ} (hu : u2 < u) :
    Real.log (u ^ 3 / ((u - 1 / 8) ^ 2 * (u + 1))) < 0 := by
  have h1 : (1 / 8 : ℝ) < u := lt_trans one_eighth_lt_u2 hu
  apply Real.log_neg
  · have : 0 < u := by linarith
    have : 0 < u - 1 / 8 := by linarith
    have : 0 < u + 1 := by linarith
    positivity
  · have hden : 0 < (u - 1 / 8) ^ 2 * (u + 1) := by
      have : 0 < u - 1 / 8 := by linarith
      have : 0 < u + 1 := by linarith
      positivity
    rw [div_lt_one hden]
    have hfac := VR_poly_factor u
    have hr1 : 0 < u - (15 - Real.sqrt 33) / 96 := by linarith [root1_lt_one_eighth]
    have hr2 : 0 < u - u2 := by linarith
    have hpos : 0 < (3 / 4 : ℝ) * (u - (15 - Real.sqrt 33) / 96) * (u - u2) := by nlinarith
    linarith

/-- Lemma 7.2(2a): `VR'` vanishes uniquely at `u2` on `(1/8, ∞)`. -/
theorem VR_deriv_eq_zero_iff {u : ℝ} (hu : (1 / 8 : ℝ) < u) :
    deriv (fun x : ℝ => VR (x : ℂ)) u = 0 ↔ u = u2 := by
  rw [(hasDerivAt_VR_ofReal hu).deriv]
  constructor
  · intro h0
    rcases lt_trichotomy u u2 with hlt | heq | hgt
    · linarith [VR_deriv_pos hu hlt]
    · exact heq
    · linarith [VR_deriv_neg hgt]
  · intro heq
    subst heq
    have hfac := VR_poly_factor u2
    have hden : (u2 - 1 / 8) ^ 2 * (u2 + 1) ≠ 0 := by
      have : 0 < u2 - 1 / 8 := by linarith [one_eighth_lt_u2]
      have : 0 < u2 + 1 := by linarith [one_eighth_lt_u2]
      positivity
    have heq2 : u2 ^ 3 = (u2 - 1 / 8) ^ 2 * (u2 + 1) := by linarith
    rw [heq2, div_self hden, Real.log_one]

/-- Lemma 7.2(2b): `VR` is strictly increasing on `[1/8, u2]`. -/
theorem VR_strictMonoOn_left :
    StrictMonoOn (fun x : ℝ => VR (x : ℂ)) (Icc (1 / 8 : ℝ) u2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (1 / 8 : ℝ) u2)
    continuous_VR_ofReal.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_VR_ofReal hx.1).deriv]
  exact VR_deriv_pos hx.1 hx.2

/-- Lemma 7.2(2c): `VR` is strictly decreasing on `[u2, ∞)`. -/
theorem VR_strictAntiOn_right :
    StrictAntiOn (fun x : ℝ => VR (x : ℂ)) (Ici u2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici u2)
    continuous_VR_ofReal.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_VR_ofReal (lt_trans one_eighth_lt_u2 hx)).deriv]
  exact VR_deriv_neg hx

/-! ### Section 4: Lemma 7.2(3) — Conjugate-Ray Distance and Closed-Form Antiderivative -/

/-- Conjugate-ray distance squared `|u(y) - conj(u(s))|² = κ²(y - s)² + (y + s)²`. -/
def D_conj (κ y s : ℝ) : ℝ :=
  κ ^ 2 * (y - s) ^ 2 + (y + s) ^ 2

/-- Closed-form antiderivative `G_conj(t, r) = (1/2) t log(t² + r²) - t + r arctan(t/r)`. -/
noncomputable def G_conj (t r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t * Real.log (t ^ 2 + r ^ 2) - t + r * Real.arctan (t / r)

lemma normSq_uRay_sub_conj (κ y s : ℝ) :
    Complex.normSq (uRay κ y - starRingEnd ℂ (uRay κ s)) = D_conj κ y s := by
  simp only [uRay, D_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im]
  ring

lemma D_conj_pos {κ y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s) : 0 < D_conj κ y s := by
  unfold D_conj
  have h1 : 0 ≤ κ ^ 2 * (y - s) ^ 2 := by positivity
  have h2 : 0 < (y + s) ^ 2 := by positivity
  linarith

/-- Lemma 7.2(3a): `D_conj κ y s` is strictly increasing in `y ≥ 0` for `0 < κ < 1` and `s > 0`. -/
theorem D_conj_strictMonoOn {κ s : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hs : 0 < s) :
    StrictMonoOn (fun y : ℝ => D_conj κ y s) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  change 0 ≤ y₁ at hy₁
  change 0 ≤ y₂ at hy₂
  unfold D_conj
  have hdiff :
      (κ ^ 2 * (y₂ - s) ^ 2 + (y₂ + s) ^ 2) - (κ ^ 2 * (y₁ - s) ^ 2 + (y₁ + s) ^ 2) =
        (y₂ - y₁) * ((1 + κ ^ 2) * (y₂ + y₁) + 2 * (1 - κ ^ 2) * s) := by ring
  have hk2 : κ ^ 2 < 1 := by nlinarith
  have hpos : 0 < (y₂ - y₁) * ((1 + κ ^ 2) * (y₂ + y₁) + 2 * (1 - κ ^ 2) * s) := by
    have hA : 0 < y₂ - y₁ := by linarith
    have hB : 0 ≤ (1 + κ ^ 2) * (y₂ + y₁) := by positivity
    have hC : 0 < 2 * (1 - κ ^ 2) * s := by nlinarith
    nlinarith
  linarith

/-- Algebraic completion-of-square identity for `D_conj`. -/
lemma D_conj_eq_scaled_sq (κ y s : ℝ) :
    let α := (1 - κ ^ 2) / (1 + κ ^ 2)
    let β := (2 * κ) / (1 + κ ^ 2)
    D_conj κ y s = (1 + κ ^ 2) * ((s + α * y) ^ 2 + (β * y) ^ 2) := by
  intro α β
  have hden : 1 + κ ^ 2 ≠ 0 := by positivity
  unfold D_conj
  dsimp only [α, β]
  field_simp [hden]
  ring

/-- Lemma 7.2(3b): `G_conj t r` is an antiderivative of `(1/2) log(t² + r²)` in `t` for `r ≠ 0`. -/
theorem hasDerivAt_G_conj {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ => G_conj x r) ((1 / 2 : ℝ) * Real.log (t ^ 2 + r ^ 2)) t := by
  unfold G_conj
  have hpos : 0 < t ^ 2 + r ^ 2 := by
    have : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    nlinarith [sq_nonneg t]
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + r ^ 2)) ((2 * t) / (t ^ 2 + r ^ 2)) t := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + r ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (r ^ 2)
    convert hsq.log hpos.ne' using 1
  have h3 : HasDerivAt (fun x : ℝ => r * Real.arctan (x / r))
      (r * ((1 / (1 + (t / r) ^ 2)) * (1 / r))) t := by
    have hdiv : HasDerivAt (fun x : ℝ => x / r) (1 / r) t := by
      simpa using (hasDerivAt_id t).div_const r
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_arctan (t / r)).comp t hdiv).const_mul r
  have hAll : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x * Real.log (x ^ 2 + r ^ 2) - x +
      r * Real.arctan (x / r))
      ((1 / 2 : ℝ) * Real.log (t ^ 2 + r ^ 2) + (1 / 2 : ℝ) * t * ((2 * t) / (t ^ 2 + r ^ 2)) - 1 +
        r * ((1 / (1 + (t / r) ^ 2)) * (1 / r))) t :=
    ((h1.mul h2).sub (hasDerivAt_id t)).add h3
  convert hAll using 1
  have hne : t ^ 2 + r ^ 2 ≠ 0 := hpos.ne'
  have hne2 : 1 + (t / r) ^ 2 ≠ 0 := by positivity
  field_simp [hr, hne, hne2]
  ring

/-- Lemma 7.2(3c): Closed-form evaluation of the conjugate-ray potential integral. -/
theorem conjugate_ray_potential_eq {κ a d y : ℝ} (hκ : 0 < κ) (had : a < d) (hy : 0 < y) :
    let α := (1 - κ ^ 2) / (1 + κ ^ 2)
    let β := (2 * κ) / (1 + κ ^ 2)
    (1 / (d - a)) * ∫ s in a..d, (1 / 2 : ℝ) * Real.log (D_conj κ y s) =
      (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) +
        (G_conj (d + α * y) (β * y) - G_conj (a + α * y) (β * y)) / (d - a) := by
  intro α β
  have hda : d - a ≠ 0 := by linarith
  have hβy : β * y ≠ 0 := by
    have : 0 < 1 + κ ^ 2 := by positivity
    have : 0 < β := div_pos (by linarith) this
    positivity
  have h1k : 0 < 1 + κ ^ 2 := by positivity
  have hrew : (fun s : ℝ => (1 / 2 : ℝ) * Real.log (D_conj κ y s)) =
      fun s : ℝ => (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) +
        (1 / 2 : ℝ) * Real.log ((s + α * y) ^ 2 + (β * y) ^ 2) := by
    ext s
    rw [D_conj_eq_scaled_sq κ y s]
    have hsqpos : 0 < (s + α * y) ^ 2 + (β * y) ^ 2 := by
      have : 0 < (β * y) ^ 2 := sq_pos_of_ne_zero hβy
      nlinarith [sq_nonneg (s + α * y)]
    rw [Real.log_mul h1k.ne' hsqpos.ne']
    ring
  rw [hrew]
  have hcont : Continuous (fun s : ℝ => (1 / 2 : ℝ) * Real.log ((s + α * y) ^ 2 + (β * y) ^ 2)) := by
    apply continuous_const.mul
    apply Continuous.log
    · exact ((continuous_id.add continuous_const).pow 2).add continuous_const
    · intro s
      have : 0 < (β * y) ^ 2 := sq_pos_of_ne_zero hβy
      nlinarith [sq_nonneg (s + α * y)]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable a d)]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hderiv : ∀ s ∈ uIcc a d,
      HasDerivAt (fun x : ℝ => G_conj (x + α * y) (β * y))
        ((1 / 2 : ℝ) * Real.log ((s + α * y) ^ 2 + (β * y) ^ 2)) s := by
    intro s _
    have hcomp := (hasDerivAt_G_conj hβy (s + α * y)).comp s ((hasDerivAt_id s).add_const (α * y))
    simpa [Function.comp_def] using hcomp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a d)]
  field_simp [hda]

/-! ### Section 5: Lemma 7.1 — Analytic Tail Bounds -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  apply Real.log_lt_log (Real.exp_pos 1)
  linarith [Real.exp_one_lt_d9]

/-- Lemma 7.1(1): For `u ≥ 10` and `z ≥ 3`,
`2 log u + Q_plus z u ≤ 2 log 10 + Q_plus z 10`. -/
theorem tail_bound_plus {z : ℤ} (hz : 3 ≤ z) {u : ℝ} (hu : 10 ≤ u) :
    2 * Real.log u + Q_plus z u ≤ 2 * Real.log 10 + Q_plus z 10 := by
  unfold Q_plus
  have hVR : VR (u : ℂ) ≤ VR ((10 : ℝ) : ℂ) := by
    have h10 : u2 ≤ 10 := by linarith [u2_lt_one]
    exact VR_strictAntiOn_right.antitoneOn h10 (le_trans h10 hu) hu
  have hlin : 2 * Real.log u - (8 / 5 : ℝ) * (u * Real.log (z : ℝ)) ≤
      2 * Real.log 10 - (8 / 5 : ℝ) * (10 * Real.log (z : ℝ)) := by
    let f : ℝ → ℝ := fun x => 2 * Real.log x - (8 / 5 : ℝ) * (x * Real.log (z : ℝ))
    have hanti : AntitoneOn f (Ici 10) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 10)
      · have h1 : ContinuousOn (fun x : ℝ => 2 * Real.log x) (Ici 10) :=
          continuousOn_const.mul (Real.continuousOn_log.mono (fun x hx => by
            change 10 ≤ x at hx
            exact ne_of_gt (by linarith)))
        have h2 : ContinuousOn (fun x : ℝ => (8 / 5 : ℝ) * (x * Real.log (z : ℝ))) (Ici 10) :=
          (continuous_const.mul (continuous_id.mul continuous_const)).continuousOn
        exact h1.sub h2
      · intro x hx
        rw [interior_Ici, mem_Ioi] at hx
        have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * x⁻¹) x :=
          (Real.hasDerivAt_log (by linarith)).const_mul 2
        have hd2 : HasDerivAt (fun t : ℝ => (8 / 5 : ℝ) * (t * Real.log (z : ℝ)))
            ((8 / 5 : ℝ) * (1 * Real.log (z : ℝ))) x :=
          ((hasDerivAt_id x).mul_const (Real.log (z : ℝ))).const_mul (8 / 5 : ℝ)
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici, mem_Ioi] at hx
        have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log t) (2 * x⁻¹) x :=
          (Real.hasDerivAt_log (by linarith)).const_mul 2
        have hd2 : HasDerivAt (fun t : ℝ => (8 / 5 : ℝ) * (t * Real.log (z : ℝ)))
            ((8 / 5 : ℝ) * (1 * Real.log (z : ℝ))) x :=
          ((hasDerivAt_id x).mul_const (Real.log (z : ℝ))).const_mul (8 / 5 : ℝ)
        have hf : HasDerivAt f (2 * x⁻¹ - (8 / 5 : ℝ) * (1 * Real.log (z : ℝ))) x := hd1.sub hd2
        rw [hf.deriv]
        have hlogz : (1 : ℝ) < Real.log (z : ℝ) := by
          have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
          exact lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hz3)
        have hinv : x⁻¹ ≤ (1 / 10 : ℝ) := by
          rw [inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) hx.le
        nlinarith
    exact hanti Set.self_mem_Ici hu hu
  linarith

/-- Helper: `Complex.log (x * y) = Complex.log x + Complex.log y` when `0 < x.re` and `0 < y.re`. -/
private lemma complex_log_mul_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x * y) = Complex.log x + Complex.log y := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  apply Complex.log_mul hx0 hy0
  have hax : |Complex.arg x| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hay : |Complex.arg y| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  rw [abs_lt] at hax hay
  exact ⟨by linarith, by linarith⟩

/-- Helper: `‖Complex.log (1 + w)‖ ≤ ‖w‖ / (1 - ‖w‖)` for `‖w‖ < 1`. -/
private lemma norm_log_one_add_le_div {w : ℂ} (hw : ‖w‖ < 1) :
    ‖Complex.log (1 + w)‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  have h1 := Complex.norm_log_one_add_le hw
  have hpos : 0 < 1 - ‖w‖ := by linarith
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  have h2 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖ ≤ ‖w‖ / (1 - ‖w‖) := by
    rw [le_div_iff₀ hpos]
    have hmul : (‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 + ‖w‖) * (1 - ‖w‖) =
        ‖w‖ ^ 2 / 2 + ‖w‖ * (1 - ‖w‖) := by
      field_simp [hpos.ne']
    rw [hmul]
    nlinarith [sq_nonneg ‖w‖]
  exact le_trans h1 h2

/-- Lemma 7.1(2a): For `y ≥ 6` and `κ ≥ 0` (in particular `κ ∈ {2/5, 9/20}`),
`VR (1/8 + κ y + y I) < 1`. -/
theorem VR_uRay_lt_one {κ y : ℝ} (hκ : 0 ≤ κ) (hy : 6 ≤ y) :
    VR (uRay κ y) < 1 := by
  set u := uRay κ y
  have hu_re : 1 / 8 ≤ u.re := by simp [u, uRay_re]; nlinarith
  have hu_re_pos : 0 < u.re := by linarith
  have hu_im : u.im = y := uRay_im κ y
  have hu_norm_ge : 6 ≤ ‖u‖ := by
    have h1 : y ≤ ‖u‖ := by
      calc y = |u.im| := by rw [hu_im, abs_of_nonneg (by linarith)]
        _ ≤ ‖u‖ := Complex.abs_im_le_norm u
    linarith
  have hu_norm_pos : 0 < ‖u‖ := by linarith
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp hu_norm_pos.ne'
  set w1 : ℂ := -((1 / 8 : ℂ) / u)
  set w2 : ℂ := (1 : ℂ) / u
  have hw1_norm : ‖w1‖ = (1 / 8 : ℝ) / ‖u‖ := by
    simp [w1]
  have hw2_norm : ‖w2‖ = 1 / ‖u‖ := by
    simp [w2]
  have hw1_lt : ‖w1‖ < 1 := by
    rw [hw1_norm, div_lt_one hu_norm_pos]; linarith
  have hw2_lt : ‖w2‖ < 1 := by
    rw [hw2_norm, div_lt_one hu_norm_pos]; linarith
  have h1w1_re : 0 < (1 + w1).re := by
    have : ‖w1‖ < 1 / 2 := by rw [hw1_norm, div_lt_iff₀ hu_norm_pos]; linarith
    have habs : |w1.re| ≤ ‖w1‖ := Complex.abs_re_le_norm w1
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp habs).1]
  have h1w2_re : 0 < (1 + w2).re := by
    have : ‖w2‖ < 1 / 2 := by rw [hw2_norm, div_lt_iff₀ hu_norm_pos]; linarith
    have habs : |w2.re| ≤ ‖w2‖ := Complex.abs_re_le_norm w2
    rw [Complex.add_re, Complex.one_re]
    linarith [(abs_le.mp habs).1]
  have hlog1 : Complex.log (u - (1 / 8 : ℂ)) = Complex.log u + Complex.log (1 + w1) := by
    have hmul : u - (1 / 8 : ℂ) = u * (1 + w1) := by
      simp only [w1]; field_simp [hu0]; ring
    rw [hmul, complex_log_mul_of_re_pos hu_re_pos h1w1_re]
  have hlog2 : Complex.log (u + 1) = Complex.log u + Complex.log (1 + w2) := by
    have hmul : u + 1 = u * (1 + w2) := by
      simp only [w2]; field_simp [hu0]
    rw [hmul, complex_log_mul_of_re_pos hu_re_pos h1w2_re]
  have hrew :
      3 * u * Complex.log u -
        2 * (u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ)) -
        (u + 1) * Complex.log (u + 1) =
      -2 * (u - (1 / 8 : ℂ)) * Complex.log (1 + w1) -
        (u + 1) * Complex.log (1 + w2) -
        (3 / 4 : ℂ) * Complex.log u := by
    rw [hlog1, hlog2]
    ring
  have hVR : VR u = -(1 / 4 : ℝ) * Real.log (1 / 8) +
      (-2 * (u - (1 / 8 : ℂ)) * Complex.log (1 + w1)).re -
      ((u + 1) * Complex.log (1 + w2)).re -
      (3 / 4 : ℝ) * Real.log ‖u‖ := by
    unfold VR
    rw [hrew]
    simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.re_ofNat,
      Complex.div_ofNat_im, Complex.im_ofNat, zero_div, zero_mul, sub_zero, Complex.log_re]
    ring
  have herr1 : (-2 * (u - (1 / 8 : ℂ)) * Complex.log (1 + w1)).re ≤ 49 / 188 := by
    have hre : (-2 * (u - (1 / 8 : ℂ)) * Complex.log (1 + w1)).re ≤
        ‖-2 * (u - (1 / 8 : ℂ)) * Complex.log (1 + w1)‖ := Complex.re_le_norm _
    have hnorm : ‖-2 * (u - (1 / 8 : ℂ)) * Complex.log (1 + w1)‖ =
        2 * ‖u - (1 / 8 : ℂ)‖ * ‖Complex.log (1 + w1)‖ := by
      rw [norm_mul, norm_mul, norm_neg]; norm_num
    have htri : ‖u - (1 / 8 : ℂ)‖ ≤ ‖u‖ + 1 / 8 := by
      have := norm_sub_le u (1 / 8 : ℂ)
      norm_num at this
      exact this
    have hlogb := norm_log_one_add_le_div hw1_lt
    rw [hw1_norm] at hlogb
    have hstep : 2 * ‖u - (1 / 8 : ℂ)‖ * ‖Complex.log (1 + w1)‖ ≤
        2 * (‖u‖ + 1 / 8) * ((1 / 8 : ℝ) / ‖u‖ / (1 - (1 / 8 : ℝ) / ‖u‖)) := by
      apply mul_le_mul (by linarith) hlogb (norm_nonneg _) (by positivity)
    have halg : 2 * (‖u‖ + 1 / 8) * ((1 / 8 : ℝ) / ‖u‖ / (1 - (1 / 8 : ℝ) / ‖u‖)) =
        (1 / 4 : ℝ) * (‖u‖ + 1 / 8) / (‖u‖ - 1 / 8) := by
      have h1 : ‖u‖ - 1 / 8 ≠ 0 := by linarith
      field_simp [hu_norm_pos.ne', h1]
      ring
    have hbound : (1 / 4 : ℝ) * (‖u‖ + 1 / 8) / (‖u‖ - 1 / 8) ≤ 49 / 188 := by
      rw [div_le_iff₀ (by linarith : 0 < ‖u‖ - 1 / 8)]
      linarith
    linarith
  have herr2 : -((u + 1) * Complex.log (1 + w2)).re ≤ 7 / 5 := by
    have hre : -((u + 1) * Complex.log (1 + w2)).re ≤
        ‖(u + 1) * Complex.log (1 + w2)‖ := by
      calc -((u + 1) * Complex.log (1 + w2)).re
          = (-((u + 1) * Complex.log (1 + w2))).re := by simp
        _ ≤ ‖-((u + 1) * Complex.log (1 + w2))‖ := Complex.re_le_norm _
        _ = ‖(u + 1) * Complex.log (1 + w2)‖ := norm_neg _
    have hnorm : ‖(u + 1) * Complex.log (1 + w2)‖ =
        ‖u + 1‖ * ‖Complex.log (1 + w2)‖ := norm_mul _ _
    have htri : ‖u + 1‖ ≤ ‖u‖ + 1 := by
      have := norm_add_le u (1 : ℂ)
      norm_num at this
      exact this
    have hlogb := norm_log_one_add_le_div hw2_lt
    rw [hw2_norm] at hlogb
    have hstep : ‖u + 1‖ * ‖Complex.log (1 + w2)‖ ≤
        (‖u‖ + 1) * ((1 / ‖u‖) / (1 - 1 / ‖u‖)) := by
      apply mul_le_mul htri hlogb (norm_nonneg _) (by positivity)
    have halg : (‖u‖ + 1) * ((1 / ‖u‖) / (1 - 1 / ‖u‖)) = (‖u‖ + 1) / (‖u‖ - 1) := by
      have h1 : ‖u‖ - 1 ≠ 0 := by linarith
      field_simp [hu_norm_pos.ne', h1]
    have hbound : (‖u‖ + 1) / (‖u‖ - 1) ≤ 7 / 5 := by
      rw [div_le_iff₀ (by linarith : 0 < ‖u‖ - 1)]
      linarith
    linarith
  have hlog_main : -(1 / 4 : ℝ) * Real.log (1 / 8) - (3 / 4 : ℝ) * Real.log ‖u‖ < -(3 / 4 : ℝ) := by
    have h18 : Real.log (1 / 8 : ℝ) = -3 * Real.log 2 := by
      have : (1 / 8 : ℝ) = (2 ^ 3 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv, Real.log_pow]
      ring
    have h6 : Real.log 6 ≤ Real.log ‖u‖ := Real.log_le_log (by norm_num) hu_norm_ge
    have h6eq : Real.log 6 = Real.log 2 + Real.log 3 := by
      have : (6 : ℝ) = 2 * 3 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num)]
    linarith [one_lt_log_three]
  linarith

/-- Upper bound `Real.log 3 < 1.0987` via `3¹² / 2¹⁹ = 531441 / 524288`. -/
private lemma log_three_lt : Real.log 3 < 1.0987 := by
  have hratio : Real.log ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19) ≤ (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hratio
  push_cast at hratio
  have hlog2 := Real.log_two_lt_d9
  norm_num at hratio
  linarith

private lemma log_twelve_lt : Real.log 12 < 2.485 := by
  have h12 : (12 : ℝ) = 2 ^ 2 * 3 := by norm_num
  rw [h12, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, log_three_lt]

private lemma log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- Helper: `y ↦ 2 log(2y) - (8/5) π y` is antitone on `[6, ∞)`. -/
private lemma antitoneOn_tail_minus_aux :
    AntitoneOn (fun y : ℝ => 2 * Real.log (2 * y) - (8 / 5 : ℝ) * Real.pi * y) (Ici 6) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 6)
  · have h1 : ContinuousOn (fun y : ℝ => 2 * Real.log (2 * y)) (Ici 6) :=
      continuousOn_const.mul (Real.continuousOn_log.comp (continuous_const.mul continuous_id).continuousOn
        (fun y hy => by
          change 6 ≤ y at hy
          exact ne_of_gt (by linarith)))
    exact h1.sub (continuous_const.mul continuous_id).continuousOn
  · intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log (2 * t)) (2 * ((2 * y)⁻¹ * 2)) y := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_log (show 2 * y ≠ 0 by linarith)).comp y
          ((hasDerivAt_id y).const_mul 2)).const_mul 2
    have hd2 : HasDerivAt (fun t : ℝ => (8 / 5 : ℝ) * Real.pi * t) ((8 / 5 : ℝ) * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul ((8 / 5 : ℝ) * Real.pi)
    exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log (2 * t)) (2 * ((2 * y)⁻¹ * 2)) y := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_log (show 2 * y ≠ 0 by linarith)).comp y
          ((hasDerivAt_id y).const_mul 2)).const_mul 2
    have hd2 : HasDerivAt (fun t : ℝ => (8 / 5 : ℝ) * Real.pi * t) ((8 / 5 : ℝ) * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul ((8 / 5 : ℝ) * Real.pi)
    have hf : HasDerivAt (fun t : ℝ => 2 * Real.log (2 * t) - (8 / 5 : ℝ) * Real.pi * t)
        (2 * ((2 * y)⁻¹ * 2) - (8 / 5 : ℝ) * Real.pi) y := hd1.sub hd2
    rw [hf.deriv]
    have hsimp : 2 * ((2 * y)⁻¹ * 2) = 2 / y := by field_simp [show y ≠ 0 by linarith]
    rw [hsimp]
    have hle : 2 / y ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith [Real.pi_gt_d4]

/-- Lemma 7.1(2b): Tail bound for `z = -1` (any `κ ≥ 0`, in particular `κ = 2/5`):
`2 log(2y) + Q_minus (-1) κ (uRay κ y) ≤ 2 log 12 + (8/5)(1 - 6π) < -23.58`. -/
theorem tail_bound_minus_one {κ y : ℝ} (hκ : 0 ≤ κ) (hy : 6 ≤ y) :
    2 * Real.log (2 * y) + Q_minus (-1) κ (uRay κ y) ≤
      2 * Real.log 12 + (8 / 5 : ℝ) * (1 - 6 * Real.pi) ∧
    2 * Real.log 12 + (8 / 5 : ℝ) * (1 - 6 * Real.pi) < -23.58 := by
  have hVR : VR (uRay κ y) < 1 := VR_uRay_lt_one hκ hy
  have hQ : Q_minus (-1) κ (uRay κ y) = (8 / 5 : ℝ) * (VR (uRay κ y) - Real.pi * y) := by
    unfold Q_minus
    rw [uRay_im, abs_of_nonneg (show (0 : ℝ) ≤ y by linarith)]
    norm_num
  have hstep1 : 2 * Real.log (2 * y) + Q_minus (-1) κ (uRay κ y) ≤
      2 * Real.log 12 + (8 / 5 : ℝ) * (1 - 6 * Real.pi) := by
    rw [hQ]
    have hmono := antitoneOn_tail_minus_aux Set.self_mem_Ici hy hy
    norm_num at hmono
    linarith
  have hstep2 : 2 * Real.log 12 + (8 / 5 : ℝ) * (1 - 6 * Real.pi) < -23.58 := by
    linarith [log_twelve_lt, Real.pi_gt_d4]
  exact ⟨hstep1, hstep2⟩

/-- Lemma 7.1(2c): Tail bound for `z = -2` with `κ = 9/20`:
`2 log(2y) + Q_minus (-2) (9/20) (uRay (9/20) y) ≤ 2 log 12 + (8/5)(1 - (1/8 + 6*(9/20)) log 2 - 6π) < -26.72`. -/
theorem tail_bound_minus_two {y : ℝ} (hy : 6 ≤ y) :
    2 * Real.log (2 * y) + Q_minus (-2) (9 / 20) (uRay (9 / 20) y) ≤
      2 * Real.log 12 + (8 / 5 : ℝ) * (1 - (1 / 8 + 6 * (9 / 20 : ℝ)) * Real.log 2 - 6 * Real.pi) ∧
    2 * Real.log 12 + (8 / 5 : ℝ) * (1 - (1 / 8 + 6 * (9 / 20 : ℝ)) * Real.log 2 - 6 * Real.pi) < -26.72 := by
  have hκ : (0 : ℝ) ≤ 9 / 20 := by norm_num
  have hVR : VR (uRay (9 / 20) y) < 1 := VR_uRay_lt_one hκ hy
  have hQ : Q_minus (-2) (9 / 20) (uRay (9 / 20) y) =
      (8 / 5 : ℝ) * (VR (uRay (9 / 20) y) - (1 / 8 + (9 / 20 : ℝ) * y) * Real.log 2 - Real.pi * y) := by
    unfold Q_minus
    rw [uRay_re, uRay_im, abs_of_nonneg (show (0 : ℝ) ≤ y by linarith)]
    norm_num
  have hstep1 : 2 * Real.log (2 * y) + Q_minus (-2) (9 / 20) (uRay (9 / 20) y) ≤
      2 * Real.log 12 + (8 / 5 : ℝ) * (1 - (1 / 8 + 6 * (9 / 20 : ℝ)) * Real.log 2 - 6 * Real.pi) := by
    rw [hQ]
    have hmono := antitoneOn_tail_minus_aux Set.self_mem_Ici hy hy
    norm_num at hmono
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hstep2 :
      2 * Real.log 12 + (8 / 5 : ℝ) * (1 - (1 / 8 + 6 * (9 / 20 : ℝ)) * Real.log 2 - 6 * Real.pi) < -26.72 := by
    linarith [log_twelve_lt, log_two_gt, Real.pi_gt_d4]
  exact ⟨hstep1, hstep2⟩

/-! ### Section 6: Proposition 6.5 — Uniform Monotonicity for `z ≥ 4` and `z ≤ -2` -/

/-- Frostman upper-bound functional `E_up(supVal, I_nu) = c² (3/2 - log c + supVal - I_nu)`
with `c = 5/8`. -/
noncomputable def E_up_val (supVal I_nu : ℝ) : ℝ :=
  (5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8) + supVal - I_nu)

/-- Frostman upper bound `E_up^+(z; U, I_nu)` on `Γ_+ = [1/8, ∞)`. -/
noncomputable def E_up_plus (z : ℤ) (U : ℝ → ℝ) (I_nu : ℝ) : ℝ :=
  E_up_val (sSup ((fun u => 2 * U u + Q_plus z u) '' Ici (1 / 8 : ℝ))) I_nu

/-- Frostman upper bound `E_up^-(z; κ, U, I_nu)` on `Γ_-`. -/
noncomputable def E_up_minus (z : ℤ) (κ : ℝ) (U : ℂ → ℝ) (I_nu : ℝ) : ℝ :=
  E_up_val (sSup ((fun y => 2 * U (gammaMinusPt κ y) + Q_minus z κ (gammaMinusPt κ y)) '' univ)) I_nu

/-- Pointwise comparison for `Q_plus` when `z ≥ 4` and `u ≥ 1/8`. -/
lemma Q_plus_sub_le {z : ℤ} (hz : 4 ≤ z) {u : ℝ} (hu : (1 / 8 : ℝ) ≤ u) :
    Q_plus z u - Q_plus 4 u ≤ -(1 / 5 : ℝ) * Real.log ((z : ℝ) / 4) := by
  unfold Q_plus
  have hz4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hlog_div : Real.log ((z : ℝ) / 4) = Real.log (z : ℝ) - Real.log 4 :=
    Real.log_div (by linarith) (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log ((z : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have h4 : ((4 : ℤ) : ℝ) = (4 : ℝ) := by norm_num
  rw [h4, hlog_div]
  nlinarith

/-- Proposition 6.5(1): Uniform monotonicity for all `z ≥ 4`. -/
theorem prop_6_5_pos {z : ℤ} (hz : 4 ≤ z) (U : ℝ → ℝ) (I_nu : ℝ)
    (hbdd : BddAbove ((fun u => 2 * U u + Q_plus 4 u) '' Ici (1 / 8 : ℝ))) :
    E_up_plus z U I_nu + (1 / 16 : ℝ) * Real.log ((z : ℝ) - 1) ≤
      E_up_plus 4 U I_nu + (1 / 16 : ℝ) * Real.log 3 + (1 / 16 : ℝ) * Real.log (4 / 3) := by
  have hz4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hne : ((fun u => 2 * U u + Q_plus z u) '' Ici (1 / 8 : ℝ)).Nonempty :=
    ⟨_, 1 / 8, Set.self_mem_Ici, rfl⟩
  have hsup :
      sSup ((fun u => 2 * U u + Q_plus z u) '' Ici (1 / 8 : ℝ)) ≤
        sSup ((fun u => 2 * U u + Q_plus 4 u) '' Ici (1 / 8 : ℝ)) -
          (1 / 5 : ℝ) * Real.log ((z : ℝ) / 4) := by
    apply csSup_le hne
    rintro _ ⟨u, hu, rfl⟩
    have hpt : 2 * U u + Q_plus z u ≤
        (2 * U u + Q_plus 4 u) - (1 / 5 : ℝ) * Real.log ((z : ℝ) / 4) := by
      linarith [Q_plus_sub_le hz hu]
    have hle : 2 * U u + Q_plus 4 u ≤
        sSup ((fun u => 2 * U u + Q_plus 4 u) '' Ici (1 / 8 : ℝ)) :=
      le_csSup hbdd ⟨u, hu, rfl⟩
    linarith
  have hE : E_up_plus z U I_nu - E_up_plus 4 U I_nu ≤
      -(1 / 16 : ℝ) * Real.log ((z : ℝ) / 4) := by
    unfold E_up_plus E_up_val
    have hlog_nonneg : 0 ≤ Real.log ((z : ℝ) / 4) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    nlinarith
  have hlog_comb :
      Real.log ((z : ℝ) - 1) - Real.log ((z : ℝ) / 4) ≤ Real.log 3 + Real.log (4 / 3) := by
    have h1 : Real.log ((z : ℝ) / 4) = Real.log (z : ℝ) - Real.log 4 :=
      Real.log_div (by linarith) (by norm_num)
    have h2 : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have h3 : Real.log ((z : ℝ) - 1) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  linarith

/-- Pointwise comparison for `Q_minus` when `z ≤ -2` and `1/8 ≤ u.re`. -/
lemma Q_minus_sub_le {z : ℤ} (hz : z ≤ -2) (κ : ℝ) {u : ℂ} (hu : (1 / 8 : ℝ) ≤ u.re) :
    Q_minus z κ u - Q_minus (-2) κ u ≤ -(1 / 5 : ℝ) * Real.log (|(z : ℝ)| / 2) := by
  unfold Q_minus
  have hzr : (z : ℝ) ≤ -2 := by exact_mod_cast hz
  have habs_z : |(z : ℝ)| = -(z : ℝ) := abs_of_nonpos (by linarith)
  have habs_m2 : |((-2 : ℤ) : ℝ)| = (2 : ℝ) := by norm_num
  have hlog_div : Real.log (|(z : ℝ)| / 2) = Real.log |(z : ℝ)| - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have hlog_nonneg : 0 ≤ Real.log (|(z : ℝ)| / 2) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  rw [habs_m2, hlog_div]
  nlinarith

/-- Proposition 6.5(2): Uniform monotonicity for all `z ≤ -2` (with `κ ≥ 0`). -/
theorem prop_6_5_neg {z : ℤ} (hz : z ≤ -2) {κ : ℝ} (hκ : 0 ≤ κ) (U : ℂ → ℝ) (I_nu : ℝ)
    (hbdd : BddAbove ((fun y => 2 * U (gammaMinusPt κ y) + Q_minus (-2) κ (gammaMinusPt κ y)) '' univ)) :
    E_up_minus z κ U I_nu + (1 / 16 : ℝ) * Real.log |(z : ℝ) - 1| ≤
      E_up_minus (-2) κ U I_nu + (1 / 16 : ℝ) * Real.log 3 := by
  have hzr : (z : ℝ) ≤ -2 := by exact_mod_cast hz
  have hne : ((fun y => 2 * U (gammaMinusPt κ y) + Q_minus z κ (gammaMinusPt κ y)) '' univ).Nonempty :=
    ⟨_, 0, trivial, rfl⟩
  have hsup :
      sSup ((fun y => 2 * U (gammaMinusPt κ y) + Q_minus z κ (gammaMinusPt κ y)) '' univ) ≤
        sSup ((fun y => 2 * U (gammaMinusPt κ y) + Q_minus (-2) κ (gammaMinusPt κ y)) '' univ) -
          (1 / 5 : ℝ) * Real.log (|(z : ℝ)| / 2) := by
    apply csSup_le hne
    rintro _ ⟨y, _, rfl⟩
    have hu : (1 / 8 : ℝ) ≤ (gammaMinusPt κ y).re := by
      rw [gammaMinusPt_re]; nlinarith [abs_nonneg y]
    have hpt : 2 * U (gammaMinusPt κ y) + Q_minus z κ (gammaMinusPt κ y) ≤
        (2 * U (gammaMinusPt κ y) + Q_minus (-2) κ (gammaMinusPt κ y)) -
          (1 / 5 : ℝ) * Real.log (|(z : ℝ)| / 2) := by
      linarith [Q_minus_sub_le hz κ hu]
    have hle : 2 * U (gammaMinusPt κ y) + Q_minus (-2) κ (gammaMinusPt κ y) ≤
        sSup ((fun y => 2 * U (gammaMinusPt κ y) + Q_minus (-2) κ (gammaMinusPt κ y)) '' univ) :=
      le_csSup hbdd ⟨y, trivial, rfl⟩
    linarith
  have hE : E_up_minus z κ U I_nu - E_up_minus (-2) κ U I_nu ≤
      -(1 / 16 : ℝ) * Real.log (|(z : ℝ)| / 2) := by
    unfold E_up_minus E_up_val
    have habs_z : |(z : ℝ)| = -(z : ℝ) := abs_of_nonpos (by linarith)
    have hlog_nonneg : 0 ≤ Real.log (|(z : ℝ)| / 2) :=
      Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    nlinarith
  have hlog_comb : Real.log |(z : ℝ) - 1| - Real.log (|(z : ℝ)| / 2) ≤ Real.log 3 := by
    have habs_z : |(z : ℝ)| = -(z : ℝ) := abs_of_nonpos (by linarith)
    have habs_zm1 : |(z : ℝ) - 1| = 1 - (z : ℝ) := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [habs_z, habs_zm1]
    have h1 : Real.log (3 * (-(z : ℝ) / 2)) = Real.log 3 + Real.log (-(z : ℝ) / 2) :=
      Real.log_mul (by norm_num) (by linarith)
    have h2 : Real.log (1 - (z : ℝ)) ≤ Real.log (3 * (-(z : ℝ) / 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  linarith

end LinearIndependenceLog2Pi2
