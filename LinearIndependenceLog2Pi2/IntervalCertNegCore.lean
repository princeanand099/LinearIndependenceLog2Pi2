import LinearIndependenceLog2Pi2.IntervalCertPosCore

/-!
# Core Kernel-Verified Interval Certification for Negative Regimes (`z = -1` and `z ≤ -2`)

Provides the exact symmetric V-contour potential `negPotential`, energy `negEnergy`,
fast 5-term `arctan` evaluator, monotonicity of `VR (uRay κ y) - π * y` for `y ≥ 0.04`,
tail bounds for `y ≥ 6`, and the master verification theorem `cert_neg_finalize`.
-/

set_option maxRecDepth 10000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

/-- Conjugate-ray segment potential `U_conj_seg κ a d y = (1/(d - a)) ∫_a^d (1/2) log(D_conj κ y s) ds`. -/
noncomputable def U_conj_seg (κ a d y : ℝ) : ℝ :=
  (1 / (d - a)) * ∫ s in a..d, (1 / 2 : ℝ) * Real.log (D_conj κ y s)

/-- Weighted conjugate-ray potential for a list of bins. -/
noncomputable def negConjPotential (κ : ℝ) (bins : List (ℤ × ℤ × ℤ)) (y : ℝ) : ℝ :=
  (bins.map fun b => toR b.2.2 * U_conj_seg κ (toR b.1) (toR b.2.1) y).sum

/-- Full symmetric V-contour logarithmic potential `U^ν(u)` evaluated at `u : ℂ` via `y = |u.im|`. -/
noncomputable def negPotential (κ : ℝ) (bins : List (ℤ × ℤ × ℤ)) (u : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2) +
    posPotential bins |u.im| + negConjPotential κ bins |u.im|)

/-- Conjugate-ray mutual energy `I_conj(ν)`. -/
noncomputable def negConjEnergy (κ : ℝ) (bins : List (ℤ × ℤ × ℤ)) : ℝ :=
  (bins.map fun b =>
    toR b.2.2 * ((1 / (toR b.2.1 - toR b.1)) *
      ∫ y in toR b.1..toR b.2.1, negConjPotential κ bins y)).sum

/-- Full symmetric V-contour logarithmic energy `I(ν)`. -/
noncomputable def negEnergy (κ : ℝ) (bins : List (ℤ × ℤ × ℤ)) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + posEnergy bins + negConjEnergy κ bins)

/-! ### Monotonicity & Closed Form of `U_conj_seg` -/

lemma U_conj_seg_zero {κ a d : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (had : a < d) :
    U_conj_seg κ a d 0 = (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + U_seg a d 0 := by
  unfold U_conj_seg
  have h1k : 0 < 1 + κ ^ 2 := by positivity
  have hda : d - a ≠ 0 := by linarith
  have hrew : ∀ s ∈ uIoc a d, (1 / 2 : ℝ) * Real.log (D_conj κ 0 s) =
      (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + Real.log |0 - s| := by
    intro s hs
    rw [Set.uIoc_of_le (le_of_lt had)] at hs
    have hspos : 0 < s := lt_of_le_of_lt ha hs.1
    unfold D_conj
    have hsq : κ ^ 2 * (0 - s) ^ 2 + (0 + s) ^ 2 = (1 + κ ^ 2) * s ^ 2 := by ring
    rw [hsq, Real.log_mul (ne_of_gt h1k) (sq_pos_of_pos hspos).ne', Real.log_pow]
    push_cast
    rw [zero_sub, abs_neg, Real.log_abs]
    ring
  have heq := intervalIntegral.integral_congr_ae (μ := MeasureTheory.volume) (by
    filter_upwards with s hs; exact hrew s hs)
  rw [heq]
  have hint_log : IntervalIntegrable (fun s : ℝ => Real.log |0 - s|) MeasureTheory.volume a d := by
    have : (fun s : ℝ => Real.log |0 - s|) = fun s => Real.log s := by
      ext s; rw [zero_sub, abs_neg, Real.log_abs]
    rw [this]
    exact intervalIntegral.intervalIntegrable_log'
  rw [intervalIntegral.integral_add intervalIntegrable_const hint_log,
    intervalIntegral.integral_const, smul_eq_mul, mul_add]
  have h1 : (1 / (d - a)) * ((d - a) * ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2))) =
      (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) := by field_simp [hda]
  rw [h1, U_seg_eq_integral had 0]

lemma U_conj_seg_mono {κ a d y₁ y₂ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (ha : 0 ≤ a) (had : a < d) (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    U_conj_seg κ a d y₁ ≤ U_conj_seg κ a d y₂ := by
  unfold U_conj_seg
  have hda : 0 < d - a := by linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hint : ∀ y : ℝ, 0 ≤ y → IntervalIntegrable (fun s => (1 / 2 : ℝ) * Real.log (D_conj κ y s))
      MeasureTheory.volume a d := by
    intro y hy0
    by_cases hyz : y = 0
    · subst hyz
      have hcongr : Set.EqOn (fun s => (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + Real.log s)
          (fun s => (1 / 2 : ℝ) * Real.log (D_conj κ 0 s)) (uIoc a d) := by
        intro s hs
        rw [Set.uIoc_of_le (le_of_lt had)] at hs
        have hspos : 0 < s := lt_of_le_of_lt ha hs.1
        dsimp only
        unfold D_conj
        have hsq : κ ^ 2 * (0 - s) ^ 2 + (0 + s) ^ 2 = (1 + κ ^ 2) * s ^ 2 := by ring
        rw [hsq, Real.log_mul (by positivity) (sq_pos_of_pos hspos).ne', Real.log_pow]
        push_cast; ring
      exact (intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log').congr hcongr
    · apply ContinuousOn.intervalIntegrable
      intro s hs
      rw [Set.uIcc_of_le (le_of_lt had)] at hs
      have hpos : 0 < D_conj κ y s := by
        unfold D_conj
        have : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
        have : 0 < (y + s) ^ 2 := sq_pos_of_pos (by linarith [hs.1])
        nlinarith [sq_nonneg (κ * (y - s))]
      exact (continuousAt_const.mul (ContinuousAt.log (by unfold D_conj; fun_prop) (ne_of_gt hpos))).continuousWithinAt
  rw [intervalIntegral.integral_of_le (le_of_lt had), intervalIntegral.integral_of_le (le_of_lt had)]
  apply MeasureTheory.integral_mono_ae (hint y₁ hy1).1 (hint y₂ (le_trans hy1 hy)).1
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
  have hspos : 0 < s := lt_of_le_of_lt ha hs.1
  have hDpos : 0 < D_conj κ y₁ s := D_conj_pos hy1 hspos
  have hDle : D_conj κ y₁ s ≤ D_conj κ y₂ s :=
    (D_conj_strictMonoOn hκ0 hκ1 hspos).monotoneOn hy1 (le_trans hy1 hy) hy
  linarith [Real.log_le_log hDpos hDle]

lemma negConjPotential_mono {κ : ℝ} {bins : List (ℤ × ℤ × ℤ)} {y₁ y₂ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hy1 : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    negConjPotential κ bins y₁ ≤ negConjPotential κ bins y₂ := by
  induction bins with
  | nil => simp [negConjPotential]
  | cons b tl ih =>
    simp only [negConjPotential, List.map_cons, List.sum_cons]
    have hb := hbins b (by simp)
    have ha : 0 ≤ toR b.1 := div_nonneg (by exact_mod_cast hb.1) (le_of_lt S_pos)
    have had : toR b.1 < toR b.2.1 := div_lt_div_of_pos_right (by exact_mod_cast hb.2.1) S_pos
    have hw : 0 ≤ toR b.2.2 := div_nonneg (by exact_mod_cast hb.2.2) (le_of_lt S_pos)
    have h1 := mul_le_mul_of_nonneg_left (U_conj_seg_mono hκ0 hκ1 ha had hy1 hy) hw
    have h2 := ih (fun b' hb' => hbins b' (by simp [hb']))
    unfold negConjPotential at h2
    linarith

/-- Monotone Riemann lower sum for `∫ y in a..d, f y` split into `n` equal subintervals (`n ≥ 1`). -/
lemma riemann_lower_sum_le_integral {f : ℝ → ℝ} {a d : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (had : a < d) (hn : 0 < n)
    (hmono : MonotoneOn f (Set.Icc a d)) :
    ((Finset.range n).sum fun m => f (a + (d - a) * (m : ℝ) / (n : ℝ))) / (n : ℝ) ≤
      (1 / (d - a)) * ∫ y in a..d, f y := by
  have hda : 0 < d - a := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let pt : ℕ → ℝ := fun m => a + (d - a) * (m : ℝ) / (n : ℝ)
  have hpt_mem : ∀ m ≤ n, pt m ∈ Set.Icc a d := by
    intro m hm
    constructor
    · dsimp only [pt]
      have hnn : 0 ≤ (d - a) * (m : ℝ) / (n : ℝ) := by positivity
      linarith
    · dsimp only [pt]
      have hmR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      have : (d - a) * (m : ℝ) / (n : ℝ) ≤ d - a := by
        rw [div_le_iff₀ hnR]; nlinarith
      linarith
  have hstep : ∀ m ∈ Finset.range n,
      (d - a) / (n : ℝ) * f (pt m) ≤ ∫ y in pt m..pt (m + 1), f y := by
    intro m hm
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hle : pt m ≤ pt (m + 1) := by
      dsimp only [pt]; push_cast
      have : (d - a) * ((m : ℝ) + 1) / (n : ℝ) - (d - a) * (m : ℝ) / (n : ℝ) = (d - a) / (n : ℝ) := by ring
      linarith [div_pos hda hnR]
    have hsub_mono : MonotoneOn f (Set.Icc (pt m) (pt (m + 1))) :=
      hmono.mono (Set.Icc_subset_Icc (hpt_mem m (le_of_lt hm_lt)).1 (hpt_mem (m + 1) hm_lt).2)
    have hint_f : IntervalIntegrable f MeasureTheory.volume (pt m) (pt (m + 1)) := by
      rw [← Set.uIcc_of_le hle] at hsub_mono
      exact hsub_mono.intervalIntegrable
    have hlen : pt (m + 1) - pt m = (d - a) / (n : ℝ) := by
      dsimp only [pt]; push_cast; ring
    have hconst : ∫ _y in pt m..pt (m + 1), f (pt m) = (d - a) / (n : ℝ) * f (pt m) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_f
    intro y hy
    exact hsub_mono ⟨le_refl _, hle⟩ hy hy.1
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ m ∈ Finset.range n, ∫ y in pt m..pt (m + 1), f y = ∫ y in pt 0..pt n, f y := by
    apply intervalIntegral.sum_integral_adjacent_intervals
    intro m hm
    have hm_lt : m < n := hm
    have hle : pt m ≤ pt (m + 1) := by
      dsimp only [pt]; push_cast
      have hdiff : (d - a) * ((m : ℝ) + 1) / (n : ℝ) - (d - a) * (m : ℝ) / (n : ℝ) = (d - a) / (n : ℝ) := by ring
      linarith [div_pos hda hnR]
    have hsub_m : MonotoneOn f (Set.uIcc (pt m) (pt (m + 1))) := by
      rw [Set.uIcc_of_le hle]
      exact hmono.mono (Set.Icc_subset_Icc (hpt_mem m (le_of_lt hm_lt)).1 (hpt_mem (m + 1) hm_lt).2)
    exact hsub_m.intervalIntegrable
  have hpt0 : pt 0 = a := by simp [pt]
  have hptn : pt n = d := by dsimp only [pt]; field_simp [ne_of_gt hnR]; ring
  rw [htel, hpt0, hptn, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / (d - a) by positivity)
  have hlhs : 1 / (d - a) * ((d - a) / (n : ℝ) * ∑ m ∈ Finset.range n, f (pt m)) =
      (∑ m ∈ Finset.range n, f (pt m)) / (n : ℝ) := by
    field_simp [ne_of_gt hda, ne_of_gt hnR]
  linarith

/-! ### Exact Real Formula & Monotonicity of `VR (uRay κ y) - π * y` -/

/-- Exact real expansion of `VR (uRay κ y) - π * y` for `κ > 0, y ≥ 0`,
using `2 * y * arctan(1 / κ) - π * y = -2 * y * arctan(κ)`. -/
private lemma complex_arg_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    Complex.arg w = Real.arctan (w.im / w.re) := by
  rw [Complex.arg_of_re_nonneg (le_of_lt hw)]
  have hnorm : ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
  have hsin : Real.sin (Real.arctan (w.im / w.re)) = w.im / ‖w‖ := by
    rw [Real.sin_arctan, hnorm]
    have h1 : 1 + (w.im / w.re) ^ 2 = (w.re ^ 2 + w.im ^ 2) / w.re ^ 2 := by
      field_simp [ne_of_gt hw]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hw)]
    field_simp [ne_of_gt hw]
  rw [← hsin, Real.arcsin_sin (le_of_lt (Real.neg_pi_div_two_lt_arctan _)) (le_of_lt (Real.arctan_lt_pi_div_two _))]

theorem VR_uRay_sub_pi_mul_eq {κ y : ℝ} (hκ : 0 < κ) (hy : 0 ≤ y) :
    VR (uRay κ y) - Real.pi * y =
      (3 / 4 : ℝ) * Real.log 2 +
      (3 / 2 : ℝ) * (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) -
      3 * y * Real.arctan (y / (1 / 8 + κ * y)) -
      2 * κ * (y * Real.log |y|) -
      κ * y * Real.log (1 + κ ^ 2) -
      2 * y * Real.arctan κ -
      (1 / 2 : ℝ) * (9 / 8 + κ * y) * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) +
      y * Real.arctan (y / (9 / 8 + κ * y)) := by
  have hre_clog : ∀ x t : ℝ, 0 < x →
      (((x : ℂ) + (t : ℂ) * Complex.I) * Complex.log ((x : ℂ) + (t : ℂ) * Complex.I)).re =
        (1 / 2 : ℝ) * x * Real.log (x ^ 2 + t ^ 2) - t * Real.arctan (t / x) := by
    intro x t hx
    set w : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
    have hw_re : w.re = x := by simp [w]
    have hw_im : w.im = t := by simp [w]
    have hw_pos : 0 < w.re := by rw [hw_re]; exact hx
    have hnorm : ‖w‖ = Real.sqrt (x ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hw_re, hw_im]; ring_nf
    have hlog_re : (Complex.log w).re = (1 / 2 : ℝ) * Real.log (x ^ 2 + t ^ 2) := by
      rw [Complex.log_re, hnorm, Real.log_sqrt (by positivity)]; ring
    have hlog_im : (Complex.log w).im = Real.arctan (t / x) := by
      rw [Complex.log_im, complex_arg_of_re_pos hw_pos, hw_re, hw_im]
    rw [Complex.mul_re, hw_re, hw_im, hlog_re, hlog_im]; ring
  have h1 : (3 * uRay κ y * Complex.log (uRay κ y)).re =
      (3 / 2 : ℝ) * (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) -
        3 * y * Real.arctan (y / (1 / 8 + κ * y)) := by
    have h := hre_clog (1 / 8 + κ * y) y (by positivity)
    have heq : (3 * uRay κ y * Complex.log (uRay κ y)).re =
        3 * (uRay κ y * Complex.log (uRay κ y)).re := by
      rw [mul_assoc]; simp [Complex.mul_re]
    rw [heq]
    have hu : uRay κ y = (((1 / 8 + κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I) := rfl
    rw [hu, h]; ring
  have h3 : ((uRay κ y + 1) * Complex.log (uRay κ y + 1)).re =
      (1 / 2 : ℝ) * (9 / 8 + κ * y) * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) -
        y * Real.arctan (y / (9 / 8 + κ * y)) := by
    have hu : uRay κ y + 1 = (((9 / 8 + κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      unfold uRay; push_cast; ring
    rw [hu, hre_clog (9 / 8 + κ * y) y (by positivity)]
  have h2 : (2 * (uRay κ y - (1 / 8 : ℂ)) * Complex.log (uRay κ y - (1 / 8 : ℂ))).re =
      2 * κ * (y * Real.log |y|) + κ * y * Real.log (1 + κ ^ 2) -
        2 * y * (Real.pi / 2 - Real.arctan κ) := by
    have hu : uRay κ y - (1 / 8 : ℂ) = (((κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      unfold uRay; push_cast; ring
    rw [hu]
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have h := hre_clog (κ * y) y (by positivity)
      have heq : (2 * (((κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          Complex.log (((κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re =
          2 * ((((κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            Complex.log (((κ * y : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re := by
        rw [mul_assoc]; simp [Complex.mul_re]
      rw [heq, h]
      have hsq : (κ * y) ^ 2 + y ^ 2 = (1 + κ ^ 2) * y ^ 2 := by ring
      have hdiv : y / (κ * y) = κ⁻¹ := by field_simp [ne_of_gt hypos, ne_of_gt hκ]
      rw [hsq, Real.log_mul (by positivity) (sq_pos_of_pos hypos).ne', Real.log_pow,
        hdiv, Real.arctan_inv_of_pos hκ, abs_of_pos hypos]
      push_cast; ring
  have hc0 : -(1 / 4 : ℝ) * Real.log (1 / 8) = (3 / 4 : ℝ) * Real.log 2 := by
    have : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
    rw [this, Real.log_zpow]; push_cast; ring
  unfold VR
  rw [Complex.sub_re, Complex.sub_re, h1, h2, h3, hc0]
  ring

/-- Helper: `VR (uRay κ y) - π * y` is antitone on `[0.04, ∞)` for `κ ∈ [2/5, 9/20]`. -/
theorem antitoneOn_VR_sub_piy {κ : ℝ} (hκ_lo : (2 / 5 : ℝ) ≤ κ) (hκ_hi : κ ≤ 9 / 20) :
    AntitoneOn (fun y : ℝ => VR (uRay κ y) - Real.pi * y) (Ici (1 / 25 : ℝ)) := by
  have hκ : 0 < κ := by linarith
  let f : ℝ → ℝ := fun y =>
    (3 / 4 : ℝ) * Real.log 2 +
    (3 / 2 : ℝ) * (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) -
    3 * y * Real.arctan (y / (1 / 8 + κ * y)) -
    2 * κ * (y * Real.log y) -
    κ * y * Real.log (1 + κ ^ 2) -
    2 * y * Real.arctan κ -
    (1 / 2 : ℝ) * (9 / 8 + κ * y) * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) +
    y * Real.arctan (y / (9 / 8 + κ * y))
  have hEq : Set.EqOn (fun y => VR (uRay κ y) - Real.pi * y) f (Ici (1 / 25 : ℝ)) := by
    intro y hy
    change (1 / 25 : ℝ) ≤ y at hy
    dsimp only [f]
    rw [VR_uRay_sub_pi_mul_eq hκ (by linarith), abs_of_pos (by linarith)]
  suffices hanti : AntitoneOn f (Ici (1 / 25 : ℝ)) by
    intro y₁ hy₁ y₂ hy₂ hle
    rw [hEq hy₁, hEq hy₂]; exact hanti hy₁ hy₂ hle
  -- Derivative of `(1/2)(a + κ y) log((a + κ y)^2 + y^2) - y arctan(y / (a + κ y))`
  -- is `(1/2) κ log((a + κ y)^2 + y^2) + κ - arctan(y / (a + κ y))`!
  have hderiv_block : ∀ a y : ℝ, 0 < a → 0 < y →
      HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (a + κ * t) * Real.log ((a + κ * t) ^ 2 + t ^ 2) -
          t * Real.arctan (t / (a + κ * t)))
        ((1 / 2 : ℝ) * κ * Real.log ((a + κ * y) ^ 2 + y ^ 2) + κ -
          Real.arctan (y / (a + κ * y))) y := by
    intro a y ha hy
    have hax : 0 < a + κ * y := by positivity
    have hr2 : 0 < (a + κ * y) ^ 2 + y ^ 2 := by positivity
    have hd_x : HasDerivAt (fun t : ℝ => a + κ * t) κ y := by
      simpa using (hasDerivAt_id y |>.const_mul κ).const_add a
    have hd_r2 : HasDerivAt (fun t : ℝ => (a + κ * t) ^ 2 + t ^ 2) (2 * (a + κ * y) * κ + 2 * y) y := by
      have h1 := hd_x.pow 2
      have h2 := hasDerivAt_pow 2 y
      convert h1.add h2 using 1; ring
    have hd_log : HasDerivAt (fun t : ℝ => Real.log ((a + κ * t) ^ 2 + t ^ 2))
        ((2 * (a + κ * y) * κ + 2 * y) / ((a + κ * y) ^ 2 + y ^ 2)) y :=
      hd_r2.log (ne_of_gt hr2)
    have hd_p1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (a + κ * t) * Real.log ((a + κ * t) ^ 2 + t ^ 2))
        ((1 / 2 : ℝ) * κ * Real.log ((a + κ * y) ^ 2 + y ^ 2) +
          (1 / 2 : ℝ) * (a + κ * y) * ((2 * (a + κ * y) * κ + 2 * y) / ((a + κ * y) ^ 2 + y ^ 2))) y := by
      exact (hd_x.const_mul (1 / 2 : ℝ)).mul hd_log
    have hd_q : HasDerivAt (fun t : ℝ => t / (a + κ * t)) (a / (a + κ * y) ^ 2) y := by
      have h := (hasDerivAt_id y).div hd_x (ne_of_gt hax)
      have hfn : (id / fun t => a + κ * t : ℝ → ℝ) = fun t => t / (a + κ * t) := rfl
      rw [hfn] at h
      convert h using 1
      simp only [id_eq]; field_simp [ne_of_gt hax]; ring
    have hd_atan : HasDerivAt (fun t : ℝ => Real.arctan (t / (a + κ * t)))
        ((a / (a + κ * y) ^ 2) / (1 + (y / (a + κ * y)) ^ 2)) y := by
      have hc := (Real.hasDerivAt_arctan (y / (a + κ * y))).comp y hd_q
      have hfn : (Real.arctan ∘ fun t => t / (a + κ * t)) = fun t => Real.arctan (t / (a + κ * t)) := rfl
      rw [hfn] at hc
      convert hc using 1; ring
    have hd_p2 : HasDerivAt (fun t : ℝ => t * Real.arctan (t / (a + κ * t)))
        (Real.arctan (y / (a + κ * y)) +
          y * ((a / (a + κ * y) ^ 2) / (1 + (y / (a + κ * y)) ^ 2))) y := by
      have h := (hasDerivAt_id y).mul hd_atan
      have hfn : (id * fun t => Real.arctan (t / (a + κ * t))) = fun t => t * Real.arctan (t / (a + κ * t)) := rfl
      rw [hfn] at h
      convert h using 1; simp only [id_eq]; ring
    convert hd_p1.sub hd_p2 using 1
    have h1q : 1 + (y / (a + κ * y)) ^ 2 ≠ 0 := by positivity
    field_simp [ne_of_gt hax, ne_of_gt hr2, h1q]
    ring
  have hf_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt f
        ((3 / 2 : ℝ) * κ * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) -
          2 * κ * Real.log y - κ * Real.log (1 + κ ^ 2) -
          (1 / 2 : ℝ) * κ * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) -
          3 * Real.arctan (y / (1 / 8 + κ * y)) - 2 * Real.arctan κ +
          Real.arctan (y / (9 / 8 + κ * y))) y := by
    intro y hy
    have hb1 := (hderiv_block (1 / 8) y (by norm_num) hy).const_mul 3
    have hb2 := hderiv_block (9 / 8) y (by norm_num) hy
    have hd_ylogy : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log y + 1) y := by
      have hm := (hasDerivAt_id y).mul (Real.hasDerivAt_log (ne_of_gt hy))
      have hfn : (id * Real.log : ℝ → ℝ) = fun t => t * Real.log t := rfl
      rw [hfn] at hm
      convert hm using 1; simp only [id_eq]; field_simp [ne_of_gt hy]
    have hd_lin1 : HasDerivAt (fun t : ℝ => κ * t * Real.log (1 + κ ^ 2)) (κ * Real.log (1 + κ ^ 2)) y := by
      have h := (hasDerivAt_id y).const_mul (κ * Real.log (1 + κ ^ 2))
      convert h using 1
      · ext t; simp only [id_eq]; ring
      · ring
    have hd_lin2 : HasDerivAt (fun t : ℝ => 2 * t * Real.arctan κ) (2 * Real.arctan κ) y := by
      have h := (hasDerivAt_id y).const_mul (2 * Real.arctan κ)
      convert h using 1
      · ext t; simp only [id_eq]; ring
      · ring
    have hcomb := (((((hasDerivAt_const y ((3 / 4 : ℝ) * Real.log 2)).add hb1).sub
      (hd_ylogy.const_mul (2 * κ))).sub hd_lin1).sub hd_lin2).sub hb2
    convert hcomb using 1
    · ext t; simp only [Pi.add_apply, Pi.sub_apply, f]; ring
    · ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici (1 / 25 : ℝ))
  · intro y hy
    exact (hf_deriv y (by change (1 / 25 : ℝ) ≤ y at hy; linarith)).continuousAt.continuousWithinAt
  · intro y hy
    have hy' := interior_subset hy
    exact (hf_deriv y (by change (1 / 25 : ℝ) ≤ y at hy'; linarith)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : (1 / 25 : ℝ) ≤ y := interior_subset hy
    have hypos : 0 < y := by linarith
    rw [(hf_deriv y hypos).deriv]
    -- Bound the log part:
    -- (3/2) κ log(r1^2) - 2 κ log y - κ log(1+κ^2) - (1/2) κ log(r2^2)
    -- = κ log(r1^2 / ((1+κ^2) y^2)) + (1/2) κ log(r1^2 / r2^2)
    -- Note r1^2 <= r2^2 so second term <= 0!
    -- And r1^2 / ((1+κ^2) y^2) = ((1/8 + κ y)^2 + y^2) / ((1+κ^2) y^2) <= (1 + 1/(8 y))^2 <= (33/8)^2 = 1089/64!
    have hr1 : 0 < (1 / 8 + κ * y) ^ 2 + y ^ 2 := by positivity
    have hr2 : 0 < (9 / 8 + κ * y) ^ 2 + y ^ 2 := by positivity
    have hr1_le_r2 : (1 / 8 + κ * y) ^ 2 + y ^ 2 ≤ (9 / 8 + κ * y) ^ 2 + y ^ 2 := by nlinarith
    have hlog_r12 : Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) ≤ Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) :=
      Real.log_le_log hr1 hr1_le_r2
    have hratio : (1 / 8 + κ * y) ^ 2 + y ^ 2 ≤ (1089 / 64 : ℝ) * ((1 + κ ^ 2) * y ^ 2) := by
      have h18y : (1 / 8 : ℝ) ≤ (25 / 8 : ℝ) * y := by linarith
      have hsq1 : (1 / 8 + κ * y) ^ 2 + y ^ 2 ≤ ((25 / 8 + κ) ^ 2 + 1) * y ^ 2 := by
        have hlin : 1 / 8 + κ * y ≤ (25 / 8 + κ) * y := by linarith
        have hsq' : (1 / 8 + κ * y) ^ 2 ≤ ((25 / 8 + κ) * y) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        nlinarith
      have hnum : (25 / 8 + κ) ^ 2 + 1 ≤ (1089 / 64 : ℝ) * (1 + κ ^ 2) := by nlinarith
      nlinarith [sq_nonneg y]
    have hlog_ratio : Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) - 2 * Real.log y - Real.log (1 + κ ^ 2) ≤
        Real.log (1089 / 64 : ℝ) := by
      have h1 := Real.log_le_log hr1 hratio
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (sq_pos_of_pos hypos).ne',
        Real.log_pow] at h1
      push_cast at h1; linarith
    have hlog_1089 : Real.log (1089 / 64 : ℝ) ≤ 2.84 := by
      -- (1089/64) = 17.015625 < 17.1 < e^(2.84) since 1089/64 < 2^4 * (17.015625/16)
      have h1 : Real.log (1089 / 64 : ℝ) = Real.log (1089 / 1024 : ℝ) + 4 * Real.log 2 := by
        have h : (1089 / 64 : ℝ) = (1089 / 1024 : ℝ) * (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
      have h2 : Real.log (1089 / 1024 : ℝ) ≤ 1089 / 1024 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h3 : Real.log 2 ≤ toR ivLog2.hi := mem_ivLog2.2
      have h4 : toR ivLog2.hi = 693147300 / 1000000000 := by unfold toR ivLog2 S; norm_num
      linarith
    have hlog_tot : (3 / 2 : ℝ) * κ * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) -
        2 * κ * Real.log y - κ * Real.log (1 + κ ^ 2) -
        (1 / 2 : ℝ) * κ * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) ≤ 1.28 := by
      have h1 : (3 / 2 : ℝ) * κ * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) -
          2 * κ * Real.log y - κ * Real.log (1 + κ ^ 2) -
          (1 / 2 : ℝ) * κ * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) =
          κ * (Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) - 2 * Real.log y - Real.log (1 + κ ^ 2)) +
          (1 / 2 : ℝ) * κ * (Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) - Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2)) := by ring
      rw [h1]
      nlinarith [hlog_ratio, hlog_r12, hlog_1089]
    -- Bound the arctan part:
    -- 3 atan(y/(1/8+κy)) + 2 atan(κ) - atan(y/(9/8+κy)) ≥ 2 atan(y/(1/8+κy)) + 2 atan(κ)
    -- Since y ≥ 1/25 and κ ≤ 9/20, y/(1/8+κy) = 1/(1/(8y)+κ) ≥ 1/(25/8 + 9/20) = 40/143 > 1/4!
    -- And atan(1/4) ≥ 0.244, atan(2/5) ≥ 0.380, wait 2*(0.244 + 0.380) = 1.248 < 1.28!
    -- So use the EXACT bound: y/(1/8+κy) ≥ 40/143 ≥ 0.2797, atan(0.2797) ≥ 0.272, 2*(0.272 + 0.380) = 1.304 > 1.28!!
    have hatan_mono1 : Real.arctan (y / (9 / 8 + κ * y)) ≤ Real.arctan (y / (1 / 8 + κ * y)) := by
      apply Real.arctan_mono
      exact div_le_div_of_nonneg_left (le_of_lt hypos) (by positivity) (by linarith)
    have harg_ge : (279 / 1000 : ℝ) ≤ y / (1 / 8 + κ * y) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hatan_arg : (272 / 1000 : ℝ) ≤ Real.arctan (279 / 1000 : ℝ) := by
      have hb := arctan_small_bounds (t := (279 / 1000 : ℝ)) (by norm_num)
      linarith [hb.1]
    have hatan_y : (272 / 1000 : ℝ) ≤ Real.arctan (y / (1 / 8 + κ * y)) :=
      le_trans hatan_arg (Real.arctan_mono harg_ge)
    have hatan_k : (379 / 1000 : ℝ) ≤ Real.arctan κ := by
      have h1 : Real.arctan (2 / 5 : ℝ) = Real.arctan (1 / 2) + Real.arctan (-(1 / 12 : ℝ)) := by
        rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
      have h2 : (463 / 1000 : ℝ) ≤ Real.arctan (1 / 2) := by
        have h := mem_ivAtanHalf.1
        have : toR ivAtanHalf.lo = 463647300 / 1000000000 := by unfold toR ivAtanHalf S; norm_num
        linarith
      have h3 : -(84 / 1000 : ℝ) ≤ Real.arctan (-(1 / 12 : ℝ)) := by
        have hb := arctan_small_bounds (t := -(1 / 12 : ℝ)) (by norm_num)
        linarith [hb.1]
      exact le_trans (by linarith) (Real.arctan_mono hκ_lo)
    linarith

/-! ### Fast 5-Term `arctan` & Conjugate-Ray Evaluators -/

/-- Fast 5-term `arctan` for `|t| ≤ 1/3` (error `≤ (1/3)^11 / 11 < 6e-7 < 1000 / S`). -/
private lemma arctan_small5_bounds {t : ℝ} (ht : |t| ≤ 1 / 3) :
    (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) - (1 / 1000000 : ℝ) ≤ Real.arctan t ∧
    Real.arctan t ≤
      (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) + (1 / 1000000 : ℝ) := by
  have h7 := arctan_small_bounds ht
  have ht11 : |t ^ 11| ≤ (1 / 3 : ℝ) ^ 11 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht 11
  have ht13 : |t ^ 13| ≤ (1 / 3 : ℝ) ^ 13 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht 13
  have h11 := abs_le.mp ht11
  have h13 := abs_le.mp ht13
  have hnum : (1 / 3 : ℝ) ^ 11 / 11 + (1 / 3 : ℝ) ^ 13 / 13 + (1 / 10000000 : ℝ) ≤ (1 / 1000000 : ℝ) := by
    norm_num
  constructor <;> linarith

def ivAtanSmall5 (T : Iv) : Iv :=
  let T2 := T.mul T
  let T3 := T.mul T2
  let T5 := T3.mul T2
  let T7 := T5.mul T2
  let T9 := T7.mul T2
  let s := (((T.sub (ivDivNatPos T3 3)).add (ivDivNatPos T5 5)).sub
    (ivDivNatPos T7 7)).add (ivDivNatPos T9 9)
  ⟨s.lo - 1000, s.hi + 1000⟩

lemma mem_ivAtanSmall5 {t : ℝ} {T : Iv} (ht : T.Mem t) (habs : |t| ≤ 1 / 3) :
    (ivAtanSmall5 T).Mem (Real.arctan t) := by
  let T2 := T.mul T; let T3 := T.mul T2; let T5 := T3.mul T2; let T7 := T5.mul T2; let T9 := T7.mul T2
  have h2 : T2.Mem (t * t) := Iv.mem_mul ht ht
  have h3 : T3.Mem (t ^ 3) := by convert Iv.mem_mul ht h2 using 1; ring
  have h5 : T5.Mem (t ^ 5) := by convert Iv.mem_mul h3 h2 using 1; ring
  have h7 : T7.Mem (t ^ 7) := by convert Iv.mem_mul h5 h2 using 1; ring
  have h9 : T9.Mem (t ^ 9) := by convert Iv.mem_mul h7 h2 using 1; ring
  have hd3 : (ivDivNatPos T3 3).Mem (t ^ 3 / 3) := by simpa using mem_ivDivNatPos (k := (3 : ℤ)) h3 (by norm_num)
  have hd5 : (ivDivNatPos T5 5).Mem (t ^ 5 / 5) := by simpa using mem_ivDivNatPos (k := (5 : ℤ)) h5 (by norm_num)
  have hd7 : (ivDivNatPos T7 7).Mem (t ^ 7 / 7) := by simpa using mem_ivDivNatPos (k := (7 : ℤ)) h7 (by norm_num)
  have hd9 : (ivDivNatPos T9 9).Mem (t ^ 9 / 9) := by simpa using mem_ivDivNatPos (k := (9 : ℤ)) h9 (by norm_num)
  let s := (((T.sub (ivDivNatPos T3 3)).add (ivDivNatPos T5 5)).sub
    (ivDivNatPos T7 7)).add (ivDivNatPos T9 9)
  have hs : s.Mem (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) :=
    Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub ht hd3) hd5) hd7) hd9
  have hb := arctan_small5_bounds habs
  have h1000 : (1 / 1000000 : ℝ) = toR 1000 := by unfold toR S; norm_num
  change toR (s.lo - 1000) ≤ Real.arctan t ∧ Real.arctan t ≤ toR (s.hi + 1000)
  rw [toR_sub, toR_add]
  constructor <;> linarith [hb.1, hb.2, hs.1, hs.2, h1000]

def ivAtanPt5 (x : ℤ) : Iv :=
  if 3 * x ≤ S then ivAtanSmall5 ⟨x, x⟩
  else if x ≤ S then ivAtanHalf.add (ivAtanSmall5 (Iv.ofRat (2 * x - S) (2 * S + x)))
  else if 3 * S ≤ x then ivPiHalf.sub (ivAtanSmall5 (Iv.ofRat S x))
  else ivPiHalf.sub (ivAtanHalf.add (ivAtanSmall5 (Iv.ofRat (2 * S - x) (2 * x + S))))

lemma mem_ivAtanPt5 {x : ℤ} (hx : 0 ≤ x) : (ivAtanPt5 x).Mem (Real.arctan (toR x)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hSint : (0 : ℤ) < S := S_pos_int
  have hxR : 0 ≤ toR x := div_nonneg (by exact_mod_cast hx) (le_of_lt hS)
  unfold ivAtanPt5
  by_cases h1 : 3 * x ≤ S
  · rw [if_pos h1]
    refine mem_ivAtanSmall5 (t := toR x) (T := ⟨x, x⟩) ⟨le_refl _, le_refl _⟩ ?_
    rw [abs_of_nonneg hxR]; unfold toR; rw [div_le_div_iff₀ hS (by norm_num)]
    have : (3 * x : ℝ) ≤ (S : ℝ) := by exact_mod_cast h1
    linarith
  · rw [if_neg h1]
    by_cases h2 : x ≤ S
    · rw [if_pos h2]
      have h1' : S < 3 * x := lt_of_not_ge h1
      have hden : 0 < 2 * S + x := by linarith
      have hsub : Real.arctan (toR x) = Real.arctan (1 / 2) +
          Real.arctan (((2 * x - S : ℤ) : ℝ) / ((2 * S + x : ℤ) : ℝ)) := by
        have harg : ((2 * x - S : ℤ) : ℝ) / ((2 * S + x : ℤ) : ℝ) =
            (toR x - 1 / 2) / (1 + toR x * (1 / 2)) := by
          unfold toR; push_cast
          have hd : 2 * (S : ℝ) + (x : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hden)
          field_simp [ne_of_gt hS, hd]
        rw [harg]
        have hpos : 0 < 1 + toR x * (1 / 2) := by linarith
        have hprod : (1 / 2 : ℝ) * ((toR x - 1 / 2) / (1 + toR x * (1 / 2))) < 1 := by
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          have : toR x ≤ 1 := by unfold toR; rw [div_le_one hS]; exact_mod_cast h2
          linarith
        rw [Real.arctan_add hprod]; congr 1; field_simp [ne_of_gt hpos]; ring
      rw [hsub]
      apply Iv.mem_add mem_ivAtanHalf
      apply mem_ivAtanSmall5 (Iv.mem_ofRat hden)
      rw [abs_le]
      have hdenR : (0 : ℝ) < ((2 * S + x : ℤ) : ℝ) := by exact_mod_cast hden
      constructor
      · rw [le_div_iff₀ hdenR]; push_cast
        have h' : (S : ℝ) < 3 * (x : ℝ) := by exact_mod_cast h1'
        linarith
      · rw [div_le_iff₀ hdenR]; push_cast
        have h' : (x : ℝ) ≤ (S : ℝ) := by exact_mod_cast h2
        linarith
    · rw [if_neg h2]
      have h2' : S < x := lt_of_not_ge h2
      have hxint : 0 < x := lt_trans hSint h2'
      have hxpos : 0 < toR x := div_pos (by exact_mod_cast hxint) hS
      have hinv_id : Real.arctan (toR x) = Real.pi / 2 - Real.arctan ((S : ℝ) / (x : ℝ)) := by
        have h := Real.arctan_inv_of_pos hxpos
        have hinv : (toR x)⁻¹ = (S : ℝ) / (x : ℝ) := by unfold toR; rw [inv_div]
        rw [hinv] at h; linarith
      by_cases h3 : 3 * S ≤ x
      · rw [if_pos h3, hinv_id]
        apply Iv.mem_sub mem_ivPiHalf
        apply mem_ivAtanSmall5 (Iv.mem_ofRat hxint)
        rw [abs_of_nonneg (div_nonneg (le_of_lt hS) (le_of_lt (by exact_mod_cast hxint)))]
        rw [div_le_div_iff₀ (by exact_mod_cast hxint) (by norm_num)]
        have h' : (3 * S : ℝ) ≤ (x : ℝ) := by exact_mod_cast h3
        linarith
      · rw [if_neg h3, hinv_id]
        have h3' : x < 3 * S := lt_of_not_ge h3
        apply Iv.mem_sub mem_ivPiHalf
        have hden : 0 < 2 * x + S := by linarith
        have hsub : Real.arctan ((S : ℝ) / (x : ℝ)) = Real.arctan (1 / 2) +
            Real.arctan (((2 * S - x : ℤ) : ℝ) / ((2 * x + S : ℤ) : ℝ)) := by
          have harg : ((2 * S - x : ℤ) : ℝ) / ((2 * x + S : ℤ) : ℝ) =
              ((S : ℝ) / (x : ℝ) - 1 / 2) / (1 + ((S : ℝ) / (x : ℝ)) * (1 / 2)) := by
            push_cast
            have hxne : (x : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hxint)
            have hdne : 2 * (x : ℝ) + (S : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hden)
            field_simp [hxne, hdne]
          rw [harg]
          have hpos : 0 < 1 + ((S : ℝ) / (x : ℝ)) * (1 / 2) := by
            have : 0 < (S : ℝ) / (x : ℝ) := div_pos hS (by exact_mod_cast hxint); linarith
          have hprod : (1 / 2 : ℝ) * (((S : ℝ) / (x : ℝ) - 1 / 2) /
              (1 + ((S : ℝ) / (x : ℝ)) * (1 / 2))) < 1 := by
            rw [mul_div_assoc', div_lt_iff₀ hpos]
            have : (S : ℝ) / (x : ℝ) < 1 := by rw [div_lt_one (by exact_mod_cast hxint)]; exact_mod_cast h2'
            linarith
          rw [Real.arctan_add hprod]; congr 1
          have hxne : (x : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hxint)
          have hxRpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxint
          field_simp [ne_of_gt hpos, hxne]
          rw [eq_div_iff (by linarith)]
          ring
        rw [hsub]
        apply Iv.mem_add mem_ivAtanHalf
        apply mem_ivAtanSmall5 (Iv.mem_ofRat hden)
        rw [abs_le]
        have hdenR : (0 : ℝ) < ((2 * x + S : ℤ) : ℝ) := by exact_mod_cast hden
        constructor
        · rw [le_div_iff₀ hdenR]; push_cast
          have h' : (x : ℝ) < 3 * (S : ℝ) := by exact_mod_cast h3'
          linarith
        · rw [div_le_iff₀ hdenR]; push_cast
          have h' : (S : ℝ) < (x : ℝ) := by exact_mod_cast h2'
          linarith

def ivAtanNN5 (I : Iv) : Iv := ⟨(ivAtanPt5 I.lo).lo, (ivAtanPt5 I.hi).hi⟩

lemma mem_ivAtanNN5 {x : ℝ} {I : Iv} (hx : I.Mem x) (h0 : 0 ≤ I.lo) :
    (ivAtanNN5 I).Mem (Real.arctan x) := by
  have hhi : 0 ≤ I.hi := by
    have : toR I.lo ≤ toR I.hi := le_trans hx.1 hx.2
    unfold toR at this
    exact_mod_cast le_trans (show (0 : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast h0)
      ((div_le_div_iff_of_pos_right S_pos).mp this)
  exact ⟨le_trans (mem_ivAtanPt5 h0).1 (Real.arctan_mono hx.1),
    le_trans (Real.arctan_mono hx.2) (mem_ivAtanPt5 hhi).2⟩

def ivLogNN (I : Iv) : Iv × Bool :=
  let (l1, ok1) := ivLogPtChecked I.lo
  let (l2, ok2) := ivLogPtChecked I.hi
  (⟨l1.lo, l2.hi⟩, ok1 && ok2 && decide (0 < I.lo))

lemma mem_ivLogNN {x : ℝ} {I : Iv} (hx : I.Mem x) (hok : (ivLogNN I).2 = true) :
    (ivLogNN I).1.Mem (Real.log x) := by
  unfold ivLogNN at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨ok1, ok2⟩, hpos⟩ := hok
  have hlo_pos : 0 < toR I.lo := div_pos (by exact_mod_cast hpos) S_pos
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hx.1
  exact ⟨le_trans (mem_ivLogPtChecked ok1).1 (Real.log_le_log hlo_pos hx.1),
    le_trans (Real.log_le_log hx_pos hx.2) (mem_ivLogPtChecked ok2).2⟩

def ivGConj (T R : Iv) : Iv × Bool :=
  let t2r2 := (ivMulNonneg T T).add (ivMulNonneg R R)
  let (L, okL) := ivLogNN t2r2
  let p1 := ivDivNatPos (T.mul L) 2
  let q := T.divPos R
  let p3 := R.mul (ivAtanNN5 q)
  ((p1.sub T).add p3, okL && decide (0 ≤ T.lo ∧ 0 < R.lo ∧ 0 ≤ q.lo))

lemma mem_ivGConj {t r : ℝ} {T R : Iv} (ht : T.Mem t) (hr : R.Mem r)
    (hok : (ivGConj T R).2 = true) :
    (ivGConj T R).1.Mem (G_conj t r) := by
  unfold ivGConj at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨okL, hT0, hR0, hq0⟩ := hok
  have ht2 : (ivMulNonneg T T).Mem (t ^ 2) := by rw [sq]; exact mem_ivMulNonneg ht ht hT0 hT0
  have hr2 : (ivMulNonneg R R).Mem (r ^ 2) := by rw [sq]; exact mem_ivMulNonneg hr hr (le_of_lt hR0) (le_of_lt hR0)
  have hL := mem_ivLogNN (Iv.mem_add ht2 hr2) okL
  have hp1 : (ivDivNatPos (T.mul (ivLogNN ((ivMulNonneg T T).add (ivMulNonneg R R))).1) 2).Mem
      ((1 / 2 : ℝ) * t * Real.log (t ^ 2 + r ^ 2)) := by
    have h := mem_ivDivNatPos (k := (2 : ℤ)) (Iv.mem_mul ht hL) (by norm_num)
    convert h using 1; push_cast; ring
  have hq : (T.divPos R).Mem (t / r) := Iv.mem_divPos ht hr hR0
  have hatan : (ivAtanNN5 (T.divPos R)).Mem (Real.arctan (t / r)) := mem_ivAtanNN5 hq hq0
  have hp3 : (R.mul (ivAtanNN5 (T.divPos R))).Mem (r * Real.arctan (t / r)) := Iv.mem_mul hr hatan
  exact Iv.mem_add (Iv.mem_sub hp1 ht) hp3

/-- Computable `U_conj_seg κ (toR a) (toR d) (toR y)` for `y ≥ 0`, given precomputed
`alphaIv` (`(1-κ²)/(1+κ²)`), `betaIv` (`2κ/(1+κ²)`), `log1k2Iv` (`log(1+κ²)`). -/
def ivUConjSeg (alphaIv betaIv log1k2Iv : Iv) (a d y : ℤ) : Iv × Bool :=
  if y = 0 then
    let (u0, ok0) := ivUSeg a d 0
    ((ivDivNatPos log1k2Iv 2).add u0, ok0)
  else
    let ay := ivMulNonneg alphaIv ⟨y, y⟩
    let by_ := ivMulNonneg betaIv ⟨y, y⟩
    let (g1, ok1) := ivGConj ((⟨d, d⟩ : Iv).add ay) by_
    let (g2, ok2) := ivGConj ((⟨a, a⟩ : Iv).add ay) by_
    let res := (ivDivNatPos log1k2Iv 2).add ((g1.sub g2).divPos ⟨d - a, d - a⟩)
    (res, ok1 && ok2 && decide (0 < y ∧ 0 < d - a ∧ 0 ≤ alphaIv.lo ∧ 0 ≤ betaIv.lo))

lemma mem_ivUConjSeg {κ : ℝ} {alphaIv betaIv log1k2Iv : Iv} {a d y : ℤ}
    (hκ : 0 < κ) (ha : 0 ≤ a) (had : a < d) (hy : 0 ≤ y)
    (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hok : (ivUConjSeg alphaIv betaIv log1k2Iv a d y).2 = true) :
    (ivUConjSeg alphaIv betaIv log1k2Iv a d y).1.Mem (U_conj_seg κ (toR a) (toR d) (toR y)) := by
  have haR : 0 ≤ toR a := div_nonneg (by exact_mod_cast ha) (le_of_lt S_pos)
  have hadR : toR a < toR d := div_lt_div_of_pos_right (by exact_mod_cast had) S_pos
  have hlog2 : (ivDivNatPos log1k2Iv 2).Mem ((1 / 2 : ℝ) * Real.log (1 + κ ^ 2)) := by
    have h := mem_ivDivNatPos (k := (2 : ℤ)) hlog (by norm_num)
    convert h using 1; push_cast; ring
  by_cases hy0 : y = 0
  · subst hy0
    have heq : ivUConjSeg alphaIv betaIv log1k2Iv a d 0 =
        ((ivDivNatPos log1k2Iv 2).add (ivUSeg a d 0).1, (ivUSeg a d 0).2) := by
      rw [ivUConjSeg, if_pos rfl]
    rw [heq] at hok ⊢
    rw [toR_zero, U_conj_seg_zero hκ haR hadR]
    have hu := mem_ivUSeg hok
    rw [toR_zero] at hu
    exact Iv.mem_add hlog2 hu
  · have heq : ivUConjSeg alphaIv betaIv log1k2Iv a d y =
        ((ivDivNatPos log1k2Iv 2).add
          (((ivGConj ((⟨d, d⟩ : Iv).add (ivMulNonneg alphaIv ⟨y, y⟩)) (ivMulNonneg betaIv ⟨y, y⟩)).1.sub
            (ivGConj ((⟨a, a⟩ : Iv).add (ivMulNonneg alphaIv ⟨y, y⟩)) (ivMulNonneg betaIv ⟨y, y⟩)).1).divPos
              ⟨d - a, d - a⟩),
         (ivGConj ((⟨d, d⟩ : Iv).add (ivMulNonneg alphaIv ⟨y, y⟩)) (ivMulNonneg betaIv ⟨y, y⟩)).2 &&
         (ivGConj ((⟨a, a⟩ : Iv).add (ivMulNonneg alphaIv ⟨y, y⟩)) (ivMulNonneg betaIv ⟨y, y⟩)).2 &&
         decide (0 < y ∧ 0 < d - a ∧ 0 ≤ alphaIv.lo ∧ 0 ≤ betaIv.lo)) := by
      rw [ivUConjSeg, if_neg hy0]
    rw [heq] at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ok1, ok2⟩, hypos, hda, hα0, hβ0⟩ := hok
    have hyR : 0 < toR y := div_pos (by exact_mod_cast hypos) S_pos
    unfold U_conj_seg
    rw [conjugate_ray_potential_eq hκ hadR hyR]
    have hay := mem_ivMulNonneg hα (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) hα0 (le_of_lt hypos)
    have hby := mem_ivMulNonneg hβ (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) hβ0 (le_of_lt hypos)
    have hg1 := mem_ivGConj (Iv.mem_add (⟨le_refl _, le_refl _⟩ : (⟨d, d⟩ : Iv).Mem (toR d)) hay) hby ok1
    have hg2 := mem_ivGConj (Iv.mem_add (⟨le_refl _, le_refl _⟩ : (⟨a, a⟩ : Iv).Mem (toR a)) hay) hby ok2
    have hden : (⟨d - a, d - a⟩ : Iv).Mem (toR d - toR a) := by
      rw [← toR_sub]; exact ⟨le_refl _, le_refl _⟩
    exact Iv.mem_add hlog2 (Iv.mem_divPos (Iv.mem_sub hg1 hg2) hden hda)

/-- Computable point evaluation of `VR (uRay κ (toR y)) - π * toR y` for `y ≥ 0`. -/
def ivVRSubPiyPt (kIv log1k2Iv atanKIv : Iv) (y : ℤ) : Iv × Bool :=
  let c0 := (Iv.ofRat 3 4).mul ivLog2
  let x := (⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩)
  let r2 := (ivMulNonneg x x).add (ivMulNonneg ⟨y, y⟩ ⟨y, y⟩)
  let (lr2, ok1) := ivLogNN r2
  let t1 := (Iv.ofRat 3 2).mul (x.mul lr2)
  let q1 := (⟨y, y⟩ : Iv).divPos x
  let t2 := (Iv.ofInt 3).mul ((⟨y, y⟩ : Iv).mul (ivAtanNN5 q1))
  let (yly, ok2) := ivXLogX y
  let t3a := ((Iv.ofInt 2).mul kIv).mul yly
  let t3b := kIv.mul ((⟨y, y⟩ : Iv).mul log1k2Iv)
  let t3c := (Iv.ofInt 2).mul ((⟨y, y⟩ : Iv).mul atanKIv)
  let w := (Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨y, y⟩)
  let wr2 := (ivMulNonneg w w).add (ivMulNonneg ⟨y, y⟩ ⟨y, y⟩)
  let (lwr2, ok3) := ivLogNN wr2
  let t4 := ivDivNatPos (w.mul lwr2) 2
  let q2 := (⟨y, y⟩ : Iv).divPos w
  let t5 := (⟨y, y⟩ : Iv).mul (ivAtanNN5 q2)
  let res := ((((((c0.add t1).sub t2).sub t3a).sub t3b).sub t3c).sub t4).add t5
  (res, ok1 && ok2 && ok3 && decide (0 ≤ y ∧ 0 ≤ kIv.lo ∧ 0 < x.lo ∧ 0 ≤ q1.lo ∧ 0 < w.lo ∧ 0 ≤ q2.lo))

lemma mem_ivVRSubPiyPt {κ : ℝ} {kIv log1k2Iv atanKIv : Iv} {y : ℤ}
    (hκ : 0 < κ) (hk : kIv.Mem κ) (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hat : atanKIv.Mem (Real.arctan κ))
    (hok : (ivVRSubPiyPt kIv log1k2Iv atanKIv y).2 = true) :
    (ivVRSubPiyPt kIv log1k2Iv atanKIv y).1.Mem (VR (uRay κ (toR y)) - Real.pi * toR y) := by
  unfold ivVRSubPiyPt at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨ok1, ok2⟩, ok3⟩, hy0, hk0, hx0, hq10, hw0, hq20⟩ := hok
  have hyR : 0 ≤ toR y := div_nonneg (by exact_mod_cast hy0) (le_of_lt S_pos)
  rw [VR_uRay_sub_pi_mul_eq hκ hyR]
  have hc0 : ((Iv.ofRat 3 4).mul ivLog2).Mem ((3 / 4 : ℝ) * Real.log 2) :=
    Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 3) (q := 4) (by norm_num)) mem_ivLog2
  have h18 : (⟨S / 8, S / 8⟩ : Iv).Mem (1 / 8 : ℝ) := by
    have : toR (S / 8) = 1 / 8 := by unfold toR S; norm_num
    exact ⟨le_of_eq this, le_of_eq this.symm⟩
  have hky : (ivMulNonneg kIv ⟨y, y⟩).Mem (κ * toR y) :=
    mem_ivMulNonneg hk ⟨le_refl _, le_refl _⟩ hk0 hy0
  have hx := Iv.mem_add h18 hky
  have hx2 : (ivMulNonneg ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩))
      ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩))).Mem ((1 / 8 + κ * toR y) ^ 2) := by
    rw [sq]; exact mem_ivMulNonneg hx hx (le_of_lt hx0) (le_of_lt hx0)
  have hy2 : (ivMulNonneg ⟨y, y⟩ ⟨y, y⟩).Mem (toR y ^ 2) := by
    rw [sq]; exact mem_ivMulNonneg ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩ hy0 hy0
  have hlr2 := mem_ivLogNN (Iv.mem_add hx2 hy2) ok1
  have ht1 : ((Iv.ofRat 3 2).mul (((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩)).mul
      (ivLogNN ((ivMulNonneg ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩))
        ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩))).add (ivMulNonneg ⟨y, y⟩ ⟨y, y⟩))).1)).Mem
      ((3 / 2 : ℝ) * (1 / 8 + κ * toR y) * Real.log ((1 / 8 + κ * toR y) ^ 2 + toR y ^ 2)) := by
    have h := Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 3) (q := 2) (by norm_num)) (Iv.mem_mul hx hlr2)
    convert h using 1; ring
  have hq1 := Iv.mem_divPos (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) hx hx0
  have ht2 : ((Iv.ofInt 3).mul ((⟨y, y⟩ : Iv).mul
      (ivAtanNN5 ((⟨y, y⟩ : Iv).divPos ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨y, y⟩)))))).Mem
      (3 * toR y * Real.arctan (toR y / (1 / 8 + κ * toR y))) := by
    have h := Iv.mem_mul (by simpa using Iv.mem_ofInt 3) (Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) (mem_ivAtanNN5 hq1 hq10))
    convert h using 1; ring
  have hyly := mem_ivXLogX ok2
  have ht3a : (((Iv.ofInt 2).mul kIv).mul (ivXLogX y).1).Mem (2 * κ * (toR y * Real.log |toR y|)) :=
    Iv.mem_mul (Iv.mem_mul (by simpa using Iv.mem_ofInt 2) hk) hyly
  have ht3b : (kIv.mul ((⟨y, y⟩ : Iv).mul log1k2Iv)).Mem (κ * toR y * Real.log (1 + κ ^ 2)) := by
    have h := Iv.mem_mul hk (Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) hlog); convert h using 1; ring
  have ht3c : ((Iv.ofInt 2).mul ((⟨y, y⟩ : Iv).mul atanKIv)).Mem (2 * toR y * Real.arctan κ) := by
    have h := Iv.mem_mul (by simpa using Iv.mem_ofInt 2) (Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) hat)
    convert h using 1; ring
  have h98 : (Iv.ofRat 9 8).Mem (9 / 8 : ℝ) := by simpa using Iv.mem_ofRat (p := 9) (q := 8) (by norm_num)
  have hw := Iv.mem_add h98 hky
  have hw2 : (ivMulNonneg ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨y, y⟩))
      ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨y, y⟩))).Mem ((9 / 8 + κ * toR y) ^ 2) := by
    rw [sq]; exact mem_ivMulNonneg hw hw (le_of_lt hw0) (le_of_lt hw0)
  have hlwr2 := mem_ivLogNN (Iv.mem_add hw2 hy2) ok3
  have ht4 : (ivDivNatPos (((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨y, y⟩)).mul
      (ivLogNN ((ivMulNonneg ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨y, y⟩))
        ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨y, y⟩))).add (ivMulNonneg ⟨y, y⟩ ⟨y, y⟩))).1) 2).Mem
      ((1 / 2 : ℝ) * (9 / 8 + κ * toR y) * Real.log ((9 / 8 + κ * toR y) ^ 2 + toR y ^ 2)) := by
    have h := mem_ivDivNatPos (k := (2 : ℤ)) (Iv.mem_mul hw hlwr2) (by norm_num)
    convert h using 1; push_cast; ring
  have hq2 := Iv.mem_divPos (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) hw hw0
  have ht5 := Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨y, y⟩ : Iv).Mem (toR y)) (mem_ivAtanNN5 hq2 hq20)
  exact Iv.mem_add (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub (Iv.mem_add hc0 ht1) ht2) ht3a) ht3b) ht3c) ht4) ht5

/-- Upper bound on `VR (uRay κ y) - π * y` for `y ∈ [toR L, toR R]` with `0 ≤ L ≤ R`.
Uses `antitoneOn_VR_sub_piy` when `L ≥ 40000000` (`0.04`), and monotone piece bounds on `[0, 0.04]`. -/
def ivVRSubPiyBoxHi (kIv log1k2Iv atanKIv : Iv) (L R : ℤ) : ℤ × Bool :=
  if 40000000 ≤ L then
    let (v, ok) := ivVRSubPiyPt kIv log1k2Iv atanKIv L
    (v.hi, ok)
  else
    let c0 := (Iv.ofRat 3 4).mul ivLog2
    let xL := (⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨L, L⟩)
    let xR := (⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨R, R⟩)
    let r2R := (ivMulNonneg xR xR).add (ivMulNonneg ⟨R, R⟩ ⟨R, R⟩)
    let (lr2R, ok1) := ivLogNN r2R
    let p1 := Max.max (xL.mul lr2R).hi (xR.mul lr2R).hi
    let t1 := ((Iv.ofRat 3 2).mul ⟨p1, p1⟩).hi
    let q1L := (⟨L, L⟩ : Iv).divPos xL
    let t2 := -((Iv.ofInt 3).mul ((⟨L, L⟩ : Iv).mul (ivAtanNN5 q1L))).lo
    let (rlogr, ok2) := ivXLogX R
    let nyly := -rlogr.lo
    let t3a := (((Iv.ofInt 2).mul kIv).mul ⟨nyly, nyly⟩).hi
    let t3b := -(kIv.mul ((⟨L, L⟩ : Iv).mul log1k2Iv)).lo
    let t3c := -((Iv.ofInt 2).mul ((⟨L, L⟩ : Iv).mul atanKIv)).lo
    let wL := (Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨L, L⟩)
    let wr2L := (ivMulNonneg wL wL).add (ivMulNonneg ⟨L, L⟩ ⟨L, L⟩)
    let (lwr2L, ok3) := ivLogNN wr2L
    let t4 := -(ivDivNatPos (wL.mul lwr2L) 2).lo
    let wR := (Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨R, R⟩)
    let q2R := (⟨R, R⟩ : Iv).divPos wR
    let t5 := ((⟨R, R⟩ : Iv).mul (ivAtanNN5 q2R)).hi
    (c0.hi + t1 + t2 + t3a + t3b + t3c + t4 + t5,
      ok1 && ok2 && ok3 && decide (0 ≤ L ∧ L ≤ R ∧ R ≤ 40000000 ∧ 0 ≤ kIv.lo ∧
        0 < xL.lo ∧ 0 < xR.lo ∧ 0 ≤ q1L.lo ∧ 0 < wL.lo ∧ 0 < wR.lo ∧ 0 ≤ q2R.lo))

private lemma antitoneOn_xlogx_zero_small :
    AntitoneOn (fun x : ℝ => x * Real.log x) (Set.Icc (0 : ℝ) (1 / 25 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact Real.continuous_mul_log.continuousOn
  · intro x hx
    have hx' := interior_subset hx
    have hxpos : 0 < x := by
      have : x ∈ Set.Ioo (0 : ℝ) (1 / 25) := by simpa [interior_Icc] using hx
      exact this.1
    exact ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 25) := by simpa [interior_Icc] using hx
    have hxpos : 0 < x := hx'.1
    have hd : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))
      have hfn : (id * Real.log : ℝ → ℝ) = fun t => t * Real.log t := rfl
      rw [hfn] at hm
      convert hm using 1; simp only [id_eq]; field_simp [ne_of_gt hxpos]
    rw [hd.deriv]
    have hlog : Real.log x ≤ Real.log (1 / 25 : ℝ) := Real.log_le_log hxpos (le_of_lt hx'.2)
    have h25 : Real.log (1 / 25 : ℝ) < -1 := by
      have : (1 / 25 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      calc Real.log (1 / 25 : ℝ) < Real.log (Real.exp (-1)) := Real.log_lt_log (by norm_num) this
        _ = -1 := Real.log_exp (-1)
    linarith

lemma le_ivVRSubPiyBoxHi {κ : ℝ} {kIv log1k2Iv atanKIv : Iv} {L R : ℤ} {y : ℝ}
    (hκ_lo : (2 / 5 : ℝ) ≤ κ) (hκ_hi : κ ≤ 9 / 20)
    (hk : kIv.Mem κ) (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hat : atanKIv.Mem (Real.arctan κ))
    (hLy : toR L ≤ y) (hyR : y ≤ toR R)
    (hok : (ivVRSubPiyBoxHi kIv log1k2Iv atanKIv L R).2 = true) :
    VR (uRay κ y) - Real.pi * y ≤ toR (ivVRSubPiyBoxHi kIv log1k2Iv atanKIv L R).1 := by
  have hκ : 0 < κ := by linarith
  unfold ivVRSubPiyBoxHi at hok ⊢
  by_cases hL4 : 40000000 ≤ L
  · rw [if_pos hL4] at hok ⊢
    have hL25 : (1 / 25 : ℝ) ≤ toR L := by
      unfold toR S; rw [le_div_iff₀ (by norm_num)]
      have : (40000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      linarith
    have hanti := antitoneOn_VR_sub_piy hκ_lo hκ_hi hL25 (le_trans hL25 hLy) hLy
    exact le_trans hanti (mem_ivVRSubPiyPt hκ hk hlog hat hok).2
  · rw [if_neg hL4] at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨ok1, ok2⟩, ok3⟩, hL0, hLR, hR4, hk0, hxL0, hxR0, hq1L0, hwL0, hwR0, hq2R0⟩ := hok
    have hLR_R : 0 ≤ toR L := div_nonneg (by exact_mod_cast hL0) (le_of_lt S_pos)
    have hy0 : 0 ≤ y := le_trans hLR_R hLy
    have hR0 : 0 ≤ R := le_trans hL0 hLR
    have hR25 : toR R ≤ 1 / 25 := by
      unfold toR S; rw [div_le_iff₀ (by norm_num)]
      have : (R : ℝ) ≤ 40000000 := by exact_mod_cast hR4
      linarith
    rw [VR_uRay_sub_pi_mul_eq hκ hy0]
    have h18 : (⟨S / 8, S / 8⟩ : Iv).Mem (1 / 8 : ℝ) := by
      have : toR (S / 8) = 1 / 8 := by unfold toR S; norm_num
      exact ⟨le_of_eq this, le_of_eq this.symm⟩
    have h98 : (Iv.ofRat 9 8).Mem (9 / 8 : ℝ) := by simpa using Iv.mem_ofRat (p := 9) (q := 8) (by norm_num)
    -- Piece c0
    have hc0 : (3 / 4 : ℝ) * Real.log 2 ≤ toR ((Iv.ofRat 3 4).mul ivLog2).hi :=
      (Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 3) (q := 4) (by norm_num)) mem_ivLog2).2
    -- Piece t1: (3/2) * (1/8 + κ y) * log((1/8 + κ y)^2 + y^2)
    have hxL := Iv.mem_add h18 (mem_ivMulNonneg hk (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) hk0 hL0)
    have hxR := Iv.mem_add h18 (mem_ivMulNonneg hk (⟨le_refl _, le_refl _⟩ : (⟨R, R⟩ : Iv).Mem (toR R)) hk0 hR0)
    have hxR2 : (ivMulNonneg ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨R, R⟩))
        ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨R, R⟩))).Mem ((1 / 8 + κ * toR R) ^ 2) := by
      rw [sq]; exact mem_ivMulNonneg hxR hxR (le_of_lt hxR0) (le_of_lt hxR0)
    have hR2 : (ivMulNonneg ⟨R, R⟩ ⟨R, R⟩).Mem (toR R ^ 2) := by
      rw [sq]; exact mem_ivMulNonneg (⟨le_refl _, le_refl _⟩ : (⟨R, R⟩ : Iv).Mem (toR R)) ⟨le_refl _, le_refl _⟩ hR0 hR0
    have hr2R_mem := Iv.mem_add hxR2 hR2
    have hlr2R := mem_ivLogNN hr2R_mem ok1
    have hlog_y_le : Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) ≤ Real.log ((1 / 8 + κ * toR R) ^ 2 + toR R ^ 2) := by
      apply Real.log_le_log (by positivity)
      have h1 : 1 / 8 + κ * y ≤ 1 / 8 + κ * toR R := by nlinarith
      exact add_le_add (pow_le_pow_left₀ (by positivity) h1 2) (pow_le_pow_left₀ hy0 hyR 2)
    set lr2R_iv := (ivLogNN ((ivMulNonneg ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨R, R⟩))
        ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨R, R⟩))).add (ivMulNonneg ⟨R, R⟩ ⟨R, R⟩))).1
    set p1 := Max.max (((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨L, L⟩)).mul lr2R_iv).hi
      (((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨R, R⟩)).mul lr2R_iv).hi
    have ht1 : (3 / 2 : ℝ) * (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) ≤
        toR ((Iv.ofRat 3 2).mul ⟨p1, p1⟩).hi := by
      have hxy : (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) ≤
          Max.max ((1 / 8 + κ * toR L) * Real.log ((1 / 8 + κ * toR R) ^ 2 + toR R ^ 2))
                  ((1 / 8 + κ * toR R) * Real.log ((1 / 8 + κ * toR R) ^ 2 + toR R ^ 2)) := by
        have hstep1 : (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) ≤
            (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * toR R) ^ 2 + toR R ^ 2) :=
          mul_le_mul_of_nonneg_left hlog_y_le (by positivity)
        rcases le_total 0 (Real.log ((1 / 8 + κ * toR R) ^ 2 + toR R ^ 2)) with hl | hl
        · exact le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hl) (le_max_right _ _))
        · exact le_trans hstep1 (le_trans (mul_le_mul_of_nonpos_right (by nlinarith) hl) (le_max_left _ _))
      have hmL := Iv.mem_mul hxL hlr2R
      have hmR := Iv.mem_mul hxR hlr2R
      have hp1_ge : (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2) ≤ toR p1 := by
        refine le_trans hxy (max_le ?_ ?_)
        · exact le_trans hmL.2 (toR_mono (le_max_left _ _))
        · exact le_trans hmR.2 (toR_mono (le_max_right _ _))
      have h32 := Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 3) (q := 2) (by norm_num))
        (⟨le_refl _, le_refl _⟩ : (⟨p1, p1⟩ : Iv).Mem (toR p1))
      calc (3 / 2 : ℝ) * (1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2)
          = (3 / 2 : ℝ) * ((1 / 8 + κ * y) * Real.log ((1 / 8 + κ * y) ^ 2 + y ^ 2)) := by ring
        _ ≤ (3 / 2 : ℝ) * toR p1 := mul_le_mul_of_nonneg_left hp1_ge (by norm_num)
        _ ≤ toR ((Iv.ofRat 3 2).mul ⟨p1, p1⟩).hi := h32.2
    -- Piece t2: -3 y atan(y / (1/8 + κ y)) ≤ -3 L atan(L / (1/8 + κ L))
    have ht2 : -(3 * y * Real.arctan (y / (1 / 8 + κ * y))) ≤
        toR (-((Iv.ofInt 3).mul ((⟨L, L⟩ : Iv).mul (ivAtanNN5 ((⟨L, L⟩ : Iv).divPos ((⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨L, L⟩)))))).lo) := by
      have hq_mono : toR L / (1 / 8 + κ * toR L) ≤ y / (1 / 8 + κ * y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hat_mono : Real.arctan (toR L / (1 / 8 + κ * toR L)) ≤ Real.arctan (y / (1 / 8 + κ * y)) :=
        Real.arctan_mono hq_mono
      have hat_nn : 0 ≤ Real.arctan (toR L / (1 / 8 + κ * toR L)) :=
        Real.arctan_nonneg.mpr (div_nonneg hLR_R (by positivity))
      have hmul_le : 3 * toR L * Real.arctan (toR L / (1 / 8 + κ * toR L)) ≤
          3 * y * Real.arctan (y / (1 / 8 + κ * y)) := by
        have := mul_le_mul hLy hat_mono hat_nn hy0; linarith
      have hm := Iv.mem_mul (by simpa using Iv.mem_ofInt 3)
        (Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L))
          (mem_ivAtanNN5 (Iv.mem_divPos ⟨le_refl _, le_refl _⟩ hxL hxL0) hq1L0))
      rw [toR_neg]; linarith [hm.1]
    -- Piece t3a: -2 κ (y log |y|) ≤ 2 κ * (-(R log R))
    have ht3a : -(2 * κ * (y * Real.log |y|)) ≤
        toR (((Iv.ofInt 2).mul kIv).mul ⟨-(ivXLogX R).1.lo, -(ivXLogX R).1.lo⟩).hi := by
      have hylog : toR R * Real.log (toR R) ≤ y * Real.log y :=
        antitoneOn_xlogx_zero_small ⟨hy0, le_trans hyR hR25⟩ ⟨le_trans hy0 hyR, hR25⟩ hyR
      have habs_y : |y| = y := abs_of_nonneg hy0
      have habs_R : |toR R| = toR R := abs_of_nonneg (le_trans hy0 hyR)
      have hR_mem := mem_ivXLogX ok2
      rw [habs_R] at hR_mem
      have hneg : -(y * Real.log |y|) ≤ toR (-(ivXLogX R).1.lo) := by
        rw [habs_y, toR_neg]; linarith [hR_mem.1]
      have h2k := Iv.mem_mul (by simpa using Iv.mem_ofInt 2) hk
      have hm := Iv.mem_mul h2k (⟨le_refl _, le_refl _⟩ : (⟨-(ivXLogX R).1.lo, -(ivXLogX R).1.lo⟩ : Iv).Mem (toR (-(ivXLogX R).1.lo)))
      have hmul : 2 * κ * (-(y * Real.log |y|)) ≤ (2 * κ) * toR (-(ivXLogX R).1.lo) :=
        mul_le_mul_of_nonneg_left hneg (by positivity)
      linarith [hm.2]
    -- Piece t3b: -κ y log(1 + κ^2) ≤ -κ L log(1 + κ^2)
    have ht3b : -(κ * y * Real.log (1 + κ ^ 2)) ≤ toR (-(kIv.mul ((⟨L, L⟩ : Iv).mul log1k2Iv)).lo) := by
      have hlog_nn : 0 ≤ Real.log (1 + κ ^ 2) := Real.log_nonneg (by nlinarith)
      have hle : κ * toR L * Real.log (1 + κ ^ 2) ≤ κ * y * Real.log (1 + κ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLy (le_of_lt hκ)) hlog_nn
      have hm := Iv.mem_mul hk (Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) hlog)
      rw [toR_neg]; linarith [hm.1]
    -- Piece t3c: -2 y atan κ ≤ -2 L atan κ
    have ht3c : -(2 * y * Real.arctan κ) ≤ toR (-((Iv.ofInt 2).mul ((⟨L, L⟩ : Iv).mul atanKIv)).lo) := by
      have hat_nn : 0 ≤ Real.arctan κ := Real.arctan_nonneg.mpr (le_of_lt hκ)
      have hle : 2 * toR L * Real.arctan κ ≤ 2 * y * Real.arctan κ := by nlinarith
      have hm := Iv.mem_mul (by simpa using Iv.mem_ofInt 2) (Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) hat)
      rw [toR_neg]; linarith [hm.1]
    -- Piece t4: -(1/2) (9/8 + κ y) log((9/8 + κ y)^2 + y^2) ≤ at L
    have hwL := Iv.mem_add h98 (mem_ivMulNonneg hk (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) hk0 hL0)
    have hwL2 : (ivMulNonneg ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨L, L⟩))
        ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨L, L⟩))).Mem ((9 / 8 + κ * toR L) ^ 2) := by
      rw [sq]; exact mem_ivMulNonneg hwL hwL (le_of_lt hwL0) (le_of_lt hwL0)
    have hL2 : (ivMulNonneg ⟨L, L⟩ ⟨L, L⟩).Mem (toR L ^ 2) := by
      rw [sq]; exact mem_ivMulNonneg (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) ⟨le_refl _, le_refl _⟩ hL0 hL0
    have hwr2L_mem := Iv.mem_add hwL2 hL2
    have hlwr2L := mem_ivLogNN hwr2L_mem ok3
    have ht4 : -((1 / 2 : ℝ) * (9 / 8 + κ * y) * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2)) ≤
        toR (-(ivDivNatPos (((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨L, L⟩)).mul (ivLogNN ((ivMulNonneg ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨L, L⟩)) ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨L, L⟩))).add (ivMulNonneg ⟨L, L⟩ ⟨L, L⟩))).1) 2).lo) := by
      have hlogL_nn : 0 ≤ Real.log ((9 / 8 + κ * toR L) ^ 2 + toR L ^ 2) :=
        Real.log_nonneg (by nlinarith)
      have hlog_mono : Real.log ((9 / 8 + κ * toR L) ^ 2 + toR L ^ 2) ≤
          Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) := by
        apply Real.log_le_log (by positivity)
        have h1 : 9 / 8 + κ * toR L ≤ 9 / 8 + κ * y := by nlinarith
        exact add_le_add (pow_le_pow_left₀ (by positivity) h1 2) (pow_le_pow_left₀ hLR_R hLy 2)
      have hle : (9 / 8 + κ * toR L) * Real.log ((9 / 8 + κ * toR L) ^ 2 + toR L ^ 2) ≤
          (9 / 8 + κ * y) * Real.log ((9 / 8 + κ * y) ^ 2 + y ^ 2) :=
        mul_le_mul (by nlinarith) hlog_mono hlogL_nn (by positivity)
      have hm := mem_ivDivNatPos (k := (2 : ℤ)) (Iv.mem_mul hwL hlwr2L) (by norm_num)
      rw [toR_neg]; push_cast at hm; linarith [hm.1]
    -- Piece t5: y atan(y / (9/8 + κ y)) ≤ R atan(R / (9/8 + κ R))
    have hwR := Iv.mem_add h98 (mem_ivMulNonneg hk (⟨le_refl _, le_refl _⟩ : (⟨R, R⟩ : Iv).Mem (toR R)) hk0 hR0)
    have ht5 : y * Real.arctan (y / (9 / 8 + κ * y)) ≤
        toR ((⟨R, R⟩ : Iv).mul (ivAtanNN5 ((⟨R, R⟩ : Iv).divPos ((Iv.ofRat 9 8).add (ivMulNonneg kIv ⟨R, R⟩))))).hi := by
      have hq_mono : y / (9 / 8 + κ * y) ≤ toR R / (9 / 8 + κ * toR R) := by
        have hRnn : 0 ≤ toR R := le_trans hy0 hyR
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hat_mono : Real.arctan (y / (9 / 8 + κ * y)) ≤ Real.arctan (toR R / (9 / 8 + κ * toR R)) :=
        Real.arctan_mono hq_mono
      have hat_nn : 0 ≤ Real.arctan (y / (9 / 8 + κ * y)) :=
        Real.arctan_nonneg.mpr (div_nonneg hy0 (by positivity))
      have hmul_le : y * Real.arctan (y / (9 / 8 + κ * y)) ≤
          toR R * Real.arctan (toR R / (9 / 8 + κ * toR R)) :=
        mul_le_mul hyR hat_mono hat_nn (le_trans hy0 hyR)
      have hm := Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨R, R⟩ : Iv).Mem (toR R))
        (mem_ivAtanNN5 (Iv.mem_divPos ⟨le_refl _, le_refl _⟩ hwR hwR0) hq2R0)
      linarith [hm.2]
    simp only [toR_add]
    linarith

/-! ### Grid Checker & Energy Lower Bound for Negative Regimes -/

def evalNegConjHi (alphaIv betaIv log1k2Iv : Iv) : List (ℤ × ℤ × ℤ) → ℤ → ℤ × Bool
  | [], _ => (0, true)
  | (a, d, w) :: tl, R =>
    let (uc, ok1) := ivUConjSeg alphaIv betaIv log1k2Iv a d R
    let (rest, ok2) := evalNegConjHi alphaIv betaIv log1k2Iv tl R
    (cdiv (w * uc.hi) S + rest, ok1 && ok2)

lemma evalNegConjHi_sound {κ : ℝ} {alphaIv betaIv log1k2Iv : Iv}
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (bins : List (ℤ × ℤ × ℤ)) (R : ℤ) (y : ℝ) (hy0 : 0 ≤ y) (hyR : y ≤ toR R)
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hok : (evalNegConjHi alphaIv betaIv log1k2Iv bins R).2 = true) :
    negConjPotential κ bins y ≤ toR (evalNegConjHi alphaIv betaIv log1k2Iv bins R).1 := by
  have hR0 : 0 ≤ R := by
    have : (0 : ℝ) ≤ toR R := le_trans hy0 hyR
    unfold toR at this
    exact_mod_cast (div_nonneg_iff.mp this).resolve_right (fun h => not_lt_of_ge h.2 S_pos) |>.1
  induction bins with
  | nil => simp [negConjPotential, evalNegConjHi, toR_zero]
  | cons b tl ih =>
    rcases b with ⟨a, d, w⟩
    simp only [negConjPotential, List.map_cons, List.sum_cons, evalNegConjHi, toR_add] at hok ⊢
    have ok1 : (ivUConjSeg alphaIv betaIv log1k2Iv a d R).2 = true := (Bool.and_eq_true _ _ |>.mp hok).1
    have ok2 : (evalNegConjHi alphaIv betaIv log1k2Iv tl R).2 = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have hb := hbins (a, d, w) (by simp)
    have haR : 0 ≤ toR a := div_nonneg (by exact_mod_cast hb.1) (le_of_lt S_pos)
    have hadR : toR a < toR d := div_lt_div_of_pos_right (by exact_mod_cast hb.2.1) S_pos
    have hwR : 0 ≤ toR w := div_nonneg (by exact_mod_cast hb.2.2) (le_of_lt S_pos)
    have huc := mem_ivUConjSeg hκ0 hb.1 hb.2.1 hR0 hα hβ hlog ok1
    have hmono := U_conj_seg_mono hκ0 hκ1 haR hadR hy0 hyR
    have hterm : toR w * U_conj_seg κ (toR a) (toR d) y ≤
        toR (cdiv (w * (ivUConjSeg alphaIv betaIv log1k2Iv a d R).1.hi) S) := by
      have h1 : toR w * U_conj_seg κ (toR a) (toR d) y ≤
          toR w * toR (ivUConjSeg alphaIv betaIv log1k2Iv a d R).1.hi :=
        mul_le_mul_of_nonneg_left (le_trans hmono huc.2) hwR
      have h2 : toR w * toR (ivUConjSeg alphaIv betaIv log1k2Iv a d R).1.hi =
          ((w * (ivUConjSeg alphaIv betaIv log1k2Iv a d R).1.hi : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
        unfold toR; push_cast; ring
      have h3 : ((w * (ivUConjSeg alphaIv betaIv log1k2Iv a d R).1.hi : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
          toR (cdiv (w * (ivUConjSeg alphaIv betaIv log1k2Iv a d R).1.hi) S) := by
        unfold toR; rw [← div_div]
        exact div_le_div_of_nonneg_right (div_le_cdiv S_pos_int) (le_of_lt S_pos)
      linarith
    have htl := ih (fun b' hb' => hbins b' (by simp [hb'])) ok2
    unfold negConjPotential at htl
    linarith

def checkNegStep (bins : List (ℤ × ℤ × ℤ)) (kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ : Iv)
    (M_sup : ℤ) (L R : ℤ) (uL_his : List ℤ) : List ℤ × Bool :=
  let (uR_his, okR) := evalBinsHi bins R
  let U_same_hi := (ivDivNatPos log1k2Iv 2).hi + combinePosUHi bins uL_his uR_his
  let (U_conj_hi, okC) := evalNegConjHi alphaIv betaIv log1k2Iv bins R
  let (vr_pi_hi, okVR) := ivVRSubPiyBoxHi kIv log1k2Iv atanKIv L R
  let xL := (⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨L, L⟩)
  let Q_hi := ((Iv.ofRat 8 5).mul ((⟨vr_pi_hi, vr_pi_hi⟩ : Iv).sub (xL.mul logAbsZ))).hi
  (uR_his, okR && okC && okVR && decide (0 ≤ L ∧ L ≤ R ∧ 0 ≤ kIv.lo ∧ U_same_hi + U_conj_hi + Q_hi ≤ M_sup))

def checkNegGridAux (bins : List (ℤ × ℤ × ℤ)) (kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ : Iv)
    (M_sup : ℤ) : ℤ → List ℤ → List ℤ → Bool
  | _, _, [] => true
  | L, uL_his, R :: rest =>
    let (uR_his, ok) := checkNegStep bins kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ M_sup L R uL_his
    ok && checkNegGridAux bins kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ M_sup R uR_his rest

def checkNegGrid (bins : List (ℤ × ℤ × ℤ)) (kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ : Iv)
    (M_sup : ℤ) : List ℤ → Bool
  | [] => false
  | L0 :: rest =>
    let (u0_his, ok0) := evalBinsHi bins L0
    ok0 && decide (rest ≠ []) &&
      checkNegGridAux bins kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ M_sup L0 u0_his rest

lemma checkNegGridAux_sound {κ : ℝ} {z : ℤ} {bins : List (ℤ × ℤ × ℤ)}
    {kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ : Iv} {M_sup : ℤ}
    (hz1 : 1 ≤ |z|) (hκ_lo : (2 / 5 : ℝ) ≤ κ) (hκ_hi : κ ≤ 9 / 20)
    (hk : kIv.Mem κ) (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hat : atanKIv.Mem (Real.arctan κ))
    (hlogz : logAbsZ.Mem (Real.log |(z : ℝ)|))
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2) :
    ∀ (pts : List ℤ) (L : ℤ) (uL_his : List ℤ),
      pts ≠ [] → 0 ≤ L → ∀ (hlenL : uL_his.length = bins.length),
      (∀ i (hi : i < bins.length),
        U_seg (toR bins[i].1) (toR bins[i].2.1) (toR L) ≤ toR (uL_his[i]'(hlenL ▸ hi))) →
      checkNegGridAux bins kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ M_sup L uL_his pts = true →
      ∀ y : ℝ, toR L ≤ y → y ≤ toR (pts.getLastD L) →
        2 * negPotential κ bins (uRay κ y) + Q_minus z κ (uRay κ y) ≤ toR M_sup := by
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  intro pts
  induction pts with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons R rest ih =>
    intro L uL_his _ hL0 hlenL hL hok y hLy hyLast
    simp only [checkNegGridAux, Bool.and_eq_true] at hok
    obtain ⟨hokStep, hokRest⟩ := hok
    unfold checkNegStep at hokStep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokStep
    obtain ⟨⟨⟨okR, okC⟩, okVR⟩, _, hLR, hk0, hbound⟩ := hokStep
    have hR_eval := evalBinsHi_sound bins R okR
    by_cases hyR : y ≤ toR R
    · have hy0 : 0 ≤ y := le_trans (div_nonneg (by exact_mod_cast hL0) (le_of_lt S_pos)) hLy
      have hU_same := combinePosUHi_sound bins uL_his (evalBinsHi bins R).1 L R y hLy hyR
        (fun b hb => ⟨(hbins b hb).2.1, (hbins b hb).2.2⟩) hlenL (evalBinsHi_length bins R) hL hR_eval
      have hU_conj := evalNegConjHi_sound hκ0 hκ1 hα hβ hlog bins R y hy0 hyR hbins okC
      have hlog2 : (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) ≤ toR (ivDivNatPos log1k2Iv 2).hi := by
        have h := mem_ivDivNatPos (k := (2 : ℤ)) hlog (by norm_num)
        have : (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) = Real.log (1 + κ ^ 2) / ((2 : ℤ) : ℝ) := by push_cast; ring
        rw [this]; exact h.2
      have h2U : 2 * negPotential κ bins (uRay κ y) ≤
          toR ((ivDivNatPos log1k2Iv 2).hi + combinePosUHi bins uL_his (evalBinsHi bins R).1) +
            toR (evalNegConjHi alphaIv betaIv log1k2Iv bins R).1 := by
        unfold negPotential
        rw [uRay_im, abs_of_nonneg hy0, toR_add]
        linarith
      have hVR := le_ivVRSubPiyBoxHi hκ_lo hκ_hi hk hlog hat hLy hyR okVR
      have h18 : (⟨S / 8, S / 8⟩ : Iv).Mem (1 / 8 : ℝ) := by
        have : toR (S / 8) = 1 / 8 := by unfold toR S; norm_num
        exact ⟨le_of_eq this, le_of_eq this.symm⟩
      have hxL := Iv.mem_add h18 (mem_ivMulNonneg hk (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) hk0 hL0)
      have hlogz_nn : 0 ≤ Real.log |(z : ℝ)| := Real.log_nonneg (by exact_mod_cast hz1)
      have hxL_le : (1 / 8 + κ * toR L) * Real.log |(z : ℝ)| ≤ (1 / 8 + κ * y) * Real.log |(z : ℝ)| :=
        mul_le_mul_of_nonneg_right (by nlinarith) hlogz_nn
      have hmul_z := Iv.mem_mul hxL hlogz
      set vr_hi := (ivVRSubPiyBoxHi kIv log1k2Iv atanKIv L R).1
      set xL_iv := (⟨S / 8, S / 8⟩ : Iv).add (ivMulNonneg kIv ⟨L, L⟩)
      have hsub_le : VR (uRay κ y) - (1 / 8 + κ * y) * Real.log |(z : ℝ)| - Real.pi * y ≤
          toR ((⟨vr_hi, vr_hi⟩ : Iv).sub (xL_iv.mul logAbsZ)).hi := by
        simp only [Iv.sub, toR_sub]; linarith [hVR, hxL_le, hmul_z.1]
      have hQ_le : Q_minus z κ (uRay κ y) ≤
          toR ((Iv.ofRat 8 5).mul ((⟨vr_hi, vr_hi⟩ : Iv).sub (xL_iv.mul logAbsZ))).hi := by
        unfold Q_minus
        rw [uRay_re, uRay_im, abs_of_nonneg hy0]
        set D := (⟨vr_hi, vr_hi⟩ : Iv).sub (xL_iv.mul logAbsZ)
        have hD_hi : D.Mem (toR D.hi) := ⟨by
          have h1 : toR (xL_iv.mul logAbsZ).lo ≤ toR (xL_iv.mul logAbsZ).hi := le_trans hmul_z.1 hmul_z.2
          simp only [D, Iv.sub, toR_sub]; linarith, le_refl _⟩
        have h85 := Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 8) (q := 5) (by norm_num)) hD_hi
        have : (8 / 5 : ℝ) * (VR (uRay κ y) - (1 / 8 + κ * y) * Real.log |(z : ℝ)| - Real.pi * y) ≤
            (8 / 5 : ℝ) * toR D.hi := mul_le_mul_of_nonneg_left hsub_le (by norm_num)
        exact le_trans this h85.2
      have htot := toR_mono hbound
      simp only [toR_add] at htot h2U
      linarith
    · cases rest with
      | nil =>
        simp only [List.getLastD_cons, List.getLastD_nil] at hyLast
        exact absurd hyLast hyR
      | cons R2 rest2 =>
        have hRy : toR R ≤ y := le_of_not_ge hyR
        have hlast_eq : (R2 :: rest2).getLastD R = (R :: R2 :: rest2).getLastD L := by
          change (R2 :: rest2).getLastD R = (R2 :: rest2).getLastD L
          exact getLastD_cons_ignore R2 rest2 R L
        exact ih R (evalBinsHi bins R).1 (List.cons_ne_nil _ _) (le_trans hL0 hLR)
          (evalBinsHi_length bins R) hR_eval hokRest y hRy (by rwa [hlast_eq])

lemma checkNegGrid_on_Icc {κ : ℝ} {z : ℤ} {bins : List (ℤ × ℤ × ℤ)} {pts : List ℤ}
    {kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ : Iv} {L0 R0 M_sup : ℤ}
    (hz1 : 1 ≤ |z|) (hL0 : 0 ≤ L0) (hκ_lo : (2 / 5 : ℝ) ≤ κ) (hκ_hi : κ ≤ 9 / 20)
    (hk : kIv.Mem κ) (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hat : atanKIv.Mem (Real.arctan κ))
    (hlogz : logAbsZ.Mem (Real.log |(z : ℝ)|))
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hhead : pts.head? = some L0) (hlast : pts.getLastD 0 = R0)
    (hok : checkNegGrid bins kIv alphaIv betaIv log1k2Iv atanKIv logAbsZ M_sup pts = true) :
    ∀ y : ℝ, toR L0 ≤ y → y ≤ toR R0 →
      2 * negPotential κ bins (uRay κ y) + Q_minus z κ (uRay κ y) ≤ toR M_sup := by
  cases pts with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [checkNegGrid, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ok0, hne⟩, hokAux⟩ := hok
    have hR0 : rest.getLastD a = R0 := by
      cases rest with
      | nil => exact absurd rfl hne
      | cons r rs =>
        have h1 : (r :: rs).getLastD a = (a :: r :: rs).getLastD 0 := by
          change (r :: rs).getLastD a = (r :: rs).getLastD 0
          exact getLastD_cons_ignore r rs a 0
        rw [h1, hlast]
    intro y hyL hyR
    exact checkNegGridAux_sound hz1 hκ_lo hκ_hi hk hα hβ hlog hat hlogz hbins
      rest a (evalBinsHi bins a).1 hne hL0 (evalBinsHi_length bins a)
      (evalBinsHi_sound bins a ok0) hokAux y hyL (by rwa [hR0])

/-! ### Computable Lower Bound on `negConjEnergy` via Riemann Lower Sums -/

def evalNegConjLo (alphaIv betaIv log1k2Iv : Iv) : List (ℤ × ℤ × ℤ) → ℤ → ℤ × Bool
  | [], _ => (0, true)
  | (a, d, w) :: tl, y0 =>
    let (uc, ok1) := ivUConjSeg alphaIv betaIv log1k2Iv a d y0
    let (rest, ok2) := evalNegConjLo alphaIv betaIv log1k2Iv tl y0
    (fdiv (w * uc.lo) S + rest, ok1 && ok2)

lemma evalNegConjLo_sound {κ : ℝ} {alphaIv betaIv log1k2Iv : Iv}
    (hκ0 : 0 < κ) (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (bins : List (ℤ × ℤ × ℤ)) (y0 : ℤ) (hy0 : 0 ≤ y0)
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hok : (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).2 = true) :
    toR (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).1 ≤ negConjPotential κ bins (toR y0) := by
  induction bins with
  | nil => simp [negConjPotential, evalNegConjLo, toR_zero]
  | cons b tl ih =>
    rcases b with ⟨a, d, w⟩
    simp only [negConjPotential, List.map_cons, List.sum_cons, evalNegConjLo, toR_add] at hok ⊢
    have ok1 : (ivUConjSeg alphaIv betaIv log1k2Iv a d y0).2 = true := (Bool.and_eq_true _ _ |>.mp hok).1
    have ok2 : (evalNegConjLo alphaIv betaIv log1k2Iv tl y0).2 = true := (Bool.and_eq_true _ _ |>.mp hok).2
    have hb := hbins (a, d, w) (by simp)
    have hwR : 0 ≤ toR w := div_nonneg (by exact_mod_cast hb.2.2) (le_of_lt S_pos)
    have huc := mem_ivUConjSeg hκ0 hb.1 hb.2.1 hy0 hα hβ hlog ok1
    have hterm : toR (fdiv (w * (ivUConjSeg alphaIv betaIv log1k2Iv a d y0).1.lo) S) ≤
        toR w * U_conj_seg κ (toR a) (toR d) (toR y0) := by
      have h1 : toR (fdiv (w * (ivUConjSeg alphaIv betaIv log1k2Iv a d y0).1.lo) S) ≤
          ((w * (ivUConjSeg alphaIv betaIv log1k2Iv a d y0).1.lo : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
        unfold toR; rw [← div_div]
        exact div_le_div_of_nonneg_right (fdiv_le_div S_pos_int) (le_of_lt S_pos)
      have h2 : ((w * (ivUConjSeg alphaIv betaIv log1k2Iv a d y0).1.lo : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) =
          toR w * toR (ivUConjSeg alphaIv betaIv log1k2Iv a d y0).1.lo := by
        unfold toR; push_cast; ring
      have h3 := mul_le_mul_of_nonneg_left huc.1 hwR
      linarith
    have htl := ih (fun b' hb' => hbins b' (by simp [hb'])) ok2
    unfold negConjPotential at htl
    linarith

def ivNegConjEnergyBinLo (alphaIv betaIv log1k2Iv : Iv) (bins : List (ℤ × ℤ × ℤ))
    (b : ℤ × ℤ × ℤ) (n_sub : ℕ) : ℤ × Bool :=
  let (a1, d1, w1) := b
  let rec go : ℕ → ℤ × Bool
    | 0 => (0, true)
    | m + 1 =>
      let y0 := a1 + fdiv ((d1 - a1) * (m : ℤ)) (n_sub : ℤ)
      let (u_lo, ok1) := evalNegConjLo alphaIv betaIv log1k2Iv bins y0
      let (rest, ok2) := go m
      (fdiv (w1 * u_lo) ((n_sub : ℤ) * S) + rest, ok1 && ok2)
  go n_sub

def ivNegConjEnergyLo (alphaIv betaIv log1k2Iv : Iv) (bins : List (ℤ × ℤ × ℤ))
    (n_sub : ℕ) : ℤ × Bool :=
  let rec go : List (ℤ × ℤ × ℤ) → ℤ × Bool
    | [] => (0, true)
    | b :: tl =>
      let (v1, ok1) := ivNegConjEnergyBinLo alphaIv betaIv log1k2Iv bins b n_sub
      let (v2, ok2) := go tl
      (v1 + v2, ok1 && ok2)
  go bins

lemma ivNegConjEnergyLo_sound {κ : ℝ} {alphaIv betaIv log1k2Iv : Iv}
    {bins : List (ℤ × ℤ × ℤ)} {n_sub : ℕ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hn : 0 < n_sub)
    (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hok : (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).2 = true) :
    toR (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).1 ≤ negConjEnergy κ bins := by
  have hmono : MonotoneOn (negConjPotential κ bins) (Ici (0 : ℝ)) :=
    fun y₁ hy₁ y₂ _ hle => negConjPotential_mono hκ0 hκ1 hbins hy₁ hle
  have hbin : ∀ b ∈ bins,
      (ivNegConjEnergyBinLo alphaIv betaIv log1k2Iv bins b n_sub).2 = true →
      toR (ivNegConjEnergyBinLo alphaIv betaIv log1k2Iv bins b n_sub).1 ≤
        toR b.2.2 * ((1 / (toR b.2.1 - toR b.1)) *
          ∫ y in toR b.1..toR b.2.1, negConjPotential κ bins y) := by
    intro b hb hokb
    rcases b with ⟨a1, d1, w1⟩
    obtain ⟨ha1, had1, hw1⟩ := hbins (a1, d1, w1) hb
    have ha1R : 0 ≤ toR a1 := div_nonneg (by exact_mod_cast ha1) (le_of_lt S_pos)
    have had1R : toR a1 < toR d1 := div_lt_div_of_pos_right (by exact_mod_cast had1) S_pos
    have hw1R : 0 ≤ toR w1 := div_nonneg (by exact_mod_cast hw1) (le_of_lt S_pos)
    have hnZ : (0 : ℤ) < (n_sub : ℤ) := by exact_mod_cast hn
    have hnR : (0 : ℝ) < (n_sub : ℝ) := by exact_mod_cast hn
    have hgo : ∀ k : ℕ,
        (ivNegConjEnergyBinLo.go alphaIv betaIv log1k2Iv bins n_sub a1 d1 w1 k).2 = true →
        toR (ivNegConjEnergyBinLo.go alphaIv betaIv log1k2Iv bins n_sub a1 d1 w1 k).1 ≤
          (toR w1 / (n_sub : ℝ)) *
            (Finset.range k).sum fun m =>
              negConjPotential κ bins (toR a1 + (toR d1 - toR a1) * (m : ℝ) / (n_sub : ℝ)) := by
      intro k
      induction k with
      | zero => intro _; simp [ivNegConjEnergyBinLo.go, toR_zero]
      | succ m ih =>
        intro hokm
        simp only [ivNegConjEnergyBinLo.go, Bool.and_eq_true, Finset.sum_range_succ, toR_add] at hokm ⊢
        obtain ⟨ok1, ok2⟩ := hokm
        set y0 : ℤ := a1 + fdiv ((d1 - a1) * (m : ℤ)) (n_sub : ℤ)
        have hy0_nn : 0 ≤ y0 := by
          have h1 : 0 ≤ fdiv ((d1 - a1) * (m : ℤ)) (n_sub : ℤ) :=
            Int.ediv_nonneg (mul_nonneg (by linarith) (Int.natCast_nonneg m)) (le_of_lt hnZ)
          linarith
        have hy0_le : toR y0 ≤ toR a1 + (toR d1 - toR a1) * (m : ℝ) / (n_sub : ℝ) := by
          dsimp only [y0]
          rw [toR_add]
          have hf := fdiv_le_div (a := (d1 - a1) * (m : ℤ)) hnZ
          have h1 : toR (fdiv ((d1 - a1) * (m : ℤ)) (n_sub : ℤ)) ≤
              (((d1 - a1) * (m : ℤ) : ℤ) : ℝ) / ((n_sub : ℝ) * (S : ℝ)) := by
            unfold toR; rw [← div_div]
            exact div_le_div_of_nonneg_right hf (le_of_lt S_pos)
          have h2 : (((d1 - a1) * (m : ℤ) : ℤ) : ℝ) / ((n_sub : ℝ) * (S : ℝ)) =
              (toR d1 - toR a1) * (m : ℝ) / (n_sub : ℝ) := by
            unfold toR; push_cast; field_simp [ne_of_gt S_pos, ne_of_gt hnR]
          linarith
        have hu_lo := evalNegConjLo_sound hκ0 hα hβ hlog bins y0 hy0_nn hbins ok1
        have hu_mono := negConjPotential_mono hκ0 hκ1 hbins
          (div_nonneg (by exact_mod_cast hy0_nn) (le_of_lt S_pos)) hy0_le
        have hterm : toR (fdiv (w1 * (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).1) ((n_sub : ℤ) * S)) ≤
            (toR w1 / (n_sub : ℝ)) *
              negConjPotential κ bins (toR a1 + (toR d1 - toR a1) * (m : ℝ) / (n_sub : ℝ)) := by
          have hden : (0 : ℤ) < (n_sub : ℤ) * S := mul_pos hnZ S_pos_int
          have h1 : toR (fdiv (w1 * (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).1) ((n_sub : ℤ) * S)) ≤
              ((w1 * (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).1 : ℤ) : ℝ) /
                (((n_sub : ℤ) * S : ℤ) * (S : ℝ)) := by
            unfold toR; rw [← div_div]
            exact div_le_div_of_nonneg_right (fdiv_le_div hden) (le_of_lt S_pos)
          have h2 : ((w1 * (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).1 : ℤ) : ℝ) /
              (((n_sub : ℤ) * S : ℤ) * (S : ℝ)) =
              (toR w1 / (n_sub : ℝ)) * toR (evalNegConjLo alphaIv betaIv log1k2Iv bins y0).1 := by
            unfold toR; push_cast; field_simp [ne_of_gt S_pos, ne_of_gt hnR]
          have h3 := mul_le_mul_of_nonneg_left (le_trans hu_lo hu_mono) (div_nonneg hw1R (le_of_lt hnR))
          linarith
        have hrest := ih ok2
        linarith
    have hrie := riemann_lower_sum_le_integral ha1R had1R hn (hmono.mono (fun _ hy => le_trans ha1R hy.1))
    have hmul := mul_le_mul_of_nonneg_left hrie hw1R
    have hstep := hgo n_sub hokb
    have heq : (toR w1 / (n_sub : ℝ)) * (Finset.range n_sub).sum (fun m =>
        negConjPotential κ bins (toR a1 + (toR d1 - toR a1) * (m : ℝ) / (n_sub : ℝ))) =
        toR w1 * (((Finset.range n_sub).sum fun m =>
          negConjPotential κ bins (toR a1 + (toR d1 - toR a1) * (m : ℝ) / (n_sub : ℝ))) / (n_sub : ℝ)) := by
      ring
    exact le_trans hstep (by rw [heq]; exact hmul)
  -- Induct over the list of bins in ivNegConjEnergyLo.go
  suffices hlist : ∀ l : List (ℤ × ℤ × ℤ), (∀ b ∈ l, b ∈ bins) →
      (ivNegConjEnergyLo.go alphaIv betaIv log1k2Iv bins n_sub l).2 = true →
      toR (ivNegConjEnergyLo.go alphaIv betaIv log1k2Iv bins n_sub l).1 ≤
        (l.map fun b => toR b.2.2 * ((1 / (toR b.2.1 - toR b.1)) *
          ∫ y in toR b.1..toR b.2.1, negConjPotential κ bins y)).sum by
    exact hlist bins (fun _ h => h) hok
  intro l
  induction l with
  | nil => intro _ _; simp [ivNegConjEnergyLo.go, toR_zero]
  | cons b tl ih =>
    intro hsub hokl
    simp only [ivNegConjEnergyLo.go, Bool.and_eq_true, List.map_cons, List.sum_cons, toR_add] at hokl ⊢
    linarith [hbin b (hsub b (by simp)) hokl.1, ih (fun b' hb' => hsub b' (by simp [hb'])) hokl.2]

/-! ### Tail Bound for `y ≥ 6` & Master Finalizer -/

/-- For `y ≥ 6`, `κ ∈ (0, 1/2]`, and bins in `[0, 1]` with `∑ w = S`,
`negPotential κ bins (uRay κ y) ≤ Real.log (2 * y)`. -/
lemma negPotential_le_log_two_mul_of_ge_six {κ : ℝ} {bins : List (ℤ × ℤ × ℤ)} {y : ℝ}
    (hκ0 : 0 < κ) (hκhalf : κ ≤ 1 / 2)
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ S ∧ 0 ≤ b.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) (hy6 : 6 ≤ y) :
    negPotential κ bins (uRay κ y) ≤ Real.log (2 * y) := by
  have hy0 : 0 ≤ y := by linarith
  have h1k2 : 1 + κ ^ 2 ≤ 5 / 4 := by nlinarith
  have hsumR : (bins.map fun b => toR b.2.2).sum = 1 := by
    have hmap : ∀ l : List (ℤ × ℤ × ℤ), (l.map fun b => toR b.2.2).sum = toR (l.map (·.2.2)).sum := by
      intro l; induction l with
      | nil => simp [toR_zero]
      | cons b tl ih => simp [ih, toR_add]
    rw [hmap, hsum, toR_S]
  have hlist_le : ∀ (f : ℤ × ℤ × ℤ → ℝ) (B : ℝ),
      (∀ b ∈ bins, f b ≤ B) → (bins.map fun b => toR b.2.2 * f b).sum ≤ B := by
    intro f B hf
    have h1 : ∀ l : List (ℤ × ℤ × ℤ), (∀ b ∈ l, 0 ≤ b.2.2 ∧ f b ≤ B) →
        (l.map fun b => toR b.2.2 * f b).sum ≤ (l.map fun b => toR b.2.2).sum * B := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons]
        have hb := h b (by simp)
        have hw : 0 ≤ toR b.2.2 := div_nonneg (by exact_mod_cast hb.1) (le_of_lt S_pos)
        have := mul_le_mul_of_nonneg_left hb.2 hw
        have := ih (fun b' hb' => h b' (by simp [hb']))
        linarith
    have := h1 bins (fun b hb => ⟨(hbins b hb).2.2.2, hf b hb⟩)
    rwa [hsumR, one_mul] at this
  have hsame : (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) + posPotential bins y ≤ Real.log (2 * y) := by
    have hpos : posPotential bins y ≤ Real.log y := by
      apply hlist_le (fun b => U_seg (toR b.1) (toR b.2.1) y) (Real.log y)
      intro b hb
      obtain ⟨ha0, had, hd1, _⟩ := hbins b hb
      have hadR : toR b.1 < toR b.2.1 := div_lt_div_of_pos_right (by exact_mod_cast had) S_pos
      have haR : 0 ≤ toR b.1 := div_nonneg (by exact_mod_cast ha0) (le_of_lt S_pos)
      have hdR : toR b.2.1 ≤ 1 := by
        unfold toR; rw [div_le_one S_pos]; exact_mod_cast hd1
      rw [← U_seg_eq_integral hadR y]
      have hlen : 0 < toR b.2.1 - toR b.1 := by linarith
      have hint : ∫ v in toR b.1..toR b.2.1, Real.log |y - v| ≤ ∫ _v in toR b.1..toR b.2.1, Real.log y := by
        apply intervalIntegral.integral_mono_on (le_of_lt hadR)
        · apply ContinuousOn.intervalIntegrable
          intro v hv; rw [Set.uIcc_of_le (le_of_lt hadR)] at hv
          have hpos : 0 < y - v := by linarith [hv.2]
          have habs : 0 < |y - v| := by rw [abs_of_pos hpos]; exact hpos
          exact ((continuous_const.sub continuous_id).abs.continuousAt.log (ne_of_gt habs)).continuousWithinAt
        · exact intervalIntegrable_const
        · intro v hv
          have hpos : 0 < y - v := by linarith [hv.2]
          rw [abs_of_pos hpos]; exact Real.log_le_log hpos (by linarith [hv.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      rw [one_div, inv_mul_le_iff₀ hlen]; linarith
    have hlog2 : (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) ≤ Real.log 2 := by
      have h1 : Real.log (1 + κ ^ 2) ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; ring
      linarith
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hconj : negConjPotential κ bins y ≤ Real.log (2 * y) := by
    apply hlist_le (fun b => U_conj_seg κ (toR b.1) (toR b.2.1) y) (Real.log (2 * y))
    intro b hb
    obtain ⟨ha0, had, hd1, _⟩ := hbins b hb
    have hadR : toR b.1 < toR b.2.1 := div_lt_div_of_pos_right (by exact_mod_cast had) S_pos
    have haR : 0 ≤ toR b.1 := div_nonneg (by exact_mod_cast ha0) (le_of_lt S_pos)
    have hdR : toR b.2.1 ≤ 1 := by
      unfold toR; rw [div_le_one S_pos]; exact_mod_cast hd1
    unfold U_conj_seg
    have hlen : 0 < toR b.2.1 - toR b.1 := by linarith
    have hint : ∫ s in toR b.1..toR b.2.1, (1 / 2 : ℝ) * Real.log (D_conj κ y s) ≤
        ∫ _s in toR b.1..toR b.2.1, Real.log (2 * y) := by
      apply intervalIntegral.integral_mono_on (le_of_lt hadR)
      · apply ContinuousOn.intervalIntegrable
        intro s hs; rw [Set.uIcc_of_le (le_of_lt hadR)] at hs
        have hpos : 0 < D_conj κ y s := by
          unfold D_conj; have : 0 < (y + s) ^ 2 := sq_pos_of_pos (by linarith [hs.1]); nlinarith [sq_nonneg (κ * (y - s))]
        exact (continuousAt_const.mul (ContinuousAt.log (by unfold D_conj; fun_prop) (ne_of_gt hpos))).continuousWithinAt
      · exact intervalIntegrable_const
      · intro s hs
        have hDpos : 0 < D_conj κ y s := by
          unfold D_conj; have : 0 < (y + s) ^ 2 := sq_pos_of_pos (by linarith [hs.1]); nlinarith [sq_nonneg (κ * (y - s))]
        have hDle : D_conj κ y s ≤ (2 * y) ^ 2 := by
          unfold D_conj
          have h1 : κ ^ 2 * (y - s) ^ 2 ≤ (1 / 4 : ℝ) * y ^ 2 := by
            have hys : |y - s| ≤ y := by rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
            have : (y - s) ^ 2 ≤ y ^ 2 := by nlinarith [hs.1, hs.2]
            nlinarith
          have h2 : (y + s) ^ 2 ≤ (7 / 6 : ℝ) ^ 2 * y ^ 2 := by nlinarith [hs.1, hs.2]
          nlinarith
        have hlog := Real.log_le_log hDpos hDle
        rw [Real.log_pow] at hlog; push_cast at hlog; linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    rw [one_div, inv_mul_le_iff₀ hlen]; linarith
  unfold negPotential
  rw [uRay_im, abs_of_nonneg hy0]
  linarith

/-- Master finalizer for negative regimes `z ≤ -1`. -/
lemma cert_neg_finalize {κ : ℝ} {z : ℤ} {bins : List (ℤ × ℤ × ℤ)}
    {alphaIv betaIv log1k2Iv : Iv} {n_sub : ℕ} {M_sup : ℤ} {arith : ℝ} {ivArith : Iv}
    (hκ0 : 0 < κ) (hκhalf : κ ≤ 1 / 2) (hn : 0 < n_sub)
    (hArith : ivArith.Mem arith)
    (hα : alphaIv.Mem ((1 - κ ^ 2) / (1 + κ ^ 2)))
    (hβ : betaIv.Mem ((2 * κ) / (1 + κ ^ 2)))
    (hlog : log1k2Iv.Mem (Real.log (1 + κ ^ 2)))
    (hbins : ∀ b ∈ bins, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ S ∧ 0 ≤ b.2.2)
    (hgrid : ∀ y : ℝ, 0 ≤ y → y ≤ 6 →
      2 * negPotential κ bins (uRay κ y) + Q_minus z κ (uRay κ y) ≤ toR M_sup)
    (htail : ∀ y : ℝ, 6 ≤ y →
      2 * negPotential κ bins (uRay κ y) + Q_minus z κ (uRay κ y) ≤ toR M_sup)
    (hok_final :
      let (I_pos, okP) := ivPosEnergy bins
      let (I_conj_lo, okC) := ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub
      let I_lo := fdiv ((ivDivNatPos log1k2Iv 2).lo + I_pos.lo + I_conj_lo) 2
      let (l58, ok58) := ivLogPtChecked 625000000
      let eup := (Iv.ofRat 25 64).mul (((Iv.ofRat 3 2).sub l58).add ((⟨M_sup, M_sup⟩ : Iv).sub ⟨I_lo, I_lo⟩))
      okP && okC && ok58 && decide ((eup.add ivArith).hi < 0) = true) :
    BddAbove ((fun y => 2 * negPotential κ bins (gammaMinusPt κ y) +
        Q_minus z κ (gammaMinusPt κ y)) '' univ) ∧
    E_up_minus z κ (negPotential κ bins) (negEnergy κ bins) + arith < 0 := by
  have hκ1 : κ < 1 := by linarith
  -- Symmetry in y: gammaMinusPt κ (-y) = conj (gammaMinusPt κ y), and both negPotential and Q_minus are even in y!
  have heven : ∀ y : ℝ,
      2 * negPotential κ bins (gammaMinusPt κ y) + Q_minus z κ (gammaMinusPt κ y) =
      2 * negPotential κ bins (uRay κ |y|) + Q_minus z κ (uRay κ |y|) := by
    intro y
    have hpot : negPotential κ bins (gammaMinusPt κ y) = negPotential κ bins (uRay κ |y|) := by
      unfold negPotential; rw [gammaMinusPt_im, uRay_im, abs_abs]
    have hQ : Q_minus z κ (gammaMinusPt κ y) = Q_minus z κ (uRay κ |y|) := by
      unfold Q_minus
      rw [gammaMinusPt_re, gammaMinusPt_im, uRay_re, uRay_im, abs_abs]
      -- VR (gammaMinusPt κ y) = VR (uRay κ |y|) since VR (conj w) = VR w!
      have hVR : VR (gammaMinusPt κ y) = VR (uRay κ |y|) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy, gammaMinusPt_eq_uRay hy]
        · have hconj : gammaMinusPt κ y = starRingEnd ℂ (uRay κ |y|) := by
            apply Complex.ext
            · simp [gammaMinusPt, uRay]
            · simp [gammaMinusPt, uRay, abs_of_nonpos hy]
          rw [hconj]
          unfold VR
          have hclog_conj : ∀ w : ℂ, 0 < w.re →
              (starRingEnd ℂ w * Complex.log (starRingEnd ℂ w)).re = (w * Complex.log w).re := by
            intro w hw
            have harg : (starRingEnd ℂ w).arg = -w.arg := by
              rw [complex_arg_of_re_pos (by simp [hw]), complex_arg_of_re_pos hw]
              simp [neg_div, Real.arctan_neg]
            rw [Complex.mul_re, Complex.mul_re, Complex.log_re, Complex.log_re,
              Complex.log_im, Complex.log_im, harg]
            simp [Complex.norm_conj]
          have h1 : (3 * starRingEnd ℂ (uRay κ |y|) * Complex.log (starRingEnd ℂ (uRay κ |y|))).re =
              (3 * uRay κ |y| * Complex.log (uRay κ |y|)).re := by
            have := hclog_conj (uRay κ |y|) (by rw [uRay_re]; positivity)
            simp only [mul_assoc, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at this ⊢
            linarith
          have h3 : ((starRingEnd ℂ (uRay κ |y|) + 1) * Complex.log (starRingEnd ℂ (uRay κ |y|) + 1)).re =
              ((uRay κ |y| + 1) * Complex.log (uRay κ |y| + 1)).re := by
            have hc : starRingEnd ℂ (uRay κ |y|) + 1 = starRingEnd ℂ (uRay κ |y| + 1) := by simp
            rw [hc]; exact hclog_conj (uRay κ |y| + 1) (by simp [uRay_re]; positivity)
          have h2 : (2 * (starRingEnd ℂ (uRay κ |y|) - (1 / 8 : ℂ)) *
              Complex.log (starRingEnd ℂ (uRay κ |y|) - (1 / 8 : ℂ))).re =
              (2 * (uRay κ |y| - (1 / 8 : ℂ)) * Complex.log (uRay κ |y| - (1 / 8 : ℂ))).re := by
            by_cases hy0 : y = 0
            · subst hy0; simp [uRay]
            · have hc : starRingEnd ℂ (uRay κ |y|) - (1 / 8 : ℂ) = starRingEnd ℂ (uRay κ |y| - (1 / 8 : ℂ)) := by
                simp [map_div₀, map_one, map_ofNat]
              rw [hc]
              have hre : 0 < (uRay κ |y| - (1 / 8 : ℂ)).re := by
                simp [uRay_re]; exact mul_pos hκ0 (abs_pos.mpr hy0)
              have := hclog_conj (uRay κ |y| - (1 / 8 : ℂ)) hre
              simp only [mul_assoc, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at this ⊢
              linarith
          rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.sub_re, h1, h2, h3]
      rw [hVR]
    rw [hpot, hQ]
  have hpt : ∀ y : ℝ, 2 * negPotential κ bins (gammaMinusPt κ y) +
      Q_minus z κ (gammaMinusPt κ y) ≤ toR M_sup := by
    intro y
    rw [heven y]
    by_cases h6 : |y| ≤ 6
    · exact hgrid |y| (abs_nonneg y) h6
    · exact htail |y| (le_of_not_ge h6)
  have hbdd : BddAbove ((fun y => 2 * negPotential κ bins (gammaMinusPt κ y) +
      Q_minus z κ (gammaMinusPt κ y)) '' univ) :=
    ⟨toR M_sup, by rintro _ ⟨y, _, rfl⟩; exact hpt y⟩
  refine ⟨hbdd, ?_⟩
  have hsup : sSup ((fun y => 2 * negPotential κ bins (gammaMinusPt κ y) +
      Q_minus z κ (gammaMinusPt κ y)) '' univ) ≤ toR M_sup :=
    csSup_le ⟨_, 0, Set.mem_univ _, rfl⟩ (by rintro _ ⟨y, _, rfl⟩; exact hpt y)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_final
  obtain ⟨⟨⟨okP, okC⟩, ok58⟩, hlt0⟩ := hok_final
  have hI_pos := mem_ivPosEnergy okP
  have hI_conj := ivNegConjEnergyLo_sound hκ0 hκ1 hn hα hβ hlog
    (fun b hb => ⟨(hbins b hb).1, (hbins b hb).2.1, (hbins b hb).2.2.2⟩) okC
  have hlog2 : toR (ivDivNatPos log1k2Iv 2).lo ≤ (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) := by
    have h := mem_ivDivNatPos (k := (2 : ℤ)) hlog (by norm_num)
    have : (1 / 2 : ℝ) * Real.log (1 + κ ^ 2) = Real.log (1 + κ ^ 2) / ((2 : ℤ) : ℝ) := by push_cast; ring
    rw [this]; exact h.1
  set I_lo : ℤ := fdiv ((ivDivNatPos log1k2Iv 2).lo + (ivPosEnergy bins).1.lo +
    (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).1) 2
  have hI_le : toR I_lo ≤ negEnergy κ bins := by
    unfold negEnergy
    have h1 : toR I_lo ≤ ((ivDivNatPos log1k2Iv 2).lo + (ivPosEnergy bins).1.lo +
        (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).1 : ℝ) / (2 * (S : ℝ)) := by
      unfold I_lo toR
      have hf := fdiv_le_div (a := (ivDivNatPos log1k2Iv 2).lo + (ivPosEnergy bins).1.lo +
        (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).1) (by norm_num : (0 : ℤ) < 2)
      push_cast at hf
      calc (fdiv _ 2 : ℝ) / (S : ℝ) ≤ ((_ : ℝ) / 2) / (S : ℝ) :=
            div_le_div_of_nonneg_right hf (le_of_lt S_pos)
        _ = (_ : ℝ) / (2 * (S : ℝ)) := by rw [div_div]
    have h2 : (((ivDivNatPos log1k2Iv 2).lo + (ivPosEnergy bins).1.lo +
        (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).1 : ℤ) : ℝ) / (2 * (S : ℝ)) =
        (1 / 2 : ℝ) * (toR (ivDivNatPos log1k2Iv 2).lo + toR (ivPosEnergy bins).1.lo +
          toR (ivNegConjEnergyLo alphaIv betaIv log1k2Iv bins n_sub).1) := by
      unfold toR; push_cast; ring
    push_cast at h2
    linarith [hI_pos.1]
  have h58_mem : (ivLogPtChecked 625000000).1.Mem (Real.log (5 / 8)) := by
    have h := mem_ivLogPtChecked ok58
    have : toR 625000000 = 5 / 8 := by unfold toR S; norm_num
    rwa [this] at h
  have heup_mem : ((Iv.ofRat 25 64).mul
      (((Iv.ofRat 3 2).sub (ivLogPtChecked 625000000).1).add
        ((⟨M_sup, M_sup⟩ : Iv).sub ⟨I_lo, I_lo⟩))).Mem (E_up_val (toR M_sup) (toR I_lo)) := by
    unfold E_up_val
    have h25 : (Iv.ofRat 25 64).Mem ((5 / 8 : ℝ) ^ 2) := by
      have : ((5 / 8 : ℝ) ^ 2) = (25 : ℝ) / 64 := by norm_num
      rw [this]; simpa using Iv.mem_ofRat (p := 25) (q := 64) (by norm_num)
    have h32 : (Iv.ofRat 3 2).Mem (3 / 2 : ℝ) := by
      simpa using Iv.mem_ofRat (p := 3) (q := 2) (by norm_num)
    have h := Iv.mem_mul h25 (Iv.mem_add (Iv.mem_sub h32 h58_mem)
      (Iv.mem_sub (⟨le_refl _, le_refl _⟩ : (⟨M_sup, M_sup⟩ : Iv).Mem (toR M_sup)) (⟨le_refl _, le_refl _⟩ : (⟨I_lo, I_lo⟩ : Iv).Mem (toR I_lo))))
    convert h using 1; ring
  have htot := Iv.mem_add heup_mem hArith
  have hltR : toR (((Iv.ofRat 25 64).mul
      (((Iv.ofRat 3 2).sub (ivLogPtChecked 625000000).1).add
        ((⟨M_sup, M_sup⟩ : Iv).sub ⟨I_lo, I_lo⟩))).add ivArith).hi < 0 := by
    unfold toR; exact div_neg_of_neg_of_pos (by exact_mod_cast hlt0) S_pos
  have heup_mono : E_up_minus z κ (negPotential κ bins) (negEnergy κ bins) ≤
      E_up_val (toR M_sup) (toR I_lo) := by
    unfold E_up_minus E_up_val
    have h25 : (0 : ℝ) ≤ (5 / 8 : ℝ) ^ 2 := by positivity
    nlinarith
  linarith [htot.2, hltR]

end LinearIndependenceLog2Pi2
