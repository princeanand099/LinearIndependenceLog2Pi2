import LinearIndependenceLog2Pi2.BinMeasures

/-!
# Section 6 (Part B2): Proposition 6.4 — Heine–Frostman Upper Bounds

Combines Proposition 2.4 (`prop_2_4_contour_pos`, `prop_2_4_contour_neg`), Heine's determinant
inequality (`heine_det_norm_le`), Lemma 6.1 (`log_norm_RqC_le`), the Hankel normalization
asymptotic (`log_hankel_scaling_le`), the Discrete Frostman Inequality (`discrete_frostman_bound`),
and the bin probability measures (`nuPos`, `nuNeg`) to prove **Proposition 6.4**:
- `prop_6_4_heine_frostman_pos` (positive regime `z ≥ 3`),
- `prop_6_4_heine_frostman_neg` (negative regime `z ≤ -1`, including `z = -1`).
-/

set_option maxHeartbeats 800000

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology Real FixedPointCert

/-! ### Helper Lemmas: Real `n`-Fold Fubini, Determinant Bridge, & Tail Bounds -/

private lemma integral_fin_prod_real {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → α → ℝ} (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun x : Fin n → α => ∏ i : Fin n, f i (x i)) (Measure.pi μ) ∧
    ∫ x : Fin n → α, (∏ i : Fin n, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫ s, f i s ∂(μ i) := by
  have hfc : ∀ i : Fin n, Integrable (fun s => (f i s : ℂ)) (μ i) :=
    fun i => (hf i).ofReal
  have hint_c := integrable_fin_prod_complex hfc
  have hint_eq : (fun x : Fin n → α => ∏ i : Fin n, (f i (x i) : ℂ)) =
      fun x : Fin n → α => ((∏ i : Fin n, f i (x i) : ℝ) : ℂ) := by
    ext x; simp
  rw [hint_eq] at hint_c
  have hint_r : Integrable (fun x : Fin n → α => ∏ i : Fin n, f i (x i)) (Measure.pi μ) := by
    have hre := hint_c.re
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hre
  refine ⟨hint_r, ?_⟩
  have hval := integral_fin_prod_complex hfc
  rw [hint_eq] at hval
  have h1 : ∫ x : Fin n → α, ((∏ i : Fin n, f i (x i) : ℝ) : ℂ) ∂(Measure.pi μ) =
      ((∫ x : Fin n → α, (∏ i : Fin n, f i (x i)) ∂(Measure.pi μ) : ℝ) : ℂ) :=
    integral_ofReal
  have h2 : ∏ i : Fin n, ∫ s, (f i s : ℂ) ∂(μ i) =
      ((∏ i : Fin n, ∫ s, f i s ∂(μ i) : ℝ) : ℂ) := by
    calc ∏ i : Fin n, ∫ s, (f i s : ℂ) ∂(μ i)
        = ∏ i : Fin n, ((∫ s, f i s ∂(μ i) : ℝ) : ℂ) :=
          Finset.prod_congr rfl fun i _ => integral_ofReal
      _ = ((∏ i : Fin n, ∫ s, f i s ∂(μ i) : ℝ) : ℂ) :=
          (Complex.ofReal_prod Finset.univ (fun i => ∫ s, f i s ∂(μ i))).symm
  rw [h1, h2] at hval
  exact Complex.ofReal_injective hval

/-- Connects `|(Hq q z a b d).det : ℝ|` to the norm of the complex matrix `(Lq q z a b d (X ^ (i + j)))`. -/
private lemma abs_det_Hq_eq_norm_complex (q : ℕ) (z a b d : ℤ) :
    |((Hq q z a b d).det : ℝ)| =
      ‖(Matrix.of fun i j : Fin (paramC q) => (Lq q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) : ℂ)).det‖ := by
  have hmat : (algebraMap ℚ ℂ).mapMatrix (Hq q z a b d) =
      Matrix.of fun i j : Fin (paramC q) => (Lq q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) : ℂ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Hq, Hpole, Hpoly, Lq,
      Matrix.add_apply, map_add, eq_ratCast, Rat.cast_add]
  rw [← hmat, ← RingHom.map_det (algebraMap ℚ ℂ) (Hq q z a b d)]
  change |((Hq q z a b d).det : ℝ)| = ‖((Hq q z a b d).det : ℂ)‖
  rw [Complex.norm_ratCast]

/-- Positivity of `‖RqC q t‖` whenever `x0 q ≤ t.re`. -/
private lemma norm_RqC_pos_of_re_ge {q : ℕ} {t : ℂ} (ht : x0 q ≤ t.re) :
    0 < ‖RqC q t‖ := by
  refine norm_pos_iff.mpr ?_
  unfold RqC RqNumPoly RqDenPoly
  rw [evalC_pow, evalC_pochPoly, evalC_pochPoly]
  have hsc : ((RqScale q : ℚ) : ℂ) ≠ 0 := by
    unfold RqScale; rw [Rat.cast_ne_zero]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  refine div_ne_zero (mul_ne_zero hsc (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)))
    (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  · intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, Rat.cast_neg, Rat.cast_natCast, neg_re, natCast_re, zero_re] at hre
    have hjB : (j : ℝ) < (paramB q : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    unfold x0 at ht; linarith
  · intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, Rat.cast_zero, zero_re, natCast_re, zero_add] at hre
    unfold x0 at ht
    linarith [Nat.cast_nonneg (α := ℝ) (paramB q), Nat.cast_nonneg (α := ℝ) j]

/-- Scaling identity for the Vandermonde square product:
`∏_{i < j} ‖t_j - t_i‖^2 = A^{C(C-1)} * ∏_{i < j} ‖t_j / A - t_i / A‖^2` for `A > 0`. -/
private lemma vandermonde_scale {C : ℕ} {A : ℝ} (hA : 0 < A) (t : Fin C → ℂ) :
    (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖t j - t i‖ ^ 2) =
      A ^ (C * (C - 1)) * ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖t j / (A : ℂ) - t i / (A : ℂ)‖ ^ 2 := by
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hA)
  have hterm : ∀ i : Fin C, ∀ j ∈ Finset.Ioi i,
      ‖t j - t i‖ ^ 2 = A ^ 2 * ‖t j / (A : ℂ) - t i / (A : ℂ)‖ ^ 2 := fun i j _ => by
    have heq : t j - t i = (A : ℂ) * (t j / (A : ℂ) - t i / (A : ℂ)) := by field_simp [hA_ne]
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, mul_pow]
  have hprod : (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖t j - t i‖ ^ 2) =
      (∏ i : Fin C, ∏ _j ∈ Finset.Ioi i, A ^ 2) *
        ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖t j / (A : ℂ) - t i / (A : ℂ)‖ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j hj => hterm i j hj
  rw [hprod]
  congr 1
  have hcard : ∀ i : Fin C, (Finset.Ioi i).card = C - 1 - (i : ℕ) := by
    intro i
    have hbij : (Finset.Ioi i).card = (Finset.Ioo (i : ℕ) C).card := by
      refine Finset.card_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp (Finset.mem_Ioi.mp hj), j.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        refine ⟨⟨m, (Finset.mem_Ioo.mp hm).2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (Finset.mem_Ioo.mp hm).1), rfl⟩
    rw [hbij, Nat.card_Ioo]; omega
  simp only [Finset.prod_const, hcard, ← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  congr 1
  have h1 : ∑ i : Fin C, (C - 1 - (i : ℕ)) = ∑ k ∈ Finset.range C, k := by
    refine Finset.sum_bij (fun i _ => C - 1 - (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (by omega)
    · intro a _ b _ h; apply Fin.ext; omega
    · intro k hk
      have hkC : k < C := Finset.mem_range.mp hk
      refine ⟨⟨C - 1 - k, by omega⟩, Finset.mem_univ _, ?_⟩; dsimp only; omega
    · intro i _; rfl
  rw [h1, mul_comm, Finset.sum_range_id_mul_two]

private lemma tendsto_log_div_atTop : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using h

private lemma tendsto_mul_log_nhdsGT_zero : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (tendsto_log_div_atTop.comp tendsto_inv_nhdsGT_zero).neg
  simp only [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  simp only [Function.comp_apply, Real.log_inv, div_inv_eq_mul]
  ring

private lemma VR_conj_of_re_gt {w : ℂ} (hw : (1 / 8 : ℝ) < w.re) :
    VR (starRingEnd ℂ w) = VR w := by
  have hre_conj : ∀ z : ℂ, 0 < z.re → (starRingEnd ℂ z * Complex.log (starRingEnd ℂ z)).re = (z * Complex.log z).re := by
    intro z hz
    have harg : z.arg ≠ Real.pi := fun h => by
      have := (Complex.arg_eq_pi_iff.mp h).1; linarith
    rw [Complex.log_conj z harg, ← map_mul, Complex.conj_re]
  unfold VR
  have h1 : starRingEnd ℂ w - (1 / 8 : ℂ) = starRingEnd ℂ (w - (1 / 8 : ℂ)) := by
    simp [map_sub, map_div₀, map_one, map_ofNat]
  have h2 : starRingEnd ℂ w + 1 = starRingEnd ℂ (w + 1) := by simp
  have hmul2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by
    simp [mul_re]
  have hmul3 : ∀ z : ℂ, ((3 : ℂ) * z).re = 3 * z.re := fun z => by
    simp [mul_re]
  rw [h1, h2]
  simp only [sub_re, mul_assoc, hmul2, hmul3]
  rw [hre_conj w (by linarith), hre_conj (w - (1 / 8 : ℂ)) (by simp; linarith),
    hre_conj (w + 1) (by simp; linarith)]

private lemma pos_tail_exp_bound {z : ℤ} (hz : 3 ≤ z) {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) {u : ℝ} (hu : 10 ≤ u) :
    4 * posPotential bins u + (12 / 5 : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ)) ≤
      4 * Real.log 4 + (12 / 5 : ℝ) * VR ((10 : ℝ) : ℂ) - (7 / 5 : ℝ) * u := by
  have hpot := posPotential_le_log_of_ge_ten bins hbins hsum hu
  have hVR : VR (u : ℂ) ≤ VR ((10 : ℝ) : ℂ) := by
    have h10 : u2 ≤ 10 := by linarith [u2_lt_one]
    exact VR_strictAntiOn_right.antitoneOn h10 (le_trans h10 hu) hu
  have hlogz : (1 : ℝ) ≤ Real.log (z : ℝ) := by
    have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (z : ℝ) := Real.log_le_log (Real.exp_pos 1) (le_trans he3 hz3)
  have hlogu : 4 * Real.log u ≤ 4 * Real.log 4 + u := by
    have h1 : Real.log (u / 4) ≤ u / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  nlinarith

private lemma neg_tail_exp_bound {z : ℤ} (hz : z ≤ -1) {κ : ℝ} (hκ0 : 0 < κ) (hκhalf : κ ≤ 1 / 2)
    {bins : List (ℤ × ℤ × ℤ)}
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) {y : ℝ} (hy6 : 6 ≤ |y|) :
    4 * negPotential κ bins (gammaMinusPt κ y) +
      (12 / 5 : ℝ) * (VR (gammaMinusPt κ y) - (gammaMinusPt κ y).re * Real.log |(z : ℝ)| - Real.pi * |y|) ≤
      4 * Real.log 4 + 12 / 5 - 5 * |y| := by
  have hpot : negPotential κ bins (gammaMinusPt κ y) ≤ Real.log (2 * |y|) := by
    have heq : negPotential κ bins (gammaMinusPt κ y) = negPotential κ bins (uRay κ |y|) := by
      unfold negPotential; simp [gammaMinusPt_im, uRay_im]
    rw [heq]
    exact negPotential_le_log_two_mul_of_ge_six hκ0 hκhalf hbins hsum hy6
  have hVR : VR (gammaMinusPt κ y) ≤ 1 := by
    have hconj : VR (gammaMinusPt κ y) = VR (uRay κ |y|) := by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy, gammaMinusPt_eq_uRay hy]
      · rw [abs_of_nonpos hy]
        have heq_c : gammaMinusPt κ y = starRingEnd ℂ (uRay κ (-y)) := by
          unfold gammaMinusPt uRay
          apply Complex.ext
          · simp [abs_of_nonpos hy]
          · simp
        rw [heq_c]
        exact VR_conj_of_re_gt (by rw [uRay_re]; nlinarith [abs_of_nonpos hy])
    exact le_of_lt (hconj ▸ VR_uRay_lt_one (le_of_lt hκ0) hy6)
  have hlogz : 0 ≤ (gammaMinusPt κ y).re * Real.log |(z : ℝ)| := by
    have hre : 0 ≤ (gammaMinusPt κ y).re := by rw [gammaMinusPt_re]; positivity
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (z : ℝ) ≤ -1 := by exact_mod_cast hz
      rw [abs_of_neg (by linarith)]; linarith
    exact mul_nonneg hre (Real.log_nonneg hz1)
  have hlog2y : 4 * Real.log (2 * |y|) ≤ 4 * Real.log 4 + 2 * |y| := by
    have h1 : Real.log (2 * |y| / 4) ≤ 2 * |y| / 4 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- If `μ` is `SigmaFinite` and `μ Sᶜ = 0` for a measurable set `S`, then `∀ᵐ x ∂(Measure.pi fun _ => μ), ∀ i, x i ∈ S`. -/
private lemma ae_pi_mem_of_compl_null {C : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {S : Set α} (hS_null : μ Sᶜ = 0) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin C => μ), ∀ i : Fin C, x i ∈ S := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hsub : {x : Fin C → α | ¬x i ∈ S} ⊆
      ⋃ n : ℕ, Set.univ.pi (fun j : Fin C => if j = i then Sᶜ else spanningSets μ n) := by
    intro x hx
    have hfin : ∀ j : Fin C, ∃ n : ℕ, x j ∈ spanningSets μ n := fun j =>
      mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial)
    choose nf hnf using hfin
    set N : ℕ := Finset.univ.sup nf
    refine mem_iUnion.mpr ⟨N, fun j _ => ?_⟩
    dsimp only
    by_cases hji : j = i
    · rw [if_pos hji]; subst hji; exact hx
    · rw [if_neg hji]
      exact monotone_spanningSets μ (Finset.le_sup (Finset.mem_univ j)) (hnf j)
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hS_null]

/-- Uniform `C`-fold integral upper bound helper (a.e. version):
if `f x ≤ M_0 * ∏ i, g (x i)` a.e. on `Fin C → α`, with `g ≥ 0` integrable and `∫ g ≤ G_bound`,
then `∫ x, f x ∂(Measure.pi (fun _ => μ)) ≤ M_0 * G_bound ^ C`. -/
private lemma integral_pi_le_of_factorized_ae {C : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ]
    {f : (Fin C → α) → ℝ} {g : α → ℝ} {M_0 G_bound : ℝ}
    (hM0 : 0 ≤ M_0) (hg_nn : ∀ s, 0 ≤ g s) (hg_int : Integrable g μ)
    (hg_le : ∫ s, g s ∂μ ≤ G_bound)
    (hf_le : ∀ᵐ x ∂(Measure.pi fun _ : Fin C => μ), f x ≤ M_0 * ∏ i : Fin C, g (x i)) :
    ∫ x : Fin C → α, f x ∂(Measure.pi fun _ : Fin C => μ) ≤ M_0 * G_bound ^ C := by
  by_cases hf_int : Integrable f (Measure.pi fun _ : Fin C => μ)
  · have hprod := integral_fin_prod_real (μ := fun _ : Fin C => μ) (f := fun _ => g) (fun _ => hg_int)
    have hmono := integral_mono_ae hf_int (hprod.1.const_mul M_0) hf_le
    rw [integral_const_mul, hprod.2, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmono
    refine le_trans hmono (mul_le_mul_of_nonneg_left ?_ hM0)
    exact pow_le_pow_left₀ (integral_nonneg hg_nn) hg_le C
  · rw [integral_undef hf_int]
    have hG_nn : 0 ≤ G_bound := le_trans (integral_nonneg hg_nn) hg_le
    exact mul_nonneg hM0 (pow_nonneg hG_nn C)

/-- Integral of `exp (-a * |y|)` over `ℝ` equals `2 / a` for `a > 0`. -/
private lemma integral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : ℝ => Real.exp (-(a * |y|))) volume ∧
    ∫ y : ℝ, Real.exp (-(a * |y|)) = 2 / a := by
  have hint_pos : IntegrableOn (fun y : ℝ => Real.exp (-(a * |y|))) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hy)]; ring_nf
  have hint_neg : IntegrableOn (fun y : ℝ => Real.exp (-(a * |y|))) (Iic (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun y : ℝ => Real.exp (a * y)) (Iic (0 : ℝ)) volume :=
      integrableOn_exp_mul_Iic ha 0
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Iic
    rw [abs_of_nonpos (mem_Iic.mp hy)]; ring_nf
  have hunion : (Iic (0 : ℝ)) ∪ (Ioi (0 : ℝ)) = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Iic_disjoint_Ioi le_rfl
  have hint : Integrable (fun y : ℝ => Real.exp (-(a * |y|))) volume := by
    rw [← integrableOn_univ, ← hunion]
    exact hint_neg.union hint_pos
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos]
  have hval_pos : ∫ y in Ioi (0 : ℝ), Real.exp (-(a * |y|)) = 1 / a := by
    have heq : ∫ y in Ioi (0 : ℝ), Real.exp (-(a * |y|)) = ∫ y in Ioi (0 : ℝ), Real.exp ((-a) * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [abs_of_pos (mem_Ioi.mp hy)]; ring_nf
    rw [heq, integral_exp_mul_Ioi (a := -a) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [ne_of_gt ha]
  have hval_neg : ∫ y in Iic (0 : ℝ), Real.exp (-(a * |y|)) = 1 / a := by
    have heq : ∫ y in Iic (0 : ℝ), Real.exp (-(a * |y|)) = ∫ y in Iic (0 : ℝ), Real.exp (a * y) :=
      setIntegral_congr_fun measurableSet_Iic fun y hy => by rw [abs_of_nonpos (mem_Iic.mp hy)]; ring_nf
    rw [heq, integral_exp_mul_Iic ha 0]
    simp only [mul_zero, Real.exp_zero]
  rw [hval_pos, hval_neg]; ring

/-! ### Part 1: Proposition 6.4(1) — Positive Regime (`z ≥ 3`) -/

/-- **Proposition 6.4(1) (Positive Regime `z ≥ 3`)**:
For any valid positive-regime bin configuration `bins` and any `ε > 0`, for all sufficiently
large odd integers `q`,
`|(Jq q z a b d : ℝ)| ≤ Real.exp ((paramA q : ℝ) ^ 2 * (E_up_plus z (posPotential bins) (posEnergy bins) + ε))`. -/
theorem prop_6_4_heine_frostman_pos {z a b d : ℤ} (hz : 3 ≤ z)
    (hrel : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) + (d : ℝ) * dilog (1 / (z : ℝ)) = 0)
    (bins : List (ℤ × ℤ × ℤ))
    (hbins : ∀ bk ∈ bins, S / 8 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ 2 * S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S)
    (hbdd : BddAbove ((fun u => 2 * posPotential bins u + Q_plus z u) '' Ici (1 / 8 : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₂ : ℕ, ∀ q : ℕ, Odd q → Q₂ ≤ q →
      |(Jq q z a b d : ℝ)| ≤
        Real.exp ((paramA q : ℝ) ^ 2 * (E_up_plus z (posPotential bins) (posEnergy bins) + ε)) := by
  haveI : IsProbabilityMeasure (nuPos bins) := ⟨nuPos_univ hbins hsum⟩
  haveI : NullSingletonClass (nuPos bins) := nuPos_noAtoms bins
  obtain ⟨C_ν, hC_ν, hlip⟩ := nuPos_log_lipschitz hbins
  set supVal : ℝ := sSup ((fun u => 2 * posPotential bins u + Q_plus z u) '' Ici (1 / 8 : ℝ))
  have hcont_mid : Continuous (fun u : ℝ => 4 * posPotential bins u + (12 / 5 : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ))) :=
    (continuous_const.mul (continuous_posPotential bins)).add
      (continuous_const.mul (continuous_VR_ofReal.sub (continuous_id.mul continuous_const)))
  obtain ⟨K_mid, hK_mid⟩ := (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 10)).exists_bound_of_continuousOn hcont_mid.continuousOn
  set K_tail : ℝ := 4 * Real.log 4 + (12 / 5 : ℝ) * VR ((10 : ℝ) : ℂ)
  set M_int : ℝ := 2 * (10 * Real.exp K_mid + Real.exp K_tail * (5 / 7 : ℝ)) + Real.exp K_mid
  have hM_int_pos : 0 < M_int := by positivity
  have hz_gt : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (show (1 : ℤ) < z by omega)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos hz_gt
  set K_trig : ℝ := (1 / (2 * Real.pi)) *
    ((|(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ)) * (Real.pi * 2) + |(d : ℝ)| * (4 * Real.pi ^ 2)) + 1
  have hK_trig_pos : 0 < K_trig := by positivity
  obtain ⟨Q_sc, hQ_sc⟩ := log_hankel_scaling_le (ε := ε / 3) (by positivity)
  set B_err : ℝ := 12 + |Real.log (K_trig * M_int)| + 4 * C_ν
  have hB_err_nn : 0 ≤ B_err := by unfold B_err; positivity
  have htend_err : Tendsto (fun q : ℕ =>
      (3 * (q : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ)))) / (16 * (q : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun q : ℕ => Real.log (8 * (q : ℝ)) / (8 * (q : ℝ))) atTop (𝓝 0) :=
      tendsto_log_div_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h3 : Tendsto (fun q : ℕ =>
        (3 * B_err / 16) * ((q : ℝ)⁻¹) +
        (24 * (15 + 4 * C_ν) / 16) * (Real.log (8 * (q : ℝ)) / (8 * (q : ℝ)))) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 * B_err / 16)).add
        (h2.const_mul (24 * (15 + 4 * C_ν) / 16))
      simpa using h
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [ne_of_gt hqr]; ring
  obtain ⟨Q_err, hQ_err⟩ := eventually_atTop.mp (htend_err.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  have htend_c2 : Tendsto (fun q : ℕ =>
      ((5 / 2 : ℝ) * (q : ℝ) + 1) * (|supVal| + |posEnergy bins|) / (16 * (q : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((5 / 2 : ℝ) * (|supVal| + |posEnergy bins|) / 16)).add
      (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2).const_mul ((|supVal| + |posEnergy bins|) / 16))
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply, Pi.pow_apply, inv_pow]
    field_simp [ne_of_gt hqr]
  obtain ⟨Q_c2, hQ_c2⟩ := eventually_atTop.mp (htend_c2.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  refine ⟨max 3 (max Q_sc (max Q_err Q_c2)), fun q hodd hq => ?_⟩
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq
  have hq_sc : Q_sc ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
  have hq_err : Q_err ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq))
  have hq_c2 : Q_c2 ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq))
  set A : ℕ := paramA q
  set C : ℕ := paramC q
  have hA_eq : (A : ℝ) = 4 * (q : ℝ) := by unfold A paramA; push_cast; ring
  have hC_eq : (C : ℝ) = (5 / 8 : ℝ) * (A : ℝ) + 1 / 2 := by
    obtain ⟨m, rfl⟩ := hodd
    have h1 : 2 * C = 5 * (2 * m + 1) + 1 := by unfold C paramC; omega
    have h2 : (2 : ℝ) * (C : ℝ) = 5 * ((2 * m + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    rw [hA_eq]; linarith only [h2]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by rw [hA_eq]; positivity
  have hC_ge2 : 2 ≤ C := by unfold C paramC; omega
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_le_3q : (C : ℝ) ≤ 3 * (q : ℝ) := by
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith only [hC_eq, hA_eq, hq3r]
  have hnorm_pos : (0 : ℝ) < (hankelNormProd q : ℝ) := by
    unfold hankelNormProd; push_cast
    exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) 2
  have hJq_eq : |(Jq q z a b d : ℝ)| = |((Hq q z a b d).det : ℝ)| / (hankelNormProd q : ℝ) := by
    unfold Jq; rw [Rat.cast_div, abs_div, abs_of_pos hnorm_pos]
  rw [hJq_eq, abs_det_Hq_eq_norm_complex]
  have h24 : ∀ i j : Fin C,
      Integrable (fun s => gammaPosParam q s ^ ((i : ℕ) + (j : ℕ)) * weightPosParam q z b d s) (muPos q) ∧
      (Lq q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) : ℂ) =
        ∫ s, gammaPosParam q s ^ ((i : ℕ) + (j : ℕ)) * weightPosParam q z b d s ∂(muPos q) :=
    fun i j => prop_2_4_contour_pos q hz hrel ((i : ℕ) + (j : ℕ))
  have hmat_eq : (Matrix.of fun i j : Fin C => (Lq q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) : ℂ)) =
      Matrix.of fun i j : Fin C => ∫ s, gammaPosParam q s ^ ((i : ℕ) + (j : ℕ)) * weightPosParam q z b d s ∂(muPos q) := by
    ext i j; exact (h24 i j).2
  rw [hmat_eq]
  have hheine := heine_det_norm_le (gammaPosParam q) (weightPosParam q z b d) (fun i j => (h24 i j).1)
  set r : ℝ := 1 / (C : ℝ)
  have hr0 : 0 < r := by positivity
  have hrhalf : r ≤ 1 / 2 := by
    unfold r; rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith [show (2 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC_ge2]
  set E_df : ℝ := -(C : ℝ) ^ 2 * posEnergy bins + (C : ℝ) * |Real.log r| +
    2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|)
  set g1D : Fin 3 × ℝ → ℝ := fun s =>
    Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (gammaPosParam q s / (A : ℂ))) * ‖weightPosParam q z b d s‖
  set slip : ℝ := C_ν * (1 / (2 * (A : ℝ))) * (1 + |Real.log (1 / (2 * (A : ℝ)))|)
  set E_1D : ℝ := 10 * Real.log (A : ℝ) + 12 + 2 * (C : ℝ) * slip + ((C : ℝ) - 2) * supVal
  have hx0_eq : x0 q = (A : ℝ) / 8 := by
    unfold x0; obtain ⟨m, rfl⟩ := hodd
    have hB : 2 * paramB (2 * m + 1) = 2 * m := by unfold paramB; omega
    have hBr : (2 : ℝ) * (paramB (2 * m + 1) : ℝ) = (2 * m : ℕ) := by exact_mod_cast hB
    rw [hA_eq]; push_cast at hBr ⊢; linarith only [hBr]
  have htrig_pos_bd : ∀ s : ℝ, ∀ y : ℝ, (|y| = 1 / 2 ∨ (s = x0 q ∧ |y| ≤ 1 / 2)) →
      x0 q ≤ s →
      ‖WposW q b d (z : ℝ) ((s : ℂ) + (y : ℂ) * I)‖ ≤
        K_trig * Real.exp (Real.log ‖RqC q (s : ℂ)‖ + 2 - s * Real.log (z : ℝ)) := by
    intro s y hcond hs
    set t : ℂ := (s : ℂ) + (y : ℂ) * I
    have hy_le : |y| ≤ 1 / 2 := by
      rcases hcond with h | ⟨_, h⟩
      · linarith
      · exact h
    have hRq_pos : 0 < ‖RqC q (s : ℂ)‖ := norm_RqC_pos_of_re_ge (by simpa using hs)
    have hRq_shift : ‖RqC q t‖ ≤ Real.exp 2 * ‖RqC q (s : ℂ)‖ := norm_RqC_imag_shift_le hs hy_le
    have hrew : WposW q b d (z : ℝ) t =
        (1 / (2 * (Real.pi : ℂ) * I)) * RqC q t * Complex.exp (-t * (Real.log (z : ℝ) : ℂ)) *
          ((-(b : ℂ) - (d : ℂ) * (Real.log (z : ℝ) : ℂ)) *
              ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
            (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)) := by
      unfold WposW; ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
    have htre : t.re = s := by simp [t]
    rw [htre]
    have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [hpref]
    have hcot_sin : ‖Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)‖ ≤ 2 ∧
        (1 / 2 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
      rcases hcond with hy12 | ⟨rfl, _⟩
      · have htr := trig_bounds_gamma_plus_horiz (x := s) hy12
        exact ⟨htr.2, by linarith [htr.1]⟩
      · have hvt := trig_bounds_vertical (paramB q : ℤ) y
        have hpt : t = (((paramB q : ℤ) : ℝ) + 1 / 2 : ℝ) + (y : ℂ) * I := by simp [t, x0]
        rw [← hpt] at hvt
        have hsin : (1 / 2 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ := by
          have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ Real.pi * |y|)
          linarith [hvt.2.1]
        exact ⟨by linarith [hvt.2.2], hsin⟩
    have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log (z : ℝ) : ℂ)) *
          ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
        (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ ≤
        (|(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ)) * (Real.pi * 2) + |(d : ℝ)| * (4 * Real.pi ^ 2) := by
      calc _ ≤ ‖(-(b : ℂ) - (d : ℂ) * (Real.log (z : ℝ) : ℂ)) *
                ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t)))‖ +
              ‖(d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add
            (by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
                refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hcot_sin.1 (le_of_lt Real.pi_pos)) (by positivity) (by positivity)
                calc ‖-(b : ℂ) - (d : ℂ) * (Real.log (z : ℝ) : ℂ)‖
                    ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log (z : ℝ) : ℂ)‖ := norm_sub_le _ _
                  _ = |(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ) := by
                      rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogz_pos])
            (by rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos]
                have hsin2 : (1 / 4 : ℝ) ≤ ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 := by nlinarith [hcot_sin.2]
                have hdiv : Real.pi ^ 2 / ‖Complex.sin ((Real.pi : ℂ) * t)‖ ^ 2 ≤ 4 * Real.pi ^ 2 := by
                  rw [div_le_iff₀ (by positivity)]; nlinarith
                exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _))
    have hexp_eq : Real.exp (Real.log ‖RqC q (s : ℂ)‖ + 2 - s * Real.log (z : ℝ)) =
        Real.exp 2 * ‖RqC q (s : ℂ)‖ * Real.exp (-(s * Real.log (z : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hRq_pos]; ring
    rw [hexp_eq]
    have hK_ge : (1 / (2 * Real.pi)) *
        ((|(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ)) * (Real.pi * 2) + |(d : ℝ)| * (4 * Real.pi ^ 2)) ≤ K_trig := by
      unfold K_trig; linarith
    have hcomb : (1 / (2 * Real.pi)) * ‖RqC q t‖ * Real.exp (-(s * Real.log (z : ℝ))) *
        ‖(-(b : ℂ) - (d : ℂ) * (Real.log (z : ℝ) : ℂ)) *
          ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))) -
        (d : ℂ) * ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * t) ^ 2)‖ ≤
        (1 / (2 * Real.pi)) * (Real.exp 2 * ‖RqC q (s : ℂ)‖) * Real.exp (-(s * Real.log (z : ℝ))) *
        ((|(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ)) * (Real.pi * 2) + |(d : ℝ)| * (4 * Real.pi ^ 2)) := by
      gcongr
    refine le_trans hcomb ?_
    have h1 : (1 / (2 * Real.pi)) * (Real.exp 2 * ‖RqC q (s : ℂ)‖) * Real.exp (-(s * Real.log (z : ℝ))) *
        ((|(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ)) * (Real.pi * 2) + |(d : ℝ)| * (4 * Real.pi ^ 2)) =
        ((1 / (2 * Real.pi)) * ((|(b : ℝ)| + |(d : ℝ)| * Real.log (z : ℝ)) * (Real.pi * 2) + |(d : ℝ)| * (4 * Real.pi ^ 2))) *
        (Real.exp 2 * ‖RqC q (s : ℂ)‖ * Real.exp (-(s * Real.log (z : ℝ)))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hK_ge (by positivity)
  have h1D_pt : ∀ s y : ℝ, (|y| = 1 / 2 ∨ (s = x0 q ∧ |y| ≤ 1 / 2)) → x0 q ≤ s →
      Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ))) *
        ‖WposW q b d (z : ℝ) ((s : ℂ) + (y : ℂ) * I)‖ ≤
      K_trig * Real.exp E_1D *
        (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ)))) := by
    intro s y hcond hs
    set u : ℝ := s / (A : ℝ)
    have hu_ge : (1 / 8 : ℝ) ≤ u := by unfold u; rw [le_div_iff₀ hA_pos]; linarith only [hs, hx0_eq]
    have hy_le : |y| ≤ 1 / 2 := by
      rcases hcond with h | ⟨_, h⟩
      · linarith
      · exact h
    have hdiff_norm : ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖ ≤ 1 / (2 * (A : ℝ)) := by
      have heq : ((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ) = ((y / (A : ℝ) : ℝ) : ℂ) * I := by
        rw [← Complex.ofReal_natCast A]
        apply Complex.ext
        · simp [u, div_ofReal_re]
        · simp [div_ofReal_im]
      rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hA_pos]
      have h1 : |y| / (A : ℝ) ≤ (1 / 2) / (A : ℝ) := div_le_div_of_nonneg_right hy_le (le_of_lt hA_pos)
      refine le_trans h1 (le_of_eq ?_)
      ring
    have hpot_shift : logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ)) ≤ posPotential bins u + slip := by
      rw [← logPotential_nuPos hbins u]
      have h12A : 1 / (2 * (A : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (1 : ℝ) ≤ (A : ℝ) := by rw [hA_eq]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3]
        linarith only [this]
      by_cases h0 : ((s : ℂ) + (y : ℂ) * I) / (A : ℂ) = (u : ℂ)
      · rw [h0]; unfold slip; linarith [show 0 ≤ C_ν * (1 / (2 * (A : ℝ))) * (1 + |Real.log (1 / (2 * (A : ℝ)))|) by positivity]
      · have hpos_d : 0 < ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
        have h1 := (abs_le.mp (hlip _ _ (le_trans hdiff_norm h12A))).2
        have hmono : ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖ * (1 + |Real.log ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖|) ≤
            (1 / (2 * (A : ℝ))) * (1 + |Real.log (1 / (2 * (A : ℝ)))|) := by
          have hlt1 : ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖ ≤ 1 / 2 := le_trans hdiff_norm h12A
          rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hpos_d) (by linarith)),
            abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
          have hmono' : MonotoneOn (fun x : ℝ => x * (1 - Real.log x)) (Ioc 0 (1 / 2)) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
            · exact continuousOn_id.mul (continuousOn_const.sub (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1))
            · intro x hx; rw [interior_Ioc] at hx; have hx0 : x ≠ 0 := ne_of_gt hx.1
              exact ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0))).differentiableAt.differentiableWithinAt
            · intro x hx; rw [interior_Ioc] at hx; have hx0 : x ≠ 0 := ne_of_gt hx.1
              have hd : HasDerivAt (fun t : ℝ => t * (1 - Real.log t)) (-Real.log x) x :=
                ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0))).congr_deriv
                  (by simp only [Pi.sub_apply, id_eq]; field_simp [hx0]; ring)
              rw [hd.deriv]; linarith [Real.log_nonpos (le_of_lt hx.1) (by linarith [hx.2])]
          exact hmono' ⟨hpos_d, hlt1⟩ ⟨by positivity, h12A⟩ hdiff_norm
        have h2 : C_ν * ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖ * (1 + |Real.log ‖((s : ℂ) + (y : ℂ) * I) / (A : ℂ) - (u : ℂ)‖|) ≤ slip := by
          unfold slip; rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hmono (le_of_lt hC_ν)
        linarith only [h1, h2]
    have hRq := log_norm_RqC_le hodd hq3 (t := (s : ℂ)) (by simpa using hs)
    have hsu : (s : ℂ) / (A : ℂ) = (u : ℂ) := by unfold u; push_cast; rfl
    rw [hsu] at hRq
    have hW := htrig_pos_bd s y hcond hs
    have hident : 2 * (C : ℝ) * posPotential bins u + (A : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ)) =
        ((C : ℝ) - 2) * (2 * posPotential bins u + Q_plus z u) +
        (4 * posPotential bins u + (12 / 5 : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ))) := by
      unfold Q_plus; rw [hC_eq]; ring
    have hsup_le : 2 * posPotential bins u + Q_plus z u ≤ supVal :=
      le_csSup hbdd ⟨u, mem_Ici.mpr hu_ge, rfl⟩
    have hC2_nn : 0 ≤ (C : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC_ge2]
    have hrem_le : 4 * posPotential bins u + (12 / 5 : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ)) ≤
        if u ≤ 10 then K_mid else K_tail - (7 / 5 : ℝ) * u := by
      split_ifs with hu10
      · have h1 := hK_mid u ⟨hu_ge, hu10⟩; rw [Real.norm_eq_abs] at h1; exact (abs_le.mp h1).2
      · exact pos_tail_exp_bound hz hbins hsum (le_of_not_ge hu10)
    have hs_eq : s * Real.log (z : ℝ) = (A : ℝ) * (u * Real.log (z : ℝ)) := by
      unfold u; field_simp [ne_of_gt hA_pos]
    have hexp_bound : 2 * (C : ℝ) * logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ)) +
        (Real.log ‖RqC q (s : ℂ)‖ + 2 - s * Real.log (z : ℝ)) ≤
        E_1D + (if u ≤ 10 then K_mid else K_tail - (7 / 5 : ℝ) * u) := by
      unfold E_1D
      have h1 : 2 * (C : ℝ) * logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ)) ≤
          2 * (C : ℝ) * posPotential bins u + 2 * (C : ℝ) * slip := by nlinarith
      have h2 : ((C : ℝ) - 2) * (2 * posPotential bins u + Q_plus z u) ≤ ((C : ℝ) - 2) * supVal :=
        mul_le_mul_of_nonneg_left hsup_le hC2_nn
      rw [hs_eq]; linarith only [h1, hRq, hident, h2, hrem_le]
    calc Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ))) *
          ‖WposW q b d (z : ℝ) ((s : ℂ) + (y : ℂ) * I)‖
        ≤ Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ))) *
          (K_trig * Real.exp (Real.log ‖RqC q (s : ℂ)‖ + 2 - s * Real.log (z : ℝ))) :=
          mul_le_mul_of_nonneg_left hW (le_of_lt (Real.exp_pos _))
      _ = K_trig * Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (((s : ℂ) + (y : ℂ) * I) / (A : ℂ)) +
            (Real.log ‖RqC q (s : ℂ)‖ + 2 - s * Real.log (z : ℝ))) := by rw [Real.exp_add]; ring
      _ ≤ K_trig * Real.exp (E_1D + (if u ≤ 10 then K_mid else K_tail - (7 / 5 : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (le_of_lt hK_trig_pos)
      _ = K_trig * Real.exp E_1D * (if u ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * u)) := by
          rw [Real.exp_add, mul_assoc]; split_ifs <;> rfl
  set dom1D : Fin 3 × ℝ → ℝ := fun p =>
    match p with
    | (⟨0, _⟩, s) => K_trig * Real.exp E_1D * (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ))))
    | (⟨1, _⟩, s) => K_trig * Real.exp E_1D * (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ))))
    | (⟨2, _⟩, _) => K_trig * Real.exp E_1D * Real.exp K_mid
  have hdom_nn : ∀ p, 0 ≤ dom1D p := fun ⟨⟨j, hj⟩, s⟩ => by
    match j, hj with
    | 0, _ => simp only [dom1D]; split_ifs <;> positivity
    | 1, _ => simp only [dom1D]; split_ifs <;> positivity
    | 2, _ => simp only [dom1D]; positivity
  have hdom_leg_int : IntegrableOn (fun s : ℝ =>
      if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ))))
      (Ioi (x0 q)) volume ∧
      ∫ s in Ioi (x0 q), (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ)))) ≤
        (A : ℝ) * (10 * Real.exp K_mid + Real.exp K_tail * (5 / 7 : ℝ)) := by
    have hsplit : Ioi (x0 q) = Ioc (x0 q) (10 * (A : ℝ)) ∪ Ioi (10 * (A : ℝ)) :=
      (Ioc_union_Ioi_eq_Ioi (by linarith [hx0_eq])).symm
    have hdisj : Disjoint (Ioc (x0 q) (10 * (A : ℝ))) (Ioi (10 * (A : ℝ))) :=
      Set.disjoint_left.mpr fun s h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
    have h1 : IntegrableOn (fun s : ℝ => if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ))))
        (Ioc (x0 q) (10 * (A : ℝ))) volume := by
      refine (integrableOn_const (C := Real.exp K_mid) (hs := measure_Ioc_lt_top.ne)).congr_fun (fun s hs => ?_) measurableSet_Ioc
      have : s / (A : ℝ) ≤ 10 := (div_le_iff₀ hA_pos).mpr hs.2
      simp [this]
    have h2 : IntegrableOn (fun s : ℝ => if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ))))
        (Ioi (10 * (A : ℝ))) volume := by
      have hexp_int : IntegrableOn (fun s : ℝ => Real.exp K_tail * Real.exp ((-(7 / (5 * (A : ℝ)))) * s))
          (Ioi (10 * (A : ℝ))) volume :=
        (integrableOn_exp_mul_Ioi (a := -(7 / (5 * (A : ℝ)))) (by linarith [show (0 : ℝ) < 7 / (5 * (A : ℝ)) by positivity]) (10 * (A : ℝ))).const_mul _
      refine hexp_int.congr_fun (fun s hs => ?_) measurableSet_Ioi
      have hgt : ¬(s / (A : ℝ) ≤ 10) := not_le.mpr ((lt_div_iff₀ hA_pos).mpr (mem_Ioi.mp hs))
      simp only [hgt, ↓reduceIte, ← Real.exp_add]
      congr 1; ring
    refine ⟨by rw [hsplit]; exact h1.union h2, ?_⟩
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi h1 h2]
    have hint1 : ∫ s in Ioc (x0 q) (10 * (A : ℝ)),
        (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ)))) ≤
        (A : ℝ) * (10 * Real.exp K_mid) := by
      have heq : ∫ s in Ioc (x0 q) (10 * (A : ℝ)),
          (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ)))) =
          ∫ _ in Ioc (x0 q) (10 * (A : ℝ)), Real.exp K_mid :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [(div_le_iff₀ hA_pos).mpr hs.2]
      rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [hx0_eq])]
      nlinarith [Real.exp_pos K_mid, hx0_eq]
    have hint2 : ∫ s in Ioi (10 * (A : ℝ)),
        (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ)))) ≤
        (A : ℝ) * (Real.exp K_tail * (5 / 7 : ℝ)) := by
      have heq : ∫ s in Ioi (10 * (A : ℝ)),
          (if s / (A : ℝ) ≤ 10 then Real.exp K_mid else Real.exp (K_tail - (7 / 5 : ℝ) * (s / (A : ℝ)))) =
          Real.exp K_tail * ∫ s in Ioi (10 * (A : ℝ)), Real.exp ((-(7 / (5 * (A : ℝ)))) * s) := by
        rw [← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hgt : ¬(s / (A : ℝ) ≤ 10) := not_le.mpr ((lt_div_iff₀ hA_pos).mpr (mem_Ioi.mp hs))
        simp only [hgt, ↓reduceIte, ← Real.exp_add]; congr 1; ring
      rw [heq, integral_exp_mul_Ioi (a := -(7 / (5 * (A : ℝ)))) (by linarith [show (0 : ℝ) < 7 / (5 * (A : ℝ)) by positivity]) (10 * (A : ℝ))]
      have h14 : Real.exp (-(7 / (5 * (A : ℝ))) * (10 * (A : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < 7 / (5 * (A : ℝ)) by positivity])
      have hdiv : (-Real.exp (-(7 / (5 * (A : ℝ))) * (10 * (A : ℝ))) / -(7 / (5 * (A : ℝ)))) =
          (A : ℝ) * (5 / 7 : ℝ) * Real.exp (-(7 / (5 * (A : ℝ))) * (10 * (A : ℝ))) := by
        field_simp [ne_of_gt hA_pos]
      rw [hdiv]
      have hmul : (A : ℝ) * (5 / 7 : ℝ) * Real.exp (-(7 / (5 * (A : ℝ))) * (10 * (A : ℝ))) ≤ (A : ℝ) * (5 / 7 : ℝ) := by nlinarith [hA_pos, h14]
      nlinarith [Real.exp_pos K_tail, hmul]
    linarith only [hint1, hint2]
  have hdom_int : Integrable dom1D (muPos q) ∧
      ∫ s, dom1D s ∂(muPos q) ≤ (A : ℝ) * K_trig * M_int * Real.exp E_1D := by
    have hemb0 : MeasurableEmbedding (Prod.mk (0 : Fin 3) : ℝ → Fin 3 × ℝ) :=
      { injective := fun _ _ h => (Prod.mk.inj h).2
        measurable := measurable_const.prodMk measurable_id
        measurableSet_image' := fun s hs => by
          have heq : Prod.mk (0 : Fin 3) '' s = ({0} : Set (Fin 3)) ×ˢ s := by
            ext ⟨j, y⟩; simp only [mem_image, mem_prod, mem_singleton_iff, Prod.mk.injEq]
            exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1.symm, h2 ▸ ha⟩, fun ⟨h1, hy⟩ => ⟨y, hy, h1.symm, rfl⟩⟩
          rw [heq]; exact (measurableSet_singleton 0).prod hs }
    have hemb1 : MeasurableEmbedding (Prod.mk (1 : Fin 3) : ℝ → Fin 3 × ℝ) :=
      { injective := fun _ _ h => (Prod.mk.inj h).2
        measurable := measurable_const.prodMk measurable_id
        measurableSet_image' := fun s hs => by
          have heq : Prod.mk (1 : Fin 3) '' s = ({1} : Set (Fin 3)) ×ˢ s := by
            ext ⟨j, y⟩; simp only [mem_image, mem_prod, mem_singleton_iff, Prod.mk.injEq]
            exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1.symm, h2 ▸ ha⟩, fun ⟨h1, hy⟩ => ⟨y, hy, h1.symm, rfl⟩⟩
          rw [heq]; exact (measurableSet_singleton 1).prod hs }
    have hemb2 : MeasurableEmbedding (Prod.mk (2 : Fin 3) : ℝ → Fin 3 × ℝ) :=
      { injective := fun _ _ h => (Prod.mk.inj h).2
        measurable := measurable_const.prodMk measurable_id
        measurableSet_image' := fun s hs => by
          have heq : Prod.mk (2 : Fin 3) '' s = ({2} : Set (Fin 3)) ×ˢ s := by
            ext ⟨j, y⟩; simp only [mem_image, mem_prod, mem_singleton_iff, Prod.mk.injEq]
            exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1.symm, h2 ▸ ha⟩, fun ⟨h1, hy⟩ => ⟨y, hy, h1.symm, rfl⟩⟩
          rw [heq]; exact (measurableSet_singleton 2).prod hs }
    have h0 : Integrable dom1D (Measure.map (Prod.mk (0 : Fin 3)) (volume.restrict (Ioi (x0 q)))) :=
      hemb0.integrable_map_iff.mpr (hdom_leg_int.1.const_mul _)
    have h1 : Integrable dom1D (Measure.map (Prod.mk (1 : Fin 3)) (volume.restrict (Ioi (x0 q)))) :=
      hemb1.integrable_map_iff.mpr (hdom_leg_int.1.const_mul _)
    have h2 : Integrable dom1D (Measure.map (Prod.mk (2 : Fin 3)) (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)))) :=
      hemb2.integrable_map_iff.mpr (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    refine ⟨by unfold muPos; exact (h0.add_measure h1).add_measure h2, ?_⟩
    unfold muPos
    rw [integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
      hemb0.integral_map, hemb1.integral_map, hemb2.integral_map]
    simp only [dom1D, MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioc]
    have hvol : (ENNReal.ofReal ((1 / 2 : ℝ) - (-1 / 2 : ℝ))).toReal = 1 := by norm_num
    rw [hvol, one_mul]
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by rw [hA_eq]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3]
    have hbd0 := mul_le_mul_of_nonneg_left hdom_leg_int.2 (by positivity : 0 ≤ K_trig * Real.exp E_1D)
    have hbd2 : K_trig * Real.exp E_1D * Real.exp K_mid ≤ (A : ℝ) * (K_trig * Real.exp E_1D * Real.exp K_mid) :=
      le_mul_of_one_le_left (by positivity) hA1
    unfold M_int; linarith only [hbd0, hbd2]
  set S_pos : Set (Fin 3 × ℝ) :=
    (({(0 : Fin 3), (1 : Fin 3)} : Set (Fin 3)) ×ˢ Ioi (x0 q)) ∪
    (({(2 : Fin 3)} : Set (Fin 3)) ×ˢ Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))
  have hS_meas : MeasurableSet S_pos :=
    ((MeasurableSet.of_discrete).prod measurableSet_Ioi).union
      ((MeasurableSet.of_discrete).prod measurableSet_Ioc)
  have hS_null : muPos q S_posᶜ = 0 := by
    unfold muPos
    have hm0 : Measurable (Prod.mk (0 : Fin 3) : ℝ → Fin 3 × ℝ) := measurable_const.prodMk measurable_id
    have hm1 : Measurable (Prod.mk (1 : Fin 3) : ℝ → Fin 3 × ℝ) := measurable_const.prodMk measurable_id
    have hm2 : Measurable (Prod.mk (2 : Fin 3) : ℝ → Fin 3 × ℝ) := measurable_const.prodMk measurable_id
    have h0 : Measure.map (Prod.mk (0 : Fin 3)) (volume.restrict (Ioi (x0 q))) S_posᶜ = 0 := by
      rw [Measure.map_apply hm0 hS_meas.compl, Measure.restrict_apply (hm0 hS_meas.compl)]
      have he : (Prod.mk (0 : Fin 3) ⁻¹' S_posᶜ) ∩ Ioi (x0 q) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hnot, hs⟩; exact hnot (Or.inl ⟨Or.inl rfl, hs⟩)
      rw [he, measure_empty]
    have h1 : Measure.map (Prod.mk (1 : Fin 3)) (volume.restrict (Ioi (x0 q))) S_posᶜ = 0 := by
      rw [Measure.map_apply hm1 hS_meas.compl, Measure.restrict_apply (hm1 hS_meas.compl)]
      have he : (Prod.mk (1 : Fin 3) ⁻¹' S_posᶜ) ∩ Ioi (x0 q) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hnot, hs⟩; exact hnot (Or.inl ⟨Or.inr rfl, hs⟩)
      rw [he, measure_empty]
    have h2 : Measure.map (Prod.mk (2 : Fin 3)) (volume.restrict (Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ))) S_posᶜ = 0 := by
      rw [Measure.map_apply hm2 hS_meas.compl, Measure.restrict_apply (hm2 hS_meas.compl)]
      have he : (Prod.mk (2 : Fin 3) ⁻¹' S_posᶜ) ∩ Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hnot, hs⟩; exact hnot (Or.inr ⟨rfl, hs⟩)
      rw [he, measure_empty]
    rw [Measure.add_apply, Measure.add_apply, h0, h1, h2]; simp
  have hg1D_le_dom_on : ∀ p ∈ S_pos, g1D p ≤ dom1D p := by
    intro ⟨⟨j, hj⟩, s⟩ hp
    match j, hj with
    | 0, _ =>
      have hs : x0 q < s := by
        rcases hp with ⟨_, hs⟩ | ⟨h2, _⟩
        · exact hs
        · simp at h2
      simpa only [g1D, dom1D, gammaPosParam, weightPosParam] using
        h1D_pt s (-1 / 2) (Or.inl (by norm_num)) (le_of_lt hs)
    | 1, _ =>
      have hs : x0 q < s := by
        rcases hp with ⟨_, hs⟩ | ⟨h2, _⟩
        · exact hs
        · simp at h2
      have hwn : ‖weightPosParam q z b d (⟨1, by omega⟩, s)‖ = ‖WposW q b d (z : ℝ) ((s : ℂ) + ((1 / 2 : ℝ) : ℂ) * I)‖ := by
        simp [weightPosParam]
      simpa only [g1D, dom1D, gammaPosParam, hwn] using
        h1D_pt s (1 / 2) (Or.inl (by norm_num)) (le_of_lt hs)
    | 2, _ =>
      have hs : s ∈ Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
        rcases hp with ⟨h01, _⟩ | ⟨_, hs⟩
        · simp at h01
        · exact hs
      have hwn : ‖weightPosParam q z b d (⟨2, by omega⟩, s)‖ = ‖WposW q b d (z : ℝ) ((x0 q : ℂ) + (s : ℂ) * I)‖ := by
        simp [weightPosParam, norm_mul]
      have hx0_le10 : x0 q / (A : ℝ) ≤ 10 := by
        rw [hx0_eq, div_le_iff₀ hA_pos]; linarith only [hA_pos]
      have hpt := h1D_pt (x0 q) s (Or.inr ⟨rfl, abs_le.mpr ⟨by linarith [hs.1], hs.2⟩⟩) le_rfl
      simpa only [g1D, dom1D, gammaPosParam, hwn, hx0_le10, ↓reduceIte] using hpt
  have hpi_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin C => muPos q),
      (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖gammaPosParam q (x j) - gammaPosParam q (x i)‖ ^ 2) *
        (∏ i : Fin C, ‖weightPosParam q z b d (x i)‖) ≤
      ((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) * ∏ i : Fin C, dom1D (x i) := by
    filter_upwards [ae_pi_mem_of_compl_null (C := C) hS_null] with x hx
    rw [vandermonde_scale hA_pos (fun i => gammaPosParam q (x i))]
    have hdf := discrete_frostman_bound (ν := nuPos bins) (R_ν := 2) (C_ν := C_ν)
      (by norm_num) (le_of_lt hC_ν) (nuPos_supp bins) (nuPos_integrable_prod hbins hsum)
      (nuPos_pot_integrable hbins) hlip (by omega) hr0 hrhalf (fun i => gammaPosParam q (x i) / (A : ℂ))
    rw [logEnergy_nuPos hbins hsum] at hdf
    have hprod_le : (∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (gammaPosParam q (x i) / (A : ℂ)))) *
        (∏ i : Fin C, ‖weightPosParam q z b d (x i)‖) ≤ ∏ i : Fin C, dom1D (x i) := by
      rw [← Finset.prod_mul_distrib]
      gcongr with i _
      exact hg1D_le_dom_on (x i) (hx i)
    calc ((A : ℝ) ^ (C * (C - 1)) *
            ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖gammaPosParam q (x j) / (A : ℂ) - gammaPosParam q (x i) / (A : ℂ)‖ ^ 2) *
          (∏ i : Fin C, ‖weightPosParam q z b d (x i)‖)
        ≤ ((A : ℝ) ^ (C * (C - 1)) *
            (Real.exp E_df * ∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (gammaPosParam q (x i) / (A : ℂ))))) *
          (∏ i : Fin C, ‖weightPosParam q z b d (x i)‖) := by
          gcongr
      _ = ((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) *
          ((∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential (nuPos bins) (gammaPosParam q (x i) / (A : ℂ)))) *
            (∏ i : Fin C, ‖weightPosParam q z b d (x i)‖)) := by ring
      _ ≤ ((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) * ∏ i : Fin C, dom1D (x i) := by gcongr
  have hint_bd := integral_pi_le_of_factorized_ae (by positivity) hdom_nn hdom_int.1 hdom_int.2 hpi_ae
  have hJq_bd : ‖(Matrix.of fun i j : Fin C => ∫ s, gammaPosParam q s ^ ((i : ℕ) + (j : ℕ)) * weightPosParam q z b d s ∂(muPos q)).det‖ /
      (hankelNormProd q : ℝ) ≤
      (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) *
        Real.exp E_df * ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C := by
    have h1 : ‖(Matrix.of fun i j : Fin C => ∫ s, gammaPosParam q s ^ ((i : ℕ) + (j : ℕ)) * weightPosParam q z b d s ∂(muPos q)).det‖ /
        (hankelNormProd q : ℝ) ≤
        ((1 / (C.factorial : ℝ)) * (((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) *
          ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C)) / (hankelNormProd q : ℝ) := by
      refine div_le_div_of_nonneg_right (le_trans hheine (mul_le_mul_of_nonneg_left hint_bd (by positivity))) (le_of_lt hnorm_pos)
    refine le_trans h1 (le_of_eq ?_)
    ring
  refine le_trans hJq_bd ?_
  have hsc_pos : 0 < ((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ)) := by
    refine div_pos (pow_pos hA_pos _) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos C)) hnorm_pos)
  have hrhs_exp : (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) *
      Real.exp E_df * ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C =
      Real.exp (Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) +
        (E_df + (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D))) := by
    have hbase : (A : ℝ) * K_trig * M_int * Real.exp E_1D =
        Real.exp (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D) := by
      calc (A : ℝ) * K_trig * M_int * Real.exp E_1D
          = Real.exp (Real.log (A : ℝ)) * Real.exp (Real.log (K_trig * M_int)) * Real.exp E_1D := by
            rw [Real.exp_log hA_pos, Real.exp_log (mul_pos hK_trig_pos hM_int_pos)]; ring
        _ = Real.exp (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D) := by
            rw [← Real.exp_add, ← Real.exp_add]
    calc (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) *
          Real.exp E_df * ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C
        = Real.exp (Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ)))) *
          (Real.exp E_df * Real.exp ((C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D))) := by
          rw [Real.exp_log hsc_pos, hbase, ← Real.exp_nat_mul]; ring
      _ = Real.exp (Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) +
            (E_df + (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D))) := by
          rw [← Real.exp_add, ← Real.exp_add]
  rw [hrhs_exp]
  refine Real.exp_le_exp.mpr ?_
  have hpart1 : Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) ≤
      (A : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8)) + ε / 3) := hQ_sc q hodd hq_sc
  have hpart2 : (C : ℝ) * ((C : ℝ) - 2) * supVal - (C : ℝ) ^ 2 * posEnergy bins ≤
      (A : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (supVal - posEnergy bins) + ε / 3) := by
    have hdiff_id : (C : ℝ) * ((C : ℝ) - 2) * supVal - (C : ℝ) ^ 2 * posEnergy bins -
        (A : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (supVal - posEnergy bins)) =
        (-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal - ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * posEnergy bins := by
      rw [hC_eq]; ring
    have habs_bd : (-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal - ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * posEnergy bins ≤
        ((5 / 2 : ℝ) * (q : ℝ) + 1) * (|supVal| + |posEnergy bins|) := by
      have h1 : (-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal ≤ ((5 / 8 : ℝ) * (A : ℝ) + 3 / 4) * |supVal| := by
        calc _ ≤ |(-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal| := le_abs_self _
          _ = |-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4| * |supVal| := abs_mul _ _
          _ = ((5 / 8 : ℝ) * (A : ℝ) + 3 / 4) * |supVal| := by
              rw [abs_of_neg (by linarith only [hA_pos])]; ring
      have h2 : -(((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * posEnergy bins) ≤ ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * |posEnergy bins| := by
        calc _ ≤ |((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * posEnergy bins| := neg_le_abs _
          _ = ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * |posEnergy bins| := by
              rw [abs_mul, abs_of_pos (by linarith only [hA_pos])]
      have h3 : (5 / 8 : ℝ) * (A : ℝ) = (5 / 2 : ℝ) * (q : ℝ) := by rw [hA_eq]; ring
      nlinarith only [h1, h2, h3, abs_nonneg supVal, abs_nonneg (posEnergy bins)]
    have hc2_lt := (div_lt_iff₀ (show (0 : ℝ) < 16 * (q : ℝ) ^ 2 by positivity)).mp (hQ_c2 q hq_c2)
    have hA2_eq : (A : ℝ) ^ 2 = 16 * (q : ℝ) ^ 2 := by rw [hA_eq]; ring
    have hc2_bd : ((5 / 2 : ℝ) * (q : ℝ) + 1) * (|supVal| + |posEnergy bins|) ≤ (A : ℝ) ^ 2 * (ε / 3) := by
      rw [hA2_eq]; linarith only [hc2_lt]
    linarith only [hdiff_id, habs_bd, hc2_bd]
  have hpart3 : (C : ℝ) * |Real.log r| + 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) +
      (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 12 + 2 * (C : ℝ) * slip) ≤
      (A : ℝ) ^ 2 * (ε / 3) := by
    have hlog8q_nn : 0 ≤ Real.log (8 * (q : ℝ)) :=
      Real.log_nonneg (by linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    have hlogr : |Real.log r| = Real.log (C : ℝ) := by
      unfold r; rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ C by omega)))]
    have hlogC : Real.log (C : ℝ) ≤ Real.log (8 * (q : ℝ)) :=
      Real.log_le_log hC_pos (by linarith only [hC_le_3q, show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    have hlogA : Real.log (A : ℝ) ≤ Real.log (8 * (q : ℝ)) :=
      Real.log_le_log hA_pos (by rw [hA_eq]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    have hlog2A : |Real.log (1 / (2 * (A : ℝ)))| = Real.log (8 * (q : ℝ)) := by
      have h2A : 2 * (A : ℝ) = 8 * (q : ℝ) := by rw [hA_eq]; ring
      rw [h2A, one_div, Real.log_inv, abs_neg, abs_of_nonneg hlog8q_nn]
    have h2Cslip : 2 * (C : ℝ) * slip ≤ C_ν * (1 + Real.log (8 * (q : ℝ))) := by
      unfold slip; rw [hlog2A]
      have hCA : (C : ℝ) / (A : ℝ) ≤ 1 := by
        rw [div_le_one hA_pos, hA_eq]; linarith only [hC_le_3q, show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3]
      have hrew : 2 * (C : ℝ) * (C_ν * (1 / (2 * (A : ℝ))) * (1 + Real.log (8 * (q : ℝ)))) =
          ((C : ℝ) / (A : ℝ)) * (C_ν * (1 + Real.log (8 * (q : ℝ)))) := by
        field_simp [ne_of_gt hA_pos]
      rw [hrew]
      exact mul_le_of_le_one_left (by positivity) hCA
    have h2C2r : 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) ≤
        (C : ℝ) * (2 * C_ν * (1 + Real.log (8 * (q : ℝ)))) := by
      have hrew : 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) =
          (C : ℝ) * (2 * C_ν * (1 + Real.log (C : ℝ))) := by
        rw [hlogr]; unfold r; field_simp [ne_of_gt hC_pos]
      rw [hrew]; gcongr
    have hlogKM : Real.log (K_trig * M_int) ≤ |Real.log (K_trig * M_int)| := le_abs_self _
    have hcomb : (C : ℝ) * |Real.log r| + 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) +
        (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 12 + 2 * (C : ℝ) * slip) ≤
        (C : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) := by
      have h1 : (C : ℝ) * |Real.log r| ≤ (C : ℝ) * Real.log (8 * (q : ℝ)) := by rw [hlogr]; gcongr
      have h2 : (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 12 + 2 * (C : ℝ) * slip) ≤
          (C : ℝ) * (11 * Real.log (8 * (q : ℝ)) + |Real.log (K_trig * M_int)| + 12 + C_ν * (1 + Real.log (8 * (q : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
        linarith only [hlogA, hlogKM, h2Cslip]
      have h3 : (C : ℝ) * (Real.log (8 * (q : ℝ)) + 2 * C_ν * (1 + Real.log (8 * (q : ℝ))) +
          (11 * Real.log (8 * (q : ℝ)) + |Real.log (K_trig * M_int)| + 12 + C_ν * (1 + Real.log (8 * (q : ℝ))))) ≤
          (C : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
        unfold B_err; nlinarith only [hC_ν, hlog8q_nn]
      linarith only [h1, h2C2r, h2, h3]
    have hC3q : (C : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) ≤
        3 * (q : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) :=
      mul_le_mul_of_nonneg_right hC_le_3q (by positivity)
    have herr_lt := (div_lt_iff₀ (show (0 : ℝ) < 16 * (q : ℝ) ^ 2 by positivity)).mp (hQ_err q hq_err)
    have hA2_eq : (A : ℝ) ^ 2 = 16 * (q : ℝ) ^ 2 := by rw [hA_eq]; ring
    have herr_bd : 3 * (q : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) ≤ (A : ℝ) ^ 2 * (ε / 3) := by
      rw [hA2_eq]; linarith only [herr_lt]
    linarith only [hcomb, hC3q, herr_bd]
  have hsum_eq : E_df + (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D) =
      ((C : ℝ) * ((C : ℝ) - 2) * supVal - (C : ℝ) ^ 2 * posEnergy bins) +
      ((C : ℝ) * |Real.log r| + 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) +
        (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 12 + 2 * (C : ℝ) * slip)) := by
    unfold E_df E_1D; ring
  have hEup : E_up_plus z (posPotential bins) (posEnergy bins) =
      (5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8) + supVal - posEnergy bins) := rfl
  rw [hEup, hsum_eq]
  linarith only [hpart1, hpart2, hpart3]

/-! ### Part 2: Proposition 6.4(2) — Negative Regime (`z ≤ -1`, including `z = -1`) -/

private lemma continuous_VR_gammaMinusPt {κ : ℝ} (hκ0 : 0 < κ) :
    Continuous (fun y : ℝ => VR (gammaMinusPt κ y)) := by
  have hcont_g : Continuous (gammaMinusPt κ) := continuous_gammaMinusPt κ
  have hslit_add : ∀ c : ℝ, -(1 / 8 : ℝ) < c →
      Continuous (fun y : ℝ => ((gammaMinusPt κ y + (c : ℂ)) * Complex.log (gammaMinusPt κ y + (c : ℂ))).re) := by
    intro c hc
    have hmap : Continuous (fun y : ℝ => gammaMinusPt κ y + (c : ℂ)) := hcont_g.add continuous_const
    refine Complex.continuous_re.comp (hmap.mul (Continuous.clog hmap fun y => Or.inl ?_))
    simp only [add_re, ofReal_re, gammaMinusPt_re]
    linarith [mul_nonneg (le_of_lt hκ0) (abs_nonneg y)]
  have hcont_sub : Continuous (fun y : ℝ =>
      ((gammaMinusPt κ y - (1 / 8 : ℂ)) * Complex.log (gammaMinusPt κ y - (1 / 8 : ℂ))).re) := by
    set f : ℝ → ℂ := fun y => gammaMinusPt κ y - (1 / 8 : ℂ)
    have hf_cont : Continuous f := hcont_g.sub continuous_const
    have hf0 : f 0 = 0 := by
      unfold f gammaMinusPt; apply Complex.ext <;> simp
    refine Complex.continuous_re.comp ?_
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y = 0
    · subst hy
      rw [Metric.continuousAt_iff]
      intro δ hδ
      have ht : Tendsto (fun z : ℂ => ‖z‖ * (|Real.log ‖z‖| + Real.pi)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x * (|Real.log x| + Real.pi)) (𝓝[>] 0) (𝓝 0) := by
          have hl := tendsto_mul_log_nhdsGT_zero
          have h2 : Tendsto (fun x : ℝ => x * (-Real.log x + Real.pi)) (𝓝[>] 0) (𝓝 0) := by
            have := (hl.neg).add ((continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const Real.pi)
            simpa [mul_add, mul_neg] using this
          refine h2.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
          rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hx.1) (le_of_lt hx.2))]
        exact h1.comp tendsto_norm_nhdsNE_zero
      obtain ⟨r, hr0, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht δ hδ
      obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := 0)) r hr0
      refine ⟨η, hη0, fun t ht => ?_⟩
      change dist (f t * Complex.log (f t)) (f 0 * Complex.log (f 0)) < δ
      rw [hf0, zero_mul, dist_eq_norm, sub_zero]
      by_cases hft : f t = 0
      · rw [hft, zero_mul, norm_zero]; exact hδ
      · rw [norm_mul]
        have hlog_bd : ‖Complex.log (f t)‖ ≤ |Real.log ‖f t‖| + Real.pi := by
          calc ‖Complex.log (f t)‖ ≤ |(Complex.log (f t)).re| + |(Complex.log (f t)).im| := Complex.norm_le_abs_re_add_abs_im _
            _ = |Real.log ‖f t‖| + |(f t).arg| := by rw [Complex.log_re, Complex.log_im]
            _ ≤ |Real.log ‖f t‖| + Real.pi := by linarith [Complex.abs_arg_le_pi (f t)]
        have hdist : dist (f t) 0 < r := by simpa [hf0] using hη ht
        have hlt : ‖f t‖ * (|Real.log ‖f t‖| + Real.pi) < δ := by
          have := hr hft hdist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_bd (norm_nonneg _)) hlt
    · have hre : 0 < (f y).re := by
        have hf_re : (f y).re = κ * |y| := by
          simp only [f, sub_re, gammaMinusPt_re, div_ofNat_re, one_re, Complex.re_ofNat]; ring
        rw [hf_re]
        exact mul_pos hκ0 (abs_pos.mpr hy)
      exact (hf_cont.continuousAt).mul (ContinuousAt.clog hf_cont.continuousAt (Or.inl hre))
  have h1 : Continuous (fun y : ℝ => (gammaMinusPt κ y * Complex.log (gammaMinusPt κ y)).re) := by
    simpa using hslit_add 0 (by norm_num)
  have h2 : Continuous (fun y : ℝ => ((gammaMinusPt κ y + 1) * Complex.log (gammaMinusPt κ y + 1)).re) := by
    simpa using hslit_add 1 (by norm_num)
  have hmul2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by simp [mul_re]
  have hVR_eq : (fun y : ℝ => VR (gammaMinusPt κ y)) =
      fun y : ℝ => -(1 / 4 : ℝ) * Real.log (1 / 8) +
        (3 * (gammaMinusPt κ y * Complex.log (gammaMinusPt κ y)).re -
         2 * ((gammaMinusPt κ y - (1 / 8 : ℂ)) * Complex.log (gammaMinusPt κ y - (1 / 8 : ℂ))).re -
         ((gammaMinusPt κ y + 1) * Complex.log (gammaMinusPt κ y + 1)).re) := by
    ext y; unfold VR
    have hmul3 : ∀ z : ℂ, ((3 : ℂ) * z).re = 3 * z.re := fun z => by simp [mul_re]
    simp only [sub_re, mul_assoc, hmul2, hmul3]
  rw [hVR_eq]
  exact continuous_const.add (((continuous_const.mul h1).sub (continuous_const.mul hcont_sub)).sub h2)

/-- **Proposition 6.4(2) (Negative Regime `z ≤ -1`)**:
For any `z ≤ -1`, `κ ∈ (0, 1/2]`, valid negative-regime bin configuration `bins`, and `ε > 0`,
for all sufficiently large odd integers `q`,
`|(Jq q z a b d : ℝ)| ≤ Real.exp ((paramA q : ℝ) ^ 2 * (E_up_minus z κ (negPotential κ bins) (negEnergy κ bins) + ε))`. -/
theorem prop_6_4_heine_frostman_neg {z a b d : ℤ} (hz : z ≤ -1) {κ : ℝ} (hκ0 : 0 < κ) (hκhalf : κ ≤ 1 / 2)
    (hrel : (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) + (d : ℝ) * dilog (1 / (z : ℝ)) = 0)
    (bins : List (ℤ × ℤ × ℤ))
    (hbins : ∀ bk ∈ bins, 0 ≤ bk.1 ∧ bk.1 < bk.2.1 ∧ bk.2.1 ≤ S ∧ 0 ≤ bk.2.2)
    (hsum : (bins.map (·.2.2)).sum = S)
    (hbdd : BddAbove ((fun y => 2 * negPotential κ bins (gammaMinusPt κ y) +
      Q_minus z κ (gammaMinusPt κ y)) '' univ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₂ : ℕ, ∀ q : ℕ, Odd q → Q₂ ≤ q →
      |(Jq q z a b d : ℝ)| ≤
        Real.exp ((paramA q : ℝ) ^ 2 *
          (E_up_minus z κ (negPotential κ bins) (negEnergy κ bins) + ε)) := by
  haveI : IsProbabilityMeasure (nuNeg κ bins) := ⟨nuNeg_univ κ hbins hsum⟩
  haveI : NullSingletonClass (nuNeg κ bins) := nuNeg_noAtoms κ bins
  obtain ⟨C_ν, hC_ν, hlip⟩ := nuNeg_log_lipschitz κ hbins
  set supVal : ℝ := sSup ((fun y => 2 * negPotential κ bins (gammaMinusPt κ y) +
    Q_minus z κ (gammaMinusPt κ y)) '' univ)
  have hcont_pot : Continuous (fun y : ℝ => negPotential κ bins (gammaMinusPt κ y)) := by
    have heq : (fun y : ℝ => negPotential κ bins (gammaMinusPt κ y)) =
        fun y : ℝ => logPotential (nuNeg κ bins) (gammaMinusPt κ y) := by
      ext y; exact (logPotential_nuNeg hbins hsum y).symm
    rw [heq]
    exact (continuous_logPotential_nuNeg κ hbins).comp (continuous_gammaMinusPt κ)
  have hcont_mid : Continuous (fun y : ℝ =>
      4 * negPotential κ bins (gammaMinusPt κ y) +
      (12 / 5 : ℝ) * (VR (gammaMinusPt κ y) - (gammaMinusPt κ y).re * Real.log |(z : ℝ)| - Real.pi * |y|)) := by
    refine (continuous_const.mul hcont_pot).add (continuous_const.mul ?_)
    exact ((continuous_VR_gammaMinusPt hκ0).sub ((Complex.continuous_re.comp (continuous_gammaMinusPt κ)).mul continuous_const)).sub
      (continuous_const.mul continuous_abs)
  obtain ⟨K_mid, hK_mid⟩ := (isCompact_Icc (a := (-6 : ℝ)) (b := 6)).exists_bound_of_continuousOn hcont_mid.continuousOn
  set K_tail : ℝ := 4 * Real.log 4 + 12 / 5
  set M_int : ℝ := 12 * Real.exp K_mid + (2 / 5 : ℝ) * Real.exp K_tail
  have hM_int_pos : 0 < M_int := by positivity
  have hz_abs_ge : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (z : ℝ) ≤ -1 := by exact_mod_cast hz
    rw [abs_of_neg (by linarith)]; linarith
  have hlogz_nn : 0 ≤ Real.log |(z : ℝ)| := Real.log_nonneg hz_abs_ge
  obtain ⟨K₀, hK₀, htrig⟩ := trig_bounds_gamma_minus hκ0
  set K_trig : ℝ := (1 / (2 * Real.pi)) * K₀ *
    ((|(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)|) + |(d : ℝ)| * (Real.pi * K₀)) * (κ + 1) + 1
  have hK_trig_pos : 0 < K_trig := by positivity
  obtain ⟨Q_sc, hQ_sc⟩ := log_hankel_scaling_le (ε := ε / 3) (by positivity)
  set B_err : ℝ := 10 + |Real.log (K_trig * M_int)| + 4 * C_ν
  have hB_err_nn : 0 ≤ B_err := by unfold B_err; positivity
  have htend_err : Tendsto (fun q : ℕ =>
      (3 * (q : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ)))) / (16 * (q : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun q : ℕ => Real.log (8 * (q : ℝ)) / (8 * (q : ℝ))) atTop (𝓝 0) :=
      tendsto_log_div_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h3 : Tendsto (fun q : ℕ =>
        (3 * B_err / 16) * ((q : ℝ)⁻¹) +
        (24 * (15 + 4 * C_ν) / 16) * (Real.log (8 * (q : ℝ)) / (8 * (q : ℝ)))) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 * B_err / 16)).add
        (h2.const_mul (24 * (15 + 4 * C_ν) / 16))
      simpa using h
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [ne_of_gt hqr]; ring
  obtain ⟨Q_err, hQ_err⟩ := eventually_atTop.mp (htend_err.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  have htend_c2 : Tendsto (fun q : ℕ =>
      ((5 / 2 : ℝ) * (q : ℝ) + 1) * (|supVal| + |negEnergy κ bins|) / (16 * (q : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((5 / 2 : ℝ) * (|supVal| + |negEnergy κ bins|) / 16)).add
      (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2).const_mul ((|supVal| + |negEnergy κ bins|) / 16))
    simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [Function.comp_apply, Pi.pow_apply, inv_pow]
    field_simp [ne_of_gt hqr]
  obtain ⟨Q_c2, hQ_c2⟩ := eventually_atTop.mp (htend_c2.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  refine ⟨max 3 (max Q_sc (max Q_err Q_c2)), fun q hodd hq => ?_⟩
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq
  have hq_sc : Q_sc ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hq)
  have hq_err : Q_err ≤ q := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq))
  have hq_c2 : Q_c2 ≤ q := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hq))
  set A : ℕ := paramA q
  set C : ℕ := paramC q
  have hA_eq : (A : ℝ) = 4 * (q : ℝ) := by unfold A paramA; push_cast; ring
  have hC_eq : (C : ℝ) = (5 / 8 : ℝ) * (A : ℝ) + 1 / 2 := by
    obtain ⟨m, rfl⟩ := hodd
    have h1 : 2 * C = 5 * (2 * m + 1) + 1 := by unfold C paramC; omega
    have h2 : (2 : ℝ) * (C : ℝ) = 5 * ((2 * m + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    rw [hA_eq]; linarith only [h2]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by rw [hA_eq]; positivity
  have hC_ge2 : 2 ≤ C := by unfold C paramC; omega
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC_le_3q : (C : ℝ) ≤ 3 * (q : ℝ) := by
    have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith only [hC_eq, hA_eq, hq3r]
  have hx0_eq : x0 q = (A : ℝ) / 8 := by
    unfold x0; obtain ⟨m, rfl⟩ := hodd
    have hB : 2 * paramB (2 * m + 1) = 2 * m := by unfold paramB; omega
    have hBr : (2 : ℝ) * (paramB (2 * m + 1) : ℝ) = (2 * m : ℕ) := by exact_mod_cast hB
    rw [hA_eq]; push_cast at hBr ⊢; linarith only [hBr]
  have hnorm_pos : (0 : ℝ) < (hankelNormProd q : ℝ) := by
    unfold hankelNormProd; push_cast
    exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) 2
  have hJq_eq : |(Jq q z a b d : ℝ)| = |((Hq q z a b d).det : ℝ)| / (hankelNormProd q : ℝ) := by
    unfold Jq; rw [Rat.cast_div, abs_div, abs_of_pos hnorm_pos]
  rw [hJq_eq, abs_det_Hq_eq_norm_complex]
  set wNeg : ℝ → ℂ := fun y => WnegX q b d |(z : ℝ)| (gammaNegPt q κ y) * gammaNegDeriv κ y
  have h24 : ∀ i j : Fin C,
      Integrable (fun y => gammaNegPt q κ y ^ ((i : ℕ) + (j : ℕ)) * wNeg y) volume ∧
      (Lq q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) : ℂ) =
        ∫ y, gammaNegPt q κ y ^ ((i : ℕ) + (j : ℕ)) * wNeg y :=
    fun i j => prop_2_4_contour_neg q hz hκ0 hrel ((i : ℕ) + (j : ℕ))
  have hmat_eq : (Matrix.of fun i j : Fin C => (Lq q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ))) : ℂ)) =
      Matrix.of fun i j : Fin C => ∫ y, gammaNegPt q κ y ^ ((i : ℕ) + (j : ℕ)) * wNeg y := by
    ext i j; exact (h24 i j).2
  rw [hmat_eq]
  have hheine := heine_det_norm_le (gammaNegPt q κ) wNeg (fun i j => (h24 i j).1)
  set r : ℝ := 1 / (C : ℝ)
  have hr0 : 0 < r := by positivity
  have hrhalf : r ≤ 1 / 2 := by
    unfold r; rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith [show (2 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC_ge2]
  set E_df : ℝ := -(C : ℝ) ^ 2 * negEnergy κ bins + (C : ℝ) * |Real.log r| +
    2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|)
  set E_1D : ℝ := 10 * Real.log (A : ℝ) + 10 + ((C : ℝ) - 2) * supVal
  set dom1D : ℝ → ℝ := fun y =>
    K_trig * Real.exp E_1D *
      ((Icc (-(6 * (A : ℝ))) (6 * (A : ℝ))).indicator (fun _ => Real.exp K_mid) y +
       Real.exp K_tail * Real.exp (-((5 / (A : ℝ)) * |y|)))
  have hdom_nn : ∀ y, 0 ≤ dom1D y := fun y => by
    unfold dom1D
    have h1 : 0 ≤ (Icc (-(6 * (A : ℝ))) (6 * (A : ℝ))).indicator (fun _ => Real.exp K_mid) y :=
      indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos K_mid)) y
    have h2 : 0 ≤ Real.exp K_tail * Real.exp (-((5 / (A : ℝ)) * |y|)) := by positivity
    exact mul_nonneg (by positivity) (add_nonneg h1 h2)
  have hscale_pt : ∀ y : ℝ, gammaNegPt q κ y / (A : ℂ) = gammaMinusPt κ (y / (A : ℝ)) := fun y => by
    unfold gammaNegPt gammaMinusPt
    rw [← Complex.ofReal_natCast A, hx0_eq, abs_div, abs_of_pos hA_pos]
    apply Complex.ext
    · rw [div_ofReal_re]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      field_simp [ne_of_gt hA_pos]
    · rw [div_ofReal_im]
      simp
  have h1D_pt : ∀ y : ℝ,
      Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (gammaNegPt q κ y / (A : ℂ))) * ‖wNeg y‖ ≤ dom1D y := by
    intro y
    set t : ℂ := gammaNegPt q κ y
    set u : ℝ := y / (A : ℝ)
    have ht_div : t / (A : ℂ) = gammaMinusPt κ u := hscale_pt y
    have ht_re : x0 q ≤ t.re := by
      simp only [t, gammaNegPt, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      linarith [mul_nonneg (le_of_lt hκ0) (abs_nonneg y)]
    have hRq_pos : 0 < ‖RqC q t‖ := norm_RqC_pos_of_re_ge ht_re
    have hRq := log_norm_RqC_le hodd hq3 ht_re
    rw [ht_div] at hRq
    have htrig_y := htrig (paramB q : ℤ) y
    have ht_eq_tr : t = (((paramB q : ℤ) : ℝ) + 1 / 2 + κ * |y| : ℝ) + (y : ℂ) * I := by
      unfold t gammaNegPt x0; push_cast; rfl
    rw [← ht_eq_tr] at htrig_y
    have hderiv_le : ‖gammaNegDeriv κ y‖ ≤ κ + 1 := by
      unfold gammaNegDeriv; rw [norm_neg]
      split_ifs
      · calc ‖(κ : ℂ) + I‖ ≤ ‖(κ : ℂ)‖ + ‖I‖ := norm_add_le _ _
          _ = κ + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ0, Complex.norm_I]
      · calc ‖-(κ : ℂ) + I‖ ≤ ‖-(κ : ℂ)‖ + ‖I‖ := norm_add_le _ _
          _ = κ + 1 := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ0, Complex.norm_I]
    have hw_bd : ‖wNeg y‖ ≤ K_trig * Real.exp (Real.log ‖RqC q t‖ - t.re * Real.log |(z : ℝ)| - Real.pi * |y|) := by
      unfold wNeg WnegX
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_neg_mul_log]
      have hpref : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hpref]
      have hbr : ‖(-(b : ℂ) - (d : ℂ) * (Real.log |(z : ℝ)| : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ ≤
          (|(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)|) + |(d : ℝ)| * (Real.pi * K₀) := by
        calc _ ≤ ‖-(b : ℂ) - (d : ℂ) * (Real.log |(z : ℝ)| : ℂ)‖ +
                ‖(d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ := norm_sub_le _ _
          _ ≤ _ := add_le_add
              (calc ‖-(b : ℂ) - (d : ℂ) * (Real.log |(z : ℝ)| : ℂ)‖
                  ≤ ‖-(b : ℂ)‖ + ‖(d : ℂ) * (Real.log |(z : ℝ)| : ℂ)‖ := norm_sub_le _ _
                _ = |(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)| := by
                    rw [norm_neg, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogz_nn])
              (by rw [mul_div_assoc, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
                    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrig_y.2 (le_of_lt Real.pi_pos)) (abs_nonneg _))
      have hK_ge : (1 / (2 * Real.pi)) * K₀ *
          ((|(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)|) + |(d : ℝ)| * (Real.pi * K₀)) * (κ + 1) ≤ K_trig := by
        unfold K_trig; linarith
      have hexp_eq : Real.exp (Real.log ‖RqC q t‖ - t.re * Real.log |(z : ℝ)| - Real.pi * |y|) =
          ‖RqC q t‖ * Real.exp (-(t.re * Real.log |(z : ℝ)|)) * Real.exp (-(Real.pi * |y|)) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hRq_pos]
      rw [hexp_eq]
      have hcomb : (1 / (2 * Real.pi)) * ‖RqC q t‖ * Real.exp (-(t.re * Real.log |(z : ℝ)|)) *
          ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t)‖ *
          ‖(-(b : ℂ) - (d : ℂ) * (Real.log |(z : ℝ)| : ℂ)) -
            (d : ℂ) * ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * t) / Complex.sin ((Real.pi : ℂ) * t))‖ *
          ‖gammaNegDeriv κ y‖ ≤
          (1 / (2 * Real.pi)) * ‖RqC q t‖ * Real.exp (-(t.re * Real.log |(z : ℝ)|)) *
          (K₀ * Real.exp (-(Real.pi * |y|))) *
          ((|(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)|) + |(d : ℝ)| * (Real.pi * K₀)) *
          (κ + 1) := by
        gcongr
        · exact htrig_y.1
      refine le_trans hcomb ?_
      have h1 : (1 / (2 * Real.pi)) * ‖RqC q t‖ * Real.exp (-(t.re * Real.log |(z : ℝ)|)) *
          (K₀ * Real.exp (-(Real.pi * |y|))) *
          ((|(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)|) + |(d : ℝ)| * (Real.pi * K₀)) * (κ + 1) =
          ((1 / (2 * Real.pi)) * K₀ * ((|(b : ℝ)| + |(d : ℝ)| * Real.log |(z : ℝ)|) + |(d : ℝ)| * (Real.pi * K₀)) * (κ + 1)) *
          (‖RqC q t‖ * Real.exp (-(t.re * Real.log |(z : ℝ)|)) * Real.exp (-(Real.pi * |y|))) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hK_ge (by positivity)
    have hpot_eq : logPotential (nuNeg κ bins) (t / (A : ℂ)) = negPotential κ bins (gammaMinusPt κ u) := by
      rw [ht_div]; exact logPotential_nuNeg hbins hsum u
    have htre_eq : t.re = (A : ℝ) * (gammaMinusPt κ u).re := by
      rw [gammaMinusPt_re]; simp only [t, gammaNegPt, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      rw [hx0_eq]; unfold u; rw [abs_div, abs_of_pos hA_pos]; field_simp [ne_of_gt hA_pos]
    have habsy_eq : |y| = (A : ℝ) * |u| := by
      unfold u; rw [abs_div, abs_of_pos hA_pos]; field_simp [ne_of_gt hA_pos]
    have hident : 2 * (C : ℝ) * negPotential κ bins (gammaMinusPt κ u) +
        (A : ℝ) * (VR (gammaMinusPt κ u) - (gammaMinusPt κ u).re * Real.log |(z : ℝ)| - Real.pi * |u|) =
        ((C : ℝ) - 2) * (2 * negPotential κ bins (gammaMinusPt κ u) + Q_minus z κ (gammaMinusPt κ u)) +
        (4 * negPotential κ bins (gammaMinusPt κ u) +
          (12 / 5 : ℝ) * (VR (gammaMinusPt κ u) - (gammaMinusPt κ u).re * Real.log |(z : ℝ)| - Real.pi * |u|)) := by
      unfold Q_minus; rw [gammaMinusPt_im, hC_eq]; ring
    have hsup_le : 2 * negPotential κ bins (gammaMinusPt κ u) + Q_minus z κ (gammaMinusPt κ u) ≤ supVal :=
      le_csSup hbdd ⟨u, mem_univ u, rfl⟩
    have hC2_nn : 0 ≤ (C : ℝ) - 2 := by linarith [show (2 : ℝ) ≤ (C : ℝ) by exact_mod_cast hC_ge2]
    have hrem_le : 4 * negPotential κ bins (gammaMinusPt κ u) +
        (12 / 5 : ℝ) * (VR (gammaMinusPt κ u) - (gammaMinusPt κ u).re * Real.log |(z : ℝ)| - Real.pi * |u|) ≤
        if |u| ≤ 6 then K_mid else K_tail - 5 * |u| := by
      split_ifs with hu6
      · have h1 := hK_mid u (abs_le.mp hu6); rw [Real.norm_eq_abs] at h1; exact (abs_le.mp h1).2
      · exact neg_tail_exp_bound hz hκ0 hκhalf hbins hsum (le_of_not_ge hu6)
    have hexp_bound : 2 * (C : ℝ) * logPotential (nuNeg κ bins) (t / (A : ℂ)) +
        (Real.log ‖RqC q t‖ - t.re * Real.log |(z : ℝ)| - Real.pi * |y|) ≤
        E_1D + (if |u| ≤ 6 then K_mid else K_tail - 5 * |u|) := by
      rw [hpot_eq, htre_eq, habsy_eq]
      have h2 : ((C : ℝ) - 2) * (2 * negPotential κ bins (gammaMinusPt κ u) + Q_minus z κ (gammaMinusPt κ u)) ≤
          ((C : ℝ) - 2) * supVal := mul_le_mul_of_nonneg_left hsup_le hC2_nn
      unfold E_1D; linarith only [hRq, hident, h2, hrem_le]
    have hdom_ge : (if |u| ≤ 6 then Real.exp K_mid else Real.exp (K_tail - 5 * |u|)) ≤
        (Icc (-(6 * (A : ℝ))) (6 * (A : ℝ))).indicator (fun _ => Real.exp K_mid) y +
          Real.exp K_tail * Real.exp (-((5 / (A : ℝ)) * |y|)) := by
      split_ifs with hu6
      · have hy_mem : y ∈ Icc (-(6 * (A : ℝ))) (6 * (A : ℝ)) := by
          have := abs_le.mp hu6
          have h1 : -(6 * (A : ℝ)) ≤ y := by
            have := (le_div_iff₀ hA_pos).mp this.1; linarith
          have h2 : y ≤ 6 * (A : ℝ) := by
            have := (div_le_iff₀ hA_pos).mp this.2; linarith
          exact ⟨h1, h2⟩
        rw [indicator_of_mem hy_mem]
        linarith [show 0 ≤ Real.exp K_tail * Real.exp (-((5 / (A : ℝ)) * |y|)) by positivity]
      · have h1 : 0 ≤ (Icc (-(6 * (A : ℝ))) (6 * (A : ℝ))).indicator (fun _ => Real.exp K_mid) y :=
          indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos K_mid)) y
        have h2 : Real.exp (K_tail - 5 * |u|) = Real.exp K_tail * Real.exp (-((5 / (A : ℝ)) * |y|)) := by
          rw [← Real.exp_add]; congr 1; rw [habsy_eq]; field_simp [ne_of_gt hA_pos]; ring
        linarith only [h1, h2]
    calc Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (t / (A : ℂ))) * ‖wNeg y‖
        ≤ Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (t / (A : ℂ))) *
          (K_trig * Real.exp (Real.log ‖RqC q t‖ - t.re * Real.log |(z : ℝ)| - Real.pi * |y|)) :=
          mul_le_mul_of_nonneg_left hw_bd (le_of_lt (Real.exp_pos _))
      _ = K_trig * Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (t / (A : ℂ)) +
            (Real.log ‖RqC q t‖ - t.re * Real.log |(z : ℝ)| - Real.pi * |y|)) := by rw [Real.exp_add]; ring
      _ ≤ K_trig * Real.exp (E_1D + (if |u| ≤ 6 then K_mid else K_tail - 5 * |u|)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (le_of_lt hK_trig_pos)
      _ = K_trig * Real.exp E_1D * (if |u| ≤ 6 then Real.exp K_mid else Real.exp (K_tail - 5 * |u|)) := by
          rw [Real.exp_add, mul_assoc]; split_ifs <;> rfl
      _ ≤ dom1D y := mul_le_mul_of_nonneg_left hdom_ge (by positivity)
  have hdom_int : Integrable dom1D volume ∧
      ∫ y : ℝ, dom1D y ≤ (A : ℝ) * K_trig * M_int * Real.exp E_1D := by
    have h1 : Integrable ((Icc (-(6 * (A : ℝ))) (6 * (A : ℝ))).indicator (fun _ => Real.exp K_mid)) volume :=
      (integrableOn_const (C := Real.exp K_mid) (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hexp := integral_exp_neg_mul_abs (a := 5 / (A : ℝ)) (by positivity)
    have h2 : Integrable (fun y : ℝ => Real.exp K_tail * Real.exp (-((5 / (A : ℝ)) * |y|))) volume :=
      hexp.1.const_mul _
    refine ⟨(h1.add h2).const_mul _, ?_⟩
    unfold dom1D
    rw [MeasureTheory.integral_const_mul, integral_add h1 h2,
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hA_pos]),
      MeasureTheory.integral_const_mul, hexp.2]
    have heq : K_trig * Real.exp E_1D * ((6 * (A : ℝ) - -(6 * (A : ℝ))) * Real.exp K_mid +
        Real.exp K_tail * (2 / (5 / (A : ℝ)))) = (A : ℝ) * K_trig * M_int * Real.exp E_1D := by
      unfold M_int; field_simp [ne_of_gt hA_pos]; ring
    exact le_of_eq heq
  have hpi_ae : ∀ᵐ x ∂(Measure.pi fun _ : Fin C => (volume : Measure ℝ)),
      (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖gammaNegPt q κ (x j) - gammaNegPt q κ (x i)‖ ^ 2) *
        (∏ i : Fin C, ‖wNeg (x i)‖) ≤
      ((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) * ∏ i : Fin C, dom1D (x i) := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [vandermonde_scale hA_pos (fun i => gammaNegPt q κ (x i))]
    have hdf := discrete_frostman_bound (ν := nuNeg κ bins) (R_ν := 2) (C_ν := C_ν)
      (by norm_num) (le_of_lt hC_ν) (nuNeg_supp (le_of_lt hκ0) hκhalf bins)
      (nuNeg_integrable_prod (le_of_lt hκ0) hκhalf hbins hsum)
      (nuNeg_pot_integrable κ hbins) hlip (by omega) hr0 hrhalf (fun i => gammaNegPt q κ (x i) / (A : ℂ))
    rw [logEnergy_nuNeg (le_of_lt hκ0) hκhalf hbins hsum] at hdf
    have hprod_le : (∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (gammaNegPt q κ (x i) / (A : ℂ)))) *
        (∏ i : Fin C, ‖wNeg (x i)‖) ≤ ∏ i : Fin C, dom1D (x i) := by
      rw [← Finset.prod_mul_distrib]
      gcongr with i _
      exact h1D_pt (x i)
    calc ((A : ℝ) ^ (C * (C - 1)) *
            ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖gammaNegPt q κ (x j) / (A : ℂ) - gammaNegPt q κ (x i) / (A : ℂ)‖ ^ 2) *
          (∏ i : Fin C, ‖wNeg (x i)‖)
        ≤ ((A : ℝ) ^ (C * (C - 1)) *
            (Real.exp E_df * ∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (gammaNegPt q κ (x i) / (A : ℂ))))) *
          (∏ i : Fin C, ‖wNeg (x i)‖) := by gcongr
      _ = ((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) *
          ((∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential (nuNeg κ bins) (gammaNegPt q κ (x i) / (A : ℂ)))) *
            (∏ i : Fin C, ‖wNeg (x i)‖)) := by ring
      _ ≤ ((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) * ∏ i : Fin C, dom1D (x i) := by gcongr
  have hint_bd := integral_pi_le_of_factorized_ae (by positivity) hdom_nn hdom_int.1 hdom_int.2 hpi_ae
  have hJq_bd : ‖(Matrix.of fun i j : Fin C => ∫ y, gammaNegPt q κ y ^ ((i : ℕ) + (j : ℕ)) * wNeg y).det‖ /
      (hankelNormProd q : ℝ) ≤
      (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) *
        Real.exp E_df * ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C := by
    have h1 : ‖(Matrix.of fun i j : Fin C => ∫ y, gammaNegPt q κ y ^ ((i : ℕ) + (j : ℕ)) * wNeg y).det‖ /
        (hankelNormProd q : ℝ) ≤
        ((1 / (C.factorial : ℝ)) * (((A : ℝ) ^ (C * (C - 1)) * Real.exp E_df) *
          ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C)) / (hankelNormProd q : ℝ) := by
      refine div_le_div_of_nonneg_right (le_trans hheine (mul_le_mul_of_nonneg_left hint_bd (by positivity))) (le_of_lt hnorm_pos)
    refine le_trans h1 (le_of_eq ?_)
    ring
  refine le_trans hJq_bd ?_
  have hsc_pos : 0 < ((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ)) := by
    refine div_pos (pow_pos hA_pos _) (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos C)) hnorm_pos)
  have hrhs_exp : (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) *
      Real.exp E_df * ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C =
      Real.exp (Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) +
        (E_df + (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D))) := by
    have hbase : (A : ℝ) * K_trig * M_int * Real.exp E_1D =
        Real.exp (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D) := by
      calc (A : ℝ) * K_trig * M_int * Real.exp E_1D
          = Real.exp (Real.log (A : ℝ)) * Real.exp (Real.log (K_trig * M_int)) * Real.exp E_1D := by
            rw [Real.exp_log hA_pos, Real.exp_log (mul_pos hK_trig_pos hM_int_pos)]; ring
        _ = Real.exp (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D) := by
            rw [← Real.exp_add, ← Real.exp_add]
    calc (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) *
          Real.exp E_df * ((A : ℝ) * K_trig * M_int * Real.exp E_1D) ^ C
        = Real.exp (Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ)))) *
          (Real.exp E_df * Real.exp ((C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D))) := by
          rw [Real.exp_log hsc_pos, hbase, ← Real.exp_nat_mul]; ring
      _ = Real.exp (Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) +
            (E_df + (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D))) := by
          rw [← Real.exp_add, ← Real.exp_add]
  rw [hrhs_exp]
  refine Real.exp_le_exp.mpr ?_
  have hpart1 : Real.log (((A : ℝ) ^ (C * (C - 1))) / ((C.factorial : ℝ) * (hankelNormProd q : ℝ))) ≤
      (A : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8)) + ε / 3) := hQ_sc q hodd hq_sc
  have hpart2 : (C : ℝ) * ((C : ℝ) - 2) * supVal - (C : ℝ) ^ 2 * negEnergy κ bins ≤
      (A : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (supVal - negEnergy κ bins) + ε / 3) := by
    have hdiff_id : (C : ℝ) * ((C : ℝ) - 2) * supVal - (C : ℝ) ^ 2 * negEnergy κ bins -
        (A : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (supVal - negEnergy κ bins)) =
        (-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal - ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * negEnergy κ bins := by
      rw [hC_eq]; ring
    have habs_bd : (-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal - ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * negEnergy κ bins ≤
        ((5 / 2 : ℝ) * (q : ℝ) + 1) * (|supVal| + |negEnergy κ bins|) := by
      have h1 : (-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal ≤ ((5 / 8 : ℝ) * (A : ℝ) + 3 / 4) * |supVal| := by
        calc _ ≤ |(-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4) * supVal| := le_abs_self _
          _ = |-(5 / 8 : ℝ) * (A : ℝ) - 3 / 4| * |supVal| := abs_mul _ _
          _ = ((5 / 8 : ℝ) * (A : ℝ) + 3 / 4) * |supVal| := by
              rw [abs_of_neg (by linarith only [hA_pos])]; ring
      have h2 : -(((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * negEnergy κ bins) ≤ ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * |negEnergy κ bins| := by
        calc _ ≤ |((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * negEnergy κ bins| := neg_le_abs _
          _ = ((5 / 8 : ℝ) * (A : ℝ) + 1 / 4) * |negEnergy κ bins| := by
              rw [abs_mul, abs_of_pos (by linarith only [hA_pos])]
      have h3 : (5 / 8 : ℝ) * (A : ℝ) = (5 / 2 : ℝ) * (q : ℝ) := by rw [hA_eq]; ring
      nlinarith only [h1, h2, h3, abs_nonneg supVal, abs_nonneg (negEnergy κ bins)]
    have hc2_lt := (div_lt_iff₀ (show (0 : ℝ) < 16 * (q : ℝ) ^ 2 by positivity)).mp (hQ_c2 q hq_c2)
    have hA2_eq : (A : ℝ) ^ 2 = 16 * (q : ℝ) ^ 2 := by rw [hA_eq]; ring
    have hc2_bd : ((5 / 2 : ℝ) * (q : ℝ) + 1) * (|supVal| + |negEnergy κ bins|) ≤ (A : ℝ) ^ 2 * (ε / 3) := by
      rw [hA2_eq]; linarith only [hc2_lt]
    linarith only [hdiff_id, habs_bd, hc2_bd]
  have hpart3 : (C : ℝ) * |Real.log r| + 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) +
      (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 10) ≤
      (A : ℝ) ^ 2 * (ε / 3) := by
    have hlog8q_nn : 0 ≤ Real.log (8 * (q : ℝ)) :=
      Real.log_nonneg (by linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    have hlogr : |Real.log r| = Real.log (C : ℝ) := by
      unfold r; rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ C by omega)))]
    have hlogC : Real.log (C : ℝ) ≤ Real.log (8 * (q : ℝ)) :=
      Real.log_le_log hC_pos (by linarith only [hC_le_3q, show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    have hlogA : Real.log (A : ℝ) ≤ Real.log (8 * (q : ℝ)) :=
      Real.log_le_log hA_pos (by rw [hA_eq]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
    have h2C2r : 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) ≤
        (C : ℝ) * (2 * C_ν * (1 + Real.log (8 * (q : ℝ)))) := by
      have hrew : 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) =
          (C : ℝ) * (2 * C_ν * (1 + Real.log (C : ℝ))) := by
        rw [hlogr]; unfold r; field_simp [ne_of_gt hC_pos]
      rw [hrew]; gcongr
    have hlogKM : Real.log (K_trig * M_int) ≤ |Real.log (K_trig * M_int)| := le_abs_self _
    have hcomb : (C : ℝ) * |Real.log r| + 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) +
        (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 10) ≤
        (C : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) := by
      have h1 : (C : ℝ) * |Real.log r| ≤ (C : ℝ) * Real.log (8 * (q : ℝ)) := by rw [hlogr]; gcongr
      have h2 : (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 10) ≤
          (C : ℝ) * (11 * Real.log (8 * (q : ℝ)) + |Real.log (K_trig * M_int)| + 10) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
        linarith only [hlogA, hlogKM]
      have h3 : (C : ℝ) * (Real.log (8 * (q : ℝ)) + 2 * C_ν * (1 + Real.log (8 * (q : ℝ))) +
          (11 * Real.log (8 * (q : ℝ)) + |Real.log (K_trig * M_int)| + 10)) ≤
          (C : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hC_pos)
        unfold B_err; nlinarith only [hC_ν, hlog8q_nn]
      linarith only [h1, h2C2r, h2, h3]
    have hC3q : (C : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) ≤
        3 * (q : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) :=
      mul_le_mul_of_nonneg_right hC_le_3q (by positivity)
    have herr_lt := (div_lt_iff₀ (show (0 : ℝ) < 16 * (q : ℝ) ^ 2 by positivity)).mp (hQ_err q hq_err)
    have hA2_eq : (A : ℝ) ^ 2 = 16 * (q : ℝ) ^ 2 := by rw [hA_eq]; ring
    have herr_bd : 3 * (q : ℝ) * (B_err + (15 + 4 * C_ν) * Real.log (8 * (q : ℝ))) ≤ (A : ℝ) ^ 2 * (ε / 3) := by
      rw [hA2_eq]; linarith only [herr_lt]
    linarith only [hcomb, hC3q, herr_bd]
  have hsum_eq : E_df + (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + E_1D) =
      ((C : ℝ) * ((C : ℝ) - 2) * supVal - (C : ℝ) ^ 2 * negEnergy κ bins) +
      ((C : ℝ) * |Real.log r| + 2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) +
        (C : ℝ) * (Real.log (A : ℝ) + Real.log (K_trig * M_int) + 10 * Real.log (A : ℝ) + 10)) := by
    unfold E_df E_1D; ring
  have hEup : E_up_minus z κ (negPotential κ bins) (negEnergy κ bins) =
      (5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8) + supVal - negEnergy κ bins) := rfl
  rw [hEup, hsum_eq]
  linarith only [hpart1, hpart2, hpart3]

end LinearIndependenceLog2Pi2
