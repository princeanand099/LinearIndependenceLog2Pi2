import LinearIndependenceLog2Pi2.LogPotentialCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Heine's Determinant Identity, Saff–Totik Theorem I.1.8, and Log-Lipschitz Continuity (Section 6)

This file formalizes the three foundational analytic ingredients of Section 6 of the manuscript
*Linear Independence of $1$, $\log 2$, and $\pi^2$*, with zero external axioms:

1. **Heine's Determinant Identity** (`heine_det_identity`, `heine_det_norm_le`):
   Expresses the determinant of a `C × C` Hankel moment matrix
   `(i, j) ↦ ∫ s, γ(s)^(i+j) * w(s) ∂μ` as `(1 / C!)` times the `C`-fold product integral
   with the squared Vandermonde factor `∏_{i < j} (γ(x_j) - γ(x_i))^2`.
2. **Saff–Totik Theorem I.1.8** (`saff_totik_I_1_8`, `saff_totik_pos_def`, `saff_totik_I_1_8_noAtoms`):
   Direct axiom-free proof of positive definiteness of the logarithmic energy for compactly
   supported finite measures of equal total mass via the 2D Gaussian Fourier transform and
   the Schwinger/Frullani heat-kernel representation.
3. **Lemma 6.2** (`lemma_6_2_log_lipschitz_general`, `lemma_6_2_gamma_plus`, `lemma_6_2_gamma_minus`):
   Uniform log-Lipschitz continuity of the logarithmic potential `U^ν` for any compactly
   supported measure with bounded density along `Γ_+ = [1/8, ∞)` or `Γ_- = {1/8 + κ|y| + iy}`.
-/

namespace LinearIndependenceLog2Pi2

open Real Complex Set Filter MeasureTheory
open scoped BigOperators Topology ENNReal

/-! ### Section 0: Self-Contained Vandermonde and Product-Integral (Fubini) Helpers -/

/-- The `n × n` Vandermonde matrix `(i, j) ↦ v i ^ (j : ℕ)`. -/
def vandermondeMat {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => v i ^ (j : ℕ)

/-- Vandermonde determinant formula:
`det (vandermondeMat v) = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)`. -/
lemma det_vandermondeMat : ∀ {n : ℕ} (v : Fin n → ℂ),
    (vandermondeMat v).det = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)
  | 0, _ => by simp
  | n + 1, v => by
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      fun k j => if k = j then 1 else if (k : ℕ) + 1 = (j : ℕ) then -v 0 else 0
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      change j < i at hij
      have hne : i ≠ j := ne_of_gt hij
      have hne2 : (i : ℕ) + 1 ≠ (j : ℕ) := by
        have : (j : ℕ) < (i : ℕ) := hij
        omega
      simp [U, hne, hne2]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      simp [U]
    have hmul : (vandermondeMat v).det = (vandermondeMat v * U).det := by
      rw [Matrix.det_mul, hU_det, mul_one]
    have hmul_entry : ∀ i j : Fin (n + 1),
        (vandermondeMat v * U) i j =
          if j = 0 then 1 else (v i - v 0) * v i ^ ((j : ℕ) - 1) := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        have hsum : ∑ k : Fin (n + 1), vandermondeMat v i k * U k 0 =
            vandermondeMat v i 0 * U 0 0 := by
          refine Finset.sum_eq_single 0 ?_ ?_
          · intro k _ hk0
            have hk0' : k ≠ 0 := hk0
            simp [U, hk0']
          · intro h; exact absurd (Finset.mem_univ 0) h
        rw [hsum]
        simp [vandermondeMat, U]
      · simp only [hj, ↓reduceIte]
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
        have hpair : j'.succ ≠ j'.castSucc := by
          intro h; exact absurd (congrArg Fin.val h) (by simp)
        have hsum : ∑ k : Fin (n + 1), vandermondeMat v i k * U k j'.succ =
            ∑ k ∈ ({j'.succ, j'.castSucc} : Finset (Fin (n + 1))),
              vandermondeMat v i k * U k j'.succ := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          have hk1 : k ≠ j'.succ := hk.1
          have hk2 : (k : ℕ) ≠ (j' : ℕ) := by
            intro heq
            apply hk.2
            ext
            simpa using heq
          simp [U, hk1, hk2]
        rw [hsum, Finset.sum_pair hpair]
        have hne : j'.castSucc ≠ j'.succ := hpair.symm
        simp only [U, ↓reduceIte, hne, Fin.val_castSucc, Fin.val_succ,
          vandermondeMat, Nat.add_sub_cancel]
        ring
    rw [hmul, Matrix.det_succ_row_zero]
    have hrow0 : ∑ j : Fin (n + 1),
        (-1 : ℂ) ^ (j : ℕ) * (vandermondeMat v * U) 0 j *
          ((vandermondeMat v * U).submatrix Fin.succ j.succAbove).det =
        (-1 : ℂ) ^ ((0 : Fin (n + 1)) : ℕ) * (vandermondeMat v * U) 0 0 *
          ((vandermondeMat v * U).submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro j _ hj
        rw [hmul_entry 0 j]
        simp [hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hrow0, hmul_entry 0 0]
    simp only [Fin.val_zero, pow_zero, ↓reduceIte, one_mul]
    have hsub : (vandermondeMat v * U).submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
        Matrix.diagonal (fun i : Fin n => v i.succ - v 0) * vandermondeMat (v ∘ Fin.succ) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hmul_entry i.succ j.succ,
        Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel,
        Matrix.diagonal_mul, vandermondeMat, Function.comp_apply]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal, det_vandermondeMat (v ∘ Fin.succ)]
    rw [Fin.prod_univ_succ]
    congr 1
    · refine Finset.prod_bij (fun (i : Fin n) _ => i.succ)
        (fun i _ => Finset.mem_Ioi.mpr (Fin.succ_pos i))
        (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun j hj => ?_)
        (fun _ _ => rfl)
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt (Finset.mem_Ioi.mp hj))
      exact ⟨j', Finset.mem_univ _, rfl⟩
    · refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_bij (fun (j : Fin n) _ => j.succ)
        (fun j hj => Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj)))
        (fun _ _ _ _ h => Fin.succ_injective _ h)
        (fun j hj => ?_)
        (fun _ _ => rfl)
      have hjpos : j ≠ 0 := by
        intro h0; subst h0; exact absurd (Finset.mem_Ioi.mp hj) (not_lt_of_ge (Fin.zero_le _))
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hjpos
      exact ⟨j', Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp (Finset.mem_Ioi.mp hj)), rfl⟩

/-- Auxiliary: a.e. section of an `AEStronglyMeasurable` function on a product space. -/
private lemma aestronglyMeasurable_prodMk_left {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y => f (x, y)) ν := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, f (x, y) = g (x, y) := Measure.ae_ae_of_ae_prod hfg
  filter_upwards [hae] with x hx
  exact ⟨fun y => g (x, y), hg.comp_measurable (measurable_const.prodMk measurable_id), hx⟩

/-- Auxiliary: `f ∘ Prod.fst` is `AEStronglyMeasurable` on `μ.prod ν`. -/
private lemma aestronglyMeasurable_comp_fst {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p : α × β => f p.1) (μ.prod ν) := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨fun p => g p.1, hg.comp_measurable measurable_fst, ?_⟩
  exact QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hfg

/-- Auxiliary: `g ∘ Prod.snd` is `AEStronglyMeasurable` on `μ.prod ν`. -/
private lemma aestronglyMeasurable_comp_snd {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun p : α × β => g p.2) (μ.prod ν) := by
  obtain ⟨h, hh, hgh⟩ := hg
  refine ⟨fun p => h p.2, hh.comp_measurable measurable_snd, ?_⟩
  exact QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hgh

/-- Self-contained Fubini for non-negative real integrable functions on a product measure. -/
private lemma integral_prod_of_nonneg {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) (hnn : ∀ p, 0 ≤ f p) :
    ∫ p, f p ∂(μ.prod ν) = ∫ x, (∫ y, f (x, y) ∂ν) ∂μ := by
  have hmeas : AEMeasurable (fun p => ENNReal.ofReal (f p)) (μ.prod ν) :=
    hf.aemeasurable.ennreal_ofReal
  have hfin : ∫⁻ p, ENNReal.ofReal (f p) ∂(μ.prod ν) ≠ ∞ := by
    have := hf.2
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)] at this
    exact this.ne
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hf.aestronglyMeasurable]
  rw [lintegral_prod _ hmeas]
  have hfin_ae : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν < ∞ := by
    rw [lintegral_prod _ hmeas] at hfin
    exact ae_lt_top' (AEMeasurable.lintegral_prod_right' hmeas) hfin
  have hae_eq : (fun x => ∫ y, f (x, y) ∂ν) =ᵐ[μ]
      (fun x => ENNReal.toReal (∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν)) := by
    filter_upwards [aestronglyMeasurable_prodMk_left hf.aestronglyMeasurable] with x hx
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => hnn (x, y)) hx
  rw [integral_congr_ae hae_eq]
  rw [integral_toReal (AEMeasurable.lintegral_prod_right' hmeas) hfin_ae]

/-- Self-contained Fubini theorem for real-valued integrable functions on a product measure. -/
lemma integral_prod_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ p, f p ∂(μ.prod ν) = ∫ x, (∫ y, f (x, y) ∂ν) ∂μ := by
  let fpos : α × β → ℝ := fun p => max (f p) 0
  let fneg : α × β → ℝ := fun p => max (-f p) 0
  have hfpos_int : Integrable fpos (μ.prod ν) := hf.pos_part
  have hfneg_int : Integrable fneg (μ.prod ν) := hf.neg.pos_part
  have hf_eq : ∀ p, f p = fpos p - fneg p := fun p => by
    simp only [fpos, fneg]
    rcases le_total 0 (f p) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have h1 := integral_prod_of_nonneg hfpos_int (fun p => le_max_right _ _)
  have h2 := integral_prod_of_nonneg hfneg_int (fun p => le_max_right _ _)
  have hpos_x_int : Integrable (fun x => ∫ y, fpos (x, y) ∂ν) μ := by
    have hmeas : AEMeasurable (fun p => ENNReal.ofReal (fpos p)) (μ.prod ν) :=
      hfpos_int.aemeasurable.ennreal_ofReal
    have hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (fpos (x, y)) ∂ν ∂μ < ∞ := by
      rw [← lintegral_prod _ hmeas]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hfpos_int.2
    have hae : (fun x => ∫ y, fpos (x, y) ∂ν) =ᵐ[μ]
        (fun x => ENNReal.toReal (∫⁻ y, ENNReal.ofReal (fpos (x, y)) ∂ν)) :=
      (aestronglyMeasurable_prodMk_left hfpos_int.aestronglyMeasurable).mono fun x hx =>
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => le_max_right _ _) hx
    refine Integrable.congr ?_ hae.symm
    exact integrable_toReal_of_lintegral_ne_top (AEMeasurable.lintegral_prod_right' hmeas) hfin.ne
  have hneg_x_int : Integrable (fun x => ∫ y, fneg (x, y) ∂ν) μ := by
    have hmeas : AEMeasurable (fun p => ENNReal.ofReal (fneg p)) (μ.prod ν) :=
      hfneg_int.aemeasurable.ennreal_ofReal
    have hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (fneg (x, y)) ∂ν ∂μ < ∞ := by
      rw [← lintegral_prod _ hmeas]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hfneg_int.2
    have hae : (fun x => ∫ y, fneg (x, y) ∂ν) =ᵐ[μ]
        (fun x => ENNReal.toReal (∫⁻ y, ENNReal.ofReal (fneg (x, y)) ∂ν)) :=
      (aestronglyMeasurable_prodMk_left hfneg_int.aestronglyMeasurable).mono fun x hx =>
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => le_max_right _ _) hx
    refine Integrable.congr ?_ hae.symm
    exact integrable_toReal_of_lintegral_ne_top (AEMeasurable.lintegral_prod_right' hmeas) hfin.ne
  have hinner_ae : ∀ᵐ x ∂μ,
      (∫ y, f (x, y) ∂ν) = (∫ y, fpos (x, y) ∂ν) - (∫ y, fneg (x, y) ∂ν) := by
    have hsm1 := aestronglyMeasurable_prodMk_left hfpos_int.aestronglyMeasurable
    have hsm2 := aestronglyMeasurable_prodMk_left hfneg_int.aestronglyMeasurable
    have hfin1 : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (fpos (x, y)) ∂ν < ∞ := by
      have hm := hfpos_int.aemeasurable.ennreal_ofReal
      refine ae_lt_top' (AEMeasurable.lintegral_prod_right' hm) ?_
      rw [← lintegral_prod _ hm]
      exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hfpos_int.2).ne
    have hfin2 : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (fneg (x, y)) ∂ν < ∞ := by
      have hm := hfneg_int.aemeasurable.ennreal_ofReal
      refine ae_lt_top' (AEMeasurable.lintegral_prod_right' hm) ?_
      rw [← lintegral_prod _ hm]
      exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hfneg_int.2).ne
    filter_upwards [hsm1, hsm2, hfin1, hfin2] with x hx1 hx2 hf1 hf2
    have hi1 : Integrable (fun y => fpos (x, y)) ν :=
      ⟨hx1, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => le_max_right _ _)).mpr hf1⟩
    have hi2 : Integrable (fun y => fneg (x, y)) ν :=
      ⟨hx2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => le_max_right _ _)).mpr hf2⟩
    have heq : (fun y => f (x, y)) = fun y => fpos (x, y) - fneg (x, y) := funext fun y => hf_eq (x, y)
    rw [heq, integral_sub hi1 hi2]
  calc
    ∫ p, f p ∂(μ.prod ν)
        = ∫ p, (fpos p - fneg p) ∂(μ.prod ν) := by congr 1; exact funext hf_eq
    _ = (∫ p, fpos p ∂(μ.prod ν)) - (∫ p, fneg p ∂(μ.prod ν)) := integral_sub hfpos_int hfneg_int
    _ = (∫ x, (∫ y, fpos (x, y) ∂ν) ∂μ) - (∫ x, (∫ y, fneg (x, y) ∂ν) ∂μ) := by rw [h1, h2]
    _ = ∫ x, ((∫ y, fpos (x, y) ∂ν) - (∫ y, fneg (x, y) ∂ν)) ∂μ :=
        (integral_sub hpos_x_int hneg_x_int).symm
    _ = ∫ x, (∫ y, f (x, y) ∂ν) ∂μ := integral_congr_ae (hinner_ae.mono fun _ h => h.symm)

/-- Symmetric Fubini theorem for real-valued integrable functions. -/
lemma integral_prod_real_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ p, f p ∂(μ.prod ν) = ∫ y, (∫ x, f (x, y) ∂μ) ∂ν := by
  have hmp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hswap : ∫ p, f p ∂(μ.prod ν) = ∫ p, f p.swap ∂(ν.prod μ) :=
    (hmp.integral_comp' (f := MeasurableEquiv.prodComm) (g := f)).symm
  have hfswap : Integrable (fun p : β × α => f p.swap) (ν.prod μ) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hf
  rw [hswap, integral_prod_real hfswap]
  rfl

/-- Product of integrable real functions is integrable on `μ.prod ν`. -/
lemma integrable_prod_mul_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
  have hsm : AEStronglyMeasurable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) :=
    (aestronglyMeasurable_comp_fst hf.aestronglyMeasurable).mul
      (aestronglyMeasurable_comp_snd hg.aestronglyMeasurable)
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun p : α × β => ‖f p.1 * g p.2‖ₑ) = fun p => ‖f p.1‖ₑ * ‖g p.2‖ₑ := by
    ext p; simp [enorm_mul]
  rw [hnorm, lintegral_prod_mul hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm]
  exact ENNReal.mul_lt_top hf.2 hg.2

/-- Product of integrable complex functions is integrable on `μ.prod ν`. -/
lemma integrable_prod_mul_complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℂ} {g : β → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
  have hsm : AEStronglyMeasurable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) :=
    (aestronglyMeasurable_comp_fst hf.aestronglyMeasurable).mul
      (aestronglyMeasurable_comp_snd hg.aestronglyMeasurable)
  refine ⟨hsm, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun p : α × β => ‖f p.1 * g p.2‖ₑ) = fun p => ‖f p.1‖ₑ * ‖g p.2‖ₑ := by
    ext p; simp [enorm_mul]
  rw [hnorm, lintegral_prod_mul hf.aestronglyMeasurable.enorm hg.aestronglyMeasurable.enorm]
  exact ENNReal.mul_lt_top hf.2 hg.2

/-- Helper: outer integral of a real integrable product function is integrable. -/
private lemma integrable_integral_prod_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {g : α × β → ℝ} (hg : Integrable g (μ.prod ν)) :
    Integrable (fun x => ∫ y, g (x, y) ∂ν) μ := by
  have hpos_int : Integrable (fun p => max (g p) 0) (μ.prod ν) := hg.pos_part
  have hneg_int : Integrable (fun p => max (-g p) 0) (μ.prod ν) := hg.neg.pos_part
  have hpos_x : Integrable (fun x => ∫ y, max (g (x, y)) 0 ∂ν) μ := by
    have hm := hpos_int.aemeasurable.ennreal_ofReal
    have hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (g (x, y)) 0) ∂ν ∂μ < ∞ := by
      rw [← lintegral_prod _ hm]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hpos_int.2
    have hae : (fun x => ∫ y, max (g (x, y)) 0 ∂ν) =ᵐ[μ]
        (fun x => ENNReal.toReal (∫⁻ y, ENNReal.ofReal (max (g (x, y)) 0) ∂ν)) :=
      (aestronglyMeasurable_prodMk_left hpos_int.aestronglyMeasurable).mono fun x hx =>
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => le_max_right _ _) hx
    exact (integrable_toReal_of_lintegral_ne_top (AEMeasurable.lintegral_prod_right' hm) hfin.ne).congr
      hae.symm
  have hneg_x : Integrable (fun x => ∫ y, max (-g (x, y)) 0 ∂ν) μ := by
    have hm := hneg_int.aemeasurable.ennreal_ofReal
    have hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (-g (x, y)) 0) ∂ν ∂μ < ∞ := by
      rw [← lintegral_prod _ hm]
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hneg_int.2
    have hae : (fun x => ∫ y, max (-g (x, y)) 0 ∂ν) =ᵐ[μ]
        (fun x => ENNReal.toReal (∫⁻ y, ENNReal.ofReal (max (-g (x, y)) 0) ∂ν)) :=
      (aestronglyMeasurable_prodMk_left hneg_int.aestronglyMeasurable).mono fun x hx =>
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => le_max_right _ _) hx
    exact (integrable_toReal_of_lintegral_ne_top (AEMeasurable.lintegral_prod_right' hm) hfin.ne).congr
      hae.symm
  have hae : (fun x => ∫ y, g (x, y) ∂ν) =ᵐ[μ]
      fun x => (∫ y, max (g (x, y)) 0 ∂ν) - (∫ y, max (-g (x, y)) 0 ∂ν) := by
    have hfin1 : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (max (g (x, y)) 0) ∂ν < ∞ := by
      have hm := hpos_int.aemeasurable.ennreal_ofReal
      refine ae_lt_top' (AEMeasurable.lintegral_prod_right' hm) ?_
      rw [← lintegral_prod _ hm]
      exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hpos_int.2).ne
    have hfin2 : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (max (-g (x, y)) 0) ∂ν < ∞ := by
      have hm := hneg_int.aemeasurable.ennreal_ofReal
      refine ae_lt_top' (AEMeasurable.lintegral_prod_right' hm) ?_
      rw [← lintegral_prod _ hm]
      exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => le_max_right _ _)).mp
        hneg_int.2).ne
    filter_upwards [aestronglyMeasurable_prodMk_left hpos_int.aestronglyMeasurable,
      aestronglyMeasurable_prodMk_left hneg_int.aestronglyMeasurable, hfin1, hfin2] with x hx1 hx2 hf1 hf2
    have hi1 : Integrable (fun y => max (g (x, y)) 0) ν :=
      ⟨hx1, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => le_max_right _ _)).mpr hf1⟩
    have hi2 : Integrable (fun y => max (-g (x, y)) 0) ν :=
      ⟨hx2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => le_max_right _ _)).mpr hf2⟩
    have heq : (fun y => g (x, y)) = fun y => max (g (x, y)) 0 - max (-g (x, y)) 0 := by
      ext y; rcases le_total 0 (g (x, y)) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [heq, integral_sub hi1 hi2]
  exact (hpos_x.sub hneg_x).congr hae.symm

/-- Fubini for complex-valued integrable functions on a product measure. -/
lemma integral_prod_complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℂ} (hf : Integrable f (μ.prod ν)) :
    ∫ p, f p ∂(μ.prod ν) = ∫ x, (∫ y, f (x, y) ∂ν) ∂μ := by
  have hre : Integrable (fun p => (f p).re) (μ.prod ν) := Complex.reCLM.integrable_comp hf
  have him : Integrable (fun p => (f p).im) (μ.prod ν) := Complex.imCLM.integrable_comp hf
  have hre_inner : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν := by
    have hfin : ∀ᵐ x ∂μ, ∫⁻ y, ‖f (x, y)‖ₑ ∂ν < ∞ := by
      refine ae_lt_top' (AEMeasurable.lintegral_prod_right' hf.aestronglyMeasurable.enorm) ?_
      rw [← lintegral_prod _ hf.aestronglyMeasurable.enorm]
      exact hf.2.ne
    filter_upwards [aestronglyMeasurable_prodMk_left hf.aestronglyMeasurable, hfin] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hre_x : Integrable (fun x => ∫ y, (f (x, y)).re ∂ν) μ := integrable_integral_prod_real hre
  have him_x : Integrable (fun x => ∫ y, (f (x, y)).im ∂ν) μ := integrable_integral_prod_real him
  have houter_int : Integrable (fun x => ∫ y, f (x, y) ∂ν) μ := by
    have hae : (fun x => ∫ y, f (x, y) ∂ν) =ᵐ[μ]
        fun x => ((∫ y, (f (x, y)).re ∂ν : ℝ) : ℂ) + ((∫ y, (f (x, y)).im ∂ν : ℝ) : ℂ) * Complex.I := by
      filter_upwards [hre_inner] with x hx
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact (Complex.reCLM.integral_comp_comm hx).symm
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
        exact (Complex.imCLM.integral_comp_comm hx).symm
    refine Integrable.congr ?_ hae.symm
    exact (Complex.ofRealCLM.integrable_comp hre_x).add
      ((Complex.ofRealCLM.integrable_comp him_x).mul_const Complex.I)
  apply Complex.ext
  · have hL : (∫ p, f p ∂(μ.prod ν)).re = ∫ p, (f p).re ∂(μ.prod ν) :=
      (Complex.reCLM.integral_comp_comm hf).symm
    have hR : (∫ x, (∫ y, f (x, y) ∂ν) ∂μ).re = ∫ x, (∫ y, f (x, y) ∂ν).re ∂μ :=
      (Complex.reCLM.integral_comp_comm houter_int).symm
    rw [hL, hR, integral_prod_real hre]
    refine integral_congr_ae ?_
    filter_upwards [hre_inner] with x hx
    exact Complex.reCLM.integral_comp_comm hx
  · have hL : (∫ p, f p ∂(μ.prod ν)).im = ∫ p, (f p).im ∂(μ.prod ν) :=
      (Complex.imCLM.integral_comp_comm hf).symm
    have hR : (∫ x, (∫ y, f (x, y) ∂ν) ∂μ).im = ∫ x, (∫ y, f (x, y) ∂ν).im ∂μ :=
      (Complex.imCLM.integral_comp_comm houter_int).symm
    rw [hL, hR, integral_prod_real him]
    refine integral_congr_ae ?_
    filter_upwards [hre_inner] with x hx
    exact Complex.imCLM.integral_comp_comm hx

/-- Symmetric Fubini for complex-valued integrable functions. -/
lemma integral_prod_complex_symm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℂ} (hf : Integrable f (μ.prod ν)) :
    ∫ p, f p ∂(μ.prod ν) = ∫ y, (∫ x, f (x, y) ∂μ) ∂ν := by
  have hmp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hswap : ∫ p, f p ∂(μ.prod ν) = ∫ p, f p.swap ∂(ν.prod μ) :=
    (hmp.integral_comp' (f := MeasurableEquiv.prodComm) (g := f)).symm
  have hfswap : Integrable (fun p : β × α => f p.swap) (ν.prod μ) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hf
  rw [hswap, integral_prod_complex hfswap]
  rfl

/-- Product integral of `f(x) * g(y)` over `μ.prod ν` for complex-valued integrable functions. -/
lemma integral_prod_mul_complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℂ} {g : β → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    ∫ p : α × β, f p.1 * g p.2 ∂(μ.prod ν) = (∫ x, f x ∂μ) * (∫ y, g y ∂ν) := by
  rw [integral_prod_complex (integrable_prod_mul_complex hf hg)]
  simp_rw [integral_const_mul, integral_mul_const]

/-- Product of `n` integrable complex functions on `Fin n → α` is integrable under `Measure.pi`. -/
lemma integrable_fin_prod_complex : ∀ {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → α → ℂ} (_hf : ∀ i, Integrable (f i) (μ i)),
    Integrable (fun x : Fin n → α => ∏ i : Fin n, f i (x i)) (Measure.pi μ)
  | 0, α, _, μ, _, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hfin : IsFiniteMeasure (Measure.pi μ) := by
        constructor
        have huniv : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => (Set.univ : Set α)) := by
          ext x; simp
        rw [huniv, Measure.pi_pi]
        simp
      exact integrable_const (1 : ℂ)
  | n + 1, α, _, μ, _, f, hf => by
      have hmp := (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => μ i) 0).symm
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      have hih : Integrable (fun y : Fin n → α => ∏ j : Fin n, f j.succ (y j))
          (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) :=
        integrable_fin_prod_complex (fun j => hf j.succ)
      have hprod := integrable_prod_mul_complex (hf 0) hih
      refine hprod.congr (Eventually.of_forall fun p => ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ]

/-- `n`-fold Fubini for a product of integrable complex functions on `Fin n → α`. -/
lemma integral_fin_prod_complex : ∀ {n : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Fin n → Measure α} [∀ i, SigmaFinite (μ i)]
    {f : Fin n → α → ℂ} (_hf : ∀ i, Integrable (f i) (μ i)),
    ∫ x : Fin n → α, (∏ i : Fin n, f i (x i)) ∂(Measure.pi μ) =
      ∏ i : Fin n, ∫ s, f i s ∂(μ i)
  | 0, _, _, _, _, _, _ => by
      simp [measureReal_def]
  | n + 1, α, _, μ, _, f, hf => by
      have hmp := (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) => μ i) 0).symm
      rw [← hmp.integral_comp']
      have hrew : (fun p : α × (Fin n → α) =>
          ∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm p) i)) =
          fun p : α × (Fin n → α) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j) := by
        ext p
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ]
      rw [hrew]
      have hih_int : Integrable (fun y : Fin n → α => ∏ j : Fin n, f j.succ (y j))
          (Measure.pi fun j : Fin n => μ (Fin.succAbove 0 j)) :=
        integrable_fin_prod_complex (fun j => hf j.succ)
      rw [integral_prod_mul_complex (hf 0) hih_int]
      have hih_eq := integral_fin_prod_complex (μ := fun j : Fin n => μ (Fin.succAbove 0 j))
        (f := fun j => f j.succ) (fun j => hf j.succ)
      rw [hih_eq, Fin.prod_univ_succ]
      simp

/-! ### Section 1: Heine's Determinant Identity -/

/-- Auxiliary: permuting coordinates of a product measure `Measure.pi (fun _ => μ)` preserves
the Bochner integral. -/
private lemma integral_comp_perm_pi {C : ℕ} {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] (τ : Equiv.Perm (Fin C)) (F : (Fin C → α) → ℂ) :
    ∫ x : Fin C → α, F (x ∘ τ) ∂(Measure.pi fun _ : Fin C => μ) =
      ∫ x : Fin C → α, F x ∂(Measure.pi fun _ : Fin C => μ) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin C => μ) τ.symm
  have h := hmp.integral_comp' (g := F)
  refine Eq.trans ?_ h
  congr 1
  ext x
  congr 1
  ext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Auxiliary: `det (vandermondeMat (v ∘ τ)) = (Equiv.Perm.sign τ : ℂ) * det (vandermondeMat v)`. -/
private lemma det_vandermondeMat_comp_perm {C : ℕ} (v : Fin C → ℂ) (τ : Equiv.Perm (Fin C)) :
    (vandermondeMat (v ∘ τ)).det = (Equiv.Perm.sign τ : ℂ) * (vandermondeMat v).det := by
  have hsub : vandermondeMat (v ∘ τ) = (vandermondeMat v).submatrix τ id := by
    ext i j
    simp [vandermondeMat, Matrix.submatrix]
  rw [hsub, Matrix.det_permute]

/-- Auxiliary: `det (vandermondeMat v)` expanded via transpose. -/
private lemma det_vandermondeMat_eq_sum_pow {C : ℕ} (v : Fin C → ℂ) :
    (vandermondeMat v).det =
      ∑ σ : Equiv.Perm (Fin C), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin C, v i ^ (σ i : ℕ) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Matrix.transpose_apply, vandermondeMat]

/-- **Heine's Determinant Identity** for any `SigmaFinite` measure `μ` and complex-valued
coordinate `γ` and weight `w`. -/
theorem heine_det_identity {C : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] (γ w : α → ℂ)
    (hint : ∀ i j : Fin C, Integrable (fun s => γ s ^ ((i : ℕ) + (j : ℕ)) * w s) μ) :
    (Matrix.of fun i j : Fin C => ∫ s, γ s ^ ((i : ℕ) + (j : ℕ)) * w s ∂μ).det =
      (1 / (C.factorial : ℂ)) *
        ∫ x : Fin C → α,
          (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)) ^ 2) *
            (∏ i : Fin C, w (x i)) ∂(Measure.pi fun _ : Fin C => μ) := by
  let μC : Measure (Fin C → α) := Measure.pi fun _ : Fin C => μ
  have hterm_int : ∀ σ : Equiv.Perm (Fin C),
      Integrable (fun x : Fin C → α =>
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin C, (γ (x i) ^ ((σ i : ℕ) + (i : ℕ)) * w (x i))) μC := by
    intro σ
    exact (integrable_fin_prod_complex (fun i => hint (σ i) i)).const_mul _
  let F : (Fin C → α) → ℂ := fun x =>
    (vandermondeMat (γ ∘ x)).det *
      (∏ i : Fin C, γ (x i) ^ (i : ℕ)) * (∏ i : Fin C, w (x i))
  have hF_eq : ∀ x : Fin C → α,
      F x = ∑ σ : Equiv.Perm (Fin C),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin C, (γ (x i) ^ ((σ i : ℕ) + (i : ℕ)) * w (x i)) := by
    intro x
    simp only [F, det_vandermondeMat_eq_sum_pow, Function.comp_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod_split :
        ∏ i : Fin C, (γ (x i) ^ ((σ i : ℕ) + (i : ℕ)) * w (x i)) =
          (∏ i : Fin C, γ (x i) ^ (σ i : ℕ)) * (∏ i : Fin C, γ (x i) ^ (i : ℕ)) *
            (∏ i : Fin C, w (x i)) := by
      simp_rw [pow_add, Finset.prod_mul_distrib]
    rw [hprod_split]
    ring
  have hF_int : Integrable F μC := by
    have hsum : Integrable (fun x : Fin C → α =>
        ∑ σ : Equiv.Perm (Fin C),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin C, (γ (x i) ^ ((σ i : ℕ) + (i : ℕ)) * w (x i))) μC :=
      integrable_finsetSum Finset.univ (fun σ _ => hterm_int σ)
    exact hsum.congr (Filter.Eventually.of_forall fun x => (hF_eq x).symm)
  have hstep1 :
      (Matrix.of fun i j : Fin C => ∫ s, γ s ^ ((i : ℕ) + (j : ℕ)) * w s ∂μ).det =
        ∫ x : Fin C → α, F x ∂μC := by
    rw [Matrix.det_apply]
    have h1 : ∀ σ : Equiv.Perm (Fin C),
        Equiv.Perm.sign σ • ∏ i : Fin C, (∫ s, γ s ^ ((σ i : ℕ) + (i : ℕ)) * w s ∂μ) =
          ∫ x : Fin C → α,
            (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin C, (γ (x i) ^ ((σ i : ℕ) + (i : ℕ)) * w (x i)) ∂μC := by
      intro σ
      rw [Units.smul_def, zsmul_eq_mul, ← integral_fin_prod_complex (fun i => hint (σ i) i),
        integral_const_mul]
    simp_rw [Matrix.of_apply, h1]
    rw [← integral_finsetSum Finset.univ (fun σ _ => hterm_int σ)]
    congr 1
    ext x
    exact (hF_eq x).symm
  have hF_perm_int : ∀ τ : Equiv.Perm (Fin C), Integrable (fun x : Fin C → α => F (x ∘ τ)) μC := by
    intro τ
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin C => μ) τ.symm
    have h := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF_int
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    change F ((MeasurableEquiv.piCongrLeft (fun _ : Fin C => α) τ.symm) x) = F (x ∘ τ)
    congr 1
    funext i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hstep2 :
      (C.factorial : ℂ) * ∫ x : Fin C → α, F x ∂μC =
        ∫ x : Fin C → α, ∑ τ : Equiv.Perm (Fin C), F (x ∘ τ) ∂μC := by
    rw [integral_finsetSum Finset.univ (fun τ _ => hF_perm_int τ)]
    simp_rw [μC, integral_comp_perm_pi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hsum_F : ∀ x : Fin C → α,
      ∑ τ : Equiv.Perm (Fin C), F (x ∘ τ) =
        (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)) ^ 2) *
          (∏ i : Fin C, w (x i)) := by
    intro x
    have hterm : ∀ τ : Equiv.Perm (Fin C),
        F (x ∘ τ) =
          (vandermondeMat (γ ∘ x)).det * (∏ i : Fin C, w (x i)) *
            ((Equiv.Perm.sign τ : ℂ) * ∏ i : Fin C, γ (x (τ i)) ^ (i : ℕ)) := by
      intro τ
      simp only [F]
      have hcomp : γ ∘ (x ∘ τ) = (γ ∘ x) ∘ τ := rfl
      rw [hcomp, det_vandermondeMat_comp_perm]
      have hw : ∏ i : Fin C, w (x (τ i)) = ∏ i : Fin C, w (x i) :=
        Fintype.prod_equiv τ (fun i => w (x (τ i))) (fun i => w (x i)) (fun _ => rfl)
      simp only [Function.comp_apply] at hw ⊢
      rw [hw]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hdet_sum :
        ∑ τ : Equiv.Perm (Fin C), (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin C, γ (x (τ i)) ^ (i : ℕ) =
          (vandermondeMat (γ ∘ x)).det := by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      simp [vandermondeMat]
    rw [hdet_sum, det_vandermondeMat]
    have hsq :
        (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i))) *
            (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i))) =
          ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)) ^ 2 := by
      rw [← sq, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_pow]
    calc
      (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ((γ ∘ x) j - (γ ∘ x) i)) * (∏ i : Fin C, w (x i)) *
          (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ((γ ∘ x) j - (γ ∘ x) i))
          = ((∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i))) *
              (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)))) *
              (∏ i : Fin C, w (x i)) := by
            simp only [Function.comp_apply]; ring
      _ = (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)) ^ 2) *
            (∏ i : Fin C, w (x i)) := by rw [hsq]
  have hfac_ne : (C.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero C)
  rw [hstep1]
  have hstep2' :
      (C.factorial : ℂ) * ∫ x : Fin C → α, F x ∂μC =
        ∫ x : Fin C → α,
          (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)) ^ 2) *
            (∏ i : Fin C, w (x i)) ∂μC := by
    rw [hstep2]
    congr 1
    ext x
    exact hsum_F x
  rw [← hstep2']
  field_simp [hfac_ne]

/-- Norm upper bound immediate from **Heine's Determinant Identity** (eq. (6.3)). -/
theorem heine_det_norm_le {C : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [SigmaFinite μ] (γ w : α → ℂ)
    (hint : ∀ i j : Fin C, Integrable (fun s => γ s ^ ((i : ℕ) + (j : ℕ)) * w s) μ) :
    ‖(Matrix.of fun i j : Fin C => ∫ s, γ s ^ ((i : ℕ) + (j : ℕ)) * w s ∂μ).det‖ ≤
      (1 / (C.factorial : ℝ)) *
        ∫ x : Fin C → α,
          (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖γ (x j) - γ (x i)‖ ^ 2) *
            (∏ i : Fin C, ‖w (x i)‖) ∂(Measure.pi fun _ : Fin C => μ) := by
  rw [heine_det_identity γ w hint, norm_mul]
  have hfac_pos : (0 : ℝ) < (C.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos C)
  have h1 : ‖(1 / (C.factorial : ℂ))‖ = 1 / (C.factorial : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have heq :
      (fun x : Fin C → α =>
        ‖(∏ i : Fin C, ∏ j ∈ Finset.Ioi i, (γ (x j) - γ (x i)) ^ 2) * (∏ i : Fin C, w (x i))‖) =
      fun x : Fin C → α =>
        (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖γ (x j) - γ (x i)‖ ^ 2) * (∏ i : Fin C, ‖w (x i)‖) := by
    ext x
    rw [norm_mul, norm_prod, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [norm_pow]
  rw [heq]

/-! ### Section 2: Saff–Totik Theorem I.1.8 (Positive Definiteness of Logarithmic Energy) -/

/-- Logarithmic mutual energy `I(μ, ν) = ∬ log ‖u - v‖ dμ(u) dν(v)` (Section 6 convention). -/
noncomputable def logMutualEnergy (μ ν : Measure ℂ) : ℝ :=
  ∫ p : ℂ × ℂ, Real.log ‖p.1 - p.2‖ ∂(μ.prod ν)

/-- Logarithmic energy `I(μ) = I(μ, μ)`. -/
noncomputable def logEnergy (μ : Measure ℂ) : ℝ :=
  logMutualEnergy μ μ

/-- Logarithmic potential `U^ν(w) = ∫ log ‖w - v‖ dν(v)` (Section 6 convention). -/
noncomputable def logPotential (ν : Measure ℂ) (w : ℂ) : ℝ :=
  ∫ v : ℂ, Real.log ‖w - v‖ ∂ν

/-- Self-contained integrability of `x ↦ exp (-a * |x|)` on `ℝ` for `a > 0`. -/
private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-a * |x|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  have hcov : (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * |x|))) =
      fun x => ⨆ n : ℕ, (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator
        (fun y => ENNReal.ofReal (Real.exp (-a * |y|))) x := by
    ext x
    apply le_antisymm
    · obtain ⟨n, hn⟩ := exists_nat_gt |x|
      refine le_iSup_of_le n ?_
      have hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
        rw [Set.mem_Ioc]
        have h1 := abs_lt.mp hn
        exact ⟨h1.1, h1.2.le⟩
      simp [Set.indicator_of_mem hx]
    · refine iSup_le fun n => ?_
      by_cases hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  have hmono : Monotone (fun n : ℕ =>
      (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (-a * |y|)))) := by
    intro m n hmn x
    by_cases hx : x ∈ Set.Ioc (-(m : ℝ)) (m : ℝ)
    · have hx' : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := by
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · simp [Set.indicator_of_notMem hx]
  rw [hcov, lintegral_iSup
    (fun n => (hcont.measurable.ennreal_ofReal).indicator measurableSet_Ioc) hmono]
  refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := 2 / a))
  rw [lintegral_indicator measurableSet_Ioc]
  have hint_n : IntegrableOn (fun y : ℝ => Real.exp (-a * |y|)) (Set.Ioc (-(n : ℝ)) (n : ℝ)) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun y => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have hle : (-(n : ℝ)) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← intervalIntegral.integral_of_le hle]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ 0) (hcont.intervalIntegrable 0 _)]
  have hneg : ∫ y in (-(n : ℝ))..0, Real.exp (-a * |y|) =
      ∫ y in (0 : ℝ)..(n : ℝ), Real.exp (-a * y) := by
    have h1 : ∀ y ∈ Set.uIcc (-(n : ℝ)) 0,
        Real.exp (-a * |y|) = (fun t : ℝ => Real.exp (-a * t)) (-y) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hy
      rw [abs_of_nonpos hy.2]
    rw [intervalIntegral.integral_congr h1,
      intervalIntegral.integral_comp_neg (f := fun t : ℝ => Real.exp (-a * t))]
    simp
  have hpos : ∫ y in (0 : ℝ)..(n : ℝ), Real.exp (-a * |y|) =
      ∫ y in (0 : ℝ)..(n : ℝ), Real.exp (-a * y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hy
    rw [abs_of_nonneg hy.1]
  rw [hneg, hpos]
  have hftc : ∫ y in (0 : ℝ)..(n : ℝ), Real.exp (-a * y) = (1 - Real.exp (-a * (n : ℝ))) / a := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => -Real.exp (-a * t) / a) (Real.exp (-a * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) y := by
        simpa using (hasDerivAt_id y).const_mul (-a)
      have h2 := (h1.exp.neg).div_const a
      convert h2 using 1
      field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [hftc]
  have hexp_pos : 0 < Real.exp (-a * (n : ℝ)) := Real.exp_pos _
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) ha.le

/-- Self-contained integrability of the Gaussian `x ↦ exp (-a * x^2)` on `ℝ` for `a > 0`. -/
private lemma integrable_exp_neg_mul_sq_self {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume := by
  refine ((integrable_exp_neg_mul_abs ha).const_mul (Real.exp a)).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (|x| - 1), hsq]

/-- Self-contained integrability of `x ↦ |x| * exp (-a * x^2)` on `ℝ` for `a > 0`. -/
private lemma integrable_abs_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) volume := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hsq : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr ha2
  refine ((integrable_exp_neg_mul_sq_self ha2).const_mul (1 / Real.sqrt (a / 2))).mono'
    (continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le)]
  have hbound : Real.sqrt (a / 2) * |x| ≤ Real.exp ((a / 2) * x ^ 2) := by
    set t := Real.sqrt (a / 2) * |x|
    have ht : t ^ 2 = (a / 2) * x ^ 2 := by
      simp only [t, mul_pow, Real.sq_sqrt ha2.le, sq_abs]
    rw [← ht]
    have h1 : t ^ 2 + 1 ≤ Real.exp (t ^ 2) := Real.add_one_le_exp (t ^ 2)
    nlinarith [sq_nonneg (t - 1 / 2)]
  have h2 : |x| ≤ (1 / Real.sqrt (a / 2)) * Real.exp ((a / 2) * x ^ 2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hsq, mul_comm]
    exact hbound
  calc |x| * Real.exp (-a * x ^ 2)
      ≤ ((1 / Real.sqrt (a / 2)) * Real.exp ((a / 2) * x ^ 2)) * Real.exp (-a * x ^ 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (1 / Real.sqrt (a / 2)) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The 1D Gaussian cosine integral `gaussCos a b = ∫ x, exp(-a x^2) cos(b x)`. -/
private noncomputable def gaussCos (a b : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (b * x)

private lemma gaussCos_zero_pos {a : ℝ} (ha : 0 < a) : 0 < gaussCos a 0 := by
  unfold gaussCos
  simp only [zero_mul, Real.cos_zero, mul_one]
  have hint := integrable_exp_neg_mul_sq_self ha
  have hle : ∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-a * x ^ 2) ≤ ∫ x : ℝ, Real.exp (-a * x ^ 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun x => (Real.exp_pos _).le)
  have hlow : Real.exp (-a) ≤ ∫ x in Set.Ioc (0 : ℝ) 1, Real.exp (-a * x ^ 2) := by
    have hconst : ∫ _ in Set.Ioc (0 : ℝ) 1, Real.exp (-a) = Real.exp (-a) := by simp
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Ioc ?_
    intro x hx
    apply Real.exp_le_exp.mpr
    have hx1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith
  exact lt_of_lt_of_le (Real.exp_pos (-a)) (le_trans hlow hle)

private lemma hasDerivAt_gaussCos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (gaussCos a) (∫ x : ℝ, -x * Real.exp (-a * x ^ 2) * Real.sin (b * x)) b := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : ∀ h : ℝ, h ≠ 0 →
      h⁻¹ • (gaussCos a (b + h) - gaussCos a b) =
        ∫ x : ℝ, Real.exp (-a * x ^ 2) * ((Real.cos ((b + h) * x) - Real.cos (b * x)) / h) := by
    intro h _
    unfold gaussCos
    have hi1 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2) * Real.cos ((b + h) * x)) volume :=
      (integrable_exp_neg_mul_sq_self ha).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    have hi2 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2) * Real.cos (b * x)) volume :=
      (integrable_exp_neg_mul_sq_self ha).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    rw [← integral_sub hi1 hi2, smul_eq_mul, ← integral_const_mul]
    congr 1; ext x; ring
  have hfilt : (fun h : ℝ => h⁻¹ • (gaussCos a (b + h) - gaussCos a b)) =ᶠ[𝓝[≠] 0]
      fun h : ℝ => ∫ x : ℝ, Real.exp (-a * x ^ 2) * ((Real.cos ((b + h) * x) - Real.cos (b * x)) / h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact hslope h hh
  rw [tendsto_congr' hfilt]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => |x| * Real.exp (-a * x ^ 2)) ?_ ?_ (integrable_abs_mul_exp_neg_mul_sq ha) ?_
  · filter_upwards [self_mem_nhdsWithin] with h _
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const h)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div]
    have hcos_lip : |Real.cos ((b + h) * x) - Real.cos (b * x)| ≤ |(b + h) * x - b * x| := by
      have := Real.lipschitzWith_cos.dist_le_mul ((b + h) * x) (b * x)
      simpa [Real.dist_eq] using this
    have hdiff : |(b + h) * x - b * x| = |x| * |h| := by
      have : (b + h) * x - b * x = x * h := by ring
      rw [this, abs_mul]
    rw [hdiff] at hcos_lip
    have hdiv_le : |Real.cos ((b + h) * x) - Real.cos (b * x)| / |h| ≤ |x| :=
      (div_le_iff₀ (abs_pos.mpr hh)).mpr hcos_lip
    calc Real.exp (-a * x ^ 2) * (|Real.cos ((b + h) * x) - Real.cos (b * x)| / |h|)
        ≤ Real.exp (-a * x ^ 2) * |x| := mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
      _ = |x| * Real.exp (-a * x ^ 2) := mul_comm _ _
  · refine Eventually.of_forall fun x => ?_
    have hd : HasDerivAt (fun t : ℝ => Real.cos (t * x)) (-Real.sin (b * x) * x) b := by
      have h1 : HasDerivAt (fun t : ℝ => t * x) x b := by simpa using (hasDerivAt_id b).mul_const x
      exact (Real.hasDerivAt_cos (b * x)).comp b h1
    have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hlim2 := hlim.const_mul (Real.exp (-a * x ^ 2))
    convert hlim2 using 1
    · ext h; simp [smul_eq_mul, div_eq_inv_mul]
    · ring_nf

private lemma gaussCos_deriv_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x : ℝ, -x * Real.exp (-a * x ^ 2) * Real.sin (b * x)) = -(b / (2 * a)) * gaussCos a b := by
  let f1 : ℝ → ℝ := fun x => -x * Real.exp (-a * x ^ 2) * Real.sin (b * x)
  let f2 : ℝ → ℝ := fun x => (b / (2 * a)) * (Real.exp (-a * x ^ 2) * Real.cos (b * x))
  have hf1_int : Integrable f1 volume := by
    refine (integrable_abs_mul_exp_neg_mul_sq ha).mono'
      (((continuous_id.neg).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [f1, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg x) (Real.exp_pos _).le) (Real.abs_sin_le_one _)
  have hf2_int : Integrable f2 volume := by
    have hcos : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2) * Real.cos (b * x)) volume :=
      (integrable_exp_neg_mul_sq_self ha).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    exact hcos.const_mul (b / (2 * a))
  have hsum_zero : ∫ x : ℝ, (f1 x + f2 x) = 0 := by
    have hsum_int : Integrable (fun x : ℝ => f1 x + f2 x) volume := hf1_int.add hf2_int
    have hlim1 : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), (f1 x + f2 x))
        atTop (𝓝 (∫ x : ℝ, (f1 x + f2 x))) := by
      have hrew : ∀ n : ℕ, ∫ x in (-(n : ℝ))..(n : ℝ), (f1 x + f2 x) =
          ∫ x : ℝ, (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun y => f1 y + f2 y) x := by
        intro n
        rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
          ← integral_indicator measurableSet_Ioc]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f1 x + f2 x‖) ?_ hsum_int.norm ?_ ?_
      · intro n; exact hsum_int.aestronglyMeasurable.indicator measurableSet_Ioc
      · intro n
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx]
      · refine Eventually.of_forall fun x => ?_
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor |x| + 1) fun n hn => ?_
        have hlt : |x| < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one |x|) (by exact_mod_cast hn)
        have hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
        simp [Set.indicator_of_mem hx]
    have hftc : ∀ n : ℕ, ∫ x in (-(n : ℝ))..(n : ℝ), (f1 x + f2 x) =
        (1 / (2 * a)) * Real.exp (-a * (n : ℝ) ^ 2) * Real.sin (b * (n : ℝ)) -
          (1 / (2 * a)) * Real.exp (-a * (-(n : ℝ)) ^ 2) * Real.sin (b * (-(n : ℝ))) := by
      intro n
      have hd : ∀ x ∈ Set.uIcc (-(n : ℝ)) (n : ℝ),
          HasDerivAt (fun t : ℝ => (1 / (2 * a)) * Real.exp (-a * t ^ 2) * Real.sin (b * t))
            (f1 x + f2 x) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-a * (2 * x)) x := by
          simpa using (hasDerivAt_pow 2 x).const_mul (-a)
        have h2 : HasDerivAt (fun t : ℝ => (1 / (2 * a)) * Real.exp (-a * t ^ 2))
            ((1 / (2 * a)) * (Real.exp (-a * x ^ 2) * (-a * (2 * x)))) x :=
          h1.exp.const_mul (1 / (2 * a))
        have h3 : HasDerivAt (fun t : ℝ => Real.sin (b * t)) (Real.cos (b * x) * b) x := by
          have hb : HasDerivAt (fun t : ℝ => b * t) b x := by simpa using (hasDerivAt_id x).const_mul b
          exact (Real.hasDerivAt_sin (b * x)).comp x hb
        convert h2.mul h3 using 1
        simp only [f1, f2]
        field_simp [ha.ne']
      have hcont : Continuous (fun x : ℝ => f1 x + f2 x) :=
        (((continuous_id.neg).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
    have hlim2 : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), (f1 x + f2 x)) atTop (𝓝 0) := by
      simp_rw [hftc]
      refine squeeze_zero_norm (a := fun n : ℕ => (1 / a) * Real.exp (-a * (n : ℝ) ^ 2)) ?_ ?_
      · intro n
        have hneg_sq : (-(n : ℝ)) ^ 2 = (n : ℝ) ^ 2 := neg_sq _
        rw [hneg_sq, mul_neg, Real.sin_neg]
        have hrew : (1 / (2 * a)) * Real.exp (-a * (n : ℝ) ^ 2) * Real.sin (b * (n : ℝ)) -
            (1 / (2 * a)) * Real.exp (-a * (n : ℝ) ^ 2) * (-Real.sin (b * (n : ℝ))) =
            (1 / a) * Real.exp (-a * (n : ℝ) ^ 2) * Real.sin (b * (n : ℝ)) := by ring
        rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr ha),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      · have harg : Tendsto (fun n : ℕ => -a * (n : ℝ) ^ 2) atTop atBot := by
          have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
          exact (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) hsq)
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (1 / a)
    exact tendsto_nhds_unique hlim1 hlim2
  rw [integral_add hf1_int hf2_int] at hsum_zero
  have hf2_eq : ∫ x : ℝ, f2 x = (b / (2 * a)) * gaussCos a b := by
    simp only [f2, gaussCos, integral_const_mul]
  linarith

/-- Closed-form 1D Gaussian cosine transform up to the positive constant `gaussCos a 0`:
`gaussCos a b = gaussCos a 0 * exp (-b^2 / (4 a))`. -/
private lemma gaussCos_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    gaussCos a b = gaussCos a 0 * Real.exp (-b ^ 2 / (4 * a)) := by
  let H : ℝ → ℝ := fun t => Real.exp (t ^ 2 / (4 * a)) * gaussCos a t
  have hH_deriv : ∀ t : ℝ, HasDerivAt H 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / (4 * a)) (2 * t / (4 * a)) t := by
      convert (hasDerivAt_pow 2 t).div_const (4 * a) using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / (4 * a)))
        (Real.exp (t ^ 2 / (4 * a)) * (2 * t / (4 * a))) t := h1.exp
    have h3 : HasDerivAt (gaussCos a) (-(t / (2 * a)) * gaussCos a t) t := by
      rw [← gaussCos_deriv_eq ha t]
      exact hasDerivAt_gaussCos ha t
    convert h2.mul h3 using 1
    field_simp [ha.ne']
    ring
  have hconst : H b = H 0 :=
    is_const_of_deriv_eq_zero (fun t => (hH_deriv t).differentiableAt)
      (fun t => (hH_deriv t).deriv) b 0
  simp only [H, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, one_mul] at hconst
  calc gaussCos a b
      = Real.exp (b ^ 2 / (4 * a)) * gaussCos a b * Real.exp (-b ^ 2 / (4 * a)) := by
        rw [mul_right_comm, ← Real.exp_add]
        have : b ^ 2 / (4 * a) + -b ^ 2 / (4 * a) = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
    _ = gaussCos a 0 * Real.exp (-b ^ 2 / (4 * a)) := by rw [hconst]

/-- Complex 1D Gaussian Fourier identity:
`∫ x, exp(-a x^2) * exp(I * b * x) = gaussCos a 0 * exp(-b^2 / (4 a))`. -/
private lemma gaussExp_eq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((b * x : ℝ) : ℂ)) =
      ((gaussCos a 0 * Real.exp (-b ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hint_c : Integrable (fun x : ℝ =>
      ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((b * x : ℝ) : ℂ))) volume := by
    have hcont : Continuous (fun x : ℝ =>
        ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((b * x : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    refine (integrable_exp_neg_mul_sq_self ha).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hodd : ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.sin (b * x) = 0 := by
    let g : ℝ → ℝ := fun x => Real.exp (-a * x ^ 2) * Real.sin (b * x)
    have hg_int : Integrable g volume :=
      (integrable_exp_neg_mul_sq_self ha).mono'
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simp only [g, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _))
    have hlim : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), g x) atTop (𝓝 (∫ x : ℝ, g x)) := by
      have hrew : ∀ n : ℕ, ∫ x in (-(n : ℝ))..(n : ℝ), g x =
          ∫ x : ℝ, (Set.Ioc (-(n : ℝ)) (n : ℝ)).indicator g x := fun n => by
        rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
          ← integral_indicator measurableSet_Ioc]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
        (fun n => hg_int.aestronglyMeasurable.indicator measurableSet_Ioc) hg_int.norm
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ)
          · simp [Set.indicator_of_mem hx]
          · simp [Set.indicator_of_notMem hx])
        (Eventually.of_forall fun x =>
          tendsto_atTop_of_eventually_const (i₀ := Nat.floor |x| + 1) fun n hn => by
            have hlt : |x| < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one |x|) (by exact_mod_cast hn)
            have hx : x ∈ Set.Ioc (-(n : ℝ)) (n : ℝ) := ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
            simp [Set.indicator_of_mem hx])
    have hzero : ∀ n : ℕ, ∫ x in (-(n : ℝ))..(n : ℝ), g x = 0 := fun n => by
      have h1 := intervalIntegral.integral_comp_neg (f := g) (a := -(n : ℝ)) (b := (n : ℝ))
      simp only [neg_neg] at h1
      have hneg : ∀ x : ℝ, g (-x) = -g x := fun x => by
        simp only [g, neg_sq, mul_neg, Real.sin_neg, mul_neg]
      simp_rw [hneg, intervalIntegral.integral_neg] at h1
      linarith
    have hlim0 : Tendsto (fun n : ℕ => ∫ x in (-(n : ℝ))..(n : ℝ), g x) atTop (𝓝 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  apply Complex.ext
  · have hre : (∫ x : ℝ, ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * x : ℝ) : ℂ))).re =
        ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.cos (b * x) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      congr 1; ext x
      rw [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hre, Complex.ofReal_re]
    exact gaussCos_eq ha b
  · have him : (∫ x : ℝ, ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b * x : ℝ) : ℂ))).im =
        ∫ x : ℝ, Real.exp (-a * x ^ 2) * Real.sin (b * x) := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c]
      congr 1; ext x
      rw [Complex.imCLM_apply, mul_comm Complex.I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [him, Complex.ofReal_im]
    exact hodd

/-- 2D Fourier character `χ_ξ(u) = exp(i (ξ₁ Re u + ξ₂ Im u))`. -/
private noncomputable def char2D (ξ : ℝ × ℝ) (u : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((ξ.1 * u.re + ξ.2 * u.im : ℝ) : ℂ))

private lemma norm_char2D (ξ : ℝ × ℝ) (u : ℂ) : ‖char2D ξ u‖ = 1 := by
  unfold char2D
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma char2D_mul_conj (ξ : ℝ × ℝ) (u v : ℂ) :
    char2D ξ u * starRingEnd ℂ (char2D ξ v) =
      Complex.exp (Complex.I * (((u.re - v.re) * ξ.1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((u.im - v.im) * ξ.2 : ℝ) : ℂ)) := by
  unfold char2D
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- 2D Gaussian Fourier identity for `exp (-τ ‖u - v‖^2)`. -/
private lemma exp_neg_mul_norm_sq_eq_integral {τ : ℝ} (hτ : 0 < τ) (u v : ℂ) :
    ((gaussCos (1 / (4 * τ)) 0 ^ 2 * Real.exp (-τ * ‖u - v‖ ^ 2) : ℝ) : ℂ) =
      ∫ ξ : ℝ × ℝ,
        ((Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ)) : ℝ) : ℂ) *
          (char2D ξ u * starRingEnd ℂ (char2D ξ v)) := by
  set a : ℝ := 1 / (4 * τ)
  have ha : 0 < a := by positivity
  let g1 : ℝ → ℂ := fun x =>
    ((Real.exp (-a * x ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (((u.re - v.re) * x : ℝ) : ℂ))
  let g2 : ℝ → ℂ := fun y =>
    ((Real.exp (-a * y ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (((u.im - v.im) * y : ℝ) : ℂ))
  have hg1_int : Integrable g1 volume := by
    have hcont : Continuous g1 :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    refine (integrable_exp_neg_mul_sq_self ha).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [g1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hg2_int : Integrable g2 volume := by
    have hcont : Continuous g2 :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
    refine (integrable_exp_neg_mul_sq_self ha).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [g2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
  have hprod := integral_prod_mul_complex hg1_int hg2_int
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) := rfl
  rw [← hvol] at hprod
  have hrew : (fun ξ : ℝ × ℝ =>
      ((Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ)) : ℝ) : ℂ) *
        (char2D ξ u * starRingEnd ℂ (char2D ξ v))) =
      fun ξ : ℝ × ℝ => g1 ξ.1 * g2 ξ.2 := by
    ext ξ
    rw [char2D_mul_conj]
    simp only [g1, g2]
    have hexp : Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ)) =
        Real.exp (-a * ξ.1 ^ 2) * Real.exp (-a * ξ.2 ^ 2) := by
      rw [← Real.exp_add]; congr 1; simp only [a]; field_simp [hτ.ne']; ring
    rw [hexp, Complex.ofReal_mul]
    ring
  rw [hrew, hprod, gaussExp_eq ha (u.re - v.re), gaussExp_eq ha (u.im - v.im)]
  rw [← Complex.ofReal_mul]
  congr 1
  have hnormsq : ‖u - v‖ ^ 2 = (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  have hexp_eq :
      Real.exp (-(u.re - v.re) ^ 2 / (4 * a)) * Real.exp (-(u.im - v.im) ^ 2 / (4 * a)) =
        Real.exp (-τ * ‖u - v‖ ^ 2) := by
    rw [← Real.exp_add, hnormsq]
    congr 1
    simp only [a]
    field_simp [hτ.ne']
    ring
  calc gaussCos a 0 ^ 2 * Real.exp (-τ * ‖u - v‖ ^ 2)
      = gaussCos a 0 ^ 2 *
          (Real.exp (-(u.re - v.re) ^ 2 / (4 * a)) * Real.exp (-(u.im - v.im) ^ 2 / (4 * a))) := by
        rw [hexp_eq]
    _ = gaussCos a 0 * Real.exp (-(u.re - v.re) ^ 2 / (4 * a)) *
          (gaussCos a 0 * Real.exp (-(u.im - v.im) ^ 2 / (4 * a))) := by ring

/-- Auxiliary: heat-kernel integral expressed in Fourier space for any two finite measures `μ, ν`. -/
private lemma heat_kernel_fourier_eq {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : ℝ} (hτ : 0 < τ) :
    ((gaussCos (1 / (4 * τ)) 0 ^ 2 *
        ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) : ℝ) : ℂ) =
      ∫ ξ : ℝ × ℝ,
        ((Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ)) : ℝ) : ℂ) *
          ((∫ u : ℂ, char2D ξ u ∂μ) * starRingEnd ℂ (∫ v : ℂ, char2D ξ v ∂ν)) := by
  set a : ℝ := 1 / (4 * τ)
  have ha : 0 < a := by positivity
  have hgauss_int : Integrable (fun ξ : ℝ × ℝ => Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ))) volume := by
    have h1 := integrable_prod_mul_real (integrable_exp_neg_mul_sq_self ha)
      (integrable_exp_neg_mul_sq_self ha)
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; simp only [a]; field_simp [hτ.ne']; ring
  let G : (ℂ × ℂ) × (ℝ × ℝ) → ℂ := fun q =>
    ((Real.exp (-(q.2.1 ^ 2 + q.2.2 ^ 2) / (4 * τ)) : ℝ) : ℂ) *
      (char2D q.2 q.1.1 * starRingEnd ℂ (char2D q.2 q.1.2))
  have hG_int : Integrable G ((μ.prod ν).prod volume) := by
    have hcont : Continuous G := by
      unfold G char2D; fun_prop
    have hdom : Integrable (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
        (1 : ℝ) * Real.exp (-(q.2.1 ^ 2 + q.2.2 ^ 2) / (4 * τ))) ((μ.prod ν).prod volume) :=
      integrable_prod_mul_real (integrable_const (1 : ℝ)) hgauss_int
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      RCLike.norm_conj, norm_char2D, mul_one, one_mul, le_rfl]
  have hfub1 := integral_prod_complex hG_int
  have hfub2 := integral_prod_complex_symm hG_int
  have hLHS : ∫ p : ℂ × ℂ, (∫ ξ : ℝ × ℝ, G (p, ξ)) ∂(μ.prod ν) =
      ((gaussCos a 0 ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) : ℝ) : ℂ) := by
    have hinner : ∀ p : ℂ × ℂ, ∫ ξ : ℝ × ℝ, G (p, ξ) =
        ((gaussCos a 0 ^ 2 * Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) := fun p =>
      (exp_neg_mul_norm_sq_eq_integral hτ p.1 p.2).symm
    simp_rw [hinner, Complex.ofReal_mul, integral_const_mul]
    congr 1
    exact integral_ofReal
  have hRHS : ∫ ξ : ℝ × ℝ, (∫ p : ℂ × ℂ, G (p, ξ) ∂(μ.prod ν)) =
      ∫ ξ : ℝ × ℝ,
        ((Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ)) : ℝ) : ℂ) *
          ((∫ u : ℂ, char2D ξ u ∂μ) * starRingEnd ℂ (∫ v : ℂ, char2D ξ v ∂ν)) := by
    congr 1; ext ξ
    simp only [G, integral_const_mul]
    congr 1
    have hχ_int_μ : Integrable (fun u : ℂ => char2D ξ u) μ := by
      have hcont : Continuous (fun u : ℂ => char2D ξ u) := by unfold char2D; fun_prop
      exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [norm_char2D])
    have hχ_int_ν : Integrable (fun v : ℂ => starRingEnd ℂ (char2D ξ v)) ν := by
      have hcont : Continuous (fun v : ℂ => starRingEnd ℂ (char2D ξ v)) := by unfold char2D; fun_prop
      exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun v => by rw [RCLike.norm_conj, norm_char2D])
    rw [integral_prod_mul_complex hχ_int_μ hχ_int_ν]
    congr 1
    exact integral_conj
  rw [← hLHS, ← hRHS, ← hfub1, hfub2]

/-- **Heat-kernel positive definiteness** for any two finite measures `μ, ν` on `ℂ` and any `τ > 0`. -/
lemma heat_kernel_energy_nonneg {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ)) +
        (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν)) -
        2 * (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν)) := by
  set a : ℝ := 1 / (4 * τ)
  have ha : 0 < a := by positivity
  set c : ℝ := gaussCos a 0
  have hc : 0 < c := gaussCos_zero_pos ha
  have h1 := heat_kernel_fourier_eq (μ := μ) (ν := μ) hτ
  have h2 := heat_kernel_fourier_eq (μ := ν) (ν := ν) hτ
  have h3 := heat_kernel_fourier_eq (μ := μ) (ν := ν) hτ
  let A : ℝ × ℝ → ℂ := fun ξ => ∫ u : ℂ, char2D ξ u ∂μ
  let B : ℝ × ℝ → ℂ := fun ξ => ∫ v : ℂ, char2D ξ v ∂ν
  let w : ℝ × ℝ → ℝ := fun ξ => Real.exp (-(ξ.1 ^ 2 + ξ.2 ^ 2) / (4 * τ))
  have hw_int : Integrable w volume := by
    have h := integrable_prod_mul_real (integrable_exp_neg_mul_sq_self ha)
      (integrable_exp_neg_mul_sq_self ha)
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [w]; rw [← Real.exp_add]; congr 1; simp only [a]; field_simp [hτ.ne']; ring
  have hint_prod : ∀ (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      Integrable (fun ξ : ℝ × ℝ =>
        ((w ξ : ℝ) : ℂ) * ((∫ u : ℂ, char2D ξ u ∂μ₁) * starRingEnd ℂ (∫ v : ℂ, char2D ξ v ∂μ₂))) volume := by
    intro μ₁ μ₂ _ _
    have hsm : AEStronglyMeasurable (fun ξ : ℝ × ℝ =>
        ((w ξ : ℝ) : ℂ) * ((∫ u : ℂ, char2D ξ u ∂μ₁) * starRingEnd ℂ (∫ v : ℂ, char2D ξ v ∂μ₂))) volume := by
      have hG : Integrable (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
          ((w q.2 : ℝ) : ℂ) * (char2D q.2 q.1.1 * starRingEnd ℂ (char2D q.2 q.1.2))) ((μ₁.prod μ₂).prod volume) := by
        have hcont : Continuous (fun q : (ℂ × ℂ) × (ℝ × ℝ) =>
            ((w q.2 : ℝ) : ℂ) * (char2D q.2 q.1.1 * starRingEnd ℂ (char2D q.2 q.1.2))) := by
          unfold w char2D; fun_prop
        refine (integrable_prod_mul_real (integrable_const (1 : ℝ)) hw_int).mono'
          hcont.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
        simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          RCLike.norm_conj, norm_char2D, mul_one, one_mul, le_rfl]
      have hre_int := integrable_integral_prod_real
        (Complex.reCLM.integrable_comp
          ((Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hG))
      have him_int := integrable_integral_prod_real
        (Complex.imCLM.integrable_comp
          ((Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hG))
      have hcomb : AEStronglyMeasurable (fun ξ : ℝ × ℝ =>
          ((∫ p : ℂ × ℂ, (((w ξ : ℝ) : ℂ) * (char2D ξ p.1 * starRingEnd ℂ (char2D ξ p.2))).re ∂(μ₁.prod μ₂) : ℝ) : ℂ) +
          ((∫ p : ℂ × ℂ, (((w ξ : ℝ) : ℂ) * (char2D ξ p.1 * starRingEnd ℂ (char2D ξ p.2))).im ∂(μ₁.prod μ₂) : ℝ) : ℂ) * Complex.I) volume :=
        (Complex.ofRealCLM.integrable_comp hre_int).aestronglyMeasurable.add
          ((Complex.ofRealCLM.integrable_comp him_int).mul_const Complex.I).aestronglyMeasurable
      refine hcomb.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hinner_int : Integrable (fun p : ℂ × ℂ =>
          ((w ξ : ℝ) : ℂ) * (char2D ξ p.1 * starRingEnd ℂ (char2D ξ p.2))) (μ₁.prod μ₂) := by
        have hcont : Continuous (fun p : ℂ × ℂ =>
            ((w ξ : ℝ) : ℂ) * (char2D ξ p.1 * starRingEnd ℂ (char2D ξ p.2))) := by
          unfold char2D; fun_prop
        refine (integrable_const (w ξ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          RCLike.norm_conj, norm_char2D, mul_one, le_rfl]
      have hχ1 : Integrable (fun u : ℂ => char2D ξ u) μ₁ := by
        have hcont : Continuous (fun u : ℂ => char2D ξ u) := by unfold char2D; fun_prop
        exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun u => by rw [norm_char2D])
      have hχ2 : Integrable (fun v : ℂ => starRingEnd ℂ (char2D ξ v)) μ₂ := by
        have hcont : Continuous (fun v : ℂ => starRingEnd ℂ (char2D ξ v)) := by unfold char2D; fun_prop
        exact (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
          (Eventually.of_forall fun v => by rw [RCLike.norm_conj, norm_char2D])
      have hval : ∫ p : ℂ × ℂ, ((w ξ : ℝ) : ℂ) * (char2D ξ p.1 * starRingEnd ℂ (char2D ξ p.2)) ∂(μ₁.prod μ₂) =
          ((w ξ : ℝ) : ℂ) * ((∫ u : ℂ, char2D ξ u ∂μ₁) * starRingEnd ℂ (∫ v : ℂ, char2D ξ v ∂μ₂)) := by
        rw [integral_const_mul, integral_prod_mul_complex hχ1 hχ2, integral_conj]
      rw [← hval]
      apply Complex.ext
      · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact Complex.reCLM.integral_comp_comm hinner_int
      · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
        exact Complex.imCLM.integral_comp_comm hinner_int
    refine (hw_int.const_mul ((μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal)).mono' hsm
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      RCLike.norm_conj]
    have h1_le : ‖∫ u : ℂ, char2D ξ u ∂μ₁‖ ≤ (μ₁ Set.univ).toReal := by
      calc ‖∫ u : ℂ, char2D ξ u ∂μ₁‖ ≤ ∫ u : ℂ, ‖char2D ξ u‖ ∂μ₁ := norm_integral_le_integral_norm _
        _ = (μ₁ Set.univ).toReal := by simp [norm_char2D, measureReal_def]
    have h2_le : ‖∫ v : ℂ, char2D ξ v ∂μ₂‖ ≤ (μ₂ Set.univ).toReal := by
      calc ‖∫ v : ℂ, char2D ξ v ∂μ₂‖ ≤ ∫ v : ℂ, ‖char2D ξ v‖ ∂μ₂ := norm_integral_le_integral_norm _
        _ = (μ₂ Set.univ).toReal := by simp [norm_char2D, measureReal_def]
    have hmul := mul_le_mul h1_le h2_le (norm_nonneg _) ENNReal.toReal_nonneg
    calc w ξ * (‖∫ u : ℂ, char2D ξ u ∂μ₁‖ * ‖∫ v : ℂ, char2D ξ v ∂μ₂‖)
        ≤ w ξ * ((μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = (μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal * w ξ := mul_comm _ _
  have hi1 := hint_prod μ μ
  have hi2 := hint_prod ν ν
  have hi3 := hint_prod μ ν
  have hre1 : c ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ) =
      ∫ ξ : ℝ × ℝ, (((w ξ : ℝ) : ℂ) * (A ξ * starRingEnd ℂ (A ξ))).re := by
    have h1' := congrArg Complex.re h1
    rw [Complex.ofReal_re] at h1'
    exact h1'.trans (Complex.reCLM.integral_comp_comm hi1).symm
  have hre2 : c ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν) =
      ∫ ξ : ℝ × ℝ, (((w ξ : ℝ) : ℂ) * (B ξ * starRingEnd ℂ (B ξ))).re := by
    have h2' := congrArg Complex.re h2
    rw [Complex.ofReal_re] at h2'
    exact h2'.trans (Complex.reCLM.integral_comp_comm hi2).symm
  have hre3 : c ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν) =
      ∫ ξ : ℝ × ℝ, (((w ξ : ℝ) : ℂ) * (A ξ * starRingEnd ℂ (B ξ))).re := by
    have h3' := congrArg Complex.re h3
    rw [Complex.ofReal_re] at h3'
    exact h3'.trans (Complex.reCLM.integral_comp_comm hi3).symm
  have hcomb_eq :
      c ^ 2 * ((∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ)) +
        (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν)) -
        2 * (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν))) =
      ∫ ξ : ℝ × ℝ, w ξ * Complex.normSq (A ξ - B ξ) := by
    have h1' : Integrable (fun ξ => (((w ξ : ℝ) : ℂ) * (A ξ * starRingEnd ℂ (A ξ))).re) volume :=
      Complex.reCLM.integrable_comp hi1
    have h2' : Integrable (fun ξ => (((w ξ : ℝ) : ℂ) * (B ξ * starRingEnd ℂ (B ξ))).re) volume :=
      Complex.reCLM.integrable_comp hi2
    have h3' : Integrable (fun ξ => (((w ξ : ℝ) : ℂ) * (A ξ * starRingEnd ℂ (B ξ))).re) volume :=
      Complex.reCLM.integrable_comp hi3
    have h12' : Integrable (fun ξ =>
        (((w ξ : ℝ) : ℂ) * (A ξ * starRingEnd ℂ (A ξ))).re +
        (((w ξ : ℝ) : ℂ) * (B ξ * starRingEnd ℂ (B ξ))).re) volume := h1'.add h2'
    have hlin : c ^ 2 * ((∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ)) +
        (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν)) -
        2 * (∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν))) =
        (c ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ)) +
        (c ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν)) -
        2 * (c ^ 2 * ∫ p : ℂ × ℂ, Real.exp (-τ * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν)) := by ring
    rw [hlin, hre1, hre2, hre3, ← integral_const_mul, ← integral_add h1' h2',
      ← integral_sub h12' (h3'.const_mul 2)]
    congr 1; ext ξ
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hnonneg : 0 ≤ ∫ ξ : ℝ × ℝ, w ξ * Complex.normSq (A ξ - B ξ) :=
    integral_nonneg fun ξ => mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
  rw [← hcomb_eq] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos hc)

/-- Truncated Schwinger/Frullani kernel
`schwingerKernel R ε M r = (1/2) ∫ t in ε..M, (exp(-t r^2) - exp(-t R^2)) / t`. -/
noncomputable def schwingerKernel (R ε M r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in ε..M, (Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)) / t

lemma schwingerKernel_nonneg {R ε M r : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hr : 0 ≤ r) (hrR : r ≤ R) : 0 ≤ schwingerKernel R ε M r := by
  unfold schwingerKernel
  apply mul_nonneg (by norm_num)
  apply intervalIntegral.integral_nonneg hεM
  intro t ht
  apply div_nonneg _ (by linarith [ht.1])
  rw [sub_nonneg]
  apply Real.exp_le_exp.mpr
  have hsq : r ^ 2 ≤ R ^ 2 := by nlinarith
  nlinarith [ht.1]

/-- Change-of-variables identity for `schwingerKernel`. -/
private lemma schwingerKernel_eq_sub {R ε M r : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hr : 0 < r) (hrR : r ≤ R) :
    schwingerKernel R ε M r =
      (1 / 2 : ℝ) * ((∫ s in (ε * r ^ 2)..(ε * R ^ 2), Real.exp (-s) / s) -
        (∫ s in (M * r ^ 2)..(M * R ^ 2), Real.exp (-s) / s)) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have hcont_r : ContinuousOn (fun t : ℝ => Real.exp (-t * r ^ 2) / t) (Set.uIcc ε M) := by
    apply ContinuousOn.div
    · exact (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    · exact continuousOn_id
    · intro t ht; rw [Set.uIcc_of_le hεM] at ht; exact ne_of_gt (lt_of_lt_of_le hε ht.1)
  have hcont_R : ContinuousOn (fun t : ℝ => Real.exp (-t * R ^ 2) / t) (Set.uIcc ε M) := by
    apply ContinuousOn.div
    · exact (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    · exact continuousOn_id
    · intro t ht; rw [Set.uIcc_of_le hεM] at ht; exact ne_of_gt (lt_of_lt_of_le hε ht.1)
  have hsub : ∫ t in ε..M, (Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)) / t =
      (∫ t in ε..M, Real.exp (-t * r ^ 2) / t) - (∫ t in ε..M, Real.exp (-t * R ^ 2) / t) := by
    have hrew : (fun t : ℝ => (Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)) / t) =
        fun t : ℝ => Real.exp (-t * r ^ 2) / t - Real.exp (-t * R ^ 2) / t := by
      ext t; exact sub_div _ _ _
    rw [hrew, intervalIntegral.integral_sub (hcont_r.intervalIntegrable) (hcont_R.intervalIntegrable)]
  have hchg : ∀ c : ℝ, 0 < c →
      ∫ t in ε..M, Real.exp (-t * c) / t = ∫ s in (ε * c)..(M * c), Real.exp (-s) / s := by
    intro c hc
    have h1 := intervalIntegral.integral_comp_mul_right (fun s : ℝ => Real.exp (-s) / s) hc.ne' (a := ε) (b := M)
    rw [smul_eq_mul] at h1
    have h2 : (fun t : ℝ => Real.exp (-(t * c)) / (t * c)) =
        fun t : ℝ => c⁻¹ * (Real.exp (-t * c) / t) := by
      ext t; rw [neg_mul]; field_simp [hc.ne']
    rw [h2, intervalIntegral.integral_const_mul] at h1
    exact mul_left_cancel₀ (inv_ne_zero hc.ne') h1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  unfold schwingerKernel
  rw [hsub, hchg (r ^ 2) hr2, hchg (R ^ 2) hR2]
  have hcont_s : ∀ a b : ℝ, 0 < a → a ≤ b →
      IntervalIntegrable (fun s : ℝ => Real.exp (-s) / s) volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
    intro s hs; rw [Set.uIcc_of_le hab] at hs; simp only [id_eq]; linarith [hs.1]
  have hle1 : ε * r ^ 2 ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
  have hle2 : ε * R ^ 2 ≤ M * R ^ 2 := mul_le_mul_of_nonneg_right hεM hR2.le
  have hle3 : ε * r ^ 2 ≤ M * r ^ 2 := mul_le_mul_of_nonneg_right hεM hr2.le
  have hle4 : M * r ^ 2 ≤ M * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hM.le
  have hsplit1 : ∫ s in (ε * r ^ 2)..(M * R ^ 2), Real.exp (-s) / s =
      (∫ s in (ε * r ^ 2)..(ε * R ^ 2), Real.exp (-s) / s) +
        (∫ s in (ε * R ^ 2)..(M * R ^ 2), Real.exp (-s) / s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_s _ _ (by positivity) hle1) (hcont_s _ _ (by positivity) hle2)).symm
  have hsplit2 : ∫ s in (ε * r ^ 2)..(M * R ^ 2), Real.exp (-s) / s =
      (∫ s in (ε * r ^ 2)..(M * r ^ 2), Real.exp (-s) / s) +
        (∫ s in (M * r ^ 2)..(M * R ^ 2), Real.exp (-s) / s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_s _ _ (by positivity) hle3) (hcont_s _ _ (by positivity) hle4)).symm
  linarith

/-- Uniform upper bound: `schwingerKernel R ε M r ≤ log (R / r)` for `0 < r ≤ R` and `0 < ε ≤ M`. -/
lemma schwingerKernel_le_log {R ε M r : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hr : 0 < r) (hrR : r ≤ R) :
    schwingerKernel R ε M r ≤ Real.log (R / r) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  rw [schwingerKernel_eq_sub hε hεM hr hrR]
  have hle1 : ε * r ^ 2 ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
  have hle4 : M * r ^ 2 ≤ M * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hM.le
  have htail_nonneg : 0 ≤ ∫ s in (M * r ^ 2)..(M * R ^ 2), Real.exp (-s) / s := by
    apply intervalIntegral.integral_nonneg hle4
    intro s hs
    exact div_nonneg (Real.exp_pos _).le (by linarith [hs.1, mul_pos hM (sq_pos_of_pos hr)])
  have hhead_le : ∫ s in (ε * r ^ 2)..(ε * R ^ 2), Real.exp (-s) / s ≤ 2 * Real.log (R / r) := by
    have hinv_int : ∫ s in (ε * r ^ 2)..(ε * R ^ 2), s⁻¹ = 2 * Real.log (R / r) := by
      rw [integral_inv_of_pos (by positivity) (by positivity)]
      have hrat : (ε * R ^ 2) / (ε * r ^ 2) = (R / r) ^ 2 := by
        field_simp [hε.ne', hr.ne']
      rw [hrat, Real.log_pow]; norm_num
    rw [← hinv_int]
    refine intervalIntegral.integral_mono_on hle1 ?_ ?_ fun s hs => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      apply ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id
      intro s hs; rw [Set.uIcc_of_le hle1] at hs; simp only [id_eq]; linarith [hs.1, mul_pos hε (sq_pos_of_pos hr)]
    · refine ContinuousOn.intervalIntegrable ?_
      apply ContinuousOn.inv₀ continuousOn_id
      intro s hs; rw [Set.uIcc_of_le hle1] at hs; simp only [id_eq]; linarith [hs.1, mul_pos hε (sq_pos_of_pos hr)]
    · rw [div_eq_mul_inv]
      have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
      have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_le_of_le_one_left (inv_nonneg.mpr hspos.le) hexp1
  linarith

/-- Pointwise convergence of the truncated Schwinger kernel to `log (R / r)`. -/
lemma tendsto_schwingerKernel {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    Tendsto (fun n : ℕ => schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) r)
      atTop (𝓝 (Real.log (R / r))) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hlow : ∀ n : ℕ,
      Real.log (R / r) - ((n + 1 : ℝ)⁻¹ * (R ^ 2 - r ^ 2)) / 2 -
          Real.exp (-((n + 1 : ℝ) * r ^ 2)) * Real.log (R / r) ≤
        schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) r := by
    intro n
    set ε : ℝ := (n + 1 : ℝ)⁻¹
    set M : ℝ := (n + 1 : ℝ)
    have hM1 : (1 : ℝ) ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hM : 0 < M := by linarith
    have hε : 0 < ε := inv_pos.mpr hM
    have hεM : ε ≤ M := le_trans (inv_le_one_of_one_le₀ hM1) hM1
    rw [schwingerKernel_eq_sub hε hεM hr hrR]
    have hle1 : ε * r ^ 2 ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    have hle4 : M * r ^ 2 ≤ M * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hM.le
    have hhead_ge : 2 * Real.log (R / r) - ε * (R ^ 2 - r ^ 2) ≤
        ∫ s in (ε * r ^ 2)..(ε * R ^ 2), Real.exp (-s) / s := by
      have hinv : ∫ s in (ε * r ^ 2)..(ε * R ^ 2), (s⁻¹ - 1) =
          2 * Real.log (R / r) - ε * (R ^ 2 - r ^ 2) := by
        have hint_inv : IntervalIntegrable (fun s : ℝ => s⁻¹) volume (ε * r ^ 2) (ε * R ^ 2) := by
          refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun s hs => ?_)
          rw [Set.uIcc_of_le hle1] at hs; exact ne_of_gt (lt_of_lt_of_le (mul_pos hε (sq_pos_of_pos hr)) hs.1)
        rw [intervalIntegral.integral_sub hint_inv intervalIntegrable_const,
          integral_inv_of_pos (by positivity) (by positivity), intervalIntegral.integral_const,
          smul_eq_mul, mul_one]
        have hrat : (ε * R ^ 2) / (ε * r ^ 2) = (R / r) ^ 2 := by field_simp [hε.ne', hr.ne']
        rw [hrat, Real.log_pow]; norm_num; ring
      rw [← hinv]
      refine intervalIntegral.integral_mono_on hle1 ?_ ?_ fun s hs => ?_
      · refine ContinuousOn.intervalIntegrable
          ((ContinuousOn.inv₀ continuousOn_id fun s hs => ?_).sub continuousOn_const)
        rw [Set.uIcc_of_le hle1] at hs; exact ne_of_gt (lt_of_lt_of_le (mul_pos hε (sq_pos_of_pos hr)) hs.1)
      · refine ContinuousOn.intervalIntegrable
          (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id fun s hs => ?_)
        rw [Set.uIcc_of_le hle1] at hs; exact ne_of_gt (lt_of_lt_of_le (mul_pos hε (sq_pos_of_pos hr)) hs.1)
      · have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
        have hexp : 1 - s ≤ Real.exp (-s) := by
          have := Real.add_one_le_exp (-s); linarith
        rw [le_div_iff₀ hspos]
        have : (s⁻¹ - 1) * s = 1 - s := by field_simp [hspos.ne']
        linarith
    have htail_le : ∫ s in (M * r ^ 2)..(M * R ^ 2), Real.exp (-s) / s ≤
        2 * Real.exp (-(M * r ^ 2)) * Real.log (R / r) := by
      have hinv : ∫ s in (M * r ^ 2)..(M * R ^ 2), Real.exp (-(M * r ^ 2)) * s⁻¹ =
          2 * Real.exp (-(M * r ^ 2)) * Real.log (R / r) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) (by positivity)]
        have hrat : (M * R ^ 2) / (M * r ^ 2) = (R / r) ^ 2 := by field_simp [hM.ne', hr.ne']
        rw [hrat, Real.log_pow]; norm_num; ring
      rw [← hinv]
      refine intervalIntegral.integral_mono_on hle4 ?_ ?_ fun s hs => ?_
      · refine ContinuousOn.intervalIntegrable
          (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn continuousOn_id fun s hs => ?_)
        rw [Set.uIcc_of_le hle4] at hs; exact ne_of_gt (lt_of_lt_of_le (mul_pos hM (sq_pos_of_pos hr)) hs.1)
      · refine ContinuousOn.intervalIntegrable
          (continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun s hs => ?_))
        rw [Set.uIcc_of_le hle4] at hs; exact ne_of_gt (lt_of_lt_of_le (mul_pos hM (sq_pos_of_pos hr)) hs.1)
      · rw [div_eq_mul_inv]
        have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs.1
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.1])) (inv_nonneg.mpr hspos.le)
    linarith
  have hup : ∀ n : ℕ, schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) r ≤ Real.log (R / r) := fun n => by
    have hM1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hεM : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := le_trans (inv_le_one_of_one_le₀ hM1) hM1
    exact schwingerKernel_le_log hε hεM hr hrR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow hup
  have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹ * (R ^ 2 - r ^ 2)) / 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv.mul_const (R ^ 2 - r ^ 2)).div_const 2
  have h2 : Tendsto (fun n : ℕ => Real.exp (-((n + 1 : ℝ) * r ^ 2)) * Real.log (R / r)) atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ => -((n + 1 : ℝ) * r ^ 2)) atTop atBot := by
      have hpos : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (sq_pos_of_pos hr)
      exact tendsto_neg_atTop_atBot.comp hpos
    simpa using (Real.tendsto_exp_atBot.comp harg).mul_const (Real.log (R / r))
  simpa using (tendsto_const_nhds.sub h1).sub h2

/-- **Saff–Totik Theorem I.1.8** (Section 6 convention `I(μ, ν) = ∬ log ‖u - v‖ dμ dν`):
For any compactly supported finite measures `μ, ν` on `ℂ` with equal total mass, zero diagonal
measure, and finite logarithmic energy, `I(μ) + I(ν) ≤ 2 I(μ, ν)`. -/
theorem saff_totik_I_1_8 {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 < R)
    (hsupp_μ : μ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0)
    (hsupp_ν : ν (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0)
    (hmass : μ Set.univ = ν Set.univ)
    (hdiag_μμ : (μ.prod μ) {p : ℂ × ℂ | p.1 = p.2} = 0)
    (hdiag_νν : (ν.prod ν) {p : ℂ × ℂ | p.1 = p.2} = 0)
    (hdiag_μν : (μ.prod ν) {p : ℂ × ℂ | p.1 = p.2} = 0)
    (hint_μμ : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ))
    (hint_νν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν.prod ν))
    (hint_μν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod ν)) :
    logEnergy μ + logEnergy ν ≤ 2 * logMutualEnergy μ ν := by
  have hstep_fin : ∀ {ε M : ℝ}, 0 < ε → ε ≤ M →
      0 ≤ (∫ p : ℂ × ℂ, schwingerKernel R ε M ‖p.1 - p.2‖ ∂(μ.prod μ)) +
          (∫ p : ℂ × ℂ, schwingerKernel R ε M ‖p.1 - p.2‖ ∂(ν.prod ν)) -
          2 * (∫ p : ℂ × ℂ, schwingerKernel R ε M ‖p.1 - p.2‖ ∂(μ.prod ν)) := by
    intro ε M hε hεM
    have hswap_one : ∀ (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
        ∫ p : ℂ × ℂ, schwingerKernel R ε M ‖p.1 - p.2‖ ∂(μ₁.prod μ₂) =
          (1 / 2 : ℝ) * ∫ t in ε..M,
            ((∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂)) -
              Real.exp (-t * R ^ 2) * ((μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal)) / t := by
      intro μ₁ μ₂ _ _
      unfold schwingerKernel
      rw [integral_const_mul]
      congr 1
      let νI : Measure ℝ := volume.restrict (Set.Ioc ε M)
      have _hfinI : IsFiniteMeasure νI := ⟨by simp [νI, Real.volume_Ioc]⟩
      have hrew : ∀ p : ℂ × ℂ,
          (∫ t in ε..M, (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - Real.exp (-t * R ^ 2)) / t) =
            ∫ t : ℝ, (Real.exp (-t * ‖p.1 - p.2‖ ^ 2) - Real.exp (-t * R ^ 2)) / t ∂νI := fun p =>
        intervalIntegral.integral_of_le hεM
      simp_rw [hrew]
      let H : (ℂ × ℂ) × ℝ → ℝ := fun q =>
        (Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2 * R ^ 2)) / q.2
      have hH_meas : Measurable H := by
        unfold H; fun_prop
      have hH_int : Integrable H ((μ₁.prod μ₂).prod νI) := by
        refine (integrable_const (2 / ε)).mono' hH_meas.aestronglyMeasurable ?_
        have hae : ∀ᵐ q ∂((μ₁.prod μ₂).prod νI), q.2 ∈ Set.Ioc ε M := by
          rw [ae_iff]
          have hset : {q : (ℂ × ℂ) × ℝ | ¬ q.2 ∈ Set.Ioc ε M} = Set.univ ×ˢ (Set.Ioc ε M)ᶜ := by
            ext ⟨p, t⟩; simp
          rw [hset, Measure.prod_prod]
          simp [νI]
        filter_upwards [hae] with q hq
        have htpos : 0 < q.2 := lt_trans hε hq.1
        simp only [H, Real.norm_eq_abs, abs_div, abs_of_pos htpos]
        have hnum : |Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) - Real.exp (-q.2 * R ^ 2)| ≤ 2 := by
          have h1 : 0 < Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) := Real.exp_pos _
          have h2 : Real.exp (-q.2 * ‖q.1.1 - q.1.2‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖q.1.1 - q.1.2‖])
          have h3 : 0 < Real.exp (-q.2 * R ^ 2) := Real.exp_pos _
          have h4 : Real.exp (-q.2 * R ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])
          rw [abs_le]; constructor <;> linarith
        exact le_trans (div_le_div_of_nonneg_right hnum htpos.le)
          (div_le_div_of_nonneg_left (by norm_num) hε hq.1.le)
      rw [← integral_prod_real hH_int, integral_prod_real_symm hH_int,
        ← intervalIntegral.integral_of_le hεM]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hεM] at ht
      have htpos : 0 < t := lt_of_lt_of_le hε ht.1
      simp only [H, div_eq_mul_inv, integral_mul_const]
      congr 1
      have hi1 : Integrable (fun p : ℂ × ℂ => Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) (μ₁.prod μ₂) := by
        have hcont : Continuous (fun p : ℂ × ℂ => Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) :=
          Real.continuous_exp.comp (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
        refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.1 - p.2‖])
      rw [integral_sub hi1 (integrable_const _), integral_const, smul_eq_mul]
      have hmeas_prod : ((μ₁.prod μ₂).real Set.univ) = (μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal := by
        rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
      rw [hmeas_prod, mul_comm]
    rw [hswap_one μ μ, hswap_one ν ν, hswap_one μ ν]
    have hcont_t : ∀ (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
        IntervalIntegrable (fun t : ℝ =>
          ((∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ₁.prod μ₂)) -
            Real.exp (-t * R ^ 2) * ((μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal)) / t) volume ε M := by
      intro μ₁ μ₂ _ _
      let νI : Measure ℝ := volume.restrict (Set.Ioc ε M)
      have _hfinI : IsFiniteMeasure νI := ⟨by simp [νI, Real.volume_Ioc]⟩
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hεM]
      let H : ℝ × (ℂ × ℂ) → ℝ := fun q =>
        (Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2) - Real.exp (-q.1 * R ^ 2)) / q.1
      have hH_meas : Measurable H := by
        unfold H; fun_prop
      have hH_int : Integrable H (νI.prod (μ₁.prod μ₂)) := by
        refine (integrable_const (2 / ε)).mono' hH_meas.aestronglyMeasurable ?_
        have hae : ∀ᵐ q ∂(νI.prod (μ₁.prod μ₂)), q.1 ∈ Set.Ioc ε M := by
          rw [ae_iff]
          have hset : {q : ℝ × (ℂ × ℂ) | ¬ q.1 ∈ Set.Ioc ε M} = (Set.Ioc ε M)ᶜ ×ˢ Set.univ := by
            ext ⟨t, p⟩; simp
          rw [hset, Measure.prod_prod]; simp [νI]
        filter_upwards [hae] with q hq
        have htpos : 0 < q.1 := lt_trans hε hq.1
        simp only [H, Real.norm_eq_abs, abs_div, abs_of_pos htpos]
        have hnum : |Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2) - Real.exp (-q.1 * R ^ 2)| ≤ 2 := by
          have h1 : 0 < Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2) := Real.exp_pos _
          have h2 : Real.exp (-q.1 * ‖q.2.1 - q.2.2‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖q.2.1 - q.2.2‖])
          have h3 : 0 < Real.exp (-q.1 * R ^ 2) := Real.exp_pos _
          have h4 : Real.exp (-q.1 * R ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])
          rw [abs_le]; constructor <;> linarith
        exact le_trans (div_le_div_of_nonneg_right hnum htpos.le)
          (div_le_div_of_nonneg_left (by norm_num) hε hq.1.le)
      refine (integrable_integral_prod_real hH_int).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have htpos : 0 < t := lt_trans hε ht.1
      simp only [H, div_eq_mul_inv, integral_mul_const]
      congr 1
      have hi1 : Integrable (fun p : ℂ × ℂ => Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) (μ₁.prod μ₂) := by
        have hcont : Continuous (fun p : ℂ × ℂ => Real.exp (-t * ‖p.1 - p.2‖ ^ 2)) :=
          Real.continuous_exp.comp (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
        refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.1 - p.2‖])
      rw [integral_sub hi1 (integrable_const _), integral_const, smul_eq_mul]
      have hmeas_prod : ((μ₁.prod μ₂).real Set.univ) = (μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal := by
        rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
      rw [hmeas_prod, mul_comm]
    have hcomb :
        (1 / 2 : ℝ) * (∫ t in ε..M,
          ((∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ)) -
            Real.exp (-t * R ^ 2) * ((μ Set.univ).toReal * (μ Set.univ).toReal)) / t) +
        (1 / 2 : ℝ) * (∫ t in ε..M,
          ((∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν)) -
            Real.exp (-t * R ^ 2) * ((ν Set.univ).toReal * (ν Set.univ).toReal)) / t) -
        2 * ((1 / 2 : ℝ) * (∫ t in ε..M,
          ((∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν)) -
            Real.exp (-t * R ^ 2) * ((μ Set.univ).toReal * (ν Set.univ).toReal)) / t)) =
        (1 / 2 : ℝ) * ∫ t in ε..M,
          ((∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod μ)) +
            (∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(ν.prod ν)) -
            2 * (∫ p : ℂ × ℂ, Real.exp (-t * ‖p.1 - p.2‖ ^ 2) ∂(μ.prod ν))) / t := by
      have hi1 := hcont_t μ μ
      have hi2 := hcont_t ν ν
      have hi3 := hcont_t μ ν
      rw [← mul_add, ← mul_assoc, mul_comm (2 : ℝ) (1 / 2 : ℝ), mul_assoc, ← mul_sub]
      congr 1
      rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi1.add hi2) (hi3.const_mul 2)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hmass]
      ring
    rw [hcomb]
    apply mul_nonneg (by norm_num)
    apply intervalIntegral.integral_nonneg hεM
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hε ht.1
    exact div_nonneg (heat_kernel_energy_nonneg htpos) htpos.le
  have hconv : ∀ (μ₁ μ₂ : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
      μ₁ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0 →
      μ₂ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0 →
      (μ₁.prod μ₂) {p : ℂ × ℂ | p.1 = p.2} = 0 →
      Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ₁.prod μ₂) →
      Tendsto (fun n : ℕ =>
          ∫ p : ℂ × ℂ, schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖p.1 - p.2‖ ∂(μ₁.prod μ₂))
        atTop (𝓝 ((μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal * Real.log R - logMutualEnergy μ₁ μ₂)) := by
    intro μ₁ μ₂ _ _ hs1 hs2 hdiag hint
    have hae_good : ∀ᵐ p ∂(μ₁.prod μ₂), 0 < ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ R := by
      have h1 : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ∈ Metric.closedBall (0 : ℂ) (R / 2) := by
        rw [ae_iff]
        have hset : {p : ℂ × ℂ | ¬ p.1 ∈ Metric.closedBall (0 : ℂ) (R / 2)} =
            (Metric.closedBall (0 : ℂ) (R / 2))ᶜ ×ˢ Set.univ := by ext ⟨u, v⟩; simp
        rw [hset, Measure.prod_prod, hs1, zero_mul]
      have h2 : ∀ᵐ p ∂(μ₁.prod μ₂), p.2 ∈ Metric.closedBall (0 : ℂ) (R / 2) := by
        rw [ae_iff]
        have hset : {p : ℂ × ℂ | ¬ p.2 ∈ Metric.closedBall (0 : ℂ) (R / 2)} =
            Set.univ ×ˢ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ := by ext ⟨u, v⟩; simp
        rw [hset, Measure.prod_prod, hs2, mul_zero]
      have h3 : ∀ᵐ p ∂(μ₁.prod μ₂), p.1 ≠ p.2 := by
        rw [ae_iff]
        simpa using hdiag
      filter_upwards [h1, h2, h3] with p hp1 hp2 hne
      constructor
      · exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      · rw [Metric.mem_closedBall, dist_zero_right] at hp1 hp2
        calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
          _ ≤ R / 2 + R / 2 := add_le_add hp1 hp2
          _ = R := add_halves R
    have hlim_eq : (μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal * Real.log R - logMutualEnergy μ₁ μ₂ =
        ∫ p : ℂ × ℂ, Real.log (R / ‖p.1 - p.2‖) ∂(μ₁.prod μ₂) := by
      have hae_log : (fun p : ℂ × ℂ => Real.log (R / ‖p.1 - p.2‖)) =ᵐ[μ₁.prod μ₂]
          fun p : ℂ × ℂ => Real.log R - Real.log ‖p.1 - p.2‖ := by
        filter_upwards [hae_good] with p hp
        exact Real.log_div hR.ne' hp.1.ne'
      rw [integral_congr_ae hae_log, integral_sub (integrable_const _) hint, integral_const, smul_eq_mul]
      have hmeas_prod : ((μ₁.prod μ₂).real Set.univ) = (μ₁ Set.univ).toReal * (μ₂ Set.univ).toReal := by
        rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
      rw [hmeas_prod]; rfl
    rw [hlim_eq]
    have hdom_int : Integrable (fun p : ℂ × ℂ => Real.log (R / ‖p.1 - p.2‖)) (μ₁.prod μ₂) := by
      refine ((integrable_const (Real.log R)).sub hint).congr ?_
      filter_upwards [hae_good] with p hp
      exact (Real.log_div hR.ne' hp.1.ne').symm
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℂ × ℂ => Real.log (R / ‖p.1 - p.2‖)) ?_ hdom_int ?_ ?_
    · intro n
      have hM1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hε : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hεM : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := le_trans (inv_le_one_of_one_le₀ hM1) hM1
      have hcont_sk : Continuous (fun r : ℝ => schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) r) := by
        unfold schwingerKernel
        refine continuous_const.mul ?_
        rw [continuous_iff_continuousAt]
        intro r₀
        have htend : Tendsto (fun r : ℝ =>
            ∫ t in ((n + 1 : ℝ)⁻¹)..(n + 1 : ℝ), (Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)) / t)
            (𝓝 r₀) (𝓝 (∫ t in ((n + 1 : ℝ)⁻¹)..(n + 1 : ℝ),
              (Real.exp (-t * r₀ ^ 2) - Real.exp (-t * R ^ 2)) / t)) := by
          simp_rw [intervalIntegral.integral_of_le hεM]
          refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 / (n + 1 : ℝ)⁻¹) ?_ ?_
            (integrableOn_const (by simp [Real.volume_Ioc])) ?_
          · refine Eventually.of_forall fun r => ?_
            have hco : ContinuousOn (fun t : ℝ => (Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)) / t)
                (Set.Ioc ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ)) := by
              apply ContinuousOn.div
              · exact ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).sub
                  (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).continuousOn
              · exact continuousOn_id
              · intro t ht; exact ne_of_gt (lt_trans hε ht.1)
            exact hco.aestronglyMeasurable measurableSet_Ioc
          · refine Eventually.of_forall fun r => ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have htpos : 0 < t := lt_trans hε ht.1
            rw [Real.norm_eq_abs, abs_div, abs_of_pos htpos]
            have hnum : |Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)| ≤ 2 := by
              have h1 := Real.exp_pos (-t * r ^ 2)
              have h2 : Real.exp (-t * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
              have h3 := Real.exp_pos (-t * R ^ 2)
              have h4 : Real.exp (-t * R ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg R])
              rw [abs_le]; constructor <;> linarith
            exact le_trans (div_le_div_of_nonneg_right hnum htpos.le)
              (div_le_div_of_nonneg_left (by norm_num) hε ht.1.le)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
            have hcont_r : Continuous (fun r : ℝ => (Real.exp (-t * r ^ 2) - Real.exp (-t * R ^ 2)) / t) :=
              ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).sub continuous_const).div_const t
            exact hcont_r.continuousAt
        exact htend
      exact (hcont_sk.comp (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable
    · intro n
      have hM1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hε : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by linarith)
      have hεM : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := le_trans (inv_le_one_of_one_le₀ hM1) hM1
      filter_upwards [hae_good] with p hp
      rw [Real.norm_of_nonneg (schwingerKernel_nonneg hε hεM (norm_nonneg _) hp.2)]
      exact schwingerKernel_le_log hε hεM hp.1 hp.2
    · filter_upwards [hae_good] with p hp
      exact tendsto_schwingerKernel hp.1 hp.2
  have hc1 := hconv μ μ hsupp_μ hsupp_μ hdiag_μμ hint_μμ
  have hc2 := hconv ν ν hsupp_ν hsupp_ν hdiag_νν hint_νν
  have hc3 := hconv μ ν hsupp_μ hsupp_ν hdiag_μν hint_μν
  have hlim_comb := (hc1.add hc2).sub (hc3.const_mul 2)
  have hnonneg_all : ∀ n : ℕ,
      0 ≤ (∫ p : ℂ × ℂ, schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖p.1 - p.2‖ ∂(μ.prod μ)) +
          (∫ p : ℂ × ℂ, schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖p.1 - p.2‖ ∂(ν.prod ν)) -
          2 * (∫ p : ℂ × ℂ, schwingerKernel R ((n + 1 : ℝ)⁻¹) (n + 1 : ℝ) ‖p.1 - p.2‖ ∂(μ.prod ν)) := fun n => by
    have hM1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    have hεM : (n + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ) := le_trans (inv_le_one_of_one_le₀ hM1) hM1
    exact hstep_fin hε hεM
  have hge := ge_of_tendsto' hlim_comb hnonneg_all
  rw [hmass] at hge
  unfold logEnergy
  linarith

/-- Positive-definite form of **Saff–Totik Theorem I.1.8**:
`∬ log (1 / ‖u - v‖) dμ dμ + ∬ log (1 / ‖u - v‖) dν dν - 2 ∬ log (1 / ‖u - v‖) dμ dν ≥ 0`. -/
theorem saff_totik_pos_def {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 < R)
    (hsupp_μ : μ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0)
    (hsupp_ν : ν (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0)
    (hmass : μ Set.univ = ν Set.univ)
    (hdiag_μμ : (μ.prod μ) {p : ℂ × ℂ | p.1 = p.2} = 0)
    (hdiag_νν : (ν.prod ν) {p : ℂ × ℂ | p.1 = p.2} = 0)
    (hdiag_μν : (μ.prod ν) {p : ℂ × ℂ | p.1 = p.2} = 0)
    (hint_μμ : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ))
    (hint_νν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν.prod ν))
    (hint_μν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod ν)) :
    0 ≤ (∫ p : ℂ × ℂ, Real.log (1 / ‖p.1 - p.2‖) ∂(μ.prod μ)) +
        (∫ p : ℂ × ℂ, Real.log (1 / ‖p.1 - p.2‖) ∂(ν.prod ν)) -
        2 * (∫ p : ℂ × ℂ, Real.log (1 / ‖p.1 - p.2‖) ∂(μ.prod ν)) := by
  have hrew : ∀ (μ₁ μ₂ : Measure ℂ),
      ∫ p : ℂ × ℂ, Real.log (1 / ‖p.1 - p.2‖) ∂(μ₁.prod μ₂) = -logMutualEnergy μ₁ μ₂ := by
    intro μ₁ μ₂
    unfold logMutualEnergy
    rw [← integral_neg]
    congr 1; ext p
    rw [one_div, Real.log_inv]
  rw [hrew, hrew, hrew]
  have h := saff_totik_I_1_8 hR hsupp_μ hsupp_ν hmass hdiag_μμ hdiag_νν hdiag_μν
    hint_μμ hint_νν hint_μν
  unfold logEnergy at h
  linarith

/-- Helper: for any atomless finite measure `ν`, the diagonal has product measure `0`. -/
lemma prod_diag_eq_zero_of_noAtoms {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass ν] : (μ.prod ν) {p : ℂ × ℂ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℂ × ℂ | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  rw [Measure.prod_apply hmeas]
  have hsec : ∀ u : ℂ, ν (Prod.mk u ⁻¹' {p : ℂ × ℂ | p.1 = p.2}) = 0 := by
    intro u
    have hset : Prod.mk u ⁻¹' {p : ℂ × ℂ | p.1 = p.2} = {u} := by
      ext v; simp [eq_comm]
    rw [hset, measure_singleton]
  simp

/-- **Saff–Totik Theorem I.1.8** specialized to atomless measures (`[NullSingletonClass μ] [NullSingletonClass ν]`). -/
theorem saff_totik_I_1_8_noAtoms {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    {R : ℝ} (hR : 0 < R)
    (hsupp_μ : μ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0)
    (hsupp_ν : ν (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0)
    (hmass : μ Set.univ = ν Set.univ)
    (hint_μμ : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ))
    (hint_νν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν.prod ν))
    (hint_μν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod ν)) :
    logEnergy μ + logEnergy ν ≤ 2 * logMutualEnergy μ ν :=
  saff_totik_I_1_8 hR hsupp_μ hsupp_ν hmass
    prod_diag_eq_zero_of_noAtoms prod_diag_eq_zero_of_noAtoms prod_diag_eq_zero_of_noAtoms
    hint_μμ hint_νν hint_μν

/-! ### Section 3: Lemma 6.2 — Uniform Log-Lipschitz Continuity of `U^ν` -/

/-- Logarithmic potential of a density `f` supported on `[a, b]` along a contour `γ : ℝ → ℂ`. -/
noncomputable def contourLogPotential (γ : ℝ → ℂ) (f : ℝ → ℝ) (a b : ℝ) (w : ℂ) : ℝ :=
  ∫ s in Set.Icc a b, Real.log ‖w - γ s‖ * f s

/-- Auxiliary: `s ↦ Real.log |s - c|` is `IntegrableOn` any closed interval `[a, b]`. -/
private lemma integrableOn_log_abs_sub (c a b : ℝ) :
    IntegrableOn (fun s : ℝ => Real.log |s - c|) (Set.Icc a b) volume := by
  have h1 : IntervalIntegrable (fun s : ℝ => Real.log (s - c)) volume a b := by
    have hlog := intervalIntegral.intervalIntegrable_log' (a := a - c) (b := b - c)
    simpa [sub_add_cancel] using hlog.comp_sub_right c
  have heq : (fun s : ℝ => Real.log |s - c|) = fun s : ℝ => Real.log (s - c) := by
    ext s; exact Real.log_abs (s - c)
  rw [heq]
  by_cases hab : a ≤ b
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp h1
  · rw [Set.Icc_eq_empty hab]; exact integrableOn_empty

/-- Auxiliary: `∫ s in (c - r)..(c + r), (A - Real.log |s - c|) = 2 * r * (A + 1 - Real.log r)`
for `r > 0`. -/
private lemma integral_const_sub_log_abs_sub (c A : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ s in (c - r)..(c + r), (A - Real.log |s - c|) = 2 * r * (A + 1 - Real.log r) := by
  have hlog_int : IntervalIntegrable (fun s : ℝ => Real.log |s - c|) volume (c - r) (c + r) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (integrableOn_log_abs_sub c (c - r) (c + r))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hlog_int,
    intervalIntegral.integral_const, smul_eq_mul]
  have hlog_eq : ∫ s in (c - r)..(c + r), Real.log |s - c| = 2 * r * (Real.log r - 1) := by
    have hrew : (fun s : ℝ => Real.log |s - c|) = fun s : ℝ => Real.log (s - c) := by
      ext s; exact Real.log_abs (s - c)
    rw [hrew, intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.log t) c,
      show c - r - c = -r by ring, show c + r - c = r by ring, integral_log, Real.log_neg_eq_log]
    ring
  rw [hlog_eq]
  ring

/-- Auxiliary: `s ↦ Real.log ‖w - γ s‖ * f s` is integrable on `Icc a b` for an expanding
continuous contour `γ` and bounded measurable density `f`. -/
lemma integrableOn_contour_log
    (γ : ℝ → ℂ) (hγ_cont : Continuous γ)
    (hγ_exp : ∀ s t : ℝ, |s - t| ≤ ‖γ s - γ t‖)
    (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (a b M : ℝ) (hab : a ≤ b) (_hM : 0 ≤ M)
    (hf_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ f s)
    (hf_le : ∀ s ∈ Set.Icc a b, f s ≤ M) (w : ℂ) :
    IntegrableOn (fun s : ℝ => Real.log ‖w - γ s‖ * f s) (Set.Icc a b) volume := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hdist_cont : Continuous (fun s : ℝ => ‖w - γ s‖) :=
    (continuous_const.sub hγ_cont).norm
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hcomp.exists_isMinOn hne hdist_cont.continuousOn
  obtain ⟨s₁, _, hs₁_max⟩ := hcomp.exists_isMaxOn hne hdist_cont.continuousOn
  set K : ℝ := max 1 ‖w - γ s₁‖
  have hK1 : 1 ≤ K := le_max_left _ _
  have hdom : IntegrableOn (fun s : ℝ => M * (Real.log K + Real.log 2 + |Real.log (|s - s₀|)|))
      (Set.Icc a b) volume := by
    have h1 : IntegrableOn (fun _ : ℝ => Real.log K + Real.log 2) (Set.Icc a b) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have h2 : IntegrableOn (fun s : ℝ => |Real.log (|s - s₀|)|) (Set.Icc a b) volume :=
      (integrableOn_log_abs_sub s₀ a b).norm
    exact (h1.add h2).const_mul M
  have hsm : AEStronglyMeasurable (fun s : ℝ => Real.log ‖w - γ s‖ * f s) (volume.restrict (Set.Icc a b)) :=
    ((Real.measurable_log.comp hdist_cont.measurable).aestronglyMeasurable).mul hf_meas.restrict
  refine hdom.mono' hsm ?_
  have hne_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), s ∈ Set.Icc a b ∧ s ≠ s₀ := by
    have h1 := ae_restrict_mem measurableSet_Icc (μ := volume) (s := Set.Icc a b)
    have h2 : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), s ≠ s₀ := by
      rw [ae_iff]
      have hsub : {s : ℝ | ¬ s ≠ s₀} = {s₀} := by ext s; simp
      rw [hsub]
      rw [Measure.restrict_apply (MeasurableSet.singleton s₀)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [h1, h2] with s hs1 hs2 using ⟨hs1, hs2⟩
  filter_upwards [hne_ae] with s ⟨hs_mem, hs_ne⟩
  have hlow : |s - s₀| / 2 ≤ ‖w - γ s‖ := by
    have h1 : |s - s₀| ≤ ‖γ s - γ s₀‖ := hγ_exp s s₀
    have h2 : ‖γ s - γ s₀‖ ≤ ‖w - γ s‖ + ‖w - γ s₀‖ := by
      calc ‖γ s - γ s₀‖ = ‖(w - γ s₀) - (w - γ s)‖ := by congr 1; ring
        _ ≤ ‖w - γ s₀‖ + ‖w - γ s‖ := norm_sub_le _ _
        _ = ‖w - γ s‖ + ‖w - γ s₀‖ := add_comm _ _
    have h3 : ‖w - γ s₀‖ ≤ ‖w - γ s‖ := hs₀_min hs_mem
    linarith
  have hup : ‖w - γ s‖ ≤ K := le_trans (hs₁_max hs_mem) (le_max_right _ _)
  have hpos : 0 < |s - s₀| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hs_ne))
  have hlog_abs : |Real.log ‖w - γ s‖| ≤ Real.log K + Real.log 2 + |Real.log (|s - s₀|)| := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (|s - s₀| / 2) ≤ Real.log ‖w - γ s‖ := Real.log_le_log hpos hlow
      rw [Real.log_div (abs_pos.mpr (sub_ne_zero.mpr hs_ne)).ne' (by norm_num)] at h1
      have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
      have habs : -|Real.log (|s - s₀|)| ≤ Real.log |s - s₀| := neg_abs_le _
      linarith
    · have h1 : Real.log ‖w - γ s‖ ≤ Real.log K := Real.log_le_log (lt_of_lt_of_le hpos hlow) hup
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [abs_nonneg (Real.log |s - s₀|)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg s hs_mem)]
  calc |Real.log ‖w - γ s‖| * f s
      ≤ (Real.log K + Real.log 2 + |Real.log (|s - s₀|)|) * M :=
        mul_le_mul hlog_abs (hf_le s hs_mem) (hf_nonneg s hs_mem)
          (by linarith [Real.log_nonneg hK1, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
            abs_nonneg (Real.log |s - s₀|)])
    _ = M * (Real.log K + Real.log 2 + |Real.log (|s - s₀|)|) := mul_comm _ _

/-- **Lemma 6.2 (General Expanding-Contour Version)**:
For any continuous contour `γ : ℝ → ℂ` satisfying `|s - t| ≤ ‖γ s - γ t‖` and any bounded
measurable density `0 ≤ f ≤ M` on `[a, b]`, `contourLogPotential γ f a b` is uniformly
log-Lipschitz on all of `ℂ` for displacements `‖w - w'‖ ≤ 1/2`. -/
theorem lemma_6_2_log_lipschitz_general
    (γ : ℝ → ℂ) (hγ_cont : Continuous γ)
    (hγ_exp : ∀ s t : ℝ, |s - t| ≤ ‖γ s - γ t‖)
    (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (a b M : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ f s)
    (hf_le : ∀ s ∈ Set.Icc a b, f s ≤ M) :
    ∃ C_ν : ℝ, 0 < C_ν ∧
      ∀ w w' : ℂ, ‖w - w'‖ ≤ 1 / 2 →
        |contourLogPotential γ f a b w - contourLogPotential γ f a b w'| ≤
          C_ν * ‖w - w'‖ * (1 + |Real.log ‖w - w'‖|) := by
  let L : ℝ := max 2 (b - a)
  have hL2 : (2 : ℝ) ≤ L := le_max_left _ _
  have hLba : b - a ≤ L := le_max_right _ _
  let C_ν : ℝ := M * (44 * Real.log 2 + 28 + 8 * Real.log L) + 1
  have hC_pos : 0 < C_ν := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    dsimp only [C_ν]
    nlinarith
  refine ⟨C_ν, hC_pos, fun w w' hww' => ?_⟩
  set δ : ℝ := ‖w - w'‖
  by_cases hδ0 : δ = 0
  · have heq : w = w' := sub_eq_zero.mp (norm_eq_zero.mp hδ0)
    subst heq
    simp [δ]
  have hδ : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ0)
  have hint_w := integrableOn_contour_log γ hγ_cont hγ_exp f hf_meas a b M hab hM hf_nonneg hf_le w
  have hint_w' := integrableOn_contour_log γ hγ_cont hγ_exp f hf_meas a b M hab hM hf_nonneg hf_le w'
  -- Attain minimum distances `s_w`, `s_w'` on `[a, b]`.
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hdist_w : Continuous (fun s : ℝ => ‖w - γ s‖) := (continuous_const.sub hγ_cont).norm
  have hdist_w' : Continuous (fun s : ℝ => ‖w' - γ s‖) := (continuous_const.sub hγ_cont).norm
  obtain ⟨sw, hsw_mem, hsw_min⟩ := isCompact_Icc.exists_isMinOn hne hdist_w.continuousOn
  obtain ⟨sw', hsw'_mem, hsw'_min⟩ := isCompact_Icc.exists_isMinOn hne hdist_w'.continuousOn
  have hlow_w : ∀ s ∈ Set.Icc a b, |s - sw| / 2 ≤ ‖w - γ s‖ := fun s hs => by
    have h1 := hγ_exp s sw
    have h2 : ‖γ s - γ sw‖ ≤ ‖w - γ s‖ + ‖w - γ sw‖ := by
      calc ‖γ s - γ sw‖ = ‖(w - γ sw) - (w - γ s)‖ := by congr 1; ring
        _ ≤ ‖w - γ sw‖ + ‖w - γ s‖ := norm_sub_le _ _
        _ = ‖w - γ s‖ + ‖w - γ sw‖ := add_comm _ _
    have h3 : ‖w - γ sw‖ ≤ ‖w - γ s‖ := hsw_min hs
    linarith
  have hlow_w' : ∀ s ∈ Set.Icc a b, |s - sw'| / 2 ≤ ‖w' - γ s‖ := fun s hs => by
    have h1 := hγ_exp s sw'
    have h2 : ‖γ s - γ sw'‖ ≤ ‖w' - γ s‖ + ‖w' - γ sw'‖ := by
      calc ‖γ s - γ sw'‖ = ‖(w' - γ sw') - (w' - γ s)‖ := by congr 1; ring
        _ ≤ ‖w' - γ sw'‖ + ‖w' - γ s‖ := norm_sub_le _ _
        _ = ‖w' - γ s‖ + ‖w' - γ sw'‖ := add_comm _ _
    have h3 : ‖w' - γ sw'‖ ≤ ‖w' - γ s‖ := hsw'_min hs
    linarith
  -- Define the 5 explicit non-negative indicator terms on `ℝ`.
  let T1 : ℝ → ℝ := (Set.Icc (sw - 4 * δ) (sw + 4 * δ)).indicator (fun s => Real.log 2 - Real.log |s - sw|)
  let T2 : ℝ → ℝ := (Set.Icc (sw' - 6 * δ) (sw' + 6 * δ)).indicator (fun s => 3 * Real.log 2 - Real.log |s - sw'|)
  let T3 : ℝ → ℝ := (Set.Icc (sw - 4 * δ) (sw + 4 * δ)).indicator (fun _ => (1 : ℝ))
  let T4 : ℝ → ℝ := (Set.Icc (sw + 4 * δ) (sw + L)).indicator (fun s => 4 * δ / |s - sw|)
  let T5 : ℝ → ℝ := (Set.Icc (sw - L) (sw - 4 * δ)).indicator (fun s => 4 * δ / |s - sw|)
  have h4δL : 4 * δ ≤ L := by linarith
  have hT1_nn : ∀ s : ℝ, 0 ≤ T1 s := fun s => by
    by_cases hs : s ∈ Set.Icc (sw - 4 * δ) (sw + 4 * δ)
    · simp only [T1, Set.indicator_of_mem hs]
      by_cases h0 : s = sw
      · subst h0; simp [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      · have hle : |s - sw| ≤ 2 := by
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        linarith [Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr h0)) hle]
    · simp [T1, Set.indicator_of_notMem hs]
  have hT2_nn : ∀ s : ℝ, 0 ≤ T2 s := fun s => by
    by_cases hs : s ∈ Set.Icc (sw' - 6 * δ) (sw' + 6 * δ)
    · simp only [T2, Set.indicator_of_mem hs]
      by_cases h0 : s = sw'
      · subst h0; simp [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      · have hle : |s - sw'| ≤ 8 := by
          rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
        have hlog8 : Real.log 8 = 3 * Real.log 2 := by
          have : (8 : ℝ) = 2 ^ 3 := by norm_num
          rw [this, Real.log_pow]; norm_num
        linarith [Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr h0)) hle]
    · simp [T2, Set.indicator_of_notMem hs]
  have hT3_nn : ∀ s : ℝ, 0 ≤ T3 s := fun s => by
    by_cases hs : s ∈ Set.Icc (sw - 4 * δ) (sw + 4 * δ)
    · simp [T3, Set.indicator_of_mem hs]
    · simp [T3, Set.indicator_of_notMem hs]
  have hT4_nn : ∀ s : ℝ, 0 ≤ T4 s := fun s => by
    by_cases hs : s ∈ Set.Icc (sw + 4 * δ) (sw + L)
    · simp only [T4, Set.indicator_of_mem hs]; positivity
    · simp [T4, Set.indicator_of_notMem hs]
  have hT5_nn : ∀ s : ℝ, 0 ≤ T5 s := fun s => by
    by_cases hs : s ∈ Set.Icc (sw - L) (sw - 4 * δ)
    · simp only [T5, Set.indicator_of_mem hs]; positivity
    · simp [T5, Set.indicator_of_notMem hs]
  -- Integrability and exact evaluation of each `T_k` on `ℝ`.
  have hT1_int : Integrable T1 volume :=
    ((integrableOn_const (by simp [Real.volume_Icc])).sub
      (integrableOn_log_abs_sub sw (sw - 4 * δ) (sw + 4 * δ))).integrable_indicator measurableSet_Icc
  have hT2_int : Integrable T2 volume :=
    ((integrableOn_const (by simp [Real.volume_Icc])).sub
      (integrableOn_log_abs_sub sw' (sw' - 6 * δ) (sw' + 6 * δ))).integrable_indicator measurableSet_Icc
  have hT3_int : Integrable T3 volume :=
    (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hT4_cont : ContinuousOn (fun s : ℝ => 4 * δ / |s - sw|) (Set.Icc (sw + 4 * δ) (sw + L)) := by
    apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).abs.continuousOn
    intro s hs; exact (abs_pos.mpr (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.1])).ne'
  have hT4_int : Integrable T4 volume :=
    hT4_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hT5_cont : ContinuousOn (fun s : ℝ => 4 * δ / |s - sw|) (Set.Icc (sw - L) (sw - 4 * δ)) := by
    apply ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).abs.continuousOn
    intro s hs; exact (abs_pos.mpr (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2])).ne'
  have hT5_int : Integrable T5 volume :=
    hT5_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hT1_val : ∫ s : ℝ, T1 s = 8 * δ * (Real.log 2 + 1 - Real.log (4 * δ)) := by
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      integral_const_sub_log_abs_sub sw (Real.log 2) (by linarith)]
    ring
  have hT2_val : ∫ s : ℝ, T2 s = 12 * δ * (3 * Real.log 2 + 1 - Real.log (6 * δ)) := by
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      integral_const_sub_log_abs_sub sw' (3 * Real.log 2) (by linarith)]
    ring
  have hT3_val : ∫ s : ℝ, T3 s = 8 * δ := by
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
    ring
  have hT4_val : ∫ s : ℝ, T4 s = 4 * δ * Real.log (L / (4 * δ)) := by
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcongr : ∀ s ∈ Set.uIcc (sw + 4 * δ) (sw + L), 4 * δ / |s - sw| = (4 * δ) * (s - sw)⁻¹ := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [abs_of_pos (by linarith [hs.1]), div_eq_mul_inv]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) sw,
      show sw + 4 * δ - sw = 4 * δ by ring, show sw + L - sw = L by ring,
      integral_inv_of_pos (by linarith) (by linarith)]
  have hT5_val : ∫ s : ℝ, T5 s = 4 * δ * Real.log (L / (4 * δ)) := by
    rw [integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hcongr : ∀ s ∈ Set.uIcc (sw - L) (sw - 4 * δ), 4 * δ / |s - sw| = (4 * δ) * (sw - s)⁻¹ := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [abs_of_neg (by linarith [hs.2]), div_eq_mul_inv]
      congr 1; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) sw,
      show sw - (sw - 4 * δ) = 4 * δ by ring, show sw - (sw - L) = L by ring,
      integral_inv_of_pos (by linarith) (by linarith)]
  -- Pointwise domination on `Icc a b` away from `{sw, sw'}`.
  let T : ℝ → ℝ := fun s => T1 s + T2 s + T3 s + T4 s + T5 s
  have hT_int : Integrable T volume :=
    (((hT1_int.add hT2_int).add hT3_int).add hT4_int).add hT5_int
  have hT_nn : ∀ s : ℝ, 0 ≤ T s := fun s => by
    dsimp only [T]; linarith [hT1_nn s, hT2_nn s, hT3_nn s, hT4_nn s, hT5_nn s]
  have hpt : ∀ s ∈ Set.Icc a b, s ≠ sw → s ≠ sw' →
      |Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖| ≤ T s := by
    intro s hs hne1 hne2
    by_cases hcase : ‖w - γ s‖ ≤ 2 * δ
    · -- Region `E_1`: `‖w - γ s‖ ≤ 2δ`, hence `|s - sw| ≤ 4δ` and `|s - sw'| ≤ 6δ`.
      have h1 : |s - sw| ≤ 4 * δ := by linarith [hlow_w s hs]
      have hs_in1 : s ∈ Set.Icc (sw - 4 * δ) (sw + 4 * δ) := by
        have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
      have hnorm_w_pos : 0 < ‖w - γ s‖ := lt_of_lt_of_le (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne1))) (hlow_w s hs)
      have hlog_w : |Real.log ‖w - γ s‖| ≤ T1 s := by
        simp only [T1, Set.indicator_of_mem hs_in1]
        have hle1 : ‖w - γ s‖ ≤ 1 := by linarith
        rw [abs_of_nonpos (Real.log_nonpos hnorm_w_pos.le hle1)]
        have h2 := Real.log_le_log (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne1))) (hlow_w s hs)
        rw [Real.log_div (abs_pos.mpr (sub_ne_zero.mpr hne1)).ne' (by norm_num)] at h2
        linarith
      have hnorm_w'_le : ‖w' - γ s‖ ≤ 3 * δ := by
        calc ‖w' - γ s‖ = ‖(w - γ s) - (w - w')‖ := by congr 1; ring
          _ ≤ ‖w - γ s‖ + ‖w - w'‖ := norm_sub_le _ _
          _ ≤ 2 * δ + δ := by linarith
          _ = 3 * δ := by ring
      have h2 : |s - sw'| ≤ 6 * δ := by linarith [hlow_w' s hs]
      have hs_in2 : s ∈ Set.Icc (sw' - 6 * δ) (sw' + 6 * δ) := by
        have := abs_le.mp h2; exact ⟨by linarith, by linarith⟩
      have hnorm_w'_pos : 0 < ‖w' - γ s‖ :=
        lt_of_lt_of_le (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne2))) (hlow_w' s hs)
      have hlog_w' : |Real.log ‖w' - γ s‖| ≤ T2 s := by
        simp only [T2, Set.indicator_of_mem hs_in2]
        have hle2 : ‖w' - γ s‖ ≤ 2 := by linarith
        have hlow_log := Real.log_le_log (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne2))) (hlow_w' s hs)
        rw [Real.log_div (abs_pos.mpr (sub_ne_zero.mpr hne2)).ne' (by norm_num)] at hlow_log
        have hup_log := Real.log_le_log hnorm_w'_pos hle2
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [abs_le]
        constructor <;> linarith
      have htri : |Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖| ≤
          |Real.log ‖w - γ s‖| + |Real.log ‖w' - γ s‖| := abs_sub _ _
      dsimp only [T]
      linarith [hT3_nn s, hT4_nn s, hT5_nn s]
    · -- Region `E_2`: `‖w - γ s‖ > 2δ`.
      push Not at hcase
      set r1 : ℝ := ‖w - γ s‖
      set r2 : ℝ := ‖w' - γ s‖
      have hr1_pos : 0 < r1 := by linarith
      have hr2_ge : r1 / 2 ≤ r2 := by
        have h1 : ‖w - γ s‖ ≤ ‖w' - γ s‖ + ‖w - w'‖ := by
          calc ‖w - γ s‖ = ‖(w' - γ s) + (w - w')‖ := by congr 1; ring
            _ ≤ ‖w' - γ s‖ + ‖w - w'‖ := norm_add_le _ _
        linarith
      have hr2_pos : 0 < r2 := by linarith
      have hr2_le : r2 ≤ r1 + δ := by
        calc ‖w' - γ s‖ = ‖(w - γ s) - (w - w')‖ := by congr 1; ring
          _ ≤ ‖w - γ s‖ + ‖w - w'‖ := norm_sub_le _ _
      have hlog_lip : |Real.log r1 - Real.log r2| ≤ 2 * δ / r1 := by
        rw [abs_le]
        constructor
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hr2_pos hr1_pos)
          rw [Real.log_div hr2_pos.ne' hr1_pos.ne'] at h1
          have h2 : r2 / r1 - 1 ≤ δ / r1 := by
            rw [sub_le_iff_le_add, div_le_iff₀ hr1_pos]
            have : (δ / r1 + 1) * r1 = δ + r1 := by field_simp [hr1_pos.ne']
            linarith
          have h3 : δ / r1 ≤ 2 * δ / r1 := div_le_div_of_nonneg_right (by linarith) hr1_pos.le
          linarith
        · have h1 := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr2_pos)
          rw [Real.log_div hr1_pos.ne' hr2_pos.ne'] at h1
          have h2 : r1 / r2 - 1 ≤ δ / r2 := by
            rw [sub_le_iff_le_add, div_le_iff₀ hr2_pos]
            have : (δ / r2 + 1) * r2 = δ + r2 := by field_simp [hr2_pos.ne']
            have htri : r1 ≤ r2 + δ := by
              calc ‖w - γ s‖ = ‖(w' - γ s) + (w - w')‖ := by congr 1; ring
                _ ≤ ‖w' - γ s‖ + ‖w - w'‖ := norm_add_le _ _
            linarith
          have h3 : δ / r2 ≤ 2 * δ / r1 := by
            rw [div_le_div_iff₀ hr2_pos hr1_pos]; nlinarith
          linarith
      by_cases hnear : |s - sw| ≤ 4 * δ
      · have hs_in3 : s ∈ Set.Icc (sw - 4 * δ) (sw + 4 * δ) := by
          have := abs_le.mp hnear; exact ⟨by linarith, by linarith⟩
        have hle1 : 2 * δ / r1 ≤ 1 := (div_le_one hr1_pos).mpr hcase.le
        have hT3_eq : T3 s = 1 := by simp [T3, Set.indicator_of_mem hs_in3]
        dsimp only [T]
        linarith [hT1_nn s, hT2_nn s, hT4_nn s, hT5_nn s]
      · push Not at hnear
        have hdist_le : |s - sw| ≤ L := by
          have : |s - sw| ≤ b - a := by
            rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hsw_mem.1, hsw_mem.2]
          linarith
        have hbound : 2 * δ / r1 ≤ 4 * δ / |s - sw| := by
          rw [div_le_div_iff₀ hr1_pos (by linarith)]
          have hlw := hlow_w s hs
          nlinarith
        rcases le_or_gt 0 (s - sw) with hpos | hneg
        · have hs_in4 : s ∈ Set.Icc (sw + 4 * δ) (sw + L) := by
            rw [abs_of_nonneg hpos] at hnear hdist_le
            exact ⟨by linarith, by linarith⟩
          have hT4_eq : T4 s = 4 * δ / |s - sw| := by simp [T4, Set.indicator_of_mem hs_in4]
          dsimp only [T]
          linarith [hT1_nn s, hT2_nn s, hT3_nn s, hT5_nn s]
        · have hs_in5 : s ∈ Set.Icc (sw - L) (sw - 4 * δ) := by
            rw [abs_of_neg hneg] at hnear hdist_le
            exact ⟨by linarith, by linarith⟩
          have hT5_eq : T5 s = 4 * δ / |s - sw| := by simp [T5, Set.indicator_of_mem hs_in5]
          dsimp only [T]
          linarith [hT1_nn s, hT2_nn s, hT3_nn s, hT4_nn s]
  -- Integrate the bound over `Icc a b ⊆ ℝ`.
  have hdiff_eq : contourLogPotential γ f a b w - contourLogPotential γ f a b w' =
      ∫ s in Set.Icc a b, (Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖) * f s := by
    unfold contourLogPotential
    rw [← integral_sub hint_w hint_w']
    congr 1; ext s; ring
  have hstep1 : |contourLogPotential γ f a b w - contourLogPotential γ f a b w'| ≤
      ∫ s in Set.Icc a b, M * T s := by
    rw [hdiff_eq]
    have h1 : |∫ s in Set.Icc a b, (Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖) * f s| ≤
        ∫ s in Set.Icc a b, |(Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖) * f s| :=
      abs_integral_le_integral_abs
    refine le_trans h1 ?_
    have hint_abs : IntegrableOn (fun s => |(Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖) * f s|)
        (Set.Icc a b) volume := by
      have hsub_int : IntegrableOn (fun s => (Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖) * f s)
          (Set.Icc a b) volume := by
        refine (hint_w.sub hint_w').congr_fun (fun s _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Icc
      exact hsub_int.norm
    refine integral_mono_ae hint_abs (hT_int.const_mul M).integrableOn ?_
    have hne1 : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), s ≠ sw := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬ s ≠ sw} = {sw} := by ext s; simp
      rw [hset, Measure.restrict_apply (MeasurableSet.singleton sw)]
      exact measure_mono_null Set.inter_subset_left (by simp)
    have hne2 : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), s ≠ sw' := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬ s ≠ sw'} = {sw'} := by ext s; simp
      rw [hset, Measure.restrict_apply (MeasurableSet.singleton sw')]
      exact measure_mono_null Set.inter_subset_left (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne1, hne2] with s hs hs1 hs2
    rw [abs_mul, abs_of_nonneg (hf_nonneg s hs)]
    calc |Real.log ‖w - γ s‖ - Real.log ‖w' - γ s‖| * f s
        ≤ T s * M := mul_le_mul (hpt s hs hs1 hs2) (hf_le s hs) (hf_nonneg s hs) (hT_nn s)
      _ = M * T s := mul_comm _ _
  have hstep2 : ∫ s in Set.Icc a b, M * T s ≤ M * ∫ s : ℝ, T s := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hT_int (Eventually.of_forall hT_nn)) hM
  have hT_eval : ∫ s : ℝ, T s =
      8 * δ * (Real.log 2 + 1 - Real.log (4 * δ)) +
      12 * δ * (3 * Real.log 2 + 1 - Real.log (6 * δ)) +
      8 * δ +
      8 * δ * Real.log (L / (4 * δ)) := by
    dsimp only [T]
    have h12 : Integrable (fun s => T1 s + T2 s) volume := hT1_int.add hT2_int
    have h123 : Integrable (fun s => T1 s + T2 s + T3 s) volume := h12.add hT3_int
    have h1234 : Integrable (fun s => T1 s + T2 s + T3 s + T4 s) volume := h123.add hT4_int
    rw [integral_add h1234 hT5_int, integral_add h123 hT4_int, integral_add h12 hT3_int,
      integral_add hT1_int hT2_int, hT1_val, hT2_val, hT3_val, hT4_val, hT5_val]
    ring
  -- Simplify the logarithms for `0 < δ ≤ 1/2`.
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ (by linarith)
  have habs_logδ : |Real.log δ| = -Real.log δ := abs_of_neg hlogδ_neg
  have hlog4δ : Real.log (4 * δ) = 2 * Real.log 2 + Real.log δ := by
    rw [Real.log_mul (by norm_num) hδ.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog6δ : Real.log (6 * δ) ≥ Real.log δ := by
    have : δ ≤ 6 * δ := by linarith
    exact Real.log_le_log hδ this
  have hlogL4δ : Real.log (L / (4 * δ)) ≤ Real.log L - Real.log δ := by
    rw [Real.log_div (by linarith) (by linarith), hlog4δ]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hT_bound : ∫ s : ℝ, T s ≤ (44 * Real.log 2 + 28 + 8 * Real.log L) * δ * (1 + |Real.log δ|) := by
    rw [hT_eval, habs_logδ]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have h1 : 8 * δ * (Real.log 2 + 1 - Real.log (4 * δ)) ≤ 8 * δ * (Real.log 2 + 1 - Real.log δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hlog4δ]; linarith
    have h2 : 12 * δ * (3 * Real.log 2 + 1 - Real.log (6 * δ)) ≤ 12 * δ * (3 * Real.log 2 + 1 - Real.log δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h3 : 8 * δ * Real.log (L / (4 * δ)) ≤ 8 * δ * (Real.log L - Real.log δ) := by
      apply mul_le_mul_of_nonneg_left hlogL4δ (by positivity)
    have hsum :
        8 * δ * (Real.log 2 + 1 - Real.log δ) +
        12 * δ * (3 * Real.log 2 + 1 - Real.log δ) +
        8 * δ +
        8 * δ * (Real.log L - Real.log δ) =
        (44 * Real.log 2 + 28 + 8 * Real.log L) * δ + 28 * δ * (-Real.log δ) := by ring
    have h4 : 28 * δ * (-Real.log δ) ≤ (44 * Real.log 2 + 28 + 8 * Real.log L) * δ * (-Real.log δ) := by
      have hpos : 0 ≤ δ * (-Real.log δ) := mul_nonneg hδ.le (by linarith)
      have hcoef : (28 : ℝ) ≤ 44 * Real.log 2 + 28 + 8 * Real.log L := by linarith
      have := mul_le_mul_of_nonneg_right hcoef hpos
      linarith
    have hrhs : (44 * Real.log 2 + 28 + 8 * Real.log L) * δ * (1 + -Real.log δ) =
        (44 * Real.log 2 + 28 + 8 * Real.log L) * δ +
        (44 * Real.log 2 + 28 + 8 * Real.log L) * δ * (-Real.log δ) := by ring
    linarith
  have hfinal : M * ∫ s : ℝ, T s ≤ C_ν * δ * (1 + |Real.log δ|) := by
    have h1 := mul_le_mul_of_nonneg_left hT_bound hM
    dsimp only [C_ν]
    nlinarith [abs_nonneg (Real.log δ)]
  exact le_trans hstep1 (le_trans hstep2 hfinal)

/-- **Lemma 6.2 specialized to `Γ_+ = [1/8, ∞)`**:
Uniform log-Lipschitz continuity of `U^ν` for any bounded measurable density on `[a, b] ⊂ ℝ`. -/
theorem lemma_6_2_gamma_plus
    (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (a b M : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ f s)
    (hf_le : ∀ s ∈ Set.Icc a b, f s ≤ M) :
    ∃ C_ν : ℝ, 0 < C_ν ∧
      ∀ w w' : ℂ, ‖w - w'‖ ≤ 1 / 2 →
        |contourLogPotential (fun s : ℝ => (s : ℂ)) f a b w -
          contourLogPotential (fun s : ℝ => (s : ℂ)) f a b w'| ≤
          C_ν * ‖w - w'‖ * (1 + |Real.log ‖w - w'‖|) :=
  lemma_6_2_log_lipschitz_general (fun s : ℝ => (s : ℂ)) Complex.continuous_ofReal
    (fun s t => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
    f hf_meas a b M hab hM hf_nonneg hf_le

/-- **Lemma 6.2 specialized to `Γ_- = {1/8 + κ|y| + iy}`**:
Uniform log-Lipschitz continuity of `U^ν` for any bounded measurable density on `[a, b]` along `Γ_-`. -/
theorem lemma_6_2_gamma_minus
    (κ : ℝ) (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (a b M : ℝ) (hab : a ≤ b) (hM : 0 ≤ M)
    (hf_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ f s)
    (hf_le : ∀ s ∈ Set.Icc a b, f s ≤ M) :
    ∃ C_ν : ℝ, 0 < C_ν ∧
      ∀ w w' : ℂ, ‖w - w'‖ ≤ 1 / 2 →
        |contourLogPotential (gammaMinusPt κ) f a b w -
          contourLogPotential (gammaMinusPt κ) f a b w'| ≤
          C_ν * ‖w - w'‖ * (1 + |Real.log ‖w - w'‖|) := by
  have hcont : Continuous (gammaMinusPt κ) := by
    unfold gammaMinusPt
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_const.mul continuous_abs))).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hexp : ∀ s t : ℝ, |s - t| ≤ ‖gammaMinusPt κ s - gammaMinusPt κ t‖ := fun s t => by
    have him : (gammaMinusPt κ s - gammaMinusPt κ t).im = s - t := by
      simp [gammaMinusPt]
    rw [← him]
    exact Complex.abs_im_le_norm _
  exact lemma_6_2_log_lipschitz_general (gammaMinusPt κ) hcont hexp
    f hf_meas a b M hab hM hf_nonneg hf_le

/-- Bridge connecting `logPotential` of a pushed-forward contour measure `ν` to `contourLogPotential`. -/
lemma logPotential_map_withDensity_eq_contourLogPotential
    (γ : ℝ → ℂ) (hγ_cont : Continuous γ)
    (f : ℝ → ℝ) (hf_meas : Measurable f)
    (a b : ℝ) (hf_nonneg : ∀ s ∈ Set.Icc a b, 0 ≤ f s) (w : ℂ) :
    logPotential (Measure.map γ ((volume.restrict (Set.Icc a b)).withDensity (fun s => ENNReal.ofReal (f s)))) w =
      contourLogPotential γ f a b w := by
  unfold logPotential contourLogPotential
  have hlog_meas : AEStronglyMeasurable (fun v : ℂ => Real.log ‖w - v‖)
      (Measure.map γ ((volume.restrict (Set.Icc a b)).withDensity (fun s => ENNReal.ofReal (f s)))) :=
    (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
  rw [integral_map hγ_cont.measurable.aemeasurable hlog_meas]
  rw [integral_withDensity_eq_integral_toReal_smul (hf_meas.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  rw [ENNReal.toReal_ofReal (hf_nonneg s hs), smul_eq_mul, mul_comm]

end LinearIndependenceLog2Pi2
