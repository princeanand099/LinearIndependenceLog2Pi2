import LinearIndependenceLog2Pi2.FixedPointCert
import LinearIndependenceLog2Pi2.LogPotentialCore
import LinearIndependenceLog2Pi2.ExactOddIntegral

/-!
# Kernel-Verified Interval Certification for Positive Regimes (`z = 3` and `z ≥ 4`)

Proves Proposition 7.3 for `z = 3` and all `z ≥ 4` using 100% kernel-verified fixed-point
integer interval arithmetic (`FixedPointCert`, zero `native_decide`, zero external axioms).
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

/-- Exact piecewise-constant probability measure potential on `Γ_+`:
`posPotential bins u = ∑ (a, d, w) ∈ bins, toR w * U_seg (toR a) (toR d) u`. -/
noncomputable def posPotential (bins : List (ℤ × ℤ × ℤ)) (u : ℝ) : ℝ :=
  (bins.map fun b => toR b.2.2 * U_seg (toR b.1) (toR b.2.1) u).sum

/-- Exact mutual energy of a single pair of bins via `F_ener` (Lemma 7.2(1c)). -/
noncomputable def posBinMutualEnergy (b1 b2 : ℤ × ℤ × ℤ) : ℝ :=
  let a1 := toR b1.1; let d1 := toR b1.2.1; let w1 := toR b1.2.2
  let a2 := toR b2.1; let d2 := toR b2.2.1; let w2 := toR b2.2.2
  (w1 / (d1 - a1)) * (w2 / (d2 - a2)) *
    (F_ener (d1 - a2) - F_ener (a1 - a2) - F_ener (d1 - d2) + F_ener (a1 - d2))

/-- Exact total logarithmic energy `I(ν)` of a piecewise-constant measure on `Γ_+`. -/
noncomputable def posEnergy (bins : List (ℤ × ℤ × ℤ)) : ℝ :=
  (bins.map fun b1 => (bins.map fun b2 => posBinMutualEnergy b1 b2).sum).sum

/-! ### Computable Fixed-Point Evaluators & Soundness Proofs -/

/-- Fast 5-term `2 * atanh(u)` bound for `u ∈ [0, 1/3]` using direct `fdiv`/`cdiv` (0 `Iv.divPos` calls).
Truncation error is `< 2 * (1/3)^11 / (11 * 8/9) < 1.3e-6`, covered by `+ 2000` (`2e-6`). -/
private lemma log_atanh5_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) + (2 / 1000000 : ℝ) := by
  have h7 := log_atanh_bounds hu0 hu1
  have hu11 : 0 ≤ u ^ 11 / 11 := by positivity
  have hu13 : 0 ≤ u ^ 13 / 13 := by positivity
  have hu11_le : u ^ 11 ≤ (1 / 3 : ℝ) ^ 11 := pow_le_pow_left₀ hu0 hu1 11
  have hu13_le : u ^ 13 ≤ (1 / 3 : ℝ) ^ 13 := pow_le_pow_left₀ hu0 hu1 13
  have hnum : 2 * ((1 / 3 : ℝ) ^ 11 / 11 + (1 / 3 : ℝ) ^ 13 / 13) + (1 / 40000000 : ℝ) ≤
      (2 / 1000000 : ℝ) := by norm_num
  constructor <;> linarith

/-- Direct division of a nonnegative interval by a positive integer `k`. -/
def ivDivNatPos (I : Iv) (k : ℤ) : Iv := ⟨fdiv I.lo k, cdiv I.hi k⟩

lemma mem_ivDivNatPos {x : ℝ} {I : Iv} {k : ℤ} (hx : I.Mem x) (hk : 0 < k) :
    (ivDivNatPos I k).Mem (x / (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  constructor
  · unfold ivDivNatPos toR
    have hf := fdiv_le_div (a := I.lo) hk
    calc (fdiv I.lo k : ℝ) / (S : ℝ) ≤ ((I.lo : ℝ) / (k : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right hf (le_of_lt hS)
      _ = ((I.lo : ℝ) / (S : ℝ)) / (k : ℝ) := by rw [div_right_comm]
      _ ≤ x / (k : ℝ) := div_le_div_of_nonneg_right hx.1 (le_of_lt hkR)
  · unfold ivDivNatPos toR
    have hc := div_le_cdiv (a := I.hi) hk
    calc x / (k : ℝ) ≤ ((I.hi : ℝ) / (S : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right hx.2 (le_of_lt hkR)
      _ = ((I.hi : ℝ) / (k : ℝ)) / (S : ℝ) := by rw [div_right_comm]
      _ ≤ (cdiv I.hi k : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hS)

/-- Fast squaring/multiplication for nonnegative intervals `0 ≤ lo`. -/
def ivMulNonneg (I J : Iv) : Iv := ⟨fdiv (I.lo * J.lo) S, cdiv (I.hi * J.hi) S⟩

lemma mem_ivMulNonneg {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y)
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : (ivMulNonneg I J).Mem (x * y) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hIlo : 0 ≤ toR I.lo := div_nonneg (by exact_mod_cast hI) (le_of_lt hS)
  have hJlo : 0 ≤ toR J.lo := div_nonneg (by exact_mod_cast hJ) (le_of_lt hS)
  have hx0 : 0 ≤ x := le_trans hIlo hx.1
  have hy0 : 0 ≤ y := le_trans hJlo hy.1
  constructor
  · unfold ivMulNonneg toR
    have hf := fdiv_le_div (a := I.lo * J.lo) S_pos_int
    calc (fdiv (I.lo * J.lo) S : ℝ) / (S : ℝ)
        ≤ (((I.lo * J.lo : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) :=
          div_le_div_of_nonneg_right hf (le_of_lt hS)
      _ = toR I.lo * toR J.lo := by unfold toR; push_cast; ring
      _ ≤ x * y := mul_le_mul hx.1 hy.1 hJlo hx0
  · unfold ivMulNonneg toR
    have hc := div_le_cdiv (a := I.hi * J.hi) S_pos_int
    calc x * y ≤ toR I.hi * toR J.hi := mul_le_mul hx.2 hy.2 hy0 (le_trans hx0 hx.2)
      _ = (((I.hi * J.hi : ℤ) : ℝ) / (S : ℝ)) / (S : ℝ) := by unfold toR; push_cast; ring
      _ ≤ (cdiv (I.hi * J.hi) S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hS)

def ivAtanh5 (U : Iv) : Iv :=
  let U2 := ivMulNonneg U U
  let U3 := ivMulNonneg U U2
  let U5 := ivMulNonneg U3 U2
  let U7 := ivMulNonneg U5 U2
  let U9 := ivMulNonneg U7 U2
  let s := (((U.add (ivDivNatPos U3 3)).add (ivDivNatPos U5 5)).add
    (ivDivNatPos U7 7)).add (ivDivNatPos U9 9)
  ⟨2 * s.lo, 2 * s.hi + 2000⟩

lemma mem_ivAtanh5 {u : ℝ} {U : Iv} (hu : U.Mem u) (hU0 : 0 ≤ U.lo) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    (ivAtanh5 U).Mem (Real.log ((1 + u) / (1 - u))) := by
  let U2 := ivMulNonneg U U
  let U3 := ivMulNonneg U U2
  let U5 := ivMulNonneg U3 U2
  let U7 := ivMulNonneg U5 U2
  let U9 := ivMulNonneg U7 U2
  have h2lo : 0 ≤ U2.lo := Int.ediv_nonneg (mul_nonneg hU0 hU0) (le_of_lt S_pos_int)
  have h3lo : 0 ≤ U3.lo := Int.ediv_nonneg (mul_nonneg hU0 h2lo) (le_of_lt S_pos_int)
  have h5lo : 0 ≤ U5.lo := Int.ediv_nonneg (mul_nonneg h3lo h2lo) (le_of_lt S_pos_int)
  have h7lo : 0 ≤ U7.lo := Int.ediv_nonneg (mul_nonneg h5lo h2lo) (le_of_lt S_pos_int)
  have h2 : U2.Mem (u * u) := mem_ivMulNonneg hu hu hU0 hU0
  have h3 : U3.Mem (u ^ 3) := by convert mem_ivMulNonneg hu h2 hU0 h2lo using 1; ring
  have h5 : U5.Mem (u ^ 5) := by convert mem_ivMulNonneg h3 h2 h3lo h2lo using 1; ring
  have h7 : U7.Mem (u ^ 7) := by convert mem_ivMulNonneg h5 h2 h5lo h2lo using 1; ring
  have h9 : U9.Mem (u ^ 9) := by convert mem_ivMulNonneg h7 h2 h7lo h2lo using 1; ring
  have hd3 : (ivDivNatPos U3 3).Mem (u ^ 3 / 3) := by simpa using mem_ivDivNatPos (k := (3 : ℤ)) h3 (by norm_num)
  have hd5 : (ivDivNatPos U5 5).Mem (u ^ 5 / 5) := by simpa using mem_ivDivNatPos (k := (5 : ℤ)) h5 (by norm_num)
  have hd7 : (ivDivNatPos U7 7).Mem (u ^ 7 / 7) := by simpa using mem_ivDivNatPos (k := (7 : ℤ)) h7 (by norm_num)
  have hd9 : (ivDivNatPos U9 9).Mem (u ^ 9 / 9) := by simpa using mem_ivDivNatPos (k := (9 : ℤ)) h9 (by norm_num)
  let s := (((U.add (ivDivNatPos U3 3)).add (ivDivNatPos U5 5)).add
    (ivDivNatPos U7 7)).add (ivDivNatPos U9 9)
  have hs : s.Mem (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) :=
    Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add hu hd3) hd5) hd7) hd9
  have hb := log_atanh5_bounds hu0 hu1
  have h2000 : (2 / 1000000 : ℝ) = toR 2000 := by unfold toR S; norm_num
  have h2lo : toR (2 * s.lo) = 2 * toR s.lo := by unfold toR; push_cast; ring
  have h2hi : toR (2 * s.hi + 2000) = 2 * toR s.hi + toR 2000 := by unfold toR; push_cast; ring
  change toR (2 * s.lo) ≤ Real.log ((1 + u) / (1 - u)) ∧ Real.log ((1 + u) / (1 - u)) ≤ toR (2 * s.hi + 2000)
  rw [h2lo, h2hi]
  constructor <;> linarith [hb.1, hb.2, hs.1, hs.2, h2000]

def ivLogPtChecked (x : ℤ) : Iv × Bool :=
  let k := findLogExp x
  let num := if 0 ≤ k then x else x * (2 ^ k.natAbs)
  let den := if 0 ≤ k then S * (2 ^ k.natAbs) else S
  let U := Iv.ofRat (num - den) (num + den)
  let klog2 : Iv := if 0 ≤ k then ⟨k * ivLog2.lo, k * ivLog2.hi⟩ else ⟨k * ivLog2.hi, k * ivLog2.lo⟩
  ((ivAtanh5 U).add klog2, logScaleValid x k)

lemma mem_ivLogPtChecked {x : ℤ} (h : (ivLogPtChecked x).2 = true) :
    (ivLogPtChecked x).1.Mem (Real.log (toR x)) := by
  unfold ivLogPtChecked at h ⊢
  dsimp only at h ⊢
  set k := findLogExp x
  have hv := h
  unfold logScaleValid at hv
  simp only [decide_eq_true_eq] at hv
  obtain ⟨hx, hlo, hhi⟩ := hv
  set num : ℤ := if 0 ≤ k then x else x * (2 ^ k.natAbs)
  set den : ℤ := if 0 ≤ k then S * (2 ^ k.natAbs) else S
  have hden_pos : 0 < den := by
    dsimp only [den]; split_ifs <;> unfold S <;> positivity
  have hnum_pos : 0 < num := lt_of_lt_of_le hden_pos hlo
  have hsum_pos : 0 < num + den := by linarith
  set u : ℝ := ((num - den : ℤ) : ℝ) / ((num + den : ℤ) : ℝ)
  have hu0 : 0 ≤ u := by
    apply div_nonneg _ (le_of_lt (by exact_mod_cast hsum_pos))
    have h1 : (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  have hu1 : u ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by exact_mod_cast hsum_pos) (by norm_num)]
    have h1 : (num : ℝ) ≤ 2 * (den : ℝ) := by exact_mod_cast hhi
    push_cast; linarith
  have hU0 : 0 ≤ (Iv.ofRat (num - den) (num + den)).lo := by
    unfold Iv.ofRat fdiv
    exact Int.ediv_nonneg (mul_nonneg (by linarith) (le_of_lt S_pos_int)) (le_of_lt hsum_pos)
  have hfrac : (1 + u) / (1 - u) = (num : ℝ) / (den : ℝ) := by
    have h1 : ((num + den : ℤ) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hsum_pos)
    have h2 : (den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hden_pos)
    dsimp only [u]; push_cast; field_simp [h1, h2]; ring
  have htoR : toR x = ((num : ℝ) / (den : ℝ)) * (2 : ℝ) ^ k := by
    unfold toR; dsimp only [num, den]
    split_ifs with hk
    · have hk' : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk
      conv_rhs => rw [← hk', zpow_natCast]
      push_cast; field_simp [show ((2 : ℝ) ^ k.natAbs) ≠ 0 by positivity, ne_of_gt S_pos]
      simp [Int.natAbs_abs]
    · have hklt : k < 0 := lt_of_not_ge hk
      have hk' : -((k.natAbs : ℕ) : ℤ) = k := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_lt hklt); linarith
      conv_rhs => rw [← hk', zpow_neg, zpow_natCast]
      push_cast; field_simp [show ((2 : ℝ) ^ k.natAbs) ≠ 0 by positivity, ne_of_gt S_pos]
      simp [Int.natAbs_neg, Int.natAbs_abs]
  have hlog_eq : Real.log (toR x) = Real.log ((1 + u) / (1 - u)) + (k : ℝ) * Real.log 2 := by
    rw [htoR, hfrac, Real.log_mul (ne_of_gt (div_pos (by exact_mod_cast hnum_pos)
      (by exact_mod_cast hden_pos))) (ne_of_gt (zpow_pos (by norm_num) k)), Real.log_zpow]
  have hklog2 : (if 0 ≤ k then (⟨k * ivLog2.lo, k * ivLog2.hi⟩ : Iv) else ⟨k * ivLog2.hi, k * ivLog2.lo⟩).Mem
      ((k : ℝ) * Real.log 2) := by
    have hl2 := mem_ivLog2
    split_ifs with hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      constructor <;> (unfold toR at hl2 ⊢; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by first | exact hl2.1 | exact hl2.2) hkR)
    · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_lt (lt_of_not_ge hk)
      constructor <;> (unfold toR at hl2 ⊢; push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left (by first | exact hl2.2 | exact hl2.1) hkR)
  rw [hlog_eq]
  exact Iv.mem_add (mem_ivAtanh5 (Iv.mem_ofRat hsum_pos) hU0 hu0 hu1) hklog2

def ivXLogX (x : ℤ) : Iv × Bool :=
  if x = 0 then (⟨0, 0⟩, true)
  else
    let ax : ℤ := (x.natAbs : ℤ)
    let (L, ok) := ivLogPtChecked ax
    (Iv.mul ⟨x, x⟩ L, ok)

lemma mem_ivXLogX {x : ℤ} (h : (ivXLogX x).2 = true) :
    (ivXLogX x).1.Mem (toR x * Real.log |toR x|) := by
  by_cases hx : x = 0
  · subst hx
    have heq : ivXLogX 0 = (⟨0, 0⟩, true) := rfl
    rw [heq, toR_zero, zero_mul]
    exact ⟨le_of_eq toR_zero, le_of_eq toR_zero.symm⟩
  · have heq : ivXLogX x = (Iv.mul ⟨x, x⟩ (ivLogPtChecked (x.natAbs : ℤ)).1,
        (ivLogPtChecked (x.natAbs : ℤ)).2) := by
      rw [ivXLogX, if_neg hx]
    rw [heq] at h ⊢
    have hlog := mem_ivLogPtChecked h
    have habs : |toR x| = toR (x.natAbs : ℤ) := by
      unfold toR
      rw [abs_div, abs_of_pos S_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact Iv.mem_mul ⟨le_refl _, le_refl _⟩ hlog

def ivUSeg (a d u : ℤ) : Iv × Bool :=
  let (t1, ok1) := ivXLogX (d - u)
  let (t2, ok2) := ivXLogX (a - u)
  let diff := t1.sub t2
  let q := diff.divPos ⟨d - a, d - a⟩
  (q.sub (Iv.ofInt 1), ok1 && ok2 && decide (0 < d - a))

lemma mem_ivUSeg {a d u : ℤ} (h : (ivUSeg a d u).2 = true) :
    (ivUSeg a d u).1.Mem (U_seg (toR a) (toR d) (toR u)) := by
  unfold ivUSeg at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok1, hok2⟩, hda⟩ := h
  have ht1 := mem_ivXLogX hok1
  have ht2 := mem_ivXLogX hok2
  rw [toR_sub] at ht1 ht2
  have hsub := Iv.mem_sub ht1 ht2
  have hden : (⟨d - a, d - a⟩ : Iv).Mem (toR d - toR a) := by
    rw [← toR_sub]; exact ⟨le_refl _, le_refl _⟩
  have hdiv := Iv.mem_divPos hsub hden hda
  have h1 : (Iv.ofInt 1).Mem (1 : ℝ) := by simpa using Iv.mem_ofInt 1
  exact Iv.mem_sub hdiv h1

def ivFEner (x : ℤ) : Iv × Bool :=
  if x = 0 then (⟨0, 0⟩, true)
  else
    let ax : ℤ := (x.natAbs : ℤ)
    let (L, ok) := ivLogPtChecked ax
    let x2 := (Iv.mul ⟨x, x⟩ ⟨x, x⟩).divPos (Iv.ofInt 2)
    (x2.mul (L.sub (Iv.ofRat 3 2)), ok)

lemma mem_ivFEner {x : ℤ} (h : (ivFEner x).2 = true) :
    (ivFEner x).1.Mem (F_ener (toR x)) := by
  by_cases hx : x = 0
  · subst hx
    have heq : ivFEner 0 = (⟨0, 0⟩, true) := rfl
    rw [heq, toR_zero]
    have hf0 : F_ener 0 = 0 := by unfold F_ener; norm_num
    rw [hf0]
    exact ⟨le_of_eq toR_zero, le_of_eq toR_zero.symm⟩
  · have heq : ivFEner x =
        (((Iv.mul ⟨x, x⟩ ⟨x, x⟩).divPos (Iv.ofInt 2)).mul ((ivLogPtChecked (x.natAbs : ℤ)).1.sub (Iv.ofRat 3 2)),
          (ivLogPtChecked (x.natAbs : ℤ)).2) := by
      rw [ivFEner, if_neg hx]
    rw [heq] at h ⊢
    have hlog := mem_ivLogPtChecked h
    have habs : |toR x| = toR (x.natAbs : ℤ) := by
      unfold toR
      rw [abs_div, abs_of_pos S_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hx2 : (Iv.mul ⟨x, x⟩ ⟨x, x⟩).Mem (toR x ^ 2) := by
      rw [sq]; exact Iv.mem_mul ⟨le_refl _, le_refl _⟩ ⟨le_refl _, le_refl _⟩
    have hhalf : ((Iv.mul ⟨x, x⟩ ⟨x, x⟩).divPos (Iv.ofInt 2)).Mem (toR x ^ 2 / 2) := by
      have h2 : (Iv.ofInt 2).Mem (2 : ℝ) := by simpa using Iv.mem_ofInt 2
      exact Iv.mem_divPos hx2 h2 (by unfold Iv.ofInt S; norm_num)
    have h32 : (Iv.ofRat 3 2).Mem (3 / 2 : ℝ) := by
      simpa using Iv.mem_ofRat (p := 3) (q := 2) (by norm_num)
    unfold F_ener
    rw [habs]
    exact Iv.mem_mul hhalf (Iv.mem_sub hlog h32)

def ivPosBinMutual (b1 b2 : ℤ × ℤ × ℤ) : Iv × Bool :=
  let (a1, d1, w1) := b1
  let (a2, d2, w2) := b2
  let r1 := Iv.ofRat w1 (d1 - a1)
  let r2 := Iv.ofRat w2 (d2 - a2)
  let (f1, ok1) := ivFEner (d1 - a2)
  let (f2, ok2) := ivFEner (a1 - a2)
  let (f3, ok3) := ivFEner (d1 - d2)
  let (f4, ok4) := ivFEner (a1 - d2)
  let num := ((f1.sub f2).sub f3).add f4
  ((r1.mul r2).mul num,
    ok1 && ok2 && ok3 && ok4 && decide (0 < d1 - a1) && decide (0 < d2 - a2))

lemma mem_ivPosBinMutual {b1 b2 : ℤ × ℤ × ℤ} (h : (ivPosBinMutual b1 b2).2 = true) :
    (ivPosBinMutual b1 b2).1.Mem (posBinMutualEnergy b1 b2) := by
  rcases b1 with ⟨a1, d1, w1⟩
  rcases b2 with ⟨a2, d2, w2⟩
  unfold ivPosBinMutual at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ok1, ok2⟩, ok3⟩, ok4⟩, hda1⟩, hda2⟩ := h
  have hf1 := mem_ivFEner ok1
  have hf2 := mem_ivFEner ok2
  have hf3 := mem_ivFEner ok3
  have hf4 := mem_ivFEner ok4
  rw [toR_sub] at hf1 hf2 hf3 hf4
  have hnum := Iv.mem_add (Iv.mem_sub (Iv.mem_sub hf1 hf2) hf3) hf4
  have hr1 : (Iv.ofRat w1 (d1 - a1)).Mem (toR w1 / (toR d1 - toR a1)) := by
    have h := Iv.mem_ofRat (p := w1) (q := d1 - a1) hda1
    have heq : (w1 : ℝ) / ((d1 - a1 : ℤ) : ℝ) = toR w1 / (toR d1 - toR a1) := by
      unfold toR; push_cast; field_simp [ne_of_gt S_pos]
    rwa [heq] at h
  have hr2 : (Iv.ofRat w2 (d2 - a2)).Mem (toR w2 / (toR d2 - toR a2)) := by
    have h := Iv.mem_ofRat (p := w2) (q := d2 - a2) hda2
    have heq : (w2 : ℝ) / ((d2 - a2 : ℤ) : ℝ) = toR w2 / (toR d2 - toR a2) := by
      unfold toR; push_cast; field_simp [ne_of_gt S_pos]
    rwa [heq] at h
  exact Iv.mem_mul (Iv.mem_mul hr1 hr2) hnum

def ivSumList (l : List (Iv × Bool)) : Iv × Bool :=
  l.foldl (fun acc x => (acc.1.add x.1, acc.2 && x.2)) (⟨0, 0⟩, true)

lemma mem_ivSumList_aux (init : Iv × Bool) (v0 : ℝ) (l : List (Iv × Bool)) (vals : List ℝ)
    (hlen : l.length = vals.length)
    (hinit : init.2 = true → init.1.Mem v0)
    (hmem : ∀ i (hi : i < l.length), (l[i]).2 = true → (l[i]).1.Mem (vals[i]'(hlen ▸ hi))) :
    (l.foldl (fun acc x => (acc.1.add x.1, acc.2 && x.2)) init).2 = true →
      (l.foldl (fun acc x => (acc.1.add x.1, acc.2 && x.2)) init).1.Mem (v0 + vals.sum) := by
  induction l generalizing init v0 vals with
  | nil =>
    cases vals with
    | nil => intro hok; simpa using hinit hok
    | cons _ _ => simp at hlen
  | cons a tl ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vtl =>
      simp only [List.foldl_cons, List.sum_cons]
      have hlen' : tl.length = vtl.length := by simpa using hlen
      have hfold_bool : ∀ (acc : Iv × Bool) (xs : List (Iv × Bool)),
          (xs.foldl (fun p q => (p.1.add q.1, p.2 && q.2)) acc).2 = true → acc.2 = true := by
        intro acc xs
        induction xs generalizing acc with
        | nil => exact id
        | cons x rest ihx =>
          intro h
          have h' := ihx _ h
          exact (Bool.and_eq_true _ _ |>.mp h').1
      intro hok
      have hstep : (init.2 && a.2) = true := hfold_bool _ tl hok
      have hinit_ok : init.2 = true := (Bool.and_eq_true _ _ |>.mp hstep).1
      have ha_ok : a.2 = true := (Bool.and_eq_true _ _ |>.mp hstep).2
      have ha_mem : a.1.Mem v := hmem 0 (by simp) ha_ok
      have hres := ih (init.1.add a.1, init.2 && a.2) (v0 + v) vtl hlen'
        (fun _ => Iv.mem_add (hinit hinit_ok) ha_mem)
        (fun i hi hok_i => hmem (i + 1) (Nat.succ_lt_succ hi) hok_i) hok
      rwa [add_assoc] at hres

def ivPosEnergy (bins : List (ℤ × ℤ × ℤ)) : Iv × Bool :=
  ivSumList (bins.map fun b1 => ivSumList (bins.map fun b2 => ivPosBinMutual b1 b2))

lemma mem_ivSumList (l : List (Iv × Bool)) (vals : List ℝ) (hlen : l.length = vals.length)
    (hmem : ∀ i (hi : i < l.length), (l[i]).2 = true → (l[i]).1.Mem (vals[i]'(hlen ▸ hi)))
    (hok : (ivSumList l).2 = true) :
    (ivSumList l).1.Mem vals.sum := by
  have h0 : (⟨0, 0⟩ : Iv).Mem (0 : ℝ) := ⟨le_of_eq toR_zero, le_of_eq toR_zero.symm⟩
  simpa [ivSumList] using mem_ivSumList_aux (⟨0, 0⟩, true) 0 l vals hlen (fun _ => h0) hmem hok

lemma mem_ivPosEnergy {bins : List (ℤ × ℤ × ℤ)} (h : (ivPosEnergy bins).2 = true) :
    (ivPosEnergy bins).1.Mem (posEnergy bins) := by
  unfold ivPosEnergy at h ⊢
  unfold posEnergy
  refine mem_ivSumList _ _ (by simp) (fun i hi hok_i => ?_) h
  have hi' : i < bins.length := by simpa using hi
  simp only [List.getElem_map] at hok_i ⊢
  refine mem_ivSumList _ _ (by simp) (fun j hj hok_j => ?_) hok_i
  simp only [List.getElem_map] at hok_j ⊢
  exact mem_ivPosBinMutual hok_j

/-- Computable `VR (toR u)` for `u ≥ S / 8`. -/
def ivVRReal (u : ℤ) : Iv × Bool :=
  let c0 := (Iv.ofRat 3 4).mul ivLog2
  let (t1, ok1) := ivXLogX u
  let (t2, ok2) := ivXLogX (u - S / 8)
  let (t3, ok3) := ivXLogX (u + S)
  (((c0.add ((Iv.ofInt 3).mul t1)).sub ((Iv.ofInt 2).mul t2)).sub t3, ok1 && ok2 && ok3)

lemma mem_ivVRReal {u : ℤ} (hu : S / 8 ≤ u) (h : (ivVRReal u).2 = true) :
    (ivVRReal u).1.Mem (VR ((toR u : ℝ) : ℂ)) := by
  unfold ivVRReal at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ok1, ok2⟩, ok3⟩ := h
  have huR : (1 / 8 : ℝ) ≤ toR u := by
    have h125 : (125000000 : ℤ) ≤ u := by unfold S at hu; omega
    unfold toR S; rw [le_div_iff₀ (by norm_num)]
    have : (125000000 : ℝ) ≤ (u : ℝ) := by exact_mod_cast h125
    linarith
  rw [VR_ofReal (toR u)]
  have hc0 : ((Iv.ofRat 3 4).mul ivLog2).Mem (-(1 / 4 : ℝ) * Real.log (1 / 8)) := by
    have heq : -(1 / 4 : ℝ) * Real.log (1 / 8) = (3 / 4 : ℝ) * Real.log 2 := by
      have : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
      rw [this, Real.log_zpow]; push_cast; ring
    rw [heq]
    have h34 : (Iv.ofRat 3 4).Mem (3 / 4 : ℝ) := by
      simpa using Iv.mem_ofRat (p := 3) (q := 4) (by norm_num)
    exact Iv.mem_mul h34 mem_ivLog2
  have ht1 : ((Iv.ofInt 3).mul (ivXLogX u).1).Mem (3 * (toR u * Real.log (toR u))) := by
    have h1 := mem_ivXLogX ok1
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ toR u)] at h1
    have h3 : (Iv.ofInt 3).Mem (3 : ℝ) := by simpa using Iv.mem_ofInt 3
    exact Iv.mem_mul h3 h1
  have ht2 : ((Iv.ofInt 2).mul (ivXLogX (u - S / 8)).1).Mem
      (2 * ((toR u - 1 / 8) * Real.log (toR u - 1 / 8))) := by
    have h2 := mem_ivXLogX ok2
    have hsub : toR (u - S / 8) = toR u - 1 / 8 := by unfold toR S; push_cast; ring
    rw [hsub, abs_of_nonneg (by linarith : (0 : ℝ) ≤ toR u - 1 / 8)] at h2
    have h2i : (Iv.ofInt 2).Mem (2 : ℝ) := by simpa using Iv.mem_ofInt 2
    exact Iv.mem_mul h2i h2
  have ht3 : (ivXLogX (u + S)).1.Mem ((toR u + 1) * Real.log (toR u + 1)) := by
    have h3 := mem_ivXLogX ok3
    have hadd : toR (u + S) = toR u + 1 := by rw [toR_add, toR_S]
    rw [hadd, abs_of_nonneg (by linarith : (0 : ℝ) ≤ toR u + 1)] at h3
    exact h3
  have hres := Iv.mem_sub (Iv.mem_sub (Iv.mem_add hc0 ht1) ht2) ht3
  convert hres using 1
  ring

def u2Lo : ℤ := 216089190
def u2Hi : ℤ := 216089200

lemma u2Lo_lt_u2 : toR u2Lo < u2 := by
  unfold toR u2Lo S u2
  have h33 : (5.74456264 : ℝ) < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  push_cast; linarith

lemma u2_lt_u2Hi : u2 < toR u2Hi := by
  unfold toR u2Hi S u2
  have h33 : Real.sqrt 33 < (5.744563 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  push_cast; linarith

def ivVRRealBoxHi (L R : ℤ) : ℤ × Bool :=
  if R ≤ u2Lo then
    let (v, ok) := ivVRReal R; (v.hi, ok)
  else if u2Hi ≤ L then
    let (v, ok) := ivVRReal L; (v.hi, ok)
  else
    let c0 := (Iv.ofRat 3 4).mul ivLog2
    let (t1, ok1) := ivXLogX L
    let (t2, ok2) := ivXLogX (R - S / 8)
    let (t3, ok3) := ivXLogX (L + S)
    let res := ((c0.add ((Iv.ofInt 3).mul t1)).sub ((Iv.ofInt 2).mul t2)).sub t3
    (res.hi, ok1 && ok2 && ok3 && decide (L = u2Lo ∧ R = u2Hi))

private lemma antitoneOn_xlogx_small : AntitoneOn (fun x : ℝ => x * Real.log x) (Set.Icc (1 / 8 : ℝ) (1 / 4)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact Real.continuous_mul_log.continuousOn
  · intro x hx
    have hx' := interior_subset hx
    have hxpos : 0 < x := by linarith [hx'.1]
    exact ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hxpos : 0 < x := by linarith [hx'.1]
    have hd : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))
      have hfn : (id * Real.log : ℝ → ℝ) = fun t => t * Real.log t := rfl
      rw [hfn] at hm
      convert hm using 1
      simp only [id_eq]; field_simp [ne_of_gt hxpos]
    rw [hd.deriv]
    have hlog : Real.log x ≤ Real.log (1 / 4) := Real.log_le_log hxpos hx'.2
    have h4 : Real.log (1 / 4 : ℝ) < -1 := by
      have : (1 / 4 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      calc Real.log (1 / 4 : ℝ) < Real.log (Real.exp (-1)) := Real.log_lt_log (by norm_num) this
        _ = -1 := Real.log_exp (-1)
    linarith

private lemma antitoneOn_xlogx_tiny : AntitoneOn (fun x : ℝ => x * Real.log x) (Set.Icc (1 / 16 : ℝ) (1 / 8)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact Real.continuous_mul_log.continuousOn
  · intro x hx
    have hx' := interior_subset hx
    have hxpos : 0 < x := by linarith [hx'.1]
    exact ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hxpos : 0 < x := by linarith [hx'.1]
    have hd : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))
      have hfn : (id * Real.log : ℝ → ℝ) = fun t => t * Real.log t := rfl
      rw [hfn] at hm
      convert hm using 1
      simp only [id_eq]; field_simp [ne_of_gt hxpos]
    rw [hd.deriv]
    have hlog : Real.log x ≤ Real.log (1 / 8) := Real.log_le_log hxpos hx'.2
    have h8 : Real.log (1 / 8 : ℝ) < -1 := by
      have : (1 / 8 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      calc Real.log (1 / 8 : ℝ) < Real.log (Real.exp (-1)) := Real.log_lt_log (by norm_num) this
        _ = -1 := Real.log_exp (-1)
    linarith

private lemma monotoneOn_xlogx_large : MonotoneOn (fun x : ℝ => x * Real.log x) (Set.Ici (1 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · exact Real.continuous_mul_log.continuousOn
  · intro x hx
    have hx' := interior_subset hx
    have hxpos : 0 < x := by linarith [Set.mem_Ici.mp hx']
    exact ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have hx1 : 1 ≤ x := Set.mem_Ici.mp hx'
    have hxpos : 0 < x := by linarith
    have hd : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hm := (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hxpos))
      have hfn : (id * Real.log : ℝ → ℝ) = fun t => t * Real.log t := rfl
      rw [hfn] at hm
      convert hm using 1
      simp only [id_eq]; field_simp [ne_of_gt hxpos]
    rw [hd.deriv]
    linarith [Real.log_nonneg hx1]

lemma le_ivVRRealBoxHi {L R : ℤ} {u : ℝ} (hL8 : S / 8 ≤ L) (hLu : toR L ≤ u) (huR : u ≤ toR R)
    (hok : (ivVRRealBoxHi L R).2 = true) :
    VR (u : ℂ) ≤ toR (ivVRRealBoxHi L R).1 := by
  have h18_L : (1 / 8 : ℝ) ≤ toR L := by
    have h125 : (125000000 : ℤ) ≤ L := by unfold S at hL8; omega
    unfold toR S; rw [le_div_iff₀ (by norm_num)]
    have : (125000000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h125
    linarith
  have hLR : L ≤ R := by
    have : toR L ≤ toR R := le_trans hLu huR
    unfold toR at this
    exact_mod_cast (div_le_div_iff_of_pos_right S_pos).mp this
  unfold ivVRRealBoxHi at hok ⊢
  by_cases h1 : R ≤ u2Lo
  · rw [if_pos h1] at hok ⊢
    have hR_u2 : toR R ≤ u2 := le_of_lt (lt_of_le_of_lt (toR_mono h1) u2Lo_lt_u2)
    have hmono := VR_strictMonoOn_left.monotoneOn
      ⟨le_trans h18_L hLu, le_trans huR hR_u2⟩ ⟨le_trans h18_L (le_trans hLu huR), hR_u2⟩ huR
    exact le_trans hmono (mem_ivVRReal (le_trans hL8 hLR) hok).2
  · rw [if_neg h1] at hok ⊢
    by_cases h2 : u2Hi ≤ L
    · rw [if_pos h2] at hok ⊢
      have hL_u2 : u2 ≤ toR L := le_of_lt (lt_of_lt_of_le u2_lt_u2Hi (toR_mono h2))
      have hanti := VR_strictAntiOn_right.antitoneOn hL_u2 (le_trans hL_u2 hLu) hLu
      exact le_trans hanti (mem_ivVRReal hL8 hok).2
    · rw [if_neg h2] at hok ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨ok1, ok2⟩, ok3⟩, rfl, rfl⟩ := hok
      rw [VR_ofReal u]
      have hL_val : toR u2Lo = (216089190 : ℝ) / 1000000000 := by unfold toR u2Lo S; norm_num
      have hR_val : toR u2Hi = (216089200 : ℝ) / 1000000000 := by unfold toR u2Hi S; norm_num
      have ht1_le : u * Real.log u ≤ toR u2Lo * Real.log (toR u2Lo) :=
        antitoneOn_xlogx_small ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hLu
      have ht2_ge : (toR u2Hi - 1 / 8) * Real.log (toR u2Hi - 1 / 8) ≤ (u - 1 / 8) * Real.log (u - 1 / 8) :=
        antitoneOn_xlogx_tiny ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have ht3_ge : (toR u2Lo + 1) * Real.log (toR u2Lo + 1) ≤ (u + 1) * Real.log (u + 1) :=
        monotoneOn_xlogx_large (show (1 : ℝ) ≤ toR u2Lo + 1 by linarith) (show (1 : ℝ) ≤ u + 1 by linarith) (by linarith)
      have hpt : -(1 / 4 : ℝ) * Real.log (1 / 8) + 3 * u * Real.log u -
          2 * (u - 1 / 8) * Real.log (u - 1 / 8) - (u + 1) * Real.log (u + 1) ≤
          -(1 / 4 : ℝ) * Real.log (1 / 8) + 3 * (toR u2Lo * Real.log (toR u2Lo)) -
          2 * ((toR u2Hi - 1 / 8) * Real.log (toR u2Hi - 1 / 8)) -
          ((toR u2Lo + 1) * Real.log (toR u2Lo + 1)) := by linarith
      have hc0 : ((Iv.ofRat 3 4).mul ivLog2).Mem (-(1 / 4 : ℝ) * Real.log (1 / 8)) := by
        have heq : -(1 / 4 : ℝ) * Real.log (1 / 8) = (3 / 4 : ℝ) * Real.log 2 := by
          have : (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℤ)) := by norm_num
          rw [this, Real.log_zpow]; push_cast; ring
        rw [heq]
        exact Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 3) (q := 4) (by norm_num)) mem_ivLog2
      have h1m := mem_ivXLogX ok1
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ toR u2Lo)] at h1m
      have h2m := mem_ivXLogX ok2
      have hsub : toR (u2Hi - S / 8) = toR u2Hi - 1 / 8 := by unfold toR S; push_cast; ring
      rw [hsub, abs_of_nonneg (by linarith : (0 : ℝ) ≤ toR u2Hi - 1 / 8)] at h2m
      have h3m := mem_ivXLogX ok3
      rw [toR_add, toR_S, abs_of_nonneg (by linarith : (0 : ℝ) ≤ toR u2Lo + 1)] at h3m
      have hbox := Iv.mem_sub (Iv.mem_sub (Iv.mem_add hc0
        (Iv.mem_mul (by simpa using Iv.mem_ofInt 3) h1m))
        (Iv.mem_mul (by simpa using Iv.mem_ofInt 2) h2m)) h3m
      exact le_trans hpt hbox.2

def evalBinsHi : List (ℤ × ℤ × ℤ) → ℤ → List ℤ × Bool
  | [], _ => ([], true)
  | b :: tl, u =>
    let (v, ok) := ivUSeg b.1 b.2.1 u
    let (rest, okRest) := evalBinsHi tl u
    (v.hi :: rest, ok && okRest)

lemma evalBinsHi_length (bins : List (ℤ × ℤ × ℤ)) (u : ℤ) :
    (evalBinsHi bins u).1.length = bins.length := by
  induction bins with
  | nil => rfl
  | cons b tl ih => simp [evalBinsHi, ih]

lemma evalBinsHi_sound (bins : List (ℤ × ℤ × ℤ)) (u : ℤ) (hok : (evalBinsHi bins u).2 = true) :
    ∀ i (hi : i < bins.length),
      U_seg (toR bins[i].1) (toR bins[i].2.1) (toR u) ≤
        toR ((evalBinsHi bins u).1[i]'(by rw [evalBinsHi_length]; exact hi)) := by
  induction bins with
  | nil => intro i hi; simp at hi
  | cons b tl ih =>
    simp only [evalBinsHi] at hok ⊢
    have hok_b : (ivUSeg b.1 b.2.1 u).2 = true := (Bool.and_eq_true _ _ |>.mp hok).1
    have hok_tl : (evalBinsHi tl u).2 = true := (Bool.and_eq_true _ _ |>.mp hok).2
    intro i hi
    cases i with
    | zero => simpa using (mem_ivUSeg hok_b).2
    | succ k => simpa using ih hok_tl k (Nat.lt_of_succ_lt_succ hi)

def combinePosUHi : List (ℤ × ℤ × ℤ) → List ℤ → List ℤ → ℤ
  | (_, _, w) :: bs, l :: ls, r :: rs =>
    cdiv (w * Max.max l r) S + combinePosUHi bs ls rs
  | _, _, _ => 0

lemma combinePosUHi_sound (bins : List (ℤ × ℤ × ℤ)) (ls rs : List ℤ) (L R : ℤ) (u : ℝ)
    (hLu : toR L ≤ u) (huR : u ≤ toR R)
    (hbins : ∀ b ∈ bins, b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hL_len : ls.length = bins.length) (hR_len : rs.length = bins.length)
    (hL : ∀ i (hi : i < bins.length), U_seg (toR bins[i].1) (toR bins[i].2.1) (toR L) ≤ toR (ls[i]'(hL_len ▸ hi)))
    (hR : ∀ i (hi : i < bins.length), U_seg (toR bins[i].1) (toR bins[i].2.1) (toR R) ≤ toR (rs[i]'(hR_len ▸ hi))) :
    posPotential bins u ≤ toR (combinePosUHi bins ls rs) := by
  induction bins generalizing ls rs with
  | nil => simp [posPotential, combinePosUHi, toR_zero]
  | cons b tl ih =>
    rcases b with ⟨a, d, w⟩
    cases ls with
    | nil => simp at hL_len
    | cons l ltl =>
      cases rs with
      | nil => simp at hR_len
      | cons r rtl =>
        simp only [posPotential, List.map_cons, List.sum_cons, combinePosUHi, toR_add]
        have hb := hbins (a, d, w) (by simp)
        have had : toR a < toR d := by
          unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast hb.1) S_pos
        have hw : (0 : ℝ) ≤ toR w := by
          unfold toR; exact div_nonneg (by exact_mod_cast hb.2) (le_of_lt S_pos)
        have huni := U_seg_unimodal had (toR L) (toR R) u hLu huR
        have hmax : Max.max (U_seg (toR a) (toR d) (toR L)) (U_seg (toR a) (toR d) (toR R)) ≤
            toR (Max.max l r) := by
          apply max_le
          · exact le_trans (hL 0 (by simp)) (toR_mono (le_max_left l r))
          · exact le_trans (hR 0 (by simp)) (toR_mono (le_max_right l r))
        have hterm : toR w * U_seg (toR a) (toR d) u ≤ toR (cdiv (w * Max.max l r) S) := by
          have h1 : toR w * U_seg (toR a) (toR d) u ≤ toR w * toR (Max.max l r) :=
            mul_le_mul_of_nonneg_left (le_trans huni hmax) hw
          have h2 : toR w * toR (Max.max l r) = ((w * Max.max l r : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
            unfold toR; push_cast; ring
          have h3 : ((w * Max.max l r : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
              toR (cdiv (w * Max.max l r) S) := by
            unfold toR
            have hc := div_le_cdiv (a := w * Max.max l r) S_pos_int
            rw [← div_div]
            exact div_le_div_of_nonneg_right hc (le_of_lt S_pos)
          linarith
        have htl := ih ltl rtl
          (fun b' hb' => hbins b' (by simp [hb']))
          (by simpa using hL_len) (by simpa using hR_len)
          (fun i hi => hL (i + 1) (Nat.succ_lt_succ hi))
          (fun i hi => hR (i + 1) (Nat.succ_lt_succ hi))
        unfold posPotential at htl
        linarith

def checkPosStep (bins : List (ℤ × ℤ × ℤ)) (logz : Iv) (M_sup : ℤ)
    (L R : ℤ) (uL_his : List ℤ) : List ℤ × Bool :=
  let (uR_his, okR) := evalBinsHi bins R
  let U_hi := combinePosUHi bins uL_his uR_his
  let (vr_hi, okVR) := ivVRRealBoxHi L R
  let Q_hi := ((Iv.ofRat 8 5).mul ((⟨vr_hi, vr_hi⟩ : Iv).sub (Iv.mul ⟨L, L⟩ logz))).hi
  (uR_his, okR && okVR && decide (L ≤ R ∧ 2 * U_hi + Q_hi ≤ M_sup))

def checkPosGridAux (bins : List (ℤ × ℤ × ℤ)) (logz : Iv) (M_sup : ℤ) :
    ℤ → List ℤ → List ℤ → Bool
  | _, _, [] => true
  | L, uL_his, R :: rest =>
    let (uR_his, ok) := checkPosStep bins logz M_sup L R uL_his
    ok && checkPosGridAux bins logz M_sup R uR_his rest

def checkPosGrid (bins : List (ℤ × ℤ × ℤ)) (logz : Iv) (M_sup : ℤ) : List ℤ → Bool
  | [] => false
  | L0 :: rest =>
    let (u0_his, ok0) := evalBinsHi bins L0
    ok0 && decide (rest ≠ []) && checkPosGridAux bins logz M_sup L0 u0_his rest

lemma getLastD_cons_ignore {α : Type*} (a : α) (l : List α) (d1 d2 : α) :
    (a :: l).getLastD d1 = (a :: l).getLastD d2 := by
  induction l generalizing a with
  | nil => rfl
  | cons b tl ih => exact ih b

lemma checkPosGridAux_sound (bins : List (ℤ × ℤ × ℤ)) (z : ℤ) (hz1 : 1 ≤ z)
    (logz : Iv) (M_sup : ℤ)
    (hlogz : logz.Mem (Real.log (z : ℝ)))
    (hbins : ∀ b ∈ bins, b.1 < b.2.1 ∧ 0 ≤ b.2.2) :
    ∀ (pts : List ℤ) (L : ℤ) (uL_his : List ℤ),
      pts ≠ [] →
      S / 8 ≤ L →
      ∀ (hlenL : uL_his.length = bins.length),
      (∀ i (hi : i < bins.length),
        U_seg (toR bins[i].1) (toR bins[i].2.1) (toR L) ≤ toR (uL_his[i]'(hlenL ▸ hi))) →
      checkPosGridAux bins logz M_sup L uL_his pts = true →
      ∀ u : ℝ, toR L ≤ u → u ≤ toR (pts.getLastD L) →
        2 * posPotential bins u + Q_plus z u ≤ toR M_sup := by
  intro pts
  induction pts with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons R rest ih =>
    intro L uL_his _ hL8 hlenL hL hok u hLu huLast
    simp only [checkPosGridAux, Bool.and_eq_true] at hok
    obtain ⟨hokStep, hokRest⟩ := hok
    unfold checkPosStep at hokStep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokStep
    obtain ⟨⟨okR, okVR⟩, hLR, hbound⟩ := hokStep
    have hR_eval := evalBinsHi_sound bins R okR
    by_cases huR : u ≤ toR R
    · have hU := combinePosUHi_sound bins uL_his (evalBinsHi bins R).1 L R u hLu huR hbins
        hlenL (evalBinsHi_length bins R) hL hR_eval
      have hVR := le_ivVRRealBoxHi hL8 hLu huR okVR
      have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
      have hLlogz : toR L * Real.log (z : ℝ) ≤ u * Real.log (z : ℝ) :=
        mul_le_mul_of_nonneg_right hLu hlogz_nn
      have hmul_mem := Iv.mem_mul (⟨le_refl _, le_refl _⟩ : (⟨L, L⟩ : Iv).Mem (toR L)) hlogz
      have hsub_le : VR (u : ℂ) - u * Real.log (z : ℝ) ≤
          toR ((⟨(ivVRRealBoxHi L R).1, (ivVRRealBoxHi L R).1⟩ : Iv).sub (Iv.mul ⟨L, L⟩ logz)).hi := by
        simp only [Iv.sub, toR_sub]
        linarith [hVR, hLlogz, hmul_mem.1]
      have h85 : (Iv.ofRat 8 5).Mem (8 / 5 : ℝ) := by
        simpa using Iv.mem_ofRat (p := 8) (q := 5) (by norm_num)
      have hQ_le : Q_plus z u ≤
          toR ((Iv.ofRat 8 5).mul ((⟨(ivVRRealBoxHi L R).1, (ivVRRealBoxHi L R).1⟩ : Iv).sub
            (Iv.mul ⟨L, L⟩ logz))).hi := by
        unfold Q_plus
        set D := (⟨(ivVRRealBoxHi L R).1, (ivVRRealBoxHi L R).1⟩ : Iv).sub (Iv.mul ⟨L, L⟩ logz)
        have hD_hi : D.Mem (toR D.hi) := ⟨by
          have h1 : toR (Iv.mul ⟨L, L⟩ logz).lo ≤ toR (Iv.mul ⟨L, L⟩ logz).hi :=
            le_trans hmul_mem.1 hmul_mem.2
          simp only [D, Iv.sub, toR_sub]; linarith, le_refl _⟩
        have hmul85 := Iv.mem_mul h85 hD_hi
        have : (8 / 5 : ℝ) * (VR (u : ℂ) - u * Real.log (z : ℝ)) ≤ (8 / 5 : ℝ) * toR D.hi :=
          mul_le_mul_of_nonneg_left hsub_le (by norm_num)
        exact le_trans this hmul85.2
      have h2U : 2 * posPotential bins u + Q_plus z u ≤
          toR (2 * combinePosUHi bins uL_his (evalBinsHi bins R).1 +
            ((Iv.ofRat 8 5).mul ((⟨(ivVRRealBoxHi L R).1, (ivVRRealBoxHi L R).1⟩ : Iv).sub
              (Iv.mul ⟨L, L⟩ logz))).hi) := by
        rw [toR_add]
        have h2 : toR (2 * combinePosUHi bins uL_his (evalBinsHi bins R).1) =
            2 * toR (combinePosUHi bins uL_his (evalBinsHi bins R).1) := by
          unfold toR; push_cast; ring
        rw [h2]; linarith
      exact le_trans h2U (toR_mono hbound)
    · cases rest with
      | nil =>
        simp only [List.getLastD_cons, List.getLastD_nil] at huLast
        exact absurd huLast huR
      | cons R2 rest2 =>
        have hRu : toR R ≤ u := le_of_not_ge huR
        have hlast_eq : (R2 :: rest2).getLastD R = (R :: R2 :: rest2).getLastD L := by
          change (R2 :: rest2).getLastD R = (R2 :: rest2).getLastD L
          exact getLastD_cons_ignore R2 rest2 R L
        have huLast' : u ≤ toR ((R2 :: rest2).getLastD R) := by
          rwa [hlast_eq]
        exact ih R (evalBinsHi bins R).1 (List.cons_ne_nil _ _) (le_trans hL8 hLR)
          (evalBinsHi_length bins R) hR_eval hokRest u hRu huLast'

/-- Tail helper: if every bin lies in `[1/8, 2]` with `w ≥ 0` and `∑ w = S`,
then `posPotential bins u ≤ Real.log u` for all `u ≥ 10`. -/
lemma posPotential_le_log_of_ge_ten (bins : List (ℤ × ℤ × ℤ))
    (hbins : ∀ b ∈ bins, S / 8 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ 2 * S ∧ 0 ≤ b.2.2)
    (hsum : (bins.map (·.2.2)).sum = S) {u : ℝ} (hu : 10 ≤ u) :
    posPotential bins u ≤ Real.log u := by
  have hterm : ∀ b ∈ bins, toR b.2.2 * U_seg (toR b.1) (toR b.2.1) u ≤ toR b.2.2 * Real.log u := by
    intro b hb
    obtain ⟨ha8, had, hd2, hw⟩ := hbins b hb
    have hadR : toR b.1 < toR b.2.1 := by
      unfold toR; exact div_lt_div_of_pos_right (by exact_mod_cast had) S_pos
    have haR : (0 : ℝ) < toR b.1 := by
      have h0 : 0 < b.1 := by unfold S at ha8; omega
      unfold toR; exact div_pos (by exact_mod_cast h0) S_pos
    have hdR : toR b.2.1 ≤ 2 := by
      have h2 : b.2.1 ≤ 2000000000 := by unfold S at hd2; omega
      unfold toR S; rw [div_le_iff₀ (by norm_num)]
      have : (b.2.1 : ℝ) ≤ 2000000000 := by exact_mod_cast h2
      push_cast; linarith
    have hwR : (0 : ℝ) ≤ toR b.2.2 := by
      unfold toR; exact div_nonneg (by exact_mod_cast hw) (le_of_lt S_pos)
    apply mul_le_mul_of_nonneg_left _ hwR
    rw [← U_seg_eq_integral hadR u]
    have hlen : 0 < toR b.2.1 - toR b.1 := by linarith
    have hint_le : ∫ v in toR b.1..toR b.2.1, Real.log |u - v| ≤
        ∫ _v in toR b.1..toR b.2.1, Real.log u := by
      apply intervalIntegral.integral_mono_on (le_of_lt hadR)
      · apply ContinuousOn.intervalIntegrable
        intro v hv
        rw [Set.uIcc_of_le (le_of_lt hadR)] at hv
        have hpos : 0 < u - v := by linarith [hv.2]
        have habs_pos : 0 < |u - v| := by rw [abs_of_pos hpos]; exact hpos
        exact ((continuous_const.sub continuous_id).abs.continuousAt.log (ne_of_gt habs_pos)).continuousWithinAt
      · exact intervalIntegrable_const
      · intro v hv
        have hpos : 0 < u - v := by linarith [hv.2]
        rw [abs_of_pos hpos]
        exact Real.log_le_log hpos (by linarith [hv.1])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    rw [one_div, inv_mul_le_iff₀ hlen]
    linarith
  have hlist_le : ∀ (l : List (ℤ × ℤ × ℤ)),
      (∀ b ∈ l, toR b.2.2 * U_seg (toR b.1) (toR b.2.1) u ≤ toR b.2.2 * Real.log u) →
      (l.map fun b => toR b.2.2 * U_seg (toR b.1) (toR b.2.1) u).sum ≤
        (l.map fun b => toR b.2.2).sum * Real.log u := by
    intro l
    induction l with
    | nil => simp
    | cons b tl ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      have h1 := h b (by simp)
      have h2 := ih (fun b' hb' => h b' (by simp [hb']))
      linarith
  have hsumR : (bins.map fun b => toR b.2.2).sum = 1 := by
    have hmap : ∀ l : List (ℤ × ℤ × ℤ), (l.map fun b => toR b.2.2).sum = toR (l.map (·.2.2)).sum := by
      intro l; induction l with
      | nil => simp [toR_zero]
      | cons b tl ih => simp [ih, toR_add]
    rw [hmap, hsum, toR_S]
  unfold posPotential
  have := hlist_le bins hterm
  rwa [hsumR, one_mul] at this

/-- Master helper: if `checkPosGrid bins logz M_sup pts = true` with `pts.head? = some L0` and
`pts.getLastD 0 = R0`, then `2 * posPotential bins u + Q_plus z u ≤ toR M_sup` on `[toR L0, toR R0]`. -/
lemma checkPosGrid_on_Icc (z : ℤ) (hz1 : 1 ≤ z)
    (bins : List (ℤ × ℤ × ℤ)) (pts : List ℤ) (L0 R0 M_sup : ℤ)
    (hL8 : S / 8 ≤ L0)
    (hlogz : (ivLogPtChecked (z * S)).1.Mem (Real.log (z : ℝ)))
    (hbins : ∀ b ∈ bins, b.1 < b.2.1 ∧ 0 ≤ b.2.2)
    (hhead : pts.head? = some L0) (hlast : pts.getLastD 0 = R0)
    (hok : checkPosGrid bins (ivLogPtChecked (z * S)).1 M_sup pts = true) :
    ∀ u : ℝ, toR L0 ≤ u → u ≤ toR R0 →
      2 * posPotential bins u + Q_plus z u ≤ toR M_sup := by
  cases pts with
  | nil => simp at hhead
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [checkPosGrid, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨ok0, hne⟩, hokAux⟩ := hok
    have hR0 : rest.getLastD a = R0 := by
      cases rest with
      | nil => exact absurd rfl hne
      | cons r rs =>
        have h1 : (r :: rs).getLastD a = (a :: r :: rs).getLastD 0 := by
          change (r :: rs).getLastD a = (r :: rs).getLastD 0
          exact getLastD_cons_ignore r rs a 0
        rw [h1, hlast]
    intro u huL huR
    exact checkPosGridAux_sound bins z hz1 (ivLogPtChecked (z * S)).1 M_sup hlogz hbins
      rest a (evalBinsHi bins a).1 hne hL8 (evalBinsHi_length bins a)
      (evalBinsHi_sound bins a ok0) hokAux u huL (by rwa [hR0])

/-- Master finalizer from pointwise bound on `[1/8, 10]` + tail + energy check. -/
lemma cert_pos_finalize (z : ℤ) (hz3 : 3 ≤ z)
    (bins : List (ℤ × ℤ × ℤ)) (M_sup : ℤ) (arith : ℝ) (ivArith : Iv)
    (hArith : ivArith.Mem arith)
    (hbins : ∀ b ∈ bins, S / 8 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ 2 * S ∧ 0 ≤ b.2.2)
    (hsum : (bins.map (·.2.2)).sum = S)
    (hok_logz : (ivLogPtChecked (z * S)).2 = true)
    (hgrid : ∀ u : ℝ, (1 / 8 : ℝ) ≤ u → u ≤ 10 →
      2 * posPotential bins u + Q_plus z u ≤ toR M_sup)
    (hok_tail :
      let (l10, ok10) := ivLogPtChecked (10 * S)
      let (vr10, okvr) := ivVRReal (10 * S)
      let q10 := (Iv.ofRat 8 5).mul (vr10.sub ((Iv.ofInt 10).mul (ivLogPtChecked (z * S)).1))
      ok10 && okvr && decide ((((Iv.ofInt 2).mul l10).add q10).hi ≤ M_sup) = true)
    (hok_final :
      let (I_iv, okI) := ivPosEnergy bins
      let (l58, ok58) := ivLogPtChecked 625000000
      let eup := (Iv.ofRat 25 64).mul (((Iv.ofRat 3 2).sub l58).add ((⟨M_sup, M_sup⟩ : Iv).sub I_iv))
      okI && ok58 && decide ((eup.add ivArith).hi < 0) = true) :
    BddAbove ((fun u => 2 * posPotential bins u + Q_plus z u) '' Ici (1 / 8 : ℝ)) ∧
    E_up_plus z (posPotential bins) (posEnergy bins) + arith < 0 := by
  have hlogz : (ivLogPtChecked (z * S)).1.Mem (Real.log (z : ℝ)) := by
    have h := mem_ivLogPtChecked hok_logz
    have hzS : toR (z * S) = (z : ℝ) := by
      unfold toR; push_cast; exact mul_div_cancel_right₀ _ (ne_of_gt S_pos)
    rwa [hzS] at h
  have hpt : ∀ u ∈ Ici (1 / 8 : ℝ), 2 * posPotential bins u + Q_plus z u ≤ toR M_sup := by
    intro u hu
    change (1 / 8 : ℝ) ≤ u at hu
    by_cases hu10 : u ≤ 10
    · exact hgrid u hu hu10
    · have h10u : 10 ≤ u := le_of_not_ge hu10
      have hpot := posPotential_le_log_of_ge_ten bins hbins hsum h10u
      have htail := tail_bound_plus hz3 h10u
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_tail
      obtain ⟨⟨ok10, okvr⟩, hle⟩ := hok_tail
      have hl10 : (ivLogPtChecked (10 * S)).1.Mem (Real.log 10) := by
        have h := mem_ivLogPtChecked ok10
        have : toR (10 * S) = 10 := by unfold toR S; norm_num
        rwa [this] at h
      have hvr10 : (ivVRReal (10 * S)).1.Mem (VR ((10 : ℝ) : ℂ)) := by
        have h := mem_ivVRReal (by unfold S; norm_num) okvr
        have : toR (10 * S) = 10 := by unfold toR S; norm_num
        rwa [this] at h
      have hq10 : ((Iv.ofRat 8 5).mul ((ivVRReal (10 * S)).1.sub
          ((Iv.ofInt 10).mul (ivLogPtChecked (z * S)).1))).Mem (Q_plus z 10) := by
        unfold Q_plus
        exact Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 8) (q := 5) (by norm_num))
          (Iv.mem_sub hvr10 (Iv.mem_mul (by simpa using Iv.mem_ofInt 10) hlogz))
      have hsum10 := Iv.mem_add (Iv.mem_mul (by simpa using Iv.mem_ofInt 2) hl10) hq10
      have hbound10 : 2 * Real.log 10 + Q_plus z 10 ≤ toR M_sup :=
        le_trans hsum10.2 (toR_mono hle)
      linarith
  have hbdd : BddAbove ((fun u => 2 * posPotential bins u + Q_plus z u) '' Ici (1 / 8 : ℝ)) :=
    ⟨toR M_sup, by rintro _ ⟨u, hu, rfl⟩; exact hpt u hu⟩
  refine ⟨hbdd, ?_⟩
  have hsup : sSup ((fun u => 2 * posPotential bins u + Q_plus z u) '' Ici (1 / 8 : ℝ)) ≤ toR M_sup :=
    csSup_le ⟨_, 1 / 8, Set.self_mem_Ici, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hpt u hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_final
  obtain ⟨⟨okI, ok58⟩, hlt0⟩ := hok_final
  have hI_mem := mem_ivPosEnergy okI
  have h58_mem : (ivLogPtChecked 625000000).1.Mem (Real.log (5 / 8)) := by
    have h := mem_ivLogPtChecked ok58
    have : toR 625000000 = 5 / 8 := by unfold toR S; norm_num
    rwa [this] at h
  have hM_mem : (⟨M_sup, M_sup⟩ : Iv).Mem (toR M_sup) := ⟨le_refl _, le_refl _⟩
  have heup_mem : ((Iv.ofRat 25 64).mul
      (((Iv.ofRat 3 2).sub (ivLogPtChecked 625000000).1).add
        ((⟨M_sup, M_sup⟩ : Iv).sub (ivPosEnergy bins).1))).Mem
      (E_up_val (toR M_sup) (posEnergy bins)) := by
    unfold E_up_val
    have h25 : (Iv.ofRat 25 64).Mem ((5 / 8 : ℝ) ^ 2) := by
      have : ((5 / 8 : ℝ) ^ 2) = (25 : ℝ) / 64 := by norm_num
      rw [this]; simpa using Iv.mem_ofRat (p := 25) (q := 64) (by norm_num)
    have h32 : (Iv.ofRat 3 2).Mem (3 / 2 : ℝ) := by
      simpa using Iv.mem_ofRat (p := 3) (q := 2) (by norm_num)
    have h := Iv.mem_mul h25 (Iv.mem_add (Iv.mem_sub h32 h58_mem) (Iv.mem_sub hM_mem hI_mem))
    convert h using 1; ring
  have htot := Iv.mem_add heup_mem hArith
  have hltR : toR (((Iv.ofRat 25 64).mul
      (((Iv.ofRat 3 2).sub (ivLogPtChecked 625000000).1).add
        ((⟨M_sup, M_sup⟩ : Iv).sub (ivPosEnergy bins).1))).add ivArith).hi < 0 := by
    unfold toR; exact div_neg_of_neg_of_pos (by exact_mod_cast hlt0) S_pos
  have heup_mono : E_up_plus z (posPotential bins) (posEnergy bins) ≤
      E_up_val (toR M_sup) (posEnergy bins) := by
    unfold E_up_plus E_up_val
    have h25 : (0 : ℝ) ≤ (5 / 8 : ℝ) ^ 2 := by positivity
    nlinarith
  linarith [htot.2, hltR]



end LinearIndependenceLog2Pi2
