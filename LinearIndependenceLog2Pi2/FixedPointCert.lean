import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Integer Interval Arithmetic for Kernel-Verified Certification

Provides a lightweight, 100% kernel-computable (zero `native_decide`, zero `partial`)
fixed-point integer interval arithmetic engine at scale `S = 10^9`, with proved sound
enclosures for `+`, `-`, `*`, `/`, `max`, `Real.log`, and `Real.arctan`.
-/

namespace LinearIndependenceLog2Pi2.FixedPointCert

/-- Fixed-point scale `S = 10^9`. -/
def S : ℤ := 1000000000

/-- Real interpretation of a fixed-point integer `x ↦ x / S`. -/
noncomputable def toR (x : ℤ) : ℝ := (x : ℝ) / (S : ℝ)

lemma S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

lemma S_pos_int : (0 : ℤ) < S := by unfold S; norm_num

lemma toR_mono {a b : ℤ} (h : a ≤ b) : toR a ≤ toR b := by
  unfold toR
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (le_of_lt S_pos)

lemma toR_add (a b : ℤ) : toR (a + b) = toR a + toR b := by
  unfold toR; push_cast; ring

lemma toR_sub (a b : ℤ) : toR (a - b) = toR a - toR b := by
  unfold toR; push_cast; ring

lemma toR_neg (a : ℤ) : toR (-a) = -toR a := by
  unfold toR; push_cast; ring

lemma toR_zero : toR 0 = 0 := by unfold toR; norm_num

lemma toR_S : toR S = 1 := by unfold toR S; norm_num

/-- Floor division `⌊a / b⌋` for `b > 0` via `Int.ediv`. -/
def fdiv (a : ℤ) (b : ℤ) : ℤ := Int.ediv a b

/-- Ceiling division `⌈a / b⌉` for `b > 0` via `Int.ediv`. -/
def cdiv (a : ℤ) (b : ℤ) : ℤ := Int.ediv (a + b - 1) b

lemma fdiv_le_div {a b : ℤ} (hb : 0 < b) : (fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  have h : fdiv a b * b ≤ a := by
    unfold fdiv
    have hmod : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
    have hdiv : b * (a.ediv b) + a % b = a := Int.mul_ediv_add_emod a b
    linarith
  exact_mod_cast h

lemma div_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h : a ≤ cdiv a b * b := by
    unfold cdiv
    have hmod : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
    have hdiv : b * ((a + b - 1).ediv b) + (a + b - 1) % b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    linarith
  exact_mod_cast h

/-- A closed fixed-point interval `[toR lo, toR hi]`. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

/-- Membership of a real number `x` in an interval `I`. -/
def Iv.Mem (x : ℝ) (I : Iv) : Prop :=
  toR I.lo ≤ x ∧ x ≤ toR I.hi

/-- Exact fixed-point enclosure of a rational `p / q` (`q > 0`). -/
def Iv.ofRat (p : ℤ) (q : ℤ) : Iv :=
  ⟨fdiv (p * S) q, cdiv (p * S) q⟩

lemma Iv.mem_ofRat {p q : ℤ} (hq : 0 < q) :
    Iv.Mem ((p : ℝ) / (q : ℝ)) (Iv.ofRat p q) := by
  constructor
  · unfold Iv.ofRat toR
    have h := fdiv_le_div (a := p * S) hq
    have hS : (0 : ℝ) < (S : ℝ) := S_pos
    rw [div_le_div_iff₀ hS (by exact_mod_cast hq)]
    have h' : (fdiv (p * S) q : ℝ) * (q : ℝ) ≤ (p * S : ℤ) := by
      rwa [le_div_iff₀ (show (0 : ℝ) < (q : ℝ) by exact_mod_cast hq)] at h
    push_cast at h'
    linarith
  · unfold Iv.ofRat toR
    have h := div_le_cdiv (a := p * S) hq
    have hS : (0 : ℝ) < (S : ℝ) := S_pos
    rw [div_le_div_iff₀ (by exact_mod_cast hq) hS]
    have h' : ((p * S : ℤ) : ℝ) ≤ (cdiv (p * S) q : ℝ) * (q : ℝ) := by
      rwa [div_le_iff₀ (show (0 : ℝ) < (q : ℝ) by exact_mod_cast hq)] at h
    push_cast at h'
    linarith

def Iv.ofInt (n : ℤ) : Iv := ⟨n * S, n * S⟩

lemma Iv.mem_ofInt (n : ℤ) : Iv.Mem (n : ℝ) (Iv.ofInt n) := by
  have hS : (S : ℝ) ≠ 0 := ne_of_gt S_pos
  constructor <;> (unfold Iv.ofInt toR; push_cast; rw [mul_div_cancel_right₀ _ hS])

def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩

lemma Iv.mem_add {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.add J).Mem (x + y) := by
  constructor <;> simp only [Iv.add, toR_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

def Iv.sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩

lemma Iv.mem_sub {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  constructor <;> simp only [Iv.sub, toR_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

lemma Iv.mem_neg {x : ℝ} {I : Iv} (hx : I.Mem x) : I.neg.Mem (-x) := by
  constructor <;> simp only [Iv.neg, toR_neg] <;> linarith [hx.1, hx.2]

def Iv.hull (I J : Iv) : Iv := ⟨min I.lo J.lo, Max.max I.hi J.hi⟩

lemma Iv.mem_hull_left {x : ℝ} {I J : Iv} (hx : I.Mem x) : (I.hull J).Mem x := by
  constructor
  · exact le_trans (toR_mono (min_le_left _ _)) hx.1
  · exact le_trans hx.2 (toR_mono (le_max_left _ _))

lemma Iv.mem_hull_right {x : ℝ} {I J : Iv} (hx : J.Mem x) : (I.hull J).Mem x := by
  constructor
  · exact le_trans (toR_mono (min_le_right _ _)) hx.1
  · exact le_trans hx.2 (toR_mono (le_max_right _ _))

lemma Iv.mem_max_real {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.hull J).Mem (Max.max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact Iv.mem_hull_right hy
  · rw [max_eq_left h]; exact Iv.mem_hull_left hx

/-- Helper: `x * y` is bounded by the four corners of `[a, b] × [c, d]`. -/
private lemma mul_mem_corners {a b c d x y : ℝ} (hxa : a ≤ x) (hxb : x ≤ b)
    (hyc : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ Max.max (Max.max (a * c) (a * d)) (Max.max (b * c) (b * d)) := by
  have hstep1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ Max.max (a * y) (b * y) := by
    rcases le_total 0 y with hy | hy
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hxa hy),
        le_trans (mul_le_mul_of_nonneg_right hxb hy) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hxb hy),
        le_trans (mul_le_mul_of_nonpos_right hxa hy) (le_max_left _ _)⟩
  have hstep_a : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ Max.max (a * c) (a * d) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hyc ha),
        le_trans (mul_le_mul_of_nonneg_left hyd ha) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd ha),
        le_trans (mul_le_mul_of_nonpos_left hyc ha) (le_max_left _ _)⟩
  have hstep_b : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ Max.max (b * c) (b * d) := by
    rcases le_total 0 b with hb | hb
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hyc hb),
        le_trans (mul_le_mul_of_nonneg_left hyd hb) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd hb),
        le_trans (mul_le_mul_of_nonpos_left hyc hb) (le_max_left _ _)⟩
  constructor
  · exact le_trans (min_le_min hstep_a.1 hstep_b.1) hstep1.1
  · exact le_trans hstep1.2 (max_le_max hstep_a.2 hstep_b.2)

/-- Interval multiplication via 4 corner products. -/
def Iv.mul (I J : Iv) : Iv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let m := min (min p1 p2) (min p3 p4)
  let M := Max.max (Max.max p1 p2) (Max.max p3 p4)
  ⟨fdiv m S, cdiv M S⟩

lemma Iv.mem_mul {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  have hS : (0 : ℤ) < S := S_pos_int
  have hSr : (0 : ℝ) < (S : ℝ) := S_pos
  have h1 : (toR I.lo * toR J.lo) = ((I.lo * J.lo : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    unfold toR; push_cast; ring
  have h2 : (toR I.lo * toR J.hi) = ((I.lo * J.hi : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    unfold toR; push_cast; ring
  have h3 : (toR I.hi * toR J.lo) = ((I.hi * J.lo : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    unfold toR; push_cast; ring
  have h4 : (toR I.hi * toR J.hi) = ((I.hi * J.hi : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
    unfold toR; push_cast; ring
  have hc := mul_mem_corners hx.1 hx.2 hy.1 hy.2
  constructor
  · unfold Iv.mul toR
    dsimp only
    set m : ℤ := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
    have hfm : (fdiv m S : ℝ) / (S : ℝ) ≤ (m : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      have hf := fdiv_le_div (a := m) hS
      calc (fdiv m S : ℝ) / (S : ℝ)
          ≤ ((m : ℝ) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hf (le_of_lt hSr)
        _ = (m : ℝ) / ((S : ℝ) * (S : ℝ)) := by rw [div_div]
    have hm_le : (m : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
        min (min (toR I.lo * toR J.lo) (toR I.lo * toR J.hi))
            (min (toR I.hi * toR J.lo) (toR I.hi * toR J.hi)) := by
      rw [h1, h2, h3, h4]
      have hss : (0 : ℝ) < (S : ℝ) * (S : ℝ) := by positivity
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by
          simp only [m]
          first
          | exact le_trans (min_le_left _ _) (min_le_left _ _)
          | exact le_trans (min_le_left _ _) (min_le_right _ _)
          | exact le_trans (min_le_right _ _) (min_le_left _ _)
          | exact le_trans (min_le_right _ _) (min_le_right _ _))) (le_of_lt hss)
    exact le_trans hfm (le_trans hm_le hc.1)
  · unfold Iv.mul toR
    dsimp only
    set M : ℤ := Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
        (Max.max (I.hi * J.lo) (I.hi * J.hi))
    have hcm : (M : ℝ) / ((S : ℝ) * (S : ℝ)) ≤ (cdiv M S : ℝ) / (S : ℝ) := by
      have hcd := div_le_cdiv (a := M) hS
      calc (M : ℝ) / ((S : ℝ) * (S : ℝ))
          = ((M : ℝ) / (S : ℝ)) / (S : ℝ) := by rw [div_div]
        _ ≤ (cdiv M S : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right hcd (le_of_lt hSr)
    have hle_M : Max.max (Max.max (toR I.lo * toR J.lo) (toR I.lo * toR J.hi))
        (Max.max (toR I.hi * toR J.lo) (toR I.hi * toR J.hi)) ≤
        (M : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      rw [h1, h2, h3, h4]
      have hss : (0 : ℝ) < (S : ℝ) * (S : ℝ) := by positivity
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by
          simp only [M]
          first
          | exact le_trans (le_max_left _ _) (le_max_left _ _)
          | exact le_trans (le_max_right _ _) (le_max_left _ _)
          | exact le_trans (le_max_left _ _) (le_max_right _ _)
          | exact le_trans (le_max_right _ _) (le_max_right _ _))) (le_of_lt hss)
    exact le_trans hc.2 (le_trans hle_M hcm)

/-- Positive reciprocal `1 / I` when `0 < I.lo`. -/
def Iv.invPos (I : Iv) : Iv :=
  ⟨fdiv (S * S) I.hi, cdiv (S * S) I.lo⟩

lemma Iv.mem_invPos {x : ℝ} {I : Iv} (hx : I.Mem x) (hpos : 0 < I.lo) :
    I.invPos.Mem x⁻¹ := by
  have hlo : (0 : ℝ) < toR I.lo := by
    unfold toR; exact div_pos (by exact_mod_cast hpos) S_pos
  have hxpos : 0 < x := lt_of_lt_of_le hlo hx.1
  have hhi_int : 0 < I.hi := by
    have : toR I.lo ≤ toR I.hi := le_trans hx.1 hx.2
    unfold toR at this
    have h' : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
      rwa [div_le_div_iff_of_pos_right S_pos] at this
    exact_mod_cast lt_of_lt_of_le (show (0 : ℝ) < (I.lo : ℝ) by exact_mod_cast hpos) h'
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  constructor
  · unfold Iv.invPos toR
    have hf := fdiv_le_div (a := S * S) hhi_int
    have h1 : (fdiv (S * S) I.hi : ℝ) / (S : ℝ) ≤ (S : ℝ) / (I.hi : ℝ) := by
      have h' : (fdiv (S * S) I.hi : ℝ) ≤ ((S * S : ℤ) : ℝ) / (I.hi : ℝ) := hf
      push_cast at h'
      calc (fdiv (S * S) I.hi : ℝ) / (S : ℝ)
          ≤ ((S : ℝ) * (S : ℝ) / (I.hi : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right h' (le_of_lt hS)
        _ = (S : ℝ) / (I.hi : ℝ) := by field_simp [ne_of_gt hS]
    have h2 : (S : ℝ) / (I.hi : ℝ) ≤ x⁻¹ := by
      have : x ≤ (I.hi : ℝ) / (S : ℝ) := hx.2
      rw [inv_eq_one_div, div_le_div_iff₀ (by exact_mod_cast hhi_int) hxpos]
      rw [le_div_iff₀ hS] at this
      linarith
    exact le_trans h1 h2
  · unfold Iv.invPos toR
    have hc := div_le_cdiv (a := S * S) hpos
    have h1 : x⁻¹ ≤ (S : ℝ) / (I.lo : ℝ) := by
      have : (I.lo : ℝ) / (S : ℝ) ≤ x := hx.1
      rw [inv_eq_one_div, div_le_div_iff₀ hxpos (by exact_mod_cast hpos)]
      rw [div_le_iff₀ hS] at this
      linarith
    have h2 : (S : ℝ) / (I.lo : ℝ) ≤ (cdiv (S * S) I.lo : ℝ) / (S : ℝ) := by
      have h' : ((S * S : ℤ) : ℝ) / (I.lo : ℝ) ≤ (cdiv (S * S) I.lo : ℝ) := hc
      push_cast at h'
      calc (S : ℝ) / (I.lo : ℝ)
          = ((S : ℝ) * (S : ℝ) / (I.lo : ℝ)) / (S : ℝ) := by field_simp [ne_of_gt hS]
        _ ≤ (cdiv (S * S) I.lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right h' (le_of_lt hS)
    exact le_trans h1 h2

/-- Division `I / J` when `0 < J.lo`. -/
def Iv.divPos (I J : Iv) : Iv := I.mul J.invPos

lemma Iv.mem_divPos {x y : ℝ} {I J : Iv} (hx : I.Mem x) (hy : J.Mem y) (hpos : 0 < J.lo) :
    (I.divPos J).Mem (x / y) := by
  rw [div_eq_mul_inv]
  exact Iv.mem_mul hx (Iv.mem_invPos hy hpos)

/-! ### Elementary Calculus Bounds for `Real.log` and `Real.arctan` -/

/-- For `u ∈ [0, 1/3]`, `2 * ∑_{k=0}^{6} u^(2k+1) / (2k+1) ≤ log((1+u)/(1-u))`
and `log((1+u)/(1-u)) ≤ 2 * ∑_{k=0}^{6} u^(2k+1) / (2k+1) + 1/40000000`. -/
lemma log_atanh_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) +
        (1 / 40000000 : ℝ) := by
  let P : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11 + t ^ 13 / 13)
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - P t
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3 : ℝ),
      HasDerivAt f (2 * t ^ 14 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hdiv : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s))
          ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
        ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) (ne_of_gt h2)
      have hcomp := (Real.hasDerivAt_log (ne_of_gt (div_pos h1 h2))).comp t hdiv
      have hcomp' : HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s)))
          (((1 + t) / (1 - t))⁻¹ * ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2)) t := hcomp
      convert hcomp' using 1
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [ne_of_gt h1, ne_of_gt h2, h1t2]
      ring
    have hP : HasDerivAt P
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8 + t ^ 10 + t ^ 12)) t := by
      unfold P
      have d1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have d3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
      have d5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
        convert ((hasDerivAt_pow 5 t).div_const 5) using 1; ring
      have d7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) (t ^ 6) t := by
        convert ((hasDerivAt_pow 7 t).div_const 7) using 1; ring
      have d9 : HasDerivAt (fun s : ℝ => s ^ 9 / 9) (t ^ 8) t := by
        convert ((hasDerivAt_pow 9 t).div_const 9) using 1; ring
      have d11 : HasDerivAt (fun s : ℝ => s ^ 11 / 11) (t ^ 10) t := by
        convert ((hasDerivAt_pow 11 t).div_const 11) using 1; ring
      have d13 : HasDerivAt (fun s : ℝ => s ^ 13 / 13) (t ^ 12) t := by
        convert ((hasDerivAt_pow 13 t).div_const 13) using 1; ring
      exact ((((((d1.add d3).add d5).add d7).add d9).add d11).add d13).const_mul 2
    convert hlog.sub hP using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [h1t2]
    ring
  have hf0 : f 0 = 0 := by simp [f, P]
  have hf_cont : ContinuousOn f (Set.Icc 0 (1 / 3)) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  constructor
  · have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3)) hf_cont
      · intro t ht
        exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hf_deriv t (interior_subset ht)).deriv]
        have ht' := interior_subset ht
        have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        positivity
    have h0u := hmono ⟨le_refl 0, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    rw [hf0] at h0u
    have : 0 ≤ Real.log ((1 + u) / (1 - u)) - P u := h0u
    dsimp only [P] at this
    linarith
  · let g : ℝ → ℝ := fun t => f t - (3 / 20 : ℝ) * t ^ 15
    have hg_anti : AntitoneOn g (Set.Icc 0 (1 / 3)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 3))
      · exact hf_cont.sub ((continuous_const.mul (continuous_pow 15)).continuousOn)
      · intro t ht
        exact ((hf_deriv t (interior_subset ht)).sub
          ((hasDerivAt_pow 15 t).const_mul (3 / 20 : ℝ))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have hgd : HasDerivAt g (2 * t ^ 14 / (1 - t ^ 2) - (9 / 4 : ℝ) * t ^ 14) t := by
          convert (hf_deriv t ht').sub ((hasDerivAt_pow 15 t).const_mul (3 / 20 : ℝ)) using 1
          ring
        rw [hgd.deriv]
        have hden : (8 / 9 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hdenpos : 0 < 1 - t ^ 2 := by linarith
        have ht14 : 0 ≤ t ^ 14 := by positivity
        rw [sub_nonpos, div_le_iff₀ hdenpos]
        nlinarith
    have h0u := hg_anti ⟨le_refl 0, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hg0 : g 0 = 0 := by simp [g, hf0]
    rw [hg0] at h0u
    have hu15 : u ^ 15 ≤ (1 / 3 : ℝ) ^ 15 := pow_le_pow_left₀ hu0 hu1 15
    have hnum : (3 / 20 : ℝ) * (1 / 3 : ℝ) ^ 15 ≤ 1 / 40000000 := by norm_num
    have hfu : Real.log ((1 + u) / (1 - u)) - P u ≤ (3 / 20 : ℝ) * u ^ 15 := by
      have : f u - (3 / 20 : ℝ) * u ^ 15 ≤ 0 := h0u
      dsimp only [f] at this
      linarith
    dsimp only [P] at hfu
    linarith

/-- For `t ∈ [-1/3, 1/3]`, alternating Taylor bounds for `Real.arctan t` with error `< 1/10^8`. -/
lemma arctan_small_bounds {t : ℝ} (ht : |t| ≤ 1 / 3) :
    (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 + t ^ 13 / 13) -
      (1 / 10000000 : ℝ) ≤ Real.arctan t ∧
    Real.arctan t ≤
      (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 + t ^ 13 / 13) +
      (1 / 10000000 : ℝ) := by
  let P : ℝ → ℝ := fun s =>
    s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
  let f : ℝ → ℝ := fun s => Real.arctan s - P s
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (-s ^ 14 / (1 + s ^ 2)) s := by
    intro s
    have ha : HasDerivAt Real.arctan (1 / (1 + s ^ 2)) s := Real.hasDerivAt_arctan s
    have hP : HasDerivAt P (1 - s ^ 2 + s ^ 4 - s ^ 6 + s ^ 8 - s ^ 10 + s ^ 12) s := by
      unfold P
      have d1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
      have d3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
        convert ((hasDerivAt_pow 3 s).div_const 3) using 1; ring
      have d5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (s ^ 4) s := by
        convert ((hasDerivAt_pow 5 s).div_const 5) using 1; ring
      have d7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (s ^ 6) s := by
        convert ((hasDerivAt_pow 7 s).div_const 7) using 1; ring
      have d9 : HasDerivAt (fun x : ℝ => x ^ 9 / 9) (s ^ 8) s := by
        convert ((hasDerivAt_pow 9 s).div_const 9) using 1; ring
      have d11 : HasDerivAt (fun x : ℝ => x ^ 11 / 11) (s ^ 10) s := by
        convert ((hasDerivAt_pow 11 s).div_const 11) using 1; ring
      have d13 : HasDerivAt (fun x : ℝ => x ^ 13 / 13) (s ^ 12) s := by
        convert ((hasDerivAt_pow 13 s).div_const 13) using 1; ring
      exact (((((d1.sub d3).add d5).sub d7).add d9).sub d11).add d13
    convert ha.sub hP using 1
    have hden : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hf0 : f 0 = 0 := by simp [f, P]
  have hbound : |f t| ≤ (1 / 10000000 : ℝ) := by
    have hlip : ∀ s ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3),
        ‖deriv f s‖ ≤ (1 / 3 : ℝ) ^ 14 := by
      intro s hs
      rw [(hf_deriv s).deriv, Real.norm_eq_abs, abs_div, abs_neg]
      have hden : 1 ≤ |1 + s ^ 2| := by
        rw [abs_of_nonneg (by positivity)]; linarith [sq_nonneg s]
      have hs14 : |s ^ 14| ≤ (1 / 3 : ℝ) ^ 14 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 14
      calc |s ^ 14| / |1 + s ^ 2| ≤ |s ^ 14| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
        _ = |s ^ 14| := div_one _
        _ ≤ (1 / 3 : ℝ) ^ 14 := hs14
    have h0mem : (0 : ℝ) ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3) := ⟨by norm_num, by norm_num⟩
    have htmem : t ∈ Set.Icc (-(1 / 3 : ℝ)) (1 / 3) := abs_le.mp ht
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := f) (s := Set.Icc (-(1 / 3 : ℝ)) (1 / 3)) (C := (1 / 3 : ℝ) ^ 14)
      (fun s _ => (hf_deriv s).differentiableAt) hlip (convex_Icc _ _) h0mem htmem
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hnum : (1 / 3 : ℝ) ^ 14 * (1 / 3 : ℝ) ≤ (1 / 10000000 : ℝ) := by norm_num
    exact le_trans (le_trans hmv (mul_le_mul_of_nonneg_left ht (by positivity))) hnum
  have habs := abs_le.mp hbound
  dsimp only [f, P] at habs
  constructor <;> linarith [habs.1, habs.2]

/-! ### Computable Fixed-Point `log` and `arctan` Enclosures -/

/-- Interval evaluation of `2 * (u + u^3/3 + ... + u^13/13) + [0, 25]` for `u ∈ [0, 1/3]`. -/
def ivAtanhSeries (U : Iv) : Iv :=
  let U2 := U.mul U
  let U3 := U.mul U2
  let U5 := U3.mul U2
  let U7 := U5.mul U2
  let U9 := U7.mul U2
  let U11 := U9.mul U2
  let U13 := U11.mul U2
  let sum := U.add (U3.divPos (Iv.ofInt 3))
    |>.add (U5.divPos (Iv.ofInt 5))
    |>.add (U7.divPos (Iv.ofInt 7))
    |>.add (U9.divPos (Iv.ofInt 9))
    |>.add (U11.divPos (Iv.ofInt 11))
    |>.add (U13.divPos (Iv.ofInt 13))
  let dbl := (Iv.ofInt 2).mul sum
  ⟨dbl.lo, dbl.hi + 25⟩

lemma mem_ivAtanhSeries {u : ℝ} {U : Iv} (hu : U.Mem u) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
    (ivAtanhSeries U).Mem (Real.log ((1 + u) / (1 - u))) := by
  let U2 := U.mul U
  let U3 := U.mul U2
  let U5 := U3.mul U2
  let U7 := U5.mul U2
  let U9 := U7.mul U2
  let U11 := U9.mul U2
  let U13 := U11.mul U2
  have h2 : U2.Mem (u * u) := Iv.mem_mul hu hu
  have h3 : U3.Mem (u ^ 3) := by convert Iv.mem_mul hu h2 using 1; ring
  have h5 : U5.Mem (u ^ 5) := by convert Iv.mem_mul h3 h2 using 1; ring
  have h7 : U7.Mem (u ^ 7) := by convert Iv.mem_mul h5 h2 using 1; ring
  have h9 : U9.Mem (u ^ 9) := by convert Iv.mem_mul h7 h2 using 1; ring
  have h11 : U11.Mem (u ^ 11) := by convert Iv.mem_mul h9 h2 using 1; ring
  have h13 : U13.Mem (u ^ 13) := by convert Iv.mem_mul h11 h2 using 1; ring
  have hd3 : (U3.divPos (Iv.ofInt 3)).Mem (u ^ 3 / 3) := by
    simpa using Iv.mem_divPos h3 (Iv.mem_ofInt 3) (by unfold Iv.ofInt S; norm_num)
  have hd5 : (U5.divPos (Iv.ofInt 5)).Mem (u ^ 5 / 5) := by
    simpa using Iv.mem_divPos h5 (Iv.mem_ofInt 5) (by unfold Iv.ofInt S; norm_num)
  have hd7 : (U7.divPos (Iv.ofInt 7)).Mem (u ^ 7 / 7) := by
    simpa using Iv.mem_divPos h7 (Iv.mem_ofInt 7) (by unfold Iv.ofInt S; norm_num)
  have hd9 : (U9.divPos (Iv.ofInt 9)).Mem (u ^ 9 / 9) := by
    simpa using Iv.mem_divPos h9 (Iv.mem_ofInt 9) (by unfold Iv.ofInt S; norm_num)
  have hd11 : (U11.divPos (Iv.ofInt 11)).Mem (u ^ 11 / 11) := by
    simpa using Iv.mem_divPos h11 (Iv.mem_ofInt 11) (by unfold Iv.ofInt S; norm_num)
  have hd13 : (U13.divPos (Iv.ofInt 13)).Mem (u ^ 13 / 13) := by
    simpa using Iv.mem_divPos h13 (Iv.mem_ofInt 13) (by unfold Iv.ofInt S; norm_num)
  let sum := U.add (U3.divPos (Iv.ofInt 3))
    |>.add (U5.divPos (Iv.ofInt 5))
    |>.add (U7.divPos (Iv.ofInt 7))
    |>.add (U9.divPos (Iv.ofInt 9))
    |>.add (U11.divPos (Iv.ofInt 11))
    |>.add (U13.divPos (Iv.ofInt 13))
  have hsum : sum.Mem (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13) :=
    Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add (Iv.mem_add hu hd3) hd5) hd7) hd9) hd11) hd13
  let dbl := (Iv.ofInt 2).mul sum
  have hdbl : dbl.Mem (2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11 + u ^ 13 / 13)) := by
    simpa using Iv.mem_mul (Iv.mem_ofInt 2) hsum
  have hb := log_atanh_bounds hu0 hu1
  have h25 : (1 / 40000000 : ℝ) = toR 25 := by unfold toR S; norm_num
  change toR dbl.lo ≤ Real.log ((1 + u) / (1 - u)) ∧ Real.log ((1 + u) / (1 - u)) ≤ toR (dbl.hi + 25)
  rw [toR_add]
  constructor
  · exact le_trans hdbl.1 hb.1
  · linarith [hb.2, hdbl.2, h25]

/-- Verified literal interval enclosure of `Real.log 2`. -/
def ivLog2 : Iv := ⟨693147100, 693147300⟩

lemma mem_ivLog2 : ivLog2.Mem (Real.log 2) := by
  have h2 : (2 : ℝ) = (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) := by norm_num
  have hrat : (Iv.ofRat 1 3).Mem (1 / 3 : ℝ) := by
    simpa using Iv.mem_ofRat (p := 1) (q := 3) (by norm_num)
  have hmem := mem_ivAtanhSeries hrat (by norm_num) (le_refl _)
  rw [← h2] at hmem
  have hlo : ivLog2.lo ≤ (ivAtanhSeries (Iv.ofRat 1 3)).lo := by decide
  have hhi : (ivAtanhSeries (Iv.ofRat 1 3)).hi ≤ ivLog2.hi := by decide
  exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩

/-- Find `k : ℤ` such that `2^k ≤ x / S ≤ 2^(k+1)` for `x > 0`. -/
def findLogExp (x : ℤ) : ℤ :=
  if x < S then
    let rec goNeg (cur : ℤ) (k : ℤ) : ℕ → ℤ
      | 0 => k
      | f + 1 => if cur < S then goNeg (2 * cur) (k - 1) f else k
    goNeg x 0 40
  else
    let rec goPos (cur : ℤ) (k : ℤ) : ℕ → ℤ
      | 0 => k
      | f + 1 => if 2 * S < cur then goPos (cur / 2) (k + 1) f else k
    goPos x 0 40

/-- Check that `k` validly scales `x` into `[1, 2]`. -/
def logScaleValid (x k : ℤ) : Bool :=
  let num := if 0 ≤ k then x else x * (2 ^ k.natAbs)
  let den := if 0 ≤ k then S * (2 ^ k.natAbs) else S
  decide (0 < x ∧ den ≤ num ∧ num ≤ 2 * den)

/-- Log of a point `x > 0` scaled by `2^k`. -/
def logPtScaled (x k : ℤ) : Iv :=
  let num := if 0 ≤ k then x else x * (2 ^ k.natAbs)
  let den := if 0 ≤ k then S * (2 ^ k.natAbs) else S
  let U := Iv.ofRat (num - den) (num + den)
  (ivAtanhSeries U).add ((Iv.ofInt k).mul ivLog2)

/-- Pointwise `log(x / S)` for `x > 0`. -/
def ivLogPt (x : ℤ) : Iv :=
  logPtScaled x (findLogExp x)

lemma mem_logPtScaled {x k : ℤ} (hv : logScaleValid x k = true) :
    (logPtScaled x k).Mem (Real.log (toR x)) := by
  unfold logScaleValid at hv
  simp only [decide_eq_true_eq] at hv
  obtain ⟨hx, hlo, hhi⟩ := hv
  set num : ℤ := if 0 ≤ k then x else x * (2 ^ k.natAbs)
  set den : ℤ := if 0 ≤ k then S * (2 ^ k.natAbs) else S
  have hden_pos : 0 < den := by
    dsimp only [den]
    split_ifs <;> unfold S <;> positivity
  have hnum_pos : 0 < num := lt_of_lt_of_le hden_pos hlo
  have hsum_pos : 0 < num + den := by linarith
  set u : ℝ := ((num - den : ℤ) : ℝ) / ((num + den : ℤ) : ℝ)
  have hu0 : 0 ≤ u := by
    apply div_nonneg
    · push_cast
      have h' : (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hlo
      linarith
    · exact le_of_lt (by exact_mod_cast hsum_pos)
  have hu1 : u ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by exact_mod_cast hsum_pos) (by norm_num)]
    push_cast
    have : (num : ℝ) ≤ 2 * (den : ℝ) := by exact_mod_cast hhi
    linarith
  have hfrac : (1 + u) / (1 - u) = (num : ℝ) / (den : ℝ) := by
    have h1 : ((num + den : ℤ) : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hsum_pos)
    have h2 : (den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hden_pos)
    dsimp only [u]
    push_cast
    field_simp [h1, h2]
    ring
  have htoR : toR x = ((num : ℝ) / (den : ℝ)) * (2 : ℝ) ^ k := by
    unfold toR
    dsimp only [num, den]
    split_ifs with hk
    · have hk' : ((k.natAbs : ℕ) : ℤ) = k := Int.natAbs_of_nonneg hk
      conv_rhs => rw [← hk', zpow_natCast]
      push_cast
      have h2ne : ((2 : ℝ) ^ k.natAbs) ≠ 0 := by positivity
      have hSne : (S : ℝ) ≠ 0 := ne_of_gt S_pos
      field_simp [h2ne, hSne]
      simp [Int.natAbs_abs]
    · have hklt : k < 0 := lt_of_not_ge hk
      have hk' : -((k.natAbs : ℕ) : ℤ) = k := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_lt hklt)
        linarith
      conv_rhs => rw [← hk', zpow_neg, zpow_natCast]
      push_cast
      have h2ne : ((2 : ℝ) ^ k.natAbs) ≠ 0 := by positivity
      have hSne : (S : ℝ) ≠ 0 := ne_of_gt S_pos
      field_simp [h2ne, hSne]
      simp [Int.natAbs_neg, Int.natAbs_abs]
  have hlog_eq : Real.log (toR x) = Real.log ((1 + u) / (1 - u)) + (k : ℝ) * Real.log 2 := by
    rw [htoR, hfrac, Real.log_mul (ne_of_gt (div_pos (by exact_mod_cast hnum_pos)
      (by exact_mod_cast hden_pos))) (ne_of_gt (zpow_pos (by norm_num) k)), Real.log_zpow]
  rw [hlog_eq]
  exact Iv.mem_add (mem_ivAtanhSeries (Iv.mem_ofRat hsum_pos) hu0 hu1)
    (Iv.mem_mul (Iv.mem_ofInt k) mem_ivLog2)

/-- Interval evaluation of `t - t^3/3 + ... + t^13/13 ± 10` for `|t| ≤ 1/3`. -/
def ivAtanSmall (T : Iv) : Iv :=
  let T2 := T.mul T
  let T3 := T.mul T2
  let T5 := T3.mul T2
  let T7 := T5.mul T2
  let T9 := T7.mul T2
  let T11 := T9.mul T2
  let T13 := T11.mul T2
  let sum := T.sub (T3.divPos (Iv.ofInt 3))
    |>.add (T5.divPos (Iv.ofInt 5))
    |>.sub (T7.divPos (Iv.ofInt 7))
    |>.add (T9.divPos (Iv.ofInt 9))
    |>.sub (T11.divPos (Iv.ofInt 11))
    |>.add (T13.divPos (Iv.ofInt 13))
  ⟨sum.lo - 100, sum.hi + 100⟩

lemma mem_ivAtanSmall {t : ℝ} {T : Iv} (ht : T.Mem t) (habs : |t| ≤ 1 / 3) :
    (ivAtanSmall T).Mem (Real.arctan t) := by
  let T2 := T.mul T
  let T3 := T.mul T2
  let T5 := T3.mul T2
  let T7 := T5.mul T2
  let T9 := T7.mul T2
  let T11 := T9.mul T2
  let T13 := T11.mul T2
  have h2 : T2.Mem (t * t) := Iv.mem_mul ht ht
  have h3 : T3.Mem (t ^ 3) := by convert Iv.mem_mul ht h2 using 1; ring
  have h5 : T5.Mem (t ^ 5) := by convert Iv.mem_mul h3 h2 using 1; ring
  have h7 : T7.Mem (t ^ 7) := by convert Iv.mem_mul h5 h2 using 1; ring
  have h9 : T9.Mem (t ^ 9) := by convert Iv.mem_mul h7 h2 using 1; ring
  have h11 : T11.Mem (t ^ 11) := by convert Iv.mem_mul h9 h2 using 1; ring
  have h13 : T13.Mem (t ^ 13) := by convert Iv.mem_mul h11 h2 using 1; ring
  have hd3 : (T3.divPos (Iv.ofInt 3)).Mem (t ^ 3 / 3) := by
    simpa using Iv.mem_divPos h3 (Iv.mem_ofInt 3) (by unfold Iv.ofInt S; norm_num)
  have hd5 : (T5.divPos (Iv.ofInt 5)).Mem (t ^ 5 / 5) := by
    simpa using Iv.mem_divPos h5 (Iv.mem_ofInt 5) (by unfold Iv.ofInt S; norm_num)
  have hd7 : (T7.divPos (Iv.ofInt 7)).Mem (t ^ 7 / 7) := by
    simpa using Iv.mem_divPos h7 (Iv.mem_ofInt 7) (by unfold Iv.ofInt S; norm_num)
  have hd9 : (T9.divPos (Iv.ofInt 9)).Mem (t ^ 9 / 9) := by
    simpa using Iv.mem_divPos h9 (Iv.mem_ofInt 9) (by unfold Iv.ofInt S; norm_num)
  have hd11 : (T11.divPos (Iv.ofInt 11)).Mem (t ^ 11 / 11) := by
    simpa using Iv.mem_divPos h11 (Iv.mem_ofInt 11) (by unfold Iv.ofInt S; norm_num)
  have hd13 : (T13.divPos (Iv.ofInt 13)).Mem (t ^ 13 / 13) := by
    simpa using Iv.mem_divPos h13 (Iv.mem_ofInt 13) (by unfold Iv.ofInt S; norm_num)
  let sum := T.sub (T3.divPos (Iv.ofInt 3))
    |>.add (T5.divPos (Iv.ofInt 5))
    |>.sub (T7.divPos (Iv.ofInt 7))
    |>.add (T9.divPos (Iv.ofInt 9))
    |>.sub (T11.divPos (Iv.ofInt 11))
    |>.add (T13.divPos (Iv.ofInt 13))
  have hsum : sum.Mem (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 + t ^ 13 / 13) :=
    Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub (Iv.mem_add (Iv.mem_sub ht hd3) hd5) hd7) hd9) hd11) hd13
  have hb := arctan_small_bounds habs
  have h10 : (1 / 10000000 : ℝ) = toR 100 := by unfold toR S; norm_num
  change toR (sum.lo - 100) ≤ Real.arctan t ∧ Real.arctan t ≤ toR (sum.hi + 100)
  rw [toR_sub, toR_add]
  constructor
  · linarith [hb.1, hsum.1, h10]
  · linarith [hb.2, hsum.2, h10]

/-- Verified literal interval for `Real.arctan (1/2) = arctan(1/3) + arctan(1/7)`. -/
def ivAtanHalf : Iv := ⟨463647300, 463647900⟩

lemma mem_ivAtanHalf : ivAtanHalf.Mem (Real.arctan (1 / 2)) := by
  have hadd : Real.arctan (1 / 3) + Real.arctan (1 / 7) = Real.arctan (1 / 2) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h13 : (Iv.ofRat 1 3).Mem (1 / 3 : ℝ) := by
    simpa using Iv.mem_ofRat (p := 1) (q := 3) (by norm_num)
  have h17 : (Iv.ofRat 1 7).Mem (1 / 7 : ℝ) := by
    simpa using Iv.mem_ofRat (p := 1) (q := 7) (by norm_num)
  have hmem := Iv.mem_add (mem_ivAtanSmall h13 (by norm_num)) (mem_ivAtanSmall h17 (by norm_num))
  rw [hadd] at hmem
  have hlo : ivAtanHalf.lo ≤ ((ivAtanSmall (Iv.ofRat 1 3)).add (ivAtanSmall (Iv.ofRat 1 7))).lo := by
    decide
  have hhi : ((ivAtanSmall (Iv.ofRat 1 3)).add (ivAtanSmall (Iv.ofRat 1 7))).hi ≤ ivAtanHalf.hi := by
    decide
  exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩

def ivPiHalf : Iv := ⟨1570795000, 1570797500⟩

lemma mem_ivPiHalf : ivPiHalf.Mem (Real.pi / 2) := by
  have hpi4 : Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4 := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have hpi2 : Real.pi / 2 = 2 * (Real.arctan (1 / 2) + Real.arctan (1 / 3)) := by linarith
  have h13 : (Iv.ofRat 1 3).Mem (1 / 3 : ℝ) := by
    simpa using Iv.mem_ofRat (p := 1) (q := 3) (by norm_num)
  have h2 : (Iv.ofInt 2).Mem (2 : ℝ) := by simpa using Iv.mem_ofInt 2
  have hmem := Iv.mem_mul h2 (Iv.mem_add mem_ivAtanHalf (mem_ivAtanSmall h13 (by norm_num)))
  rw [← hpi2] at hmem
  have hlo : ivPiHalf.lo ≤ ((Iv.ofInt 2).mul (ivAtanHalf.add (ivAtanSmall (Iv.ofRat 1 3)))).lo := by
    decide
  have hhi : ((Iv.ofInt 2).mul (ivAtanHalf.add (ivAtanSmall (Iv.ofRat 1 3)))).hi ≤ ivPiHalf.hi := by
    decide
  exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩

def ivPi : Iv := ⟨3141590000, 3141595000⟩

lemma mem_ivPi : ivPi.Mem Real.pi := by
  have hpi : Real.pi = 2 * (Real.pi / 2) := by ring
  have h2 : (Iv.ofInt 2).Mem (2 : ℝ) := by simpa using Iv.mem_ofInt 2
  have hmem := Iv.mem_mul h2 mem_ivPiHalf
  rw [← hpi] at hmem
  have hlo : ivPi.lo ≤ ((Iv.ofInt 2).mul ivPiHalf).lo := by decide
  have hhi : ((Iv.ofInt 2).mul ivPiHalf).hi ≤ ivPi.hi := by decide
  exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩

/-- Computable `arctan` of a nonnegative point `x ≥ 0` representing `x / S`. -/
def ivAtanPt (x : ℤ) : Iv :=
  if 3 * x ≤ S then
    ivAtanSmall ⟨x, x⟩
  else if x ≤ S then
    ivAtanHalf.add (ivAtanSmall (Iv.ofRat (2 * x - S) (2 * S + x)))
  else if 3 * S ≤ x then
    ivPiHalf.sub (ivAtanSmall (Iv.ofRat S x))
  else
    ivPiHalf.sub (ivAtanHalf.add (ivAtanSmall (Iv.ofRat (2 * S - x) (2 * x + S))))

lemma mem_ivAtanPt {x : ℤ} (hx : 0 ≤ x) : (ivAtanPt x).Mem (Real.arctan (toR x)) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos
  have hSint : (0 : ℤ) < S := S_pos_int
  have hxR : 0 ≤ toR x := by
    unfold toR; exact div_nonneg (by exact_mod_cast hx) (le_of_lt hS)
  unfold ivAtanPt
  by_cases h1 : 3 * x ≤ S
  · rw [if_pos h1]
    refine mem_ivAtanSmall (t := toR x) (T := ⟨x, x⟩) ⟨le_refl _, le_refl _⟩ ?_
    rw [abs_of_nonneg hxR]
    unfold toR
    rw [div_le_div_iff₀ hS (by norm_num)]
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
          have : toR x ≤ 1 := by
            unfold toR; rw [div_le_one hS]; exact_mod_cast h2
          linarith
        rw [Real.arctan_add hprod]
        congr 1
        field_simp [ne_of_gt hpos]; ring
      rw [hsub]
      apply Iv.mem_add mem_ivAtanHalf
      apply mem_ivAtanSmall (Iv.mem_ofRat hden)
      rw [abs_le]
      have hdenR : (0 : ℝ) < ((2 * S + x : ℤ) : ℝ) := by exact_mod_cast hden
      constructor
      · rw [le_div_iff₀ hdenR]; push_cast
        have : (S : ℝ) < 3 * (x : ℝ) := by exact_mod_cast h1'
        linarith
      · rw [div_le_iff₀ hdenR]; push_cast
        have : (x : ℝ) ≤ (S : ℝ) := by exact_mod_cast h2
        linarith
    · rw [if_neg h2]
      have h2' : S < x := lt_of_not_ge h2
      have hxint : 0 < x := lt_trans hSint h2'
      have hxpos : 0 < toR x := by unfold toR; exact div_pos (by exact_mod_cast hxint) hS
      have hinv_id : Real.arctan (toR x) = Real.pi / 2 - Real.arctan ((S : ℝ) / (x : ℝ)) := by
        have h := Real.arctan_inv_of_pos hxpos
        have hinv : (toR x)⁻¹ = (S : ℝ) / (x : ℝ) := by unfold toR; rw [inv_div]
        rw [hinv] at h; linarith
      by_cases h3 : 3 * S ≤ x
      · rw [if_pos h3, hinv_id]
        apply Iv.mem_sub mem_ivPiHalf
        apply mem_ivAtanSmall (Iv.mem_ofRat hxint)
        rw [abs_of_nonneg (div_nonneg (le_of_lt hS) (le_of_lt (by exact_mod_cast hxint)))]
        rw [div_le_div_iff₀ (by exact_mod_cast hxint) (by norm_num)]
        have : (3 * S : ℝ) ≤ (x : ℝ) := by exact_mod_cast h3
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
            have : 0 < (S : ℝ) / (x : ℝ) := div_pos hS (by exact_mod_cast hxint)
            linarith
          have hprod : (1 / 2 : ℝ) * (((S : ℝ) / (x : ℝ) - 1 / 2) /
              (1 + ((S : ℝ) / (x : ℝ)) * (1 / 2))) < 1 := by
            rw [mul_div_assoc', div_lt_iff₀ hpos]
            have : (S : ℝ) / (x : ℝ) < 1 := by
              rw [div_lt_one (by exact_mod_cast hxint)]; exact_mod_cast h2'
            linarith
          rw [Real.arctan_add hprod]
          congr 1
          have hxne : (x : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hxint)
          field_simp [ne_of_gt hpos, hxne]
          rw [eq_div_iff (by
            have hxposR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxint
            linarith)]
          ring
        rw [hsub]
        apply Iv.mem_add mem_ivAtanHalf
        apply mem_ivAtanSmall (Iv.mem_ofRat hden)
        rw [abs_le]
        have hdenR : (0 : ℝ) < ((2 * x + S : ℤ) : ℝ) := by exact_mod_cast hden
        constructor
        · rw [le_div_iff₀ hdenR]; push_cast
          have : (x : ℝ) < 3 * (S : ℝ) := by exact_mod_cast h3'
          linarith
        · rw [div_le_iff₀ hdenR]; push_cast
          have : (S : ℝ) < (x : ℝ) := by exact_mod_cast h2'
          linarith

/-- Computable `arctan` of a nonnegative interval `I` (monotonicity of `arctan`). -/
def Iv.atanNonneg (I : Iv) : Iv :=
  ⟨(ivAtanPt I.lo).lo, (ivAtanPt I.hi).hi⟩

lemma Iv.mem_atanNonneg {x : ℝ} {I : Iv} (hx : I.Mem x) (h0 : 0 ≤ I.lo) :
    I.atanNonneg.Mem (Real.arctan x) := by
  have hhi : 0 ≤ I.hi := by
    have : toR I.lo ≤ toR I.hi := le_trans hx.1 hx.2
    unfold toR at this
    have : (I.lo : ℝ) ≤ (I.hi : ℝ) := by rwa [div_le_div_iff_of_pos_right S_pos] at this
    exact_mod_cast le_trans (show (0 : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast h0) this
  constructor
  · exact le_trans (mem_ivAtanPt h0).1 (Real.arctan_mono hx.1)
  · exact le_trans (Real.arctan_mono hx.2) (mem_ivAtanPt hhi).2

end LinearIndependenceLog2Pi2.FixedPointCert
