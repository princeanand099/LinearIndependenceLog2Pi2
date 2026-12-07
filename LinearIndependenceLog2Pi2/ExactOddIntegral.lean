import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace LinearIndependenceLog2Pi2

open MeasureTheory intervalIntegral

/-!
# Exact Odd-Prime Density and Integral (Lemma 5.2)

This file defines the exact piecewise-linear odd-prime density `phiOdd` on `(0, 1]`
matching eq. (5.2) of the manuscript and proves Lemma 5.2:
`∫ x in (0 : ℝ)..1, phiOdd x = (I_odd_rat : ℝ)` and `(I_odd_rat : ℝ) < 0.359292624`.
-/

/-- `u_A(x) = 1 / x`. -/
noncomputable def uA (x : ℝ) : ℝ := 1 / x

/-- `u_B(x) = 1 / (8 x)`. -/
noncomputable def uB (x : ℝ) : ℝ := 1 / (8 * x)

/-- `u_C(x) = 5 / (8 x)`. -/
noncomputable def uC (x : ℝ) : ℝ := 5 / (8 * x)

/-- Integer part `q_A(x) = ⌊u_A(x)⌋`. -/
noncomputable def qA (x : ℝ) : ℤ := ⌊uA x⌋

/-- Integer part `q_B(x) = ⌊u_B(x)⌋`. -/
noncomputable def qB (x : ℝ) : ℤ := ⌊uB x⌋

/-- Integer part `q_C(x) = ⌊u_C(x)⌋`. -/
noncomputable def qC (x : ℝ) : ℤ := ⌊uC x⌋

/-- Fractional part `f_A(x) = u_A(x) - q_A(x)`. -/
noncomputable def fA (x : ℝ) : ℝ := uA x - (qA x : ℝ)

/-- Fractional part `f_B(x) = u_B(x) - q_B(x)`. -/
noncomputable def fB (x : ℝ) : ℝ := uB x - (qB x : ℝ)

/-- Fractional part `f_C(x) = u_C(x) - q_C(x)`. -/
noncomputable def fC (x : ℝ) : ℝ := uC x - (qC x : ℝ)

/-- `g(x) = q_A(x) - 2 q_B(x)`. -/
noncomputable def gOdd (x : ℝ) : ℤ := qA x - 2 * qB x

/-- `norm(x) = q_C(x)(q_C(x) - 1) + 2 q_C(x) f_C(x)`. -/
noncomputable def normOdd (x : ℝ) : ℝ :=
  (qC x : ℝ) * ((qC x : ℝ) - 1) + 2 * (qC x : ℝ) * fC x

/-- Residue-class interval length `ℓ_1(x) = min(f_A, 1 - f_B)`. -/
noncomputable def l1 (x : ℝ) : ℝ := min (fA x) (1 - fB x)

/-- Residue-class interval length `ℓ_2(x) = max(0, 1 - f_B - f_A)`. -/
noncomputable def l2 (x : ℝ) : ℝ := max 0 (1 - fB x - fA x)

/-- Residue-class interval length `ℓ_3(x) = max(0, f_A - (1 - f_B))`. -/
noncomputable def l3 (x : ℝ) : ℝ := max 0 (fA x - (1 - fB x))

/-- Residue-class interval length `ℓ_4(x) = 1 - max(f_A, 1 - f_B)`. -/
noncomputable def l4 (x : ℝ) : ℝ := 1 - max (fA x) (1 - fB x)

/-- Membership indicator for Family 1 (`-2 + 2j` for `0 ≤ j ≤ q - 1`, and `2q`). -/
def inFam1 (q v : ℤ) : Bool :=
  (v % 2 == 0 && decide (-2 ≤ v) && decide (v ≤ 2 * q - 4)) || v == 2 * q

/-- Membership indicator for Family 2 (`-1 + 2j` for `0 ≤ j ≤ q - 2`, and `2q - 1`). -/
def inFam2 (q v : ℤ) : Bool :=
  (v % 2 == 1 && decide (-1 ≤ v) && decide (v ≤ 2 * q - 5)) || v == 2 * q - 1

/-- Membership indicator for Family 3 (`2j` for `0 ≤ j ≤ q - 1`, and `2q + 2`). -/
def inFam3 (q v : ℤ) : Bool :=
  (v % 2 == 0 && decide (0 ≤ v) && decide (v ≤ 2 * q - 2)) || v == 2 * q + 2

/-- Membership indicator for Family 4 (`1 + 2j` for `0 ≤ j ≤ q - 2`, and `2q + 1`). -/
def inFam4 (q v : ℤ) : Bool :=
  (v % 2 == 1 && decide (1 ≤ v) && decide (v ≤ 2 * q - 3)) || v == 2 * q + 1

/-- Total weight assigned to integer marginal value `v` across all five families. -/
noncomputable def marginalWeight (x : ℝ) (v : ℤ) : ℝ :=
  (if inFam1 (qA x) v then l1 x else 0) +
  (if inFam2 (qA x) v then l2 x else 0) +
  (if inFam3 (qA x) v then l3 x else 0) +
  (if inFam4 (qA x) v then l4 x else 0) +
  (if v == gOdd x then uC x else 0)

/-- Sorted list of `(value, weight)` pairs for `v ∈ [-2, 2 q_A(x) + 2]`. -/
noncomputable def marginalList (x : ℝ) : List (ℤ × ℝ) :=
  (List.range (2 * (qA x).toNat + 5)).map fun (k : ℕ) =>
    ((k : ℤ) - 2, marginalWeight x ((k : ℤ) - 2))

/-- Greedy weighted sum of the `rem` smallest items in a sorted list of `(value, weight)` pairs. -/
def greedyFold : ℝ → List (ℤ × ℝ) → ℝ
  | _, [] => 0
  | rem, (v, w) :: rest =>
    let take := min rem w
    (v : ℝ) * take + greedyFold (rem - take) rest

/-- Greedy weighted sum `S(x)` of the `u_C(x)` smallest weighted marginals. -/
noncomputable def S_odd (x : ℝ) : ℝ :=
  greedyFold (uC x) (marginalList x)

/-- `λ(x) = x (S(x) - norm(x))`. -/
noncomputable def lambdaOdd (x : ℝ) : ℝ :=
  x * (S_odd x - normOdd x)

/-- Exact piecewise-linear odd-prime density `Φ_odd(x)` (eq. 5.2). -/
noncomputable def phiOdd (x : ℝ) : ℝ :=
  if x ≤ 1 / 32 then 5 / 4 else min (5 / 4) (-lambdaOdd x)

/-- Exact rational value of `I_odd = ∫_0^1 Φ_odd(x) dx`. -/
def I_odd_rat : ℚ :=
  26158685570440761934604905514539 / 72806074651135782083622816921600

theorem I_odd_rat_lt : (I_odd_rat : ℝ) < 0.359292624 := by
  unfold I_odd_rat
  norm_num

/-! ### Greedy-fold algebraic lemmas -/

private lemma greedyFold_zero :
    ∀ (items : List (ℤ × ℝ)), (∀ p ∈ items, 0 ≤ p.2) → greedyFold 0 items = 0
  | [], _ => rfl
  | (v, w) :: rest, h => by
    have hw : 0 ≤ w := h (v, w) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.2 := fun p hp => h p (by simp [hp])
    simp [greedyFold, min_eq_left hw, greedyFold_zero rest hrest]

private lemma greedyFold_append_of_le :
    ∀ (before after : List (ℤ × ℝ)) (rem : ℝ),
      (∀ p ∈ before, 0 ≤ p.2) →
      (before.map Prod.snd).sum ≤ rem →
      greedyFold rem (before ++ after) =
        (before.map (fun p => (p.1 : ℝ) * p.2)).sum +
          greedyFold (rem - (before.map Prod.snd).sum) after
  | [], after, rem, _, _ => by simp
  | (v, w) :: rest, after, rem, hpos, hle => by
    have hw : 0 ≤ w := hpos (v, w) (by simp)
    have hrest : ∀ p ∈ rest, 0 ≤ p.2 := fun p hp => hpos p (by simp [hp])
    have hsum_nonneg : 0 ≤ (rest.map Prod.snd).sum :=
      List.sum_nonneg (fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact hrest p hp)
    have hle' : w + (rest.map Prod.snd).sum ≤ rem := by simpa using hle
    have hw_le : w ≤ rem := by linarith
    have hrest_le : (rest.map Prod.snd).sum ≤ rem - w := by linarith
    simp only [List.cons_append, greedyFold, min_eq_right hw_le, List.map_cons, List.sum_cons]
    rw [greedyFold_append_of_le rest after (rem - w) hrest hrest_le]
    have hsub : rem - w - (rest.map Prod.snd).sum = rem - (w + (rest.map Prod.snd).sum) := by ring
    rw [hsub]
    ring

private lemma greedyFold_eq_of_split (rem : ℝ) (before after : List (ℤ × ℝ)) (v : ℤ) (w : ℝ)
    (hbefore : ∀ p ∈ before, 0 ≤ p.2)
    (hafter : ∀ p ∈ after, 0 ≤ p.2)
    (hlo : (before.map Prod.snd).sum ≤ rem)
    (hhi : rem ≤ (before.map Prod.snd).sum + w) :
    greedyFold rem (before ++ (v, w) :: after) =
      (before.map (fun p => (p.1 : ℝ) * p.2)).sum +
        (v : ℝ) * (rem - (before.map Prod.snd).sum) := by
  rw [greedyFold_append_of_le before ((v, w) :: after) rem hbefore hlo]
  simp only [greedyFold]
  have htake : min (rem - (before.map Prod.snd).sum) w = rem - (before.map Prod.snd).sum :=
    min_eq_left (by linarith)
  rw [htake, sub_self, greedyFold_zero after hafter, add_zero]

private lemma marginalWeight_nonneg (x : ℝ) (hx : 0 < x) (v : ℤ) :
    0 ≤ marginalWeight x v := by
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
  have huC : 0 ≤ uC x := by
    unfold uC
    positivity
  unfold marginalWeight
  have h1 : 0 ≤ if inFam1 (qA x) v then l1 x else 0 := by split_ifs <;> linarith
  have h2 : 0 ≤ if inFam2 (qA x) v then l2 x else 0 := by split_ifs <;> linarith
  have h3 : 0 ≤ if inFam3 (qA x) v then l3 x else 0 := by split_ifs <;> linarith
  have h4 : 0 ≤ if inFam4 (qA x) v then l4 x else 0 := by split_ifs <;> linarith
  have h5 : 0 ≤ if v == gOdd x then uC x else 0 := by split_ifs <;> linarith
  linarith

/-! ### Exact integer-scaled affine arithmetic in `u = 1/x` -/

private def addAff (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def subAff (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)
private def scaleAff (k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (k * p.1, k * p.2)

private noncomputable def evalAff8 (p : ℤ × ℤ) (u : ℝ) : ℝ :=
  ((p.1 : ℝ) * u + (p.2 : ℝ)) / 8

private lemma evalAff8_zero (u : ℝ) : evalAff8 (0, 0) u = 0 := by
  simp [evalAff8]

private lemma evalAff8_add (p q : ℤ × ℤ) (u : ℝ) :
    evalAff8 (addAff p q) u = evalAff8 p u + evalAff8 q u := by
  simp only [evalAff8, addAff, Int.cast_add]
  ring

private lemma evalAff8_sub (p q : ℤ × ℤ) (u : ℝ) :
    evalAff8 (subAff p q) u = evalAff8 p u - evalAff8 q u := by
  simp only [evalAff8, subAff, Int.cast_sub]
  ring

private lemma evalAff8_scale (k : ℤ) (p : ℤ × ℤ) (u : ℝ) :
    evalAff8 (scaleAff k p) u = (k : ℝ) * evalAff8 p u := by
  simp only [evalAff8, scaleAff, Int.cast_mul]
  ring

private def l1Aff8 (qA_n qB_n : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  if caseGe then (-1, 8 + 8 * (qB_n : ℤ)) else (8, -8 * (qA_n : ℤ))

private def l2Aff8 (qA_n qB_n : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  if caseGe then (0, 0) else (-9, 8 + 8 * (qA_n : ℤ) + 8 * (qB_n : ℤ))

private def l3Aff8 (qA_n qB_n : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  if caseGe then (9, -8 - 8 * (qA_n : ℤ) - 8 * (qB_n : ℤ)) else (0, 0)

private def l4Aff8 (qA_n qB_n : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  if caseGe then (-8, 8 + 8 * (qA_n : ℤ)) else (1, -8 * (qB_n : ℤ))

private def normAff8 (qC_n : ℕ) : ℤ × ℤ :=
  (10 * (qC_n : ℤ), -8 * (qC_n : ℤ) * (qC_n : ℤ) - 8 * (qC_n : ℤ))

private def weightAff8 (qA_n qB_n : ℕ) (caseGe : Bool) (v : ℤ) : ℤ × ℤ :=
  let q : ℤ := qA_n
  let g : ℤ := q - 2 * (qB_n : ℤ)
  addAff (if inFam1 q v then l1Aff8 qA_n qB_n caseGe else (0, 0))
    (addAff (if inFam2 q v then l2Aff8 qA_n qB_n caseGe else (0, 0))
      (addAff (if inFam3 q v then l3Aff8 qA_n qB_n caseGe else (0, 0))
        (addAff (if inFam4 q v then l4Aff8 qA_n qB_n caseGe else (0, 0))
          (if v == g then (5, 0) else (0, 0)))))

private def sumAff : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps => addAff p (sumAff ps)

private lemma evalAff8_sumAff (u : ℝ) :
    ∀ (ps : List (ℤ × ℤ)), evalAff8 (sumAff ps) u = (ps.map (fun p => evalAff8 p u)).sum
  | [] => by simp [sumAff, evalAff8_zero]
  | p :: ps => by
    simp only [sumAff, evalAff8_add, List.map_cons, List.sum_cons, evalAff8_sumAff u ps]

private def WBeforeAff8 (qA_n qB_n kCrit : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  sumAff ((List.range kCrit).map fun (k : ℕ) => weightAff8 qA_n qB_n caseGe ((k : ℤ) - 2))

private def SBeforeAff8 (qA_n qB_n kCrit : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  sumAff ((List.range kCrit).map fun (k : ℕ) =>
    let v : ℤ := (k : ℤ) - 2
    scaleAff v (weightAff8 qA_n qB_n caseGe v))

private def negLamAff8 (qA_n qB_n qC_n kCrit : ℕ) (caseGe : Bool) : ℤ × ℤ :=
  let wBef := WBeforeAff8 qA_n qB_n kCrit caseGe
  let sBef := SBeforeAff8 qA_n qB_n kCrit caseGe
  let vCrit : ℤ := (kCrit : ℤ) - 2
  let sTot := addAff sBef (scaleAff vCrit (subAff (5, 0) wBef))
  subAff (normAff8 qC_n) sTot

/-- Certificate data for a single affine subinterval `(aN/aD, bN/bD)` of `[1/32, 1]`. -/
private structure OddPiece where
  aN : ℕ
  aD : ℕ
  bN : ℕ
  bD : ℕ
  qA_n : ℕ
  qB_n : ℕ
  qC_n : ℕ
  caseGe : Bool
  kCrit : ℕ
  capped : Bool
  m8 : ℤ
  c8 : ℤ

private def OddPiece.aRat (p : OddPiece) : ℚ := (p.aN : ℚ) / (p.aD : ℚ)
private def OddPiece.bRat (p : OddPiece) : ℚ := (p.bN : ℚ) / (p.bD : ℚ)

private def OddPiece.integralRat (p : OddPiece) : ℚ :=
  (p.bRat - p.aRat) * ((p.m8 : ℚ) / 8 * (p.aRat + p.bRat) / 2 + (p.c8 : ℚ) / 8)

private def OddPiece.valid (p : OddPiece) : Bool :=
  let aN : ℤ := p.aN
  let aD : ℤ := p.aD
  let bN : ℤ := p.bN
  let bD : ℤ := p.bD
  let wBef := WBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe
  let wCrit := weightAff8 p.qA_n p.qB_n p.caseGe ((p.kCrit : ℤ) - 2)
  let dLo := subAff (5, 0) wBef
  let dHi := subAff (addAff wBef wCrit) (5, 0)
  let nl := negLamAff8 p.qA_n p.qB_n p.qC_n p.kCrit p.caseGe
  decide (0 < p.aN) &&
  decide (0 < p.aD) &&
  decide (0 < p.bN) &&
  decide (0 < p.bD) &&
  decide (p.aN * p.bD < p.bN * p.aD) &&
  decide (p.aD ≤ 32 * p.aN) &&
  decide (p.qA_n * p.bN ≤ p.bD) &&
  decide (p.aD ≤ (p.qA_n + 1) * p.aN) &&
  decide (8 * p.qB_n * p.bN ≤ p.bD) &&
  decide (p.aD ≤ 8 * (p.qB_n + 1) * p.aN) &&
  decide (8 * p.qC_n * p.bN ≤ 5 * p.bD) &&
  decide (5 * p.aD ≤ 8 * (p.qC_n + 1) * p.aN) &&
  (if p.caseGe then
     decide (8 * (p.qA_n + p.qB_n + 1) * p.bN ≤ 9 * p.bD)
   else
     decide (9 * p.aD ≤ 8 * (p.qA_n + p.qB_n + 1) * p.aN)) &&
  decide (p.kCrit < 2 * p.qA_n + 5) &&
  decide (0 ≤ dLo.1 * bD + dLo.2 * bN) &&
  decide (0 ≤ dLo.1 * aD + dLo.2 * aN) &&
  decide (0 ≤ dHi.1 * bD + dHi.2 * bN) &&
  decide (0 ≤ dHi.1 * aD + dHi.2 * aN) &&
  (if p.capped then
     decide (0 ≤ nl.2 * aN + (nl.1 - 10) * aD) &&
     decide (0 ≤ nl.2 * bN + (nl.1 - 10) * bD) &&
     (p.m8 == 0) && (p.c8 == 10)
   else
     decide (nl.2 * aN + (nl.1 - 10) * aD ≤ 0) &&
     decide (nl.2 * bN + (nl.1 - 10) * bD ≤ 0) &&
     (p.m8 == nl.2) && (p.c8 == nl.1))

private def isChained : List OddPiece → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => (p.bN == q.aN && p.bD == q.aD) && isChained (q :: rest)

private def validPartition (ps : List OddPiece) : Bool :=
  ps.all OddPiece.valid && isChained ps

/-! ### Soundness of the integer piece checker -/

private lemma affine_nonneg_on_Ioo {A B u lo hi : ℝ}
    (hlo : lo < u) (hhi : u < hi)
    (h1 : 0 ≤ A * lo + B) (h2 : 0 ≤ A * hi + B) :
    0 ≤ A * u + B := by
  have hdiff : 0 < hi - lo := by linarith
  have ht1 : 0 ≤ (hi - u) / (hi - lo) := by positivity
  have ht2 : 0 ≤ (u - lo) / (hi - lo) := by positivity
  have hcomb : A * u + B =
      ((hi - u) / (hi - lo)) * (A * lo + B) + ((u - lo) / (hi - lo)) * (A * hi + B) := by
    field_simp
    ring
  rw [hcomb]
  nlinarith

private lemma affine_nonpos_on_Ioo {A B u lo hi : ℝ}
    (hlo : lo < u) (hhi : u < hi)
    (h1 : A * lo + B ≤ 0) (h2 : A * hi + B ≤ 0) :
    A * u + B ≤ 0 := by
  have := affine_nonneg_on_Ioo (A := -A) (B := -B) hlo hhi (by linarith) (by linarith)
  linarith

private lemma OddPiece.phiOdd_eq_on_Ioo (p : OddPiece) (hv : p.valid = true)
    {x : ℝ} (hx : x ∈ Set.Ioo (p.aRat : ℝ) (p.bRat : ℝ)) :
    phiOdd x = ((p.m8 : ℝ) / 8) * x + ((p.c8 : ℝ) / 8) := by
  simp only [OddPiece.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haN, haD⟩, hbN⟩, hbD⟩, hab⟩, h32⟩, hqAlo⟩, hqAhi⟩,
    hqBlo⟩, hqBhi⟩, hqClo⟩, hqChi⟩, hcase⟩, hkCrit⟩, hdLoB⟩, hdLoA⟩, hdHiB⟩, hdHiA⟩, hcap⟩
  have haN_r : (0 : ℝ) < p.aN := by exact_mod_cast haN
  have haD_r : (0 : ℝ) < p.aD := by exact_mod_cast haD
  have hbN_r : (0 : ℝ) < p.bN := by exact_mod_cast hbN
  have hbD_r : (0 : ℝ) < p.bD := by exact_mod_cast hbD
  have ha_eq : (p.aRat : ℝ) = (p.aN : ℝ) / (p.aD : ℝ) := by simp [OddPiece.aRat]
  have hb_eq : (p.bRat : ℝ) = (p.bN : ℝ) / (p.bD : ℝ) := by simp [OddPiece.bRat]
  have hx_lo : (p.aN : ℝ) / (p.aD : ℝ) < x := by rw [← ha_eq]; exact hx.1
  have hx_hi : x < (p.bN : ℝ) / (p.bD : ℝ) := by rw [← hb_eq]; exact hx.2
  have hx_pos : 0 < x := lt_trans (div_pos haN_r haD_r) hx_lo
  have h1_32 : (1 : ℝ) / 32 < x := by
    have h32_r : (p.aD : ℝ) ≤ 32 * (p.aN : ℝ) := by exact_mod_cast h32
    have : (1 : ℝ) / 32 ≤ (p.aN : ℝ) / (p.aD : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) haD_r]
      linarith
    linarith
  set u : ℝ := 1 / x with hu_def
  have hu_lo : (p.bD : ℝ) / (p.bN : ℝ) < u := by
    rw [hu_def, div_lt_div_iff₀ hbN_r hx_pos]
    have := (lt_div_iff₀ hbD_r).mp hx_hi
    linarith
  have hu_hi : u < (p.aD : ℝ) / (p.aN : ℝ) := by
    rw [hu_def, div_lt_div_iff₀ hx_pos haN_r]
    have := (div_lt_iff₀ haD_r).mp hx_lo
    linarith
  -- Floor equalities qA, qB, qC
  have hqA_eq : qA x = (p.qA_n : ℤ) := by
    unfold qA uA
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : (p.qA_n : ℝ) * (p.bN : ℝ) ≤ (p.bD : ℝ) := by exact_mod_cast hqAlo
      have h2 : (p.qA_n : ℝ) ≤ (p.bD : ℝ) / (p.bN : ℝ) := (le_div_iff₀ hbN_r).mpr h1
      simpa [hu_def] using le_of_lt (lt_of_le_of_lt h2 hu_lo)
    · have h1 : (p.aD : ℝ) ≤ ((p.qA_n : ℝ) + 1) * (p.aN : ℝ) := by exact_mod_cast hqAhi
      have h2 : (p.aD : ℝ) / (p.aN : ℝ) ≤ (p.qA_n : ℝ) + 1 := (div_le_iff₀ haN_r).mpr h1
      simpa [hu_def] using lt_of_lt_of_le hu_hi h2
  have hqB_eq : qB x = (p.qB_n : ℤ) := by
    unfold qB uB
    rw [Int.floor_eq_iff]
    have huB : 1 / (8 * x) = u / 8 := by rw [hu_def]; ring
    rw [huB]
    constructor
    · have h1 : 8 * (p.qB_n : ℝ) * (p.bN : ℝ) ≤ (p.bD : ℝ) := by exact_mod_cast hqBlo
      have h2 : (p.qB_n : ℝ) ≤ (p.bD : ℝ) / (p.bN : ℝ) / 8 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), le_div_iff₀ hbN_r]; linarith
      exact le_of_lt (lt_of_le_of_lt h2 (by linarith))
    · have h1 : (p.aD : ℝ) ≤ 8 * ((p.qB_n : ℝ) + 1) * (p.aN : ℝ) := by exact_mod_cast hqBhi
      have h2 : (p.aD : ℝ) / (p.aN : ℝ) / 8 ≤ (p.qB_n : ℝ) + 1 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8), div_le_iff₀ haN_r]; linarith
      exact lt_of_lt_of_le (by linarith) h2
  have hqC_eq : qC x = (p.qC_n : ℤ) := by
    unfold qC uC
    rw [Int.floor_eq_iff]
    have huC : 5 / (8 * x) = 5 * u / 8 := by rw [hu_def]; ring
    rw [huC]
    constructor
    · have h1 : 8 * (p.qC_n : ℝ) * (p.bN : ℝ) ≤ 5 * (p.bD : ℝ) := by exact_mod_cast hqClo
      have h2 : (p.qC_n : ℝ) ≤ 5 * ((p.bD : ℝ) / (p.bN : ℝ)) / 8 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
        have : 8 * (p.qC_n : ℝ) ≤ 5 * (p.bD : ℝ) / (p.bN : ℝ) := by
          rw [le_div_iff₀ hbN_r]; linarith
        linarith [mul_div_assoc (5 : ℝ) (p.bD : ℝ) (p.bN : ℝ)]
      exact le_of_lt (lt_of_le_of_lt h2 (by linarith))
    · have h1 : 5 * (p.aD : ℝ) ≤ 8 * ((p.qC_n : ℝ) + 1) * (p.aN : ℝ) := by exact_mod_cast hqChi
      have h2 : 5 * ((p.aD : ℝ) / (p.aN : ℝ)) / 8 ≤ (p.qC_n : ℝ) + 1 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
        have : 5 * (p.aD : ℝ) / (p.aN : ℝ) ≤ 8 * ((p.qC_n : ℝ) + 1) := by
          rw [div_le_iff₀ haN_r]; linarith
        linarith [mul_div_assoc (5 : ℝ) (p.aD : ℝ) (p.aN : ℝ)]
      exact lt_of_lt_of_le (by linarith) h2
  have hg_eq : gOdd x = (p.qA_n : ℤ) - 2 * (p.qB_n : ℤ) := by
    unfold gOdd; rw [hqA_eq, hqB_eq]
  have hfA_eq : fA x = u - (p.qA_n : ℝ) := by
    unfold fA uA; rw [hqA_eq, Int.cast_natCast, hu_def]
  have hfB_eq : fB x = u / 8 - (p.qB_n : ℝ) := by
    unfold fB uB; rw [hqB_eq, Int.cast_natCast, hu_def]; ring
  have hfC_eq : fC x = 5 * u / 8 - (p.qC_n : ℝ) := by
    unfold fC uC; rw [hqC_eq, Int.cast_natCast, hu_def]; ring
  have huC_eq : uC x = evalAff8 (5, 0) u := by
    unfold uC evalAff8; rw [hu_def]; ring
  have hnorm_eq : normOdd x = evalAff8 (normAff8 p.qC_n) u := by
    unfold normOdd evalAff8 normAff8
    rw [hqC_eq, hfC_eq]
    push_cast
    ring
  -- Check l1..l4 equal their affine expressions
  have hl_eqs :
      l1 x = evalAff8 (l1Aff8 p.qA_n p.qB_n p.caseGe) u ∧
      l2 x = evalAff8 (l2Aff8 p.qA_n p.qB_n p.caseGe) u ∧
      l3 x = evalAff8 (l3Aff8 p.qA_n p.qB_n p.caseGe) u ∧
      l4 x = evalAff8 (l4Aff8 p.qA_n p.qB_n p.caseGe) u := by
    cases hcg : p.caseGe
    · -- caseGe = false: fA + fB ≤ 1
      simp only [hcg, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcase
      have h9 : 9 * (p.aD : ℝ) ≤ 8 * ((p.qA_n : ℝ) + (p.qB_n : ℝ) + 1) * (p.aN : ℝ) := by
        exact_mod_cast hcase
      have hsum : fA x + fB x ≤ 1 := by
        rw [hfA_eq, hfB_eq]
        have hu9 : 9 * u ≤ 8 * ((p.qA_n : ℝ) + (p.qB_n : ℝ) + 1) := by
          have : 9 * ((p.aD : ℝ) / (p.aN : ℝ)) ≤ 8 * ((p.qA_n : ℝ) + (p.qB_n : ℝ) + 1) := by
            rw [← mul_div_assoc, div_le_iff₀ haN_r]; linarith
          linarith
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [l1, l1Aff8, evalAff8, Bool.false_eq_true, ↓reduceIte]
        rw [min_eq_left (by linarith), hfA_eq]; push_cast; ring
      · simp only [l2, l2Aff8, evalAff8, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_right (by linarith), hfA_eq, hfB_eq]; push_cast; ring
      · simp only [l3, l3Aff8, evalAff8, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_left (by linarith)]; norm_num
      · simp only [l4, l4Aff8, evalAff8, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_right (by linarith), hfB_eq]; push_cast; ring
    · -- caseGe = true: 1 ≤ fA + fB
      simp only [hcg, ↓reduceIte, decide_eq_true_eq] at hcase
      have h9 : 8 * ((p.qA_n : ℝ) + (p.qB_n : ℝ) + 1) * (p.bN : ℝ) ≤ 9 * (p.bD : ℝ) := by
        exact_mod_cast hcase
      have hsum : 1 ≤ fA x + fB x := by
        rw [hfA_eq, hfB_eq]
        have hu9 : 8 * ((p.qA_n : ℝ) + (p.qB_n : ℝ) + 1) ≤ 9 * u := by
          have : 8 * ((p.qA_n : ℝ) + (p.qB_n : ℝ) + 1) ≤ 9 * ((p.bD : ℝ) / (p.bN : ℝ)) := by
            rw [← mul_div_assoc, le_div_iff₀ hbN_r]; linarith
          linarith
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [l1, l1Aff8, evalAff8, ↓reduceIte]
        rw [min_eq_right (by linarith), hfB_eq]; push_cast; ring
      · simp only [l2, l2Aff8, evalAff8, ↓reduceIte]
        rw [max_eq_left (by linarith)]; norm_num
      · simp only [l3, l3Aff8, evalAff8, ↓reduceIte]
        rw [max_eq_right (by linarith), hfA_eq, hfB_eq]; push_cast; ring
      · simp only [l4, l4Aff8, evalAff8, ↓reduceIte]
        rw [max_eq_left (by linarith), hfA_eq]; push_cast; ring
  have hw_eq : ∀ v : ℤ, marginalWeight x v = evalAff8 (weightAff8 p.qA_n p.qB_n p.caseGe v) u := by
    intro v
    unfold marginalWeight weightAff8
    rw [hqA_eq, hg_eq, evalAff8_add, evalAff8_add, evalAff8_add, evalAff8_add]
    rcases hl_eqs with ⟨hl1, hl2, hl3, hl4⟩
    have h1 : (if inFam1 (p.qA_n : ℤ) v then l1 x else 0) =
        evalAff8 (if inFam1 (p.qA_n : ℤ) v then l1Aff8 p.qA_n p.qB_n p.caseGe else (0, 0)) u := by
      split_ifs <;> simp [hl1, evalAff8_zero]
    have h2 : (if inFam2 (p.qA_n : ℤ) v then l2 x else 0) =
        evalAff8 (if inFam2 (p.qA_n : ℤ) v then l2Aff8 p.qA_n p.qB_n p.caseGe else (0, 0)) u := by
      split_ifs <;> simp [hl2, evalAff8_zero]
    have h3 : (if inFam3 (p.qA_n : ℤ) v then l3 x else 0) =
        evalAff8 (if inFam3 (p.qA_n : ℤ) v then l3Aff8 p.qA_n p.qB_n p.caseGe else (0, 0)) u := by
      split_ifs <;> simp [hl3, evalAff8_zero]
    have h4 : (if inFam4 (p.qA_n : ℤ) v then l4 x else 0) =
        evalAff8 (if inFam4 (p.qA_n : ℤ) v then l4Aff8 p.qA_n p.qB_n p.caseGe else (0, 0)) u := by
      split_ifs <;> simp [hl4, evalAff8_zero]
    have h5 : (if v == (p.qA_n : ℤ) - 2 * (p.qB_n : ℤ) then uC x else 0) =
        evalAff8 (if v == (p.qA_n : ℤ) - 2 * (p.qB_n : ℤ) then (5, 0) else (0, 0)) u := by
      split_ifs <;> simp [huC_eq, evalAff8_zero]
    rw [h1, h2, h3, h4, h5]; ring
  -- Split marginalList at kCrit
  have htoNat : (qA x).toNat = p.qA_n := by rw [hqA_eq]; exact Int.toNat_natCast p.qA_n
  set N := 2 * p.qA_n + 5
  have hml_eq : marginalList x =
      (List.range N).map (fun (k : ℕ) => ((k : ℤ) - 2, marginalWeight x ((k : ℤ) - 2))) := by
    unfold marginalList; rw [htoNat]
  have hrange_split : List.range N =
      List.range p.kCrit ++ p.kCrit :: (List.range (N - p.kCrit - 1)).map (· + (p.kCrit + 1)) := by
    have h1 : N = p.kCrit + (1 + (N - p.kCrit - 1)) := by omega
    conv_lhs => rw [h1]
    rw [List.range_add, List.range_add]
    simp [List.range_one, Nat.add_comm]
  set before := (List.range p.kCrit).map (fun (k : ℕ) => ((k : ℤ) - 2, marginalWeight x ((k : ℤ) - 2)))
  set after := ((List.range (N - p.kCrit - 1)).map (· + (p.kCrit + 1))).map
    (fun (k : ℕ) => ((k : ℤ) - 2, marginalWeight x ((k : ℤ) - 2)))
  have hml_split : marginalList x =
      before ++ (((p.kCrit : ℤ) - 2), marginalWeight x ((p.kCrit : ℤ) - 2)) :: after := by
    rw [hml_eq, hrange_split, List.map_append, List.map_cons]
  have hbefore_nn : ∀ q ∈ before, 0 ≤ q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
    exact marginalWeight_nonneg x hx_pos _
  have hafter_nn : ∀ q ∈ after, 0 ≤ q.2 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
    exact marginalWeight_nonneg x hx_pos _
  have hWbef_eq : (before.map Prod.snd).sum = evalAff8 (WBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe) u := by
    rw [WBeforeAff8, evalAff8_sumAff]
    simp only [before, List.map_map, Function.comp_def, hw_eq]
  have hSbef_eq : (before.map (fun q => (q.1 : ℝ) * q.2)).sum =
      evalAff8 (SBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe) u := by
    rw [SBeforeAff8, evalAff8_sumAff]
    simp only [before, List.map_map, Function.comp_def, hw_eq, evalAff8_scale]
  -- Verify greedy bounds at u ∈ (bD/bN, aD/aN)
  set dLo := subAff (5, 0) (WBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe)
  set dHi := subAff (addAff (WBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe)
    (weightAff8 p.qA_n p.qB_n p.caseGe ((p.kCrit : ℤ) - 2))) (5, 0)
  have hdLo_nn : 0 ≤ evalAff8 dLo u := by
    unfold evalAff8
    have h1 : 0 ≤ (dLo.1 : ℝ) * ((p.bD : ℝ) / (p.bN : ℝ)) + (dLo.2 : ℝ) := by
      have hi : (0 : ℝ) ≤ (dLo.1 : ℝ) * (p.bD : ℝ) + (dLo.2 : ℝ) * (p.bN : ℝ) := by
        exact_mod_cast hdLoB
      have : (dLo.1 : ℝ) * ((p.bD : ℝ) / (p.bN : ℝ)) + (dLo.2 : ℝ) =
          ((dLo.1 : ℝ) * (p.bD : ℝ) + (dLo.2 : ℝ) * (p.bN : ℝ)) / (p.bN : ℝ) := by
        field_simp
      rw [this]; exact div_nonneg hi (le_of_lt hbN_r)
    have h2 : 0 ≤ (dLo.1 : ℝ) * ((p.aD : ℝ) / (p.aN : ℝ)) + (dLo.2 : ℝ) := by
      have hi : (0 : ℝ) ≤ (dLo.1 : ℝ) * (p.aD : ℝ) + (dLo.2 : ℝ) * (p.aN : ℝ) := by
        exact_mod_cast hdLoA
      have : (dLo.1 : ℝ) * ((p.aD : ℝ) / (p.aN : ℝ)) + (dLo.2 : ℝ) =
          ((dLo.1 : ℝ) * (p.aD : ℝ) + (dLo.2 : ℝ) * (p.aN : ℝ)) / (p.aN : ℝ) := by
        field_simp
      rw [this]; exact div_nonneg hi (le_of_lt haN_r)
    have hnum := affine_nonneg_on_Ioo hu_lo hu_hi h1 h2
    linarith
  have hdHi_nn : 0 ≤ evalAff8 dHi u := by
    unfold evalAff8
    have h1 : 0 ≤ (dHi.1 : ℝ) * ((p.bD : ℝ) / (p.bN : ℝ)) + (dHi.2 : ℝ) := by
      have hi : (0 : ℝ) ≤ (dHi.1 : ℝ) * (p.bD : ℝ) + (dHi.2 : ℝ) * (p.bN : ℝ) := by
        exact_mod_cast hdHiB
      have : (dHi.1 : ℝ) * ((p.bD : ℝ) / (p.bN : ℝ)) + (dHi.2 : ℝ) =
          ((dHi.1 : ℝ) * (p.bD : ℝ) + (dHi.2 : ℝ) * (p.bN : ℝ)) / (p.bN : ℝ) := by
        field_simp
      rw [this]; exact div_nonneg hi (le_of_lt hbN_r)
    have h2 : 0 ≤ (dHi.1 : ℝ) * ((p.aD : ℝ) / (p.aN : ℝ)) + (dHi.2 : ℝ) := by
      have hi : (0 : ℝ) ≤ (dHi.1 : ℝ) * (p.aD : ℝ) + (dHi.2 : ℝ) * (p.aN : ℝ) := by
        exact_mod_cast hdHiA
      have : (dHi.1 : ℝ) * ((p.aD : ℝ) / (p.aN : ℝ)) + (dHi.2 : ℝ) =
          ((dHi.1 : ℝ) * (p.aD : ℝ) + (dHi.2 : ℝ) * (p.aN : ℝ)) / (p.aN : ℝ) := by
        field_simp
      rw [this]; exact div_nonneg hi (le_of_lt haN_r)
    have hnum := affine_nonneg_on_Ioo hu_lo hu_hi h1 h2
    linarith
  have hlo_greedy : (before.map Prod.snd).sum ≤ uC x := by
    rw [hWbef_eq, huC_eq]
    have : evalAff8 dLo u = evalAff8 (5, 0) u - evalAff8 (WBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe) u :=
      evalAff8_sub _ _ _
    linarith
  have hhi_greedy : uC x ≤ (before.map Prod.snd).sum + marginalWeight x ((p.kCrit : ℤ) - 2) := by
    rw [hWbef_eq, huC_eq, hw_eq]
    have : evalAff8 dHi u =
        (evalAff8 (WBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe) u +
          evalAff8 (weightAff8 p.qA_n p.qB_n p.caseGe ((p.kCrit : ℤ) - 2)) u) -
        evalAff8 (5, 0) u := by
      rw [evalAff8_sub, evalAff8_add]
    linarith
  have hS_eq : S_odd x =
      evalAff8 (addAff (SBeforeAff8 p.qA_n p.qB_n p.kCrit p.caseGe)
        (scaleAff ((p.kCrit : ℤ) - 2) dLo)) u := by
    unfold S_odd
    rw [hml_split, greedyFold_eq_of_split (uC x) before after ((p.kCrit : ℤ) - 2)
      (marginalWeight x ((p.kCrit : ℤ) - 2)) hbefore_nn hafter_nn hlo_greedy hhi_greedy]
    rw [hSbef_eq, hWbef_eq, huC_eq, evalAff8_add, evalAff8_scale, evalAff8_sub]
  set nl := negLamAff8 p.qA_n p.qB_n p.qC_n p.kCrit p.caseGe
  have hnegLam_eq : -lambdaOdd x = ((nl.2 : ℝ) / 8) * x + ((nl.1 : ℝ) / 8) := by
    unfold lambdaOdd
    have hdiff : normOdd x - S_odd x = evalAff8 nl u := by
      rw [hnorm_eq, hS_eq, ← evalAff8_sub]; rfl
    have : -(x * (S_odd x - normOdd x)) = x * (normOdd x - S_odd x) := by ring
    rw [this, hdiff, evalAff8, hu_def]
    field_simp [ne_of_gt hx_pos]
    ring
  -- Finally apply phiOdd and capped check
  unfold phiOdd
  rw [if_neg (not_le.mpr h1_32), hnegLam_eq]
  cases hcp : p.capped
  · simp only [hcp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hcap
    rcases hcap with ⟨⟨⟨hcA, hcB⟩, hm8⟩, hc8⟩
    have hA : (nl.2 : ℝ) * ((p.aN : ℝ) / (p.aD : ℝ)) + ((nl.1 : ℝ) - 10) ≤ 0 := by
      have hi : (nl.2 : ℝ) * (p.aN : ℝ) + ((nl.1 : ℝ) - 10) * (p.aD : ℝ) ≤ 0 := by exact_mod_cast hcA
      have : (nl.2 : ℝ) * ((p.aN : ℝ) / (p.aD : ℝ)) + ((nl.1 : ℝ) - 10) =
          ((nl.2 : ℝ) * (p.aN : ℝ) + ((nl.1 : ℝ) - 10) * (p.aD : ℝ)) / (p.aD : ℝ) := by
        field_simp
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg hi (le_of_lt haD_r)
    have hB : (nl.2 : ℝ) * ((p.bN : ℝ) / (p.bD : ℝ)) + ((nl.1 : ℝ) - 10) ≤ 0 := by
      have hi : (nl.2 : ℝ) * (p.bN : ℝ) + ((nl.1 : ℝ) - 10) * (p.bD : ℝ) ≤ 0 := by exact_mod_cast hcB
      have : (nl.2 : ℝ) * ((p.bN : ℝ) / (p.bD : ℝ)) + ((nl.1 : ℝ) - 10) =
          ((nl.2 : ℝ) * (p.bN : ℝ) + ((nl.1 : ℝ) - 10) * (p.bD : ℝ)) / (p.bD : ℝ) := by
        field_simp
      rw [this]; exact div_nonpos_of_nonpos_of_nonneg hi (le_of_lt hbD_r)
    have hle10 := affine_nonpos_on_Ioo hx_lo hx_hi hA hB
    rw [min_eq_right (by linarith), hm8, hc8]
  · simp only [hcp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcap
    rcases hcap with ⟨⟨⟨hcA, hcB⟩, hm8⟩, hc8⟩
    have hA : 0 ≤ (nl.2 : ℝ) * ((p.aN : ℝ) / (p.aD : ℝ)) + ((nl.1 : ℝ) - 10) := by
      have hi : (0 : ℝ) ≤ (nl.2 : ℝ) * (p.aN : ℝ) + ((nl.1 : ℝ) - 10) * (p.aD : ℝ) := by exact_mod_cast hcA
      have : (nl.2 : ℝ) * ((p.aN : ℝ) / (p.aD : ℝ)) + ((nl.1 : ℝ) - 10) =
          ((nl.2 : ℝ) * (p.aN : ℝ) + ((nl.1 : ℝ) - 10) * (p.aD : ℝ)) / (p.aD : ℝ) := by
        field_simp
      rw [this]; exact div_nonneg hi (le_of_lt haD_r)
    have hB : 0 ≤ (nl.2 : ℝ) * ((p.bN : ℝ) / (p.bD : ℝ)) + ((nl.1 : ℝ) - 10) := by
      have hi : (0 : ℝ) ≤ (nl.2 : ℝ) * (p.bN : ℝ) + ((nl.1 : ℝ) - 10) * (p.bD : ℝ) := by exact_mod_cast hcB
      have : (nl.2 : ℝ) * ((p.bN : ℝ) / (p.bD : ℝ)) + ((nl.1 : ℝ) - 10) =
          ((nl.2 : ℝ) * (p.bN : ℝ) + ((nl.1 : ℝ) - 10) * (p.bD : ℝ)) / (p.bD : ℝ) := by
        field_simp
      rw [this]; exact div_nonneg hi (le_of_lt hbD_r)
    have hge10 := affine_nonneg_on_Ioo hx_lo hx_hi hA hB
    rw [min_eq_left (by linarith), hm8, hc8]
    norm_num

/-! ### Piecewise-affine integration lemmas -/

private lemma ae_uIoc_eq_of_eq_on_Ioo {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → f x = g x := by
  have hne : ∀ᵐ x ∂volume, x ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hxb hx
  rw [Set.uIoc_of_le (le_of_lt hab)] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma intervalIntegrable_affine (a b m c : ℝ) :
    IntervalIntegrable (fun x => m * x + c) volume a b := by
  exact (Continuous.intervalIntegrable (by fun_prop) a b)

private lemma integral_affine (a b m c : ℝ) :
    ∫ x in a..b, (m * x + c) = (b - a) * (m * (a + b) / 2 + c) := by
  have h1 : IntervalIntegrable (fun x => m * x) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have h2 : IntervalIntegrable (fun _ => c) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma OddPiece.aRat_lt_bRat (p : OddPiece) (hv : p.valid = true) :
    (p.aRat : ℝ) < (p.bRat : ℝ) := by
  simp only [OddPiece.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, haD⟩, _⟩, hbD⟩, hab⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have haD_r : (0 : ℝ) < p.aD := by exact_mod_cast haD
  have hbD_r : (0 : ℝ) < p.bD := by exact_mod_cast hbD
  have hab_r : (p.aN : ℝ) * (p.bD : ℝ) < (p.bN : ℝ) * (p.aD : ℝ) := by exact_mod_cast hab
  simp only [OddPiece.aRat, OddPiece.bRat, Rat.cast_div, Rat.cast_natCast]
  rwa [div_lt_div_iff₀ haD_r hbD_r]

private lemma OddPiece.integrable_and_integral (p : OddPiece) (hv : p.valid = true) :
    IntervalIntegrable phiOdd volume (p.aRat : ℝ) (p.bRat : ℝ) ∧
    ∫ x in (p.aRat : ℝ)..(p.bRat : ℝ), phiOdd x = (p.integralRat : ℝ) := by
  have hab := p.aRat_lt_bRat hv
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (p.aRat : ℝ) (p.bRat : ℝ) →
      phiOdd x = ((p.m8 : ℝ) / 8) * x + ((p.c8 : ℝ) / 8) :=
    ae_uIoc_eq_of_eq_on_Ioo hab (fun x hx => p.phiOdd_eq_on_Ioo hv hx)
  have hint_aff := intervalIntegrable_affine (p.aRat : ℝ) (p.bRat : ℝ) ((p.m8 : ℝ) / 8) ((p.c8 : ℝ) / 8)
  have hint_phi : IntervalIntegrable phiOdd volume (p.aRat : ℝ) (p.bRat : ℝ) := by
    refine hint_aff.congr_ae ?_
    change ∀ᵐ x ∂volume.restrict _, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with x hx hmem
    exact (hx hmem).symm
  refine ⟨hint_phi, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, integral_affine]
  simp [OddPiece.integralRat]

private def firstARat : List OddPiece → ℚ
  | [] => 0
  | p :: _ => p.aRat

private def lastBRat : List OddPiece → ℚ
  | [] => 0
  | [p] => p.bRat
  | _ :: q :: rest => lastBRat (q :: rest)

private lemma pieces_integrable_and_integral :
    ∀ (ps : List OddPiece) (a b : ℚ),
      ps ≠ [] →
      ps.all OddPiece.valid = true →
      isChained ps = true →
      firstARat ps = a →
      lastBRat ps = b →
      IntervalIntegrable phiOdd volume (a : ℝ) (b : ℝ) ∧
      ∫ x in (a : ℝ)..(b : ℝ), phiOdd x = ((ps.map OddPiece.integralRat).sum : ℚ)
  | [], _, _, hne, _, _, _, _ => absurd rfl hne
  | [p], a, b, _, hval, _, ha, hb => by
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hval
    simp only [firstARat, lastBRat] at ha hb
    subst ha hb
    simpa using p.integrable_and_integral hval
  | p :: q :: rest, a, b, _, hval, hch, ha, hb => by
    rw [List.all_cons, Bool.and_eq_true] at hval
    simp only [isChained, Bool.and_eq_true, beq_iff_eq] at hch
    simp only [firstARat, lastBRat] at ha hb
    have hmid : p.bRat = q.aRat := by
      simp [OddPiece.aRat, OddPiece.bRat, hch.1.1, hch.1.2]
    have hp := p.integrable_and_integral hval.1
    have hrest := pieces_integrable_and_integral (q :: rest) q.aRat b
      (List.cons_ne_nil _ _) hval.2 hch.2 rfl hb
    subst ha
    rw [hmid] at hp
    refine ⟨hp.1.trans hrest.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hp.1 hrest.1, hp.2, hrest.2]
    simp

/-! ### Exact 87-piece partition of `[1/32, 1]` -/

private def oddPieces : List OddPiece :=
[
  ⟨1, 32, 11, 346, 31, 3, 19, true, 27, true, 0, 10⟩,
  ⟨11, 346, 9, 280, 31, 3, 19, true, 27, false, -4152, 142⟩,
  ⟨9, 280, 1, 31, 31, 3, 19, false, 27, false, -4432, 151⟩,
  ⟨1, 31, 5, 152, 30, 3, 19, true, 26, true, 0, 10⟩,
  ⟨5, 152, 15, 454, 30, 3, 18, true, 26, true, 0, 10⟩,
  ⟨15, 454, 9, 272, 30, 3, 18, true, 26, false, -3632, 130⟩,
  ⟨9, 272, 1, 30, 30, 3, 18, false, 26, false, -3904, 139⟩,
  ⟨1, 30, 3, 88, 29, 3, 18, true, 25, true, 0, 10⟩,
  ⟨3, 88, 135, 3928, 29, 3, 18, false, 25, true, 0, 10⟩,
  ⟨135, 3928, 1, 29, 29, 3, 18, false, 25, false, -3928, 145⟩,
  ⟨1, 29, 5, 144, 28, 3, 18, true, 24, true, 0, 10⟩,
  ⟨5, 144, 9, 256, 28, 3, 17, true, 24, true, 0, 10⟩,
  ⟨9, 256, 1, 28, 28, 3, 17, false, 24, true, 0, 10⟩,
  ⟨1, 28, 9, 248, 27, 3, 17, true, 23, true, 0, 10⟩,
  ⟨9, 248, 5, 136, 27, 3, 17, false, 23, true, 0, 10⟩,
  ⟨5, 136, 1, 27, 27, 3, 16, false, 23, true, 0, 10⟩,
  ⟨1, 27, 3, 80, 26, 3, 16, true, 22, true, 0, 10⟩,
  ⟨3, 80, 1, 26, 26, 3, 16, false, 22, true, 0, 10⟩,
  ⟨1, 26, 9, 232, 25, 3, 16, true, 21, true, 0, 10⟩,
  ⟨9, 232, 5, 128, 25, 3, 16, false, 21, true, 0, 10⟩,
  ⟨5, 128, 1, 25, 25, 3, 15, false, 21, true, 0, 10⟩,
  ⟨1, 25, 9, 224, 24, 3, 15, true, 20, true, 0, 10⟩,
  ⟨9, 224, 1, 24, 24, 3, 15, false, 20, true, 0, 10⟩,
  ⟨1, 24, 9, 208, 23, 2, 14, true, 21, false, -2296, 104⟩,
  ⟨9, 208, 1, 23, 23, 2, 14, false, 21, false, -2504, 113⟩,
  ⟨1, 23, 5, 112, 22, 2, 14, true, 20, false, -2136, 102⟩,
  ⟨5, 112, 9, 200, 22, 2, 13, true, 20, false, -1912, 92⟩,
  ⟨9, 200, 1, 22, 22, 2, 13, false, 20, false, -2112, 101⟩,
  ⟨1, 22, 3, 64, 21, 2, 13, true, 19, false, -1936, 98⟩,
  ⟨3, 64, 1, 21, 21, 2, 13, false, 19, false, -2128, 107⟩,
  ⟨1, 21, 43, 896, 20, 2, 13, true, 18, true, 0, 10⟩,
  ⟨43, 896, 5, 104, 20, 2, 13, true, 18, false, -1792, 96⟩,
  ⟨5, 104, 9, 184, 20, 2, 12, true, 18, false, -1584, 86⟩,
  ⟨9, 184, 1, 20, 20, 2, 12, false, 18, false, -1768, 95⟩,
  ⟨1, 20, 41, 804, 19, 2, 12, true, 17, true, 0, 10⟩,
  ⟨41, 804, 9, 176, 19, 2, 12, true, 17, false, -1608, 92⟩,
  ⟨9, 176, 5, 96, 19, 2, 12, false, 17, false, -1784, 101⟩,
  ⟨5, 96, 1, 19, 19, 2, 11, false, 17, false, -1592, 91⟩,
  ⟨1, 19, 3, 56, 18, 2, 11, true, 16, true, 0, 10⟩,
  ⟨3, 56, 79, 1456, 18, 2, 11, false, 16, true, 0, 10⟩,
  ⟨79, 1456, 1, 18, 18, 2, 11, false, 16, false, -1456, 89⟩,
  ⟨1, 18, 9, 160, 17, 2, 11, true, 15, true, 0, 10⟩,
  ⟨9, 160, 5, 88, 17, 2, 11, false, 15, true, 0, 10⟩,
  ⟨5, 88, 25, 432, 17, 2, 10, false, 15, true, 0, 10⟩,
  ⟨25, 432, 1, 17, 17, 2, 10, false, 15, false, -1296, 85⟩,
  ⟨1, 17, 9, 152, 16, 2, 10, true, 14, true, 0, 10⟩,
  ⟨9, 152, 73, 1176, 16, 2, 10, false, 14, true, 0, 10⟩,
  ⟨73, 1176, 1, 16, 16, 2, 10, false, 14, false, -1176, 83⟩,
  ⟨1, 16, 9, 136, 15, 1, 9, true, 15, false, -984, 66⟩,
  ⟨9, 136, 1, 15, 15, 1, 9, false, 15, false, -1120, 75⟩,
  ⟨1, 15, 5, 72, 14, 1, 9, true, 14, false, -880, 64⟩,
  ⟨5, 72, 9, 128, 14, 1, 8, true, 14, false, -736, 54⟩,
  ⟨9, 128, 1, 14, 14, 1, 8, false, 14, false, -864, 63⟩,
  ⟨1, 14, 3, 40, 13, 1, 8, true, 13, false, -752, 60⟩,
  ⟨3, 40, 1, 13, 13, 1, 8, false, 13, false, -872, 69⟩,
  ⟨1, 13, 5, 64, 12, 1, 8, true, 12, false, -664, 58⟩,
  ⟨5, 64, 9, 112, 12, 1, 7, true, 12, false, -536, 48⟩,
  ⟨9, 112, 1, 12, 12, 1, 7, false, 12, false, -648, 57⟩,
  ⟨1, 12, 9, 104, 11, 1, 7, true, 11, false, -552, 54⟩,
  ⟨9, 104, 5, 56, 11, 1, 7, false, 11, false, -656, 63⟩,
  ⟨5, 56, 1, 11, 11, 1, 6, false, 11, false, -544, 53⟩,
  ⟨1, 11, 3, 32, 10, 1, 6, true, 10, false, -368, 42⟩,
  ⟨3, 32, 1, 10, 10, 1, 6, false, 10, false, -464, 51⟩,
  ⟨1, 10, 9, 88, 9, 1, 6, true, 9, false, -384, 48⟩,
  ⟨9, 88, 5, 48, 9, 1, 6, false, 9, false, -472, 57⟩,
  ⟨5, 48, 1, 9, 9, 1, 5, false, 9, false, -376, 47⟩,
  ⟨1, 9, 13, 116, 8, 1, 5, true, 8, true, 0, 10⟩,
  ⟨13, 116, 9, 80, 8, 1, 5, true, 8, false, -232, 36⟩,
  ⟨9, 80, 1, 8, 8, 1, 5, false, 8, false, -312, 45⟩,
  ⟨1, 8, 9, 64, 7, 0, 4, true, 9, false, -216, 28⟩,
  ⟨9, 64, 1, 7, 7, 0, 4, false, 9, false, -280, 37⟩,
  ⟨1, 7, 5, 32, 6, 0, 4, true, 8, false, -168, 26⟩,
  ⟨5, 32, 9, 56, 6, 0, 3, true, 8, false, -104, 16⟩,
  ⟨9, 56, 1, 6, 6, 0, 3, false, 8, false, -160, 25⟩,
  ⟨1, 6, 3, 16, 5, 0, 3, true, 7, false, -112, 22⟩,
  ⟨3, 16, 1, 5, 5, 0, 3, false, 7, false, -160, 31⟩,
  ⟨1, 5, 5, 24, 4, 0, 3, true, 6, false, -80, 20⟩,
  ⟨5, 24, 9, 40, 4, 0, 2, true, 6, false, -32, 10⟩,
  ⟨9, 40, 1, 4, 4, 0, 2, false, 6, false, -72, 19⟩,
  ⟨1, 4, 9, 32, 3, 0, 2, true, 5, false, -40, 16⟩,
  ⟨9, 32, 5, 16, 3, 0, 2, false, 5, false, -72, 25⟩,
  ⟨5, 16, 1, 3, 3, 0, 1, false, 5, false, -40, 15⟩,
  ⟨1, 3, 3, 8, 2, 0, 1, true, 4, false, 8, 4⟩,
  ⟨3, 8, 1, 2, 2, 0, 1, false, 4, false, -40, 22⟩,
  ⟨1, 2, 9, 16, 1, 0, 1, true, 3, false, -8, 11⟩,
  ⟨9, 16, 5, 8, 1, 0, 1, false, 3, false, -40, 29⟩,
  ⟨5, 8, 1, 1, 1, 0, 0, false, 3, false, -24, 19⟩
]

private lemma oddPieces_valid : validPartition oddPieces = true := by
  decide

private lemma oddPieces_sum_eq :
    (5 / 128 : ℚ) + (oddPieces.map OddPiece.integralRat).sum = I_odd_rat := by
  unfold oddPieces I_odd_rat
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    OddPiece.integralRat, OddPiece.aRat, OddPiece.bRat]
  norm_num

/-- `phiOdd` is interval integrable on `[0, 1]`. -/
theorem phiOdd_intervalIntegrable :
    IntervalIntegrable phiOdd MeasureTheory.volume 0 1 := by
  have hleft : IntervalIntegrable phiOdd volume (0 : ℝ) ((1 / 32 : ℚ) : ℝ) := by
    have hconst : IntervalIntegrable (fun _ => (5 / 4 : ℝ)) volume (0 : ℝ) ((1 / 32 : ℚ) : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hconst.congr_ae ?_
    change ∀ᵐ x ∂volume.restrict _, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact ae_uIoc_eq_of_eq_on_Ioo (a := (0 : ℝ)) (b := ((1 / 32 : ℚ) : ℝ)) (by norm_num)
      (f := fun _ => (5 / 4 : ℝ)) (g := phiOdd) (fun x hx => by
        unfold phiOdd
        have hxle : x ≤ 1 / 32 := by
          have : x < ((1 / 32 : ℚ) : ℝ) := hx.2
          norm_num at this
          linarith
        rw [if_pos hxle])
  have hv := oddPieces_valid
  unfold validPartition at hv
  rw [Bool.and_eq_true] at hv
  have hright := (pieces_integrable_and_integral oddPieces (1 / 32) 1
    (by decide) hv.1 hv.2 (by simp [firstARat, oddPieces, OddPiece.aRat]) (by simp [lastBRat, oddPieces, OddPiece.bRat])).1
  have h01 := hleft.trans hright
  simpa using h01

/-- Exact rational evaluation of the odd-prime integral (Lemma 5.2). -/
theorem integral_phiOdd :
    ∫ x in (0 : ℝ)..1, phiOdd x = (I_odd_rat : ℝ) := by
  have hleft_int : IntervalIntegrable phiOdd volume (0 : ℝ) ((1 / 32 : ℚ) : ℝ) := by
    have hconst : IntervalIntegrable (fun _ => (5 / 4 : ℝ)) volume (0 : ℝ) ((1 / 32 : ℚ) : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine hconst.congr_ae ?_
    change ∀ᵐ x ∂volume.restrict _, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    exact ae_uIoc_eq_of_eq_on_Ioo (a := (0 : ℝ)) (b := ((1 / 32 : ℚ) : ℝ)) (by norm_num)
      (f := fun _ => (5 / 4 : ℝ)) (g := phiOdd) (fun x hx => by
        unfold phiOdd
        have hxle : x ≤ 1 / 32 := by
          have : x < ((1 / 32 : ℚ) : ℝ) := hx.2
          norm_num at this
          linarith
        rw [if_pos hxle])
  have hleft_val : ∫ x in (0 : ℝ)..((1 / 32 : ℚ) : ℝ), phiOdd x = ((5 / 128 : ℚ) : ℝ) := by
    have hae := ae_uIoc_eq_of_eq_on_Ioo (a := (0 : ℝ)) (b := ((1 / 32 : ℚ) : ℝ)) (by norm_num)
      (f := phiOdd) (g := fun _ => (5 / 4 : ℝ)) (fun x hx => by
        unfold phiOdd
        have hxle : x ≤ 1 / 32 := by
          have : x < ((1 / 32 : ℚ) : ℝ) := hx.2
          norm_num at this
          linarith
        rw [if_pos hxle])
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hv := oddPieces_valid
  unfold validPartition at hv
  rw [Bool.and_eq_true] at hv
  have hright := pieces_integrable_and_integral oddPieces (1 / 32) 1
    (by decide) hv.1 hv.2 (by simp [firstARat, oddPieces, OddPiece.aRat]) (by simp [lastBRat, oddPieces, OddPiece.bRat])
  have hcomb : ∫ x in (0 : ℝ)..((1 : ℚ) : ℝ), phiOdd x =
      ((5 / 128 : ℚ) : ℝ) + ((oddPieces.map OddPiece.integralRat).sum : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright.1, hleft_val, hright.2]
  have hsum_r : ((5 / 128 : ℚ) : ℝ) + ((oddPieces.map OddPiece.integralRat).sum : ℝ) =
      (I_odd_rat : ℝ) := by
    exact_mod_cast oddPieces_sum_eq
  simpa using hcomb.trans hsum_r

/-- Upper bound form of Lemma 5.2. -/
theorem integral_phiOdd_le :
    ∫ x in (0 : ℝ)..1, phiOdd x ≤ (I_odd_rat : ℝ) :=
  le_of_eq integral_phiOdd

end LinearIndependenceLog2Pi2
