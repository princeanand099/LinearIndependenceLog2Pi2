import LinearIndependenceLog2Pi2.AlgebraicNonvanishing
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Polynomial

/-- Rising factorial polynomial `(X + a)_n = ∏_{j=0}^{n-1} (X + a + j)` in `ℚ[X]`. -/
noncomputable def pochPoly (a : ℚ) (n : ℕ) : Polynomial ℚ :=
  ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (a + (j : ℚ)))

/-- Numerator polynomial `(X - B)_B^2` of `R_q(t)`. -/
noncomputable def RqNumPoly (q : ℕ) : Polynomial ℚ :=
  (pochPoly (-(paramB q : ℚ)) (paramB q)) ^ 2

/-- Denominator polynomial `(X)_{A+1}` of `R_q(t)` (monic of degree `A + 1`). -/
noncomputable def RqDenPoly (q : ℕ) : Polynomial ℚ :=
  pochPoly 0 (paramA q + 1)

/-- Scale factor `A! / B!^2` in `ℚ`. -/
def RqScale (q : ℕ) : ℚ :=
  ((paramA q).factorial : ℚ) / (((paramB q).factorial : ℚ) ^ 2)

/-- Polynomial quotient `Q_P(t)` of `P(t) * R_q(t)` obtained by Euclidean division
of `RqScale q * P(t) * RqNumPoly q` by the monic polynomial `RqDenPoly q`. -/
noncomputable def quotPoly (q : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  (Polynomial.C (RqScale q) * P * RqNumPoly q) /ₘ RqDenPoly q

/-- Pole part of the rational linear functional `L_q(P)`. -/
def LqPole (q : ℕ) (z a b d : ℤ) (P : Polynomial ℚ) : ℚ :=
  ∑ k ∈ Finset.range (paramA q + 1),
    (cCoeff q k : ℚ) * P.eval (-(k : ℚ)) * ((z : ℚ) ^ k) *
      (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹))

/-- Polynomial-tail part of the rational linear functional `L_q(P)`. -/
noncomputable def LqPoly (q : ℕ) (z b d : ℤ) (P : Polynomial ℚ) : ℚ :=
  let Q := quotPoly q P
  (-(b : ℚ) * (∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r * Tr r (z : ℚ)) -
    (d : ℚ) * (∑ r ∈ Finset.Icc 1 Q.natDegree, (r : ℚ) * Q.coeff r * Tr (r - 1) (z : ℚ)))

/-- The rational linear functional `L_q = L_q^pole + L_q^poly`. -/
noncomputable def Lq (q : ℕ) (z a b d : ℤ) (P : Polynomial ℚ) : ℚ :=
  LqPole q z a b d P + LqPoly q z b d P

/-- Pole weights `w_k` in `H_pole = ∑ w_k v_k v_k^T`. -/
def poleWeight (q : ℕ) (z a b d : ℤ) (k : ℕ) : ℚ :=
  (cCoeff q k : ℚ) * ((z : ℚ) ^ k) *
    (-(a : ℚ) + (b : ℚ) * harm1 k ((z : ℚ)⁻¹) - (d : ℚ) * harm2 k ((z : ℚ)⁻¹))

/-- The `C × C` pole Hankel matrix `H_pole`. -/
noncomputable def Hpole (q : ℕ) (z a b d : ℤ) : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
  fun i j => LqPole q z a b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))

/-- The `C × C` polynomial-tail Hankel matrix `H_poly`. -/
noncomputable def Hpoly (q : ℕ) (z b d : ℤ) : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
  fun i j => LqPoly q z b d (Polynomial.X ^ ((i : ℕ) + (j : ℕ)))

/-- The `C × C` Hankel matrix `H_q = H_pole + H_poly`. -/
noncomputable def Hq (q : ℕ) (z a b d : ℤ) : Matrix (Fin (paramC q)) (Fin (paramC q)) ℚ :=
  Hpole q z a b d + Hpoly q z b d

/-- Normalization factorial product `∏_{i=0}^{C-1} i!^2`. -/
def hankelNormProd (q : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (paramC q), ((i.factorial : ℚ) ^ 2)

/-- The normalized Hankel determinant `J_q = det(H_q) / ∏_{i=0}^{C-1} i!^2`. -/
noncomputable def Jq (q : ℕ) (z a b d : ℤ) : ℚ :=
  (Hq q z a b d).det / hankelNormProd q

/-- The effective prime threshold `Q_0(z, d)` from eq. (3.4). -/
def Q0 (z d : ℤ) : ℕ :=
  max 7 (max d.natAbs (max z.natAbs (max (z - 1).natAbs
    (max (P0 z).natAbs (max (P1 z).natAbs (max (P2 z).natAbs (P3 z).natAbs))))))

end LinearIndependenceLog2Pi2
