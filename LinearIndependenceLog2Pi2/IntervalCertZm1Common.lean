import LinearIndependenceLog2Pi2.IntervalCertNegCore

/-!
# Common Definitions and Constant Proofs for `z = -1` (`κ = 2/5`)
-/

set_option maxRecDepth 10000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def bins_zm1 : List (ℤ × ℤ × ℤ) :=
[
  (0, 42900000, 164160000), (42900000, 85700000, 135930000), (85700000, 128600000, 120680000),
  (128600000, 171400000, 104470000), (171400000, 214300000, 92060000), (214300000, 257100000, 80370000),
  (257100000, 300000000, 70510000), (300000000, 342900000, 61120000), (342900000, 385700000, 52300000),
  (385700000, 428600000, 44010000), (428600000, 471400000, 35220000), (471400000, 514300000, 25980000),
  (514300000, 557100000, 13190000)
]

def M_sup_zm1 : ℤ := -4675200000

/-- Precomputed literal intervals for `κ = 2/5` (avoids kernel recomputation). -/
def kIv_m1 : Iv := ⟨400000000, 400000000⟩
def alphaIv_m1 : Iv := ⟨724137931, 724137932⟩
def betaIv_m1 : Iv := ⟨689655172, 689655173⟩
def log1k2Iv_m1 : Iv := ⟨148420002, 148422012⟩
def atanKIv_m1 : Iv := ⟨380505065, 380507670⟩
def ivLog1_m1 : Iv := ⟨0, 0⟩

lemma hk_m1 : kIv_m1.Mem (2 / 5 : ℝ) := by
  constructor <;> (unfold kIv_m1 toR S; norm_num)

lemma hα_m1 : alphaIv_m1.Mem ((1 - (2 / 5 : ℝ) ^ 2) / (1 + (2 / 5 : ℝ) ^ 2)) := by
  constructor <;> (unfold alphaIv_m1 toR S; norm_num)

lemma hβ_m1 : betaIv_m1.Mem ((2 * (2 / 5 : ℝ)) / (1 + (2 / 5 : ℝ) ^ 2)) := by
  constructor <;> (unfold betaIv_m1 toR S; norm_num)

lemma hlog1k_m1 : log1k2Iv_m1.Mem (Real.log (1 + (2 / 5 : ℝ) ^ 2)) := by
  have hok : (ivLogNN (Iv.ofRat 29 25)).2 = true := Eq.refl true
  have hmem := mem_ivLogNN (by simpa using Iv.mem_ofRat (p := 29) (q := 25) (by norm_num)) hok
  have h29 : 1 + (2 / 5 : ℝ) ^ 2 = 29 / 25 := by norm_num
  rw [h29]
  have hlo : log1k2Iv_m1.lo ≤ (ivLogNN (Iv.ofRat 29 25)).1.lo := by decide
  have hhi : (ivLogNN (Iv.ofRat 29 25)).1.hi ≤ log1k2Iv_m1.hi := by decide
  exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩

lemma hat_m1 : atanKIv_m1.Mem (Real.arctan (2 / 5 : ℝ)) := by
  have hmem := mem_ivAtanNN5 hk_m1 (by decide)
  have hlo : atanKIv_m1.lo ≤ (ivAtanNN5 kIv_m1).lo := by decide
  have hhi : (ivAtanNN5 kIv_m1).hi ≤ atanKIv_m1.hi := by decide
  exact ⟨le_trans (toR_mono hlo) hmem.1, le_trans hmem.2 (toR_mono hhi)⟩

lemma hlog1_m1 : ivLog1_m1.Mem (Real.log |((-1 : ℤ) : ℝ)|) := by
  have : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
  rw [this, Real.log_one]
  constructor <;> (unfold ivLog1_m1 toR S; norm_num)

lemma hbins_zm1_full : ∀ b ∈ bins_zm1, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ S ∧ 0 ≤ b.2.2 := by
  decide

lemma hbins_zm1 : ∀ b ∈ bins_zm1, 0 ≤ b.1 ∧ b.1 < b.2.1 ∧ 0 ≤ b.2.2 :=
  fun b hb => ⟨(hbins_zm1_full b hb).1, (hbins_zm1_full b hb).2.1, (hbins_zm1_full b hb).2.2.2⟩

end LinearIndependenceLog2Pi2
