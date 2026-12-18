import TricomiScaled
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Real Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

/-- Smooth positive extension of the base 1+s, used only to justify
a two-sided differentiation theorem at q=0 for the rescaled integral. -/
def powerBase (s : ℝ) : ℝ := 1+smoothTransition (2*s+1)*s
def powerExtension (c s : ℝ) : ℝ := powerBase s ^ c

theorem powerBase_pos (s : ℝ) : 0 < powerBase s := by
  by_cases h₀ : s ≤ -1/2
  · have hz : 2*s+1 ≤ 0 := by linarith
    simp [powerBase,smoothTransition.zero_of_nonpos hz]
  by_cases hp : 0 ≤ s
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (smoothTransition.nonneg _) hp)
  · have H := mul_le_mul_of_nonpos_right (smoothTransition.le_one (2*s+1)) (le_of_not_ge hp)
    unfold powerBase
    linarith

theorem powerExtension_contDiff (c : ℝ) : ContDiff ℝ ∞ (powerExtension c) := by
  have H : ContDiff ℝ ∞ powerBase := contDiff_const.add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul contDiff_id)
  exact H.rpow_const_of_ne (fun x => (powerBase_pos x).ne')

theorem powerExtension_eq_pos (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    powerExtension c x = (1+x)^c := by
  have H : 1 ≤ 2*x+1 := by linarith
  simp [powerExtension,powerBase,smoothTransition.one_of_one_le H]

theorem powerExtension_eq_neg (c : ℝ) {x : ℝ} (hx : x ≤ -1/2) :
    powerExtension c x = 1 := by
  have H : 2*x+1 ≤ 0 := by linarith
  simp [powerExtension,powerBase,smoothTransition.zero_of_nonpos H]

theorem powerExtension_deriv_zero (c : ℝ) : deriv (powerExtension c) 0 = c := by
  have hD : HasDerivAt (fun s : ℝ => (1+s)^c) c 0 := by
    have R := ((hasDerivAt_id (0:ℝ)).const_add 1).rpow_const (p := c) (Or.inl (by norm_num))
    simpa using R
  have hD' : HasDerivWithinAt (powerExtension c) c (Ici 0) 0 :=
    hD.hasDerivWithinAt.congr (fun x hx => powerExtension_eq_pos c hx) (powerExtension_eq_pos c le_rfl)
  have hU : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0 := (uniqueDiffOn_Ici (0:ℝ)) 0 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
  exact (((powerExtension_contDiff c).differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.derivWithin hU).symm.trans
    (hD'.derivWithin hU)

def scaledSmoothU (a c q : ℝ) : ℝ :=
  (∫ x in Ioi (0:ℝ), exp (-x)*x^(a-1)*powerExtension c (q*x)) / Gamma a

theorem scaledSmoothU_matches (a c : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    scaledSmoothU a c q = scaledU a c q := by
  unfold scaledSmoothU scaledU
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
    rw [powerExtension_eq_pos c (mul_nonneg hq (le_of_lt hx))])

#print axioms powerExtension_deriv_zero
#print axioms scaledSmoothU_matches
end XuSchwarz
