import VBFejerPeak
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
namespace VirasoroFull
set_option maxHeartbeats 1000000

theorem vb_character_smooth (k : ℤ) : ContDiff ℝ ∞ (vbCharacter k) := by
  unfold vbCharacter
  have H : ContDiff ℝ ∞ (fun x : ℝ=>(k:ℂ)*Complex.I*(x:ℂ)) := contDiff_const.mul Complex.ofRealCLM.contDiff
  exact ((show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).restrict_scalars ℝ).comp H

theorem vb_fejer_smooth (m : ℕ) : ContDiff ℝ ∞ (vbFejer m) := by
  let f : ℝ→ℂ := fun x=>(m:ℂ)⁻¹ * ∑ j ∈ Finset.range m,vbCharacter (j:ℤ) x
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (ContDiff.sum fun i _=>vb_character_smooth i)
  have hr : ContDiff ℝ ∞ (fun x=>(f x).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ (fun x=>(f x).im) := Complex.imCLM.contDiff.comp hf
  have H : vbFejer m = fun x=>(f x).re*(f x).re+(f x).im*(f x).im := by
    funext x
    exact (Complex.sq_norm (f x)).trans (Complex.normSq_apply _)
  rw [H]
  exact (hr.mul hr).add (hi.mul hi)

theorem vb_peak_smooth (N : ℕ) : ContDiff ℝ ∞ (vbPeak N) := by
  unfold vbPeak
  exact contDiff_const.mul (ContDiff.sum fun i _=>contDiff_const.mul (vb_fejer_smooth (i+1)))

#print axioms vb_fejer_smooth
#print axioms vb_peak_smooth
end VirasoroFull
