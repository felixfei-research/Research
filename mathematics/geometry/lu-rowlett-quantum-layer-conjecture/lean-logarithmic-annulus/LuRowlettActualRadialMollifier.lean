import LuRowlettActualHarmonicCirclePolarMean
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

def realRadialBump (R:ℝ) (hR:0<R) : ContDiffBump (0:ℝ) where
  rIn:=R^2/2
  rOut:=R^2
  rIn_pos:=by positivity
  rIn_lt_rOut:=by nlinarith

def radialProfile (R:ℝ) (hR:0<R) (r:ℝ) :ℝ := realRadialBump R hR (r^2)
def radialMollifier (R:ℝ) (hR:0<R) (z:ℂ) :ℝ := radialProfile R hR ‖z‖

theorem radialProfileContinuous (R:ℝ) (hR:0<R) : Continuous (radialProfile R hR):=
  (realRadialBump R hR).continuous.comp (continuous_id.pow 2)

theorem radialProfileZero (R:ℝ) (hR:0<R) (r:ℝ) (hr:R≤r):radialProfile R hR r=0:=by
  apply (realRadialBump R hR).zero_of_le_dist
  change R^2≤dist (r^2) 0
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem radialMollifierSmooth (R:ℝ) (hR:0<R):ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (radialMollifier R hR):=
  (realRadialBump R hR).contDiff.comp (contDiff_norm_sq ℂ)

theorem radialMollifierSupport (R:ℝ) (hR:0<R):tsupport (radialMollifier R hR)⊆closedBall 0 R:=by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  change radialMollifier R hR z≠0 at hz
  rw [mem_closedBall,dist_zero_right,not_le] at hn
  exact hz (radialProfileZero R hR ‖z‖ hn.le)

theorem radialMollifierCompact (R:ℝ) (hR:0<R):HasCompactSupport (radialMollifier R hR):=
  (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport _) (radialMollifierSupport R hR)

theorem radialMollifierMassPositive (R:ℝ) (hR:0<R):0<∫ z:ℂ,radialMollifier R hR z:=by
  have hn:0≤radialMollifier R hR:=fun z=>(realRadialBump R hR).nonneg
  have hi:Integrable (radialMollifier R hR) volume:=
    (radialMollifierSmooth R hR).continuous.integrable_of_hasCompactSupport (radialMollifierCompact R hR)
  apply (integral_pos_iff_support_of_nonneg hn hi).2
  have ho:IsOpen (Function.support (radialMollifier R hR)):=
    (radialMollifierSmooth R hR).continuous.isOpen_support
  have hz:radialMollifier R hR 0=1:=by
    apply (realRadialBump R hR).one_of_mem_closedBall
    simp [realRadialBump,show 0≤R^2/2 by positivity]
  exact ho.measure_pos volume ⟨0,by simp [hz]⟩

/-- A concrete nonzero smooth radial compact kernel has the exact local
mean reproduction identity for actual smooth harmonic functions. -/
theorem actualRadialMollifierReproduces (H:ℂ→ℝ) (x:ℂ) (R:ℝ) (hR:0<R)
    (hH:Continuous H) (hh:HarmonicOnNhd H (closedBall x R)) :
    actualMollification H (radialMollifier R hR) x=H x*(∫ z,radialMollifier R hR z) := by
  unfold actualMollification
  rw [convolution_mul_swap]
  rw [←integral_neg_eq_self (fun t:ℂ=>H (x-t)*radialMollifier R hR t) volume]
  simp only [sub_neg_eq_add,radialMollifier,norm_neg]
  simp_rw [mul_comm (H _)]
  have he:=actualHarmonicRadialMean H x (radialProfile R hR) R hH (radialProfileContinuous R hR) hR (fun r hr=>radialProfileZero R hR r hr) hh
  simpa [mul_comm] using he

#print axioms radialMollifierMassPositive
#print axioms actualRadialMollifierReproduces
end
end LuRowlettLogPotential
