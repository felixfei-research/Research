import CylinderBarrier
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def axis (e : V) : V →L[ℝ] ℝ := innerSL ℝ e
def transverseSpace (e : V) : Submodule ℝ V := LinearMap.ker (axis e).toLinearMap

theorem axis_unit {e : V} (he : ‖e‖ = 1) : axis e e = 1 := by
  change @inner ℝ V _ e e = 1
  rw [real_inner_self_eq_norm_sq, he]; norm_num

def residual (e : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (ContinuousLinearMap.smulRight (axis e) e)
theorem residual_mem {e : V} (he : ‖e‖ = 1) (x : V) : residual e x ∈ transverseSpace e := by
  change axis e (x - axis e x • e) = 0
  rw [map_sub,map_smul,axis_unit he,smul_eq_mul,mul_one,sub_self]

def invChart (e : V) (he : ‖e‖ = 1) : V →L[ℝ] ℝ × transverseSpace e :=
  (axis e).prod ((residual e).codRestrict _ (residual_mem he))

def chart (e : V) : ℝ × transverseSpace e → V :=
  fun ty => ty.1 • e + (ty.2 : V)

theorem chart_invChart {e : V} (he : ‖e‖ = 1) (x : V) : chart e (invChart e he x) = x := by
  change axis e x • e + (x-axis e x • e) = x
  abel

theorem invChart_chart {e : V} (he : ‖e‖ = 1) (z : ℝ × transverseSpace e) :
    invChart e he (chart e z) = z := by
  have hz : axis e (z.2 : V) = 0 := z.2.property
  have hax : axis e (chart e z) = z.1 := by
    unfold chart
    rw [map_add,map_smul,axis_unit he,hz,smul_eq_mul,mul_one,add_zero]
  apply Prod.ext
  · exact hax
  · apply Subtype.ext
    change chart e z - axis e (chart e z) • e = (z.2 : V)
    rw [hax]; unfold chart; abel

theorem invChart_axis_move {e : V} (he : ‖e‖ = 1) (x : V) (t : ℝ) :
    invChart e he (x + t • e) = ((invChart e he x).1 + t, (invChart e he x).2) := by
  have hx : invChart e he e = (1,0) := by
    have h := invChart_chart he ((1,0) : ℝ × transverseSpace e)
    simpa [chart] using h
  rw [map_add,map_smul,hx]
  ext <;> simp

end
end TruncatedCircumradius
