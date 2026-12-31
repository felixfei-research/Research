import SemidiskPolarTestIntegral
import SemidiskActualFlatTangent
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_angular_weak {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    (hs:∀ z∈Ω,0≤(spatialToLocal o n z).2) {k R:ℝ} (hk:k^2=firstLambda Ω) (hR:0<R)
    (hJ:∀ r∈Ioo 0 R,0≤scaledJ k r) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η)
    (hηp:∀ r,0≤η r) (hηs:tsupport η⊆Ioo 0 R) :
    0≤∫ r,besselTestWeight k η r*angularMoment (chartFunction (interiorRep u) o n) r := by
  let φ:=besselRadialTest k η
  let μ:=greenBoundaryMeasure ho hb hn hconv u hu
  have hφ:ContDiff ℝ ∞ φ:=besselRadialTest_smooth k hη hηs
  have hc:HasCompactSupport φ:=besselRadialTest_compact k hηs
  obtain ⟨⟨C,hC⟩,hZ⟩:=physical_rotated_halfplane ho hb hn hconv u hu o n hn' hs
  have H:=actual_rotated_green ho hb hn hconv u hu o n hn' hφ hc (r:=1) zero_lt_one
  simp only [inv_one,one_smul,div_one,one_pow,one_mul,physicalBlowup] at H
  rw [←hk] at H
  have hNonneg:∀ᵐ z ∂μ,0≤φ (spatialToLocal o n z):=by
    filter_upwards [greenMeasure_ae_boundary ho hb hn hconv u hu] with z hz
    have hClosed:IsClosed {q:Point|0≤(spatialToLocal o n q).2}:=isClosed_le continuous_const (by unfold spatialToLocal;fun_prop)
    have hpos:0≤(spatialToLocal o n z).2:=closure_minimal hs hClosed (frontier_subset_closure hz)
    exact besselRadialTest_nonneg k hηp hηs hJ hpos
  have HH:=integral_nonneg_of_ae hNonneg
  rw [H] at HH
  rw [←actual_bessel_polar_integral hC.continuous hZ k hη hR hηs]
  exact HH

#print axioms actual_angular_weak
end SemidiskPhysical
