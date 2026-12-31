import SemidiskActualHalfplane
import SemidiskActualFlatLimit
import SemidiskBoundaryCutoff
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem actual_rotated_test_compact {φ:Point→ℝ} (hc:HasCompactSupport φ) (o n:Point)
    (hn:n∈UnitNormals) {r:ℝ} (hr:0<r) :
    HasCompactSupport (fun z=>φ (r⁻¹•spatialToLocal o n z)) := by
  have H:IsCompact ((fun p:Point=>localToSpatial o n (r•p)) '' tsupport φ):=hc.image (by unfold localToSpatial;fun_prop)
  apply H.of_isClosed_subset isClosed_closure
  apply closure_minimal _ H.isClosed
  intro z hz
  refine ⟨r⁻¹•spatialToLocal o n z,subset_tsupport φ hz,?_⟩
  change localToSpatial o n (r•(r⁻¹•spatialToLocal o n z))=z
  rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,from_to_spatial_inverse o n z hn]

theorem actual_rotated_green {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn':n∈UnitNormals)
    {φ:Point→ℝ} (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) {r:ℝ} (hr:0<r) :
    (∫ q,φ (r⁻¹•spatialToLocal o n q) ∂greenBoundaryMeasure ho hb hn hconv u hu)/r =
      ∫ p,physicalBlowup (chartFunction (interiorRep u) o n) r p *
      (planarLaplacian φ p+(r^2*firstLambda Ω)*φ p) := by
  let ψ:=scaledTest φ 0 r ∘ spatialToLocal o n
  have hψ:ContDiff ℝ ∞ ψ:=(scaledTest_smooth hφ 0 r).comp (by unfold spatialToLocal;fun_prop)
  have he:ψ=(fun q=>φ (r⁻¹•spatialToLocal o n q)):=by funext z; simp [ψ,scaledTest]
  have hpc:HasCompactSupport ψ:=he.symm ▸ actual_rotated_test_compact hc o n hn' hr
  rw [←he,greenBoundaryMeasure_test ho hb hn hconv u hu ψ hψ hpc]
  have hLap(q:Point):planarLaplacian ψ q=(r⁻¹)^2*planarLaplacian φ (r⁻¹•spatialToLocal o n q):=by
    unfold ψ
    rw [rotationTest_lap (scaledTest_smooth hφ 0 r) o n q hn',scaledTest_lap hφ]
    simp
  let F:=fun q:Point=>interiorRep u q*((r⁻¹)^2*planarLaplacian φ (r⁻¹•spatialToLocal o n q)+firstLambda Ω*φ (r⁻¹•spatialToLocal o n q))
  have hF:Continuous F:=(interiorRep_continuous ho hb hn hconv u hu).mul
    ((continuous_const.mul ((lap_continuous hφ).comp (by unfold spatialToLocal;fun_prop))).add
      (continuous_const.mul (hφ.continuous.comp (by unfold spatialToLocal;fun_prop))))
  have hReplace:(∫ q,mass Ω u q*(planarLaplacian ψ q+firstLambda Ω*ψ q))=∫ q,F q:=by
    apply integral_congr_ae
    filter_upwards [interiorRep_ae ho hb hn u hu] with q hq
    unfold F
    rw [hLap,he,hq]
  rw [hReplace]
  have hMP:=localToSpatial_measurePreserving o n hn'
  have hMap:=integral_map hMP.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ:=Measure.map (localToSpatial o n) volume))
  rw [hMP.map_eq] at hMap
  rw [hMap]
  let K:=fun p:Point=>chartFunction (interiorRep u) o n (r•p) *
    ((r⁻¹)^2*planarLaplacian φ p+firstLambda Ω*φ p)
  have hK:Continuous K:=((interiorRep_continuous ho hb hn hconv u hu).comp
    (by unfold localToSpatial;fun_prop)).mul
      ((continuous_const.mul (lap_continuous hφ)).add (continuous_const.mul hφ.continuous))
  have hEq:(fun p:Point=>F (localToSpatial o n p))=(fun p=>K (r⁻¹•p)):=by
    funext p
    simp only [F,K,chartFunction,Function.comp_apply,to_from_spatial_inverse o n p hn',smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [hEq,integral_scale_inv hr K hK]
  rw [show (r^2*(∫z,K z))/r=(r^2/r)*(∫z,K z) by ring,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  unfold K physicalBlowup
  field_simp
  <;> ring

#print axioms actual_rotated_test_compact
#print axioms actual_rotated_green
end SemidiskPhysical
