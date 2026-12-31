import SemidiskSmoothGraphNorms
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel EndoConnected EndoJordan
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical

theorem inverse_chart_as_rotation (o n:Point) (hn:n∈UnitNormals):
    localToSpatial o n=spatialToLocal ( -spatialToLocal 0 n o) (-n.1,n.2) := by
  funext p
  have h:n.1^2+n.2^2=1:=hn
  apply Prod.ext
  · simp [localToSpatial,spatialToLocal];linear_combination -o.1*h
  · simp [localToSpatial,spatialToLocal];linear_combination -o.2*h

theorem inverse_normal_unit {n:Point} (hn:n∈UnitNormals):(-n.1,n.2)∈UnitNormals:=by
  change (-n.1)^2+n.2^2=1
  simpa using hn

theorem rotation_tsupport_subset {f:Point→ℝ} (hc:HasCompactSupport f) (o n:Point)
    (hn:n∈UnitNormals):
    tsupport (f ∘ spatialToLocal o n)⊆localToSpatial o n '' tsupport f := by
  have hK:=hc.image (show Continuous (localToSpatial o n) by unfold localToSpatial;fun_prop)
  apply closure_minimal _ hK.isClosed
  intro q hq
  exact ⟨spatialToLocal o n q,subset_tsupport f hq,from_to_spatial_inverse o n q hn⟩

theorem rotation_compact {f:Point→ℝ} (hc:HasCompactSupport f) (o n:Point)
    (hn:n∈UnitNormals):HasCompactSupport (f ∘ spatialToLocal o n):=
  (hc.image (show Continuous (localToSpatial o n) by unfold localToSpatial;fun_prop)).of_isClosed_subset
    isClosed_closure (rotation_tsupport_subset hc o n hn)

theorem rotation_core_support {f:Point→ℝ} (hc:HasCompactSupport f) {Ω:Set Point}
    (hs:tsupport f⊆Ω) (o n:Point) (hn:n∈UnitNormals):
    tsupport (f ∘ spatialToLocal o n)⊆spatialToLocal o n ⁻¹' Ω:=by
  intro z hz
  obtain ⟨p,hp,rfl⟩:=rotation_tsupport_subset hc o n hn hz
  change spatialToLocal o n (localToSpatial o n p)∈Ω
  rw [to_from_spatial_inverse o n p hn]
  exact hs hp

theorem inverse_rotation_core_support {f:Point→ℝ} (hc:HasCompactSupport f) {Ω D:Set Point}
    (hs:tsupport f⊆Ω) (o n:Point) (hn:n∈UnitNormals)
    (hΩ:Ω=spatialToLocal o n ⁻¹' D):
    HasCompactSupport (f ∘ localToSpatial o n) ∧ tsupport (f ∘ localToSpatial o n)⊆D := by
  rw [inverse_chart_as_rotation o n hn]
  refine ⟨rotation_compact hc _ _ (inverse_normal_unit hn),?_⟩
  have H:=rotation_core_support hc hs (-spatialToLocal 0 n o) (-n.1,n.2) (inverse_normal_unit hn)
  intro z hz
  have hh:=H hz
  change spatialToLocal (-spatialToLocal 0 n o) (-n.1,n.2) z∈Ω at hh
  rw [←inverse_chart_as_rotation o n hn,hΩ] at hh
  change spatialToLocal o n (localToSpatial o n z)∈D at hh
  rwa [to_from_spatial_inverse o n z hn] at hh

#print axioms inverse_chart_as_rotation
#print axioms rotation_tsupport_subset
#print axioms rotation_core_support
#print axioms inverse_rotation_core_support
end SemidiskPhysical
