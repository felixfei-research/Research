import SemidiskActualAngularComparison
import SemidiskSharpAttainment
import SemidiskInteriorPositivity
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff InnerProductSpace
namespace SemidiskPhysical
set_option maxHeartbeats 2000000

theorem interiorRep_mass_one {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u):
    (∫ p,(interiorRep u p)^2)=1 := by
  have H:⟪mass Ω u,mass Ω u⟫_ℝ=1:=by rw [real_inner_self_eq_norm_sq,hu.1,one_pow]
  rw [MeasureTheory.L2.inner_def] at H
  apply Eq.trans _ H
  apply integral_congr_ae
  filter_upwards [interiorRep_ae ho hb hn u hu] with p hp
  rw [hp]
  change _=mass Ω u p*mass Ω u p
  ring

theorem euclideanBoundary_ae_frontier (Ω:Set Point):
    ∀ᵐ o ∂euclideanBoundaryMeasure Ω,o∈frontier Ω:=by
  unfold euclideanBoundaryMeasure
  exact ae_restrict_mem isClosed_frontier.measurableSet

theorem actual_sharp_semidisk_forward {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) {k j:ℝ} (hk:0<k) (hj:0<j)
    (hkEq:k^2=firstLambda Ω) (hz:j1 j=0) (hFirst:∀ r∈Ioo 0 j,0<j1 r):
    let g:=actualNormalFlux ho hb hn hconv u hu
    let σ:=euclideanBoundaryMeasure Ω
    (∀ᵐ o ∂σ,g o/k^2≤1/(Real.sqrt Real.pi*j*|j0 j|)) ∧
    (IsLeast {L:ℝ|∀ᵐ o ∂σ,g o/k^2≤L} (1/(Real.sqrt Real.pi*j*|j0 j|)) →
      ∃ o∈closure Ω,∃ n∈UnitNormals,Ω=spatialToLocal o n ⁻¹' domain (j/k)) := by
  let U:=interiorRep u
  let g:=actualNormalFlux ho hb hn hconv u hu
  let σ:=euclideanBoundaryMeasure Ω
  let K:=closure Ω
  have hU:Continuous U:=interiorRep_continuous ho hb hn hconv u hu
  have hc:HasCompactSupport U:=interiorRep_compact hb u
  have hK:IsCompact K:=hb.isCompact_closure
  have iU:Integrable U:=hU.integrable_of_hasCompactSupport hc
  have iU2:Integrable (fun p=>U p^2):=(hU.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hc.mul_left (f':=U))
  have nU:=interiorRep_mass_one ho hb hn u hu
  obtain ⟨P⟩:=actual_physical_diameter_chart ho hb hn hconv
  have hChart:∀ᵐ o ∂σ,o∈K ∧ ∃ n∈UnitNormals,
      g o/fluxCap k j≤∫ p,U p*rigidMode k j o n p:=by
    filter_upwards [euclideanBoundary_ae_frontier Ω,actual_tangent_ae ho hb hn hconv u hu P] with o ho' hT
    obtain ⟨n,hn',hs,hLim⟩:=hT
    exact ⟨frontier_subset_closure ho',n,hn',actual_physical_chart_overlap ho hb hn hconv u hu o n hn' hs hk hj hkEq hz hFirst hLim⟩
  obtain ⟨hBound,hRigid⟩:=shape_from_ae_sharp_chart_overlap U hU iU iU2 nU Ω
    (interiorRep_positive_iff ho hb hn hconv u hu) hk hj hz hFirst σ g K hK hChart
  have hF:fluxCap k j/k^2=1/(Real.sqrt Real.pi*j*|j0 j|):=(same_first_root_model_attains_sharp hk hj hz hFirst).2.2.2
  constructor
  · rw [←hF]
    exact hBound.mono (fun _ h=>div_le_div_of_nonneg_right h (sq_nonneg _))
  · intro h
    rw [←hF] at h
    apply hRigid
    refine ⟨hBound,?_⟩
    intro L hL
    change (∀ᵐ o ∂σ,g o≤L) at hL
    have H:=h.2 (show ∀ᵐ o ∂σ,g o/k^2≤L/k^2 from hL.mono (fun _ ho=>div_le_div_of_nonneg_right ho (sq_nonneg _)))
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hk)).1 H

#print axioms interiorRep_mass_one
#print axioms euclideanBoundary_ae_frontier
#print axioms actual_sharp_semidisk_forward
end SemidiskPhysical
