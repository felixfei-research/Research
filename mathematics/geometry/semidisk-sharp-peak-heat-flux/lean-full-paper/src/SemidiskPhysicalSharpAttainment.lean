import SemidiskFlatFluxReadout
import SemidiskActualSharpForward
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 1600000

theorem actual_rigid_sharp_attainment {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (o n:Point) (hn:n∈UnitNormals)
    {k j:ℝ} (hk:0<k) (hj:0<j) (hz:j1 j=0) (hFirst:∀ r∈Ioo 0 j,0<j1 r)
    (hΩ:Ω=spatialToLocal o n ⁻¹' domain (j/k)):
    IsLeast {L:ℝ|∀ᵐ p ∂euclideanBoundaryMeasure Ω,
      actualNormalFlux ho hb hN hconv u hu p/k^2≤L} (1/(Real.sqrt Real.pi*j*|j0 j|)) := by
  let g:=actualNormalFlux ho hb hN hconv u hu
  let σ:=euclideanBoundaryMeasure Ω
  have hΛ:k^2=firstLambda Ω:=le_antisymm (actual_rigid_firstLambda_lower ho hb hN o n hn hk hFirst hΩ)
    (actual_rigid_firstLambda_upper ho hN o n hn hk hj hz hFirst hΩ)
  have hBound:∀ᵐ p ∂σ,g p/k^2≤1/(Real.sqrt Real.pi*j*|j0 j|):=
    (actual_sharp_semidisk_forward ho hb hN hconv u hu hk hj hΛ hz hFirst).1
  refine ⟨hBound,?_⟩
  intro L hL
  change ∀ᵐ p ∂σ,g p/k^2≤L at hL
  by_contra H
  have hF:fluxCap k j/k^2=1/(Real.sqrt Real.pi*j*|j0 j|):=(same_first_root_model_attains_sharp hk hj hz hFirst).2.2.2
  have hStrict:L*k^2<fluxCap k j:=(lt_div_iff₀ (sq_pos_of_pos hk)).mp (by rw [hF];exact lt_of_not_ge H)
  obtain ⟨δ,hδ,hδR,hPeak⟩:=midpoint_peak_positive_length (div_pos hj hk)
    (show L*k^2<k/(2*normFactor k j) from hStrict)
  let a:=δ/2
  have ha:0<a:=by dsimp [a];positivity
  have haδ:a<δ:=by dsimp [a];linarith
  have haR:a<j/k:=haδ.trans_le hδR
  let S:=flatSegment o n a
  have hS:MeasurableSet S:=(flatSegment_compact o n a).measurableSet
  have hSpos:0<σ S:=flatSegment_measure_pos ho o n hn hΩ ha haR
  obtain ⟨P⟩:=actual_physical_diameter_chart ho hb hN hconv
  have hT:=actual_tangent_ae ho hb hN hconv u hu P
  have hBad:∀ᵐ p ∂σ.restrict S,False:=by
    filter_upwards [hT.filter_mono (ae_mono Measure.restrict_le_self),hL.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hS] with p ht hl hp
    obtain ⟨x,hx,rfl⟩:=hp
    have hxδ:|x|<δ:=(abs_le.mpr hx).trans_lt haδ
    have hxR:|x|<j/k:=hxδ.trans_le hδR
    have hLower:=actual_flat_flux_lower ho hb hN hconv u hu o n hn hk hj hz hFirst hΩ hxR ht
    have hPeak':L*k^2<diameterFlux k j x:=hPeak x (abs_lt.mp hxδ)
    have hUpper:g (localToSpatial o n (x,0))≤L*k^2:=(div_le_iff₀ (sq_pos_of_pos hk)).mp hl
    exact (not_lt_of_ge (hLower.trans hUpper)) hPeak'
  rw [ae_iff] at hBad
  have hzero:σ S=0:=by
    simpa only [not_false_eq_true,setOf_true,Measure.restrict_apply_univ] using hBad
  exact hSpos.ne' hzero

#print axioms actual_rigid_sharp_attainment
end SemidiskPhysical
