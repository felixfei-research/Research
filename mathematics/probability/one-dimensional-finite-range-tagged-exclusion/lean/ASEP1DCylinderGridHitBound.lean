import ASEP1DCylinderExitStationary
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def cylinderGridHit {Ω:Type*} (E:ℕ→Set Ω) (n:ℕ):Set Ω:=⋃i∈Finset.range (n+1),E i
theorem cylinderGridHit_measurable {Ω:Type*} [MeasurableSpace Ω] (E:ℕ→Set Ω) (hE:∀i,MeasurableSet (E i)) (n:ℕ):
    MeasurableSet (cylinderGridHit E n):=by unfold cylinderGridHit;exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _=>hE i)
theorem cylinderGridHit_succ_subset {Ω:Type*} (E:ℕ→Set Ω) (n:ℕ):
    cylinderGridHit E (n+1)⊆cylinderGridHit E n∪((E n)ᶜ∩E (n+1)):=by
  intro a ha
  simp only [cylinderGridHit,mem_iUnion,Finset.mem_range,mem_union,mem_inter_iff,mem_compl_iff] at ha ⊢
  obtain ⟨i,hi,ha⟩:=ha
  by_cases h:i<n+1
  · left;exact ⟨i,h,ha⟩
  · have he:i=n+1:=by omega
    subst i
    by_cases hn:a∈E n
    · left;exact ⟨n,by omega,hn⟩
    · right;exact ⟨hn,ha⟩
theorem cylinderGridHit_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ] (E:ℕ→Set Ω)
    (hE:∀i,MeasurableSet (E i)) (m c:ℝ≥0∞) (hm:∀i,μ (E i)=m) (n:ℕ)
    (hc:∀i<n,μ (E i∩(E (i+1))ᶜ)≤c):
    μ (cylinderGridHit E n)≤m+n*c:=by
  induction n with
  | zero=>simpa [cylinderGridHit] using (hm 0).le
  | succ n ih=>
    calc
      _≤μ (cylinderGridHit E n∪((E n)ᶜ∩E (n+1))):=measure_mono (cylinderGridHit_succ_subset E n)
      _≤μ (cylinderGridHit E n)+μ ((E n)ᶜ∩E (n+1)):=measure_union_le _ _
      _≤m+n*c+c:=by
        apply add_le_add (ih fun i hi=>hc i (by omega))
        rw [stationary_enter_exit_equal μ (E n) (E (n+1)) (hE n) (hE _) (by rw [hm,hm])]
        exact hc n (by omega)
      _=_:=by push_cast;ring
theorem envCylinderGridHit_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D V:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (hA:∀η ξ:ActualPalmConfig,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A))
    (T:NNReal) (hT:0<T) (n:ℕ) (hsmall:(8*(∑z∈D,p z))*(rankMeshWidth 0 T n:ℝ)≤1/2):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      (cylinderGridHit (fun i=>envCylinderEvent D A (rankMeshTime 0 (rankMeshWidth 0 T n) i)) (n+1))≤
      actualPalmBernoulliMeasure ρ hρ hρ1 A *
        (1+(n+1:ℕ)*ENNReal.ofReal (localCylinderExitBound D V p (rankMeshWidth 0 T n:ℝ))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  have hd:0<d:=rankMeshWidth_pos 0 T hT n
  let E:=fun i=>envCylinderEvent D A (τ i)
  have hAm:MeasurableSet A:=actualPalmCylinderSetMeasurable ⟨V,hA⟩
  have hm:∀i,μ (E i)=actualPalmBernoulliMeasure ρ hρ hρ1 A:=fun i=>envCylinderEvent_stationary ρ hρ hρ1 D hD p hp A hAm (τ i)
  have hc:∀i<n+1,μ (E i∩(E (i+1))ᶜ)≤actualPalmBernoulliMeasure ρ hρ hρ1 A * ENNReal.ofReal (localCylinderExitBound D V p (d:ℝ)):=by
    intro i _
    have he:τ (i+1)=τ i+d:=rankMeshTime_succ 0 d i
    have hst:τ i<τ (i+1):=by rw [he];exact lt_add_of_pos_right _ hd
    have hei:((τ (i+1):ℝ)-(τ i:ℝ))=(d:ℝ):=by rw [he,NNReal.coe_add,add_sub_cancel_left]
    have H:=envCylinderExit_mass ρ hρ hρ1 D V hD p hp A hA (τ i) (τ (i+1)) hst (by rwa [hei])
    rwa [hei] at H
  have H:=cylinderGridHit_bound μ E (fun i=>envCylinderEvent_measurable D A hAm (τ i)) _ _ hm (n+1) hc
  apply H.trans_eq
  push_cast
  ring
#print axioms cylinderGridHit_measurable
#print axioms cylinderGridHit_succ_subset
#print axioms cylinderGridHit_bound
#print axioms envCylinderGridHit_bound
end
end ASEP1D
