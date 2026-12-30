import ASEP1DOrdinaryBulkUpdate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def patternEvent (A B:Finset ℤ):Set (ℤ→Bool):={η|(∀x∈A,η x=true)∧(∀x∈B,η x=false)}
def patternMask (A B:Finset ℤ):{x:ℤ//x∈A∪B}→Bool:=fun x=>decide (x.1∈A)
theorem patternEvent_preimage (A B:Finset ℤ) (hAB:Disjoint A B):
    patternEvent A B=finiteRestriction (A∪B) ⁻¹' {patternMask A B}:=by
  ext η
  simp only [patternEvent,Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hA,hB⟩
    funext x
    change η x.1=decide (x.1∈A)
    rcases Finset.mem_union.mp x.2 with hx|hx
    · simp [hx,hA _ hx]
    · have hy:x.1∉A:=fun ha=>Finset.disjoint_left.mp hAB ha hx
      simp [hy,hB _ hx]
  · intro h
    constructor
    · intro x hx
      simpa [finiteRestriction,patternMask,hx] using congrFun h ⟨x,Finset.mem_union_left B hx⟩
    · intro x hx
      have hy:x∉A:=fun ha=>Finset.disjoint_left.mp hAB ha hx
      simpa [finiteRestriction,patternMask,hy] using congrFun h ⟨x,Finset.mem_union_right A hx⟩
theorem patternEvent_measurable (A B:Finset ℤ) (hAB:Disjoint A B):MeasurableSet (patternEvent A B):=by
  rw [patternEvent_preimage A B hAB]
  exact (finiteRestriction_measurable _) (measurableSet_singleton _)
theorem patternMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (A B:Finset ℤ) (hAB:Disjoint A B):
    palmMeasure ρ hρ hρ1 (patternEvent A B)=ENNReal.ofReal (ρ^A.card*(1-ρ)^B.card):=by
  rw [patternEvent_preimage A B hAB,←Measure.map_apply (finiteRestriction_measurable _) (measurableSet_singleton _),finiteMarginal]
  congr 1
  unfold actualBernoulliProductWeight patternMask
  rw [Finset.prod_coe_sort (A∪B) (fun x:ℤ=>actualBulkBernoulliWeight ρ (decide (x∈A)))]
  rw [Finset.prod_union hAB]
  congr 1
  · rw [←Finset.prod_const ρ]
    apply Finset.prod_congr rfl
    intro x hx;simp [actualBulkBernoulliWeight,hx]
  · rw [←Finset.prod_const (1-ρ)]
    apply Finset.prod_congr rfl
    intro x hx
    have hy:x∉A:=fun ha=>Finset.disjoint_left.mp hAB ha hx
    simp [actualBulkBernoulliWeight,hy]
theorem actual_envAt_patternMass (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s:NNReal) (A B:Finset ℤ) (hAB:Disjoint A B):
    pathLaw S ρ hρ hρ1 p hp ((fun a=>envAt S a s)⁻¹'patternEvent A B)=ENNReal.ofReal (ρ^A.card*(1-ρ)^B.card):=by
  rw [←Measure.map_apply (envAt_measurable S s) (patternEvent_measurable A B hAB),envAt_stationary S hS ρ hρ hρ1 p hp s,patternMass ρ hρ hρ1 A B hAB]
#print axioms patternEvent_preimage
#print axioms patternEvent_measurable
#print axioms patternMass
#print axioms actual_envAt_patternMass
end
end ASEP1D
