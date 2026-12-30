import ASEP1DDeterministicOrderArrowInverse
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def LineCylinderSet (A:Set (ℤ→Bool)):Prop:=
  ∃V:Finset ℤ,∀η ξ:ℤ→Bool,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A)
def lineMaskExtend (V:Finset ℤ) (b:{x:ℤ//x∈V}→Bool):ℤ→Bool:=
  fun x=>if hx:x∈V then b ⟨x,hx⟩ else false
theorem lineCylinderSet_preimage (A:Set (ℤ→Bool)) (V:Finset ℤ) (h:∀η ξ:ℤ→Bool,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A)):
    A=finiteRestriction V ⁻¹' (lineMaskExtend V ⁻¹' A):=by
  ext η
  change η∈A↔lineMaskExtend V (finiteRestriction V η)∈A
  exact h η _ (fun x hx=>by simp [lineMaskExtend,finiteRestriction,hx])
theorem lineCylinderSet_measurable (A:Set (ℤ→Bool)) (hA:LineCylinderSet A):MeasurableSet A:=by
  obtain ⟨V,hV⟩:=hA
  rw [lineCylinderSet_preimage A V hV]
  exact (MeasurableSet.of_discrete).preimage (finiteRestriction_measurable V)
theorem lineCylinderGenerate:
    (inferInstance:MeasurableSpace (ℤ→Bool))=MeasurableSpace.generateFrom {s|LineCylinderSet s}:=by
  apply le_antisymm
  · change MeasurableSpace.pi≤_
    unfold MeasurableSpace.pi
    apply iSup_le
    intro x s hs
    obtain ⟨t,ht,rfl⟩:=MeasurableSpace.measurableSet_comap.mp hs
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{x},fun η ξ h=>by simpa [Set.mem_preimage] using congrArg (fun z:Bool=>z∈t) (h x (Finset.mem_singleton_self _)) |>.to_iff⟩
  · exact MeasurableSpace.generateFrom_le (fun s hs=>lineCylinderSet_measurable s hs)
theorem lineCylinderPiSystem:IsPiSystem {s:Set (ℤ→Bool)|LineCylinderSet s}:=by
  intro s hs t ht _
  obtain ⟨V,hV⟩:=hs
  obtain ⟨W,hW⟩:=ht
  refine ⟨V∪W,fun η ξ h=>?_⟩
  simp only [mem_inter_iff,hV η ξ (fun x hx=>h x (Finset.mem_union_left _ hx)),hW η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))]
theorem lineCylinderProbabilityExt (μ ν:Measure (ℤ→Bool)) [IsProbabilityMeasure μ]
    (h:∀s,LineCylinderSet s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|LineCylinderSet s} (fun _:ℕ=>univ) lineCylinderGenerate lineCylinderPiSystem
  · change (⋃_:ℕ,(univ:Set (ℤ→Bool)))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _=>Iff.rfl⟩
  · intro i;rw [measure_univ];exact ENNReal.one_ne_top
  · exact h
theorem finiteRestriction_pattern (V:Finset ℤ) (b:{x:ℤ//x∈V}→Bool):
    ∃A B:Finset ℤ,Disjoint A B∧finiteRestriction V ⁻¹' {b}=patternEvent A B:=by
  let A:=V.filter (fun x=>lineMaskExtend V b x=true)
  let B:=V.filter (fun x=>lineMaskExtend V b x=false)
  have hAB:Disjoint A B:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Bool.noConfusion ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  refine ⟨A,B,hAB,?_⟩
  ext η
  simp only [Set.mem_preimage,Set.mem_singleton_iff,patternEvent,Set.mem_setOf_eq]
  constructor
  · intro he;constructor
    · intro x hx;obtain ⟨hxV,hxB⟩:=Finset.mem_filter.mp hx;simpa [finiteRestriction,lineMaskExtend,hxV] using (congrFun he ⟨x,hxV⟩).trans (by simpa [lineMaskExtend,hxV] using hxB)
    · intro x hx;obtain ⟨hxV,hxB⟩:=Finset.mem_filter.mp hx;simpa [finiteRestriction,lineMaskExtend,hxV] using (congrFun he ⟨x,hxV⟩).trans (by simpa [lineMaskExtend,hxV] using hxB)
  · rintro ⟨hA,hB⟩;funext x
    cases hb:b x
    · have hx:x.1∈B:=Finset.mem_filter.mpr ⟨x.2,by simpa [lineMaskExtend,x.2] using hb⟩
      exact hB _ hx
    · have hx:x.1∈A:=Finset.mem_filter.mpr ⟨x.2,by simpa [lineMaskExtend,x.2] using hb⟩
      exact hA _ hx
theorem linePermutation_pattern (e:ℤ≃ℤ) (A B:Finset ℤ):
    (fun η:ℤ→Bool=>η∘e) ⁻¹' patternEvent A B=patternEvent (A.map e.toEmbedding) (B.map e.toEmbedding):=by
  ext η
  simp only [Set.mem_preimage,patternEvent,mem_setOf_eq,Function.comp_apply,Finset.mem_map,Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hA,hB⟩;constructor
    · rintro x ⟨i,hi,rfl⟩;exact hA i hi
    · rintro x ⟨i,hi,rfl⟩;exact hB i hi
  · rintro ⟨hA,hB⟩;constructor
    · intro x hx;exact hA (e x) ⟨x,hx,rfl⟩
    · intro x hx;exact hB (e x) ⟨x,hx,rfl⟩
theorem linePermutation_preservesPalm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (e:ℤ≃ℤ):
    Measure.map (fun η:ℤ→Bool=>η∘e) (palmMeasure ρ hρ hρ1)=palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let f:=fun η:ℤ→Bool=>η∘e
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  let ν:=Measure.map f μ
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hf.aemeasurable
  apply lineCylinderProbabilityExt ν μ
  intro A hA
  obtain ⟨V,hV⟩:=hA
  rw [lineCylinderSet_preimage A V hV,←Measure.map_apply (finiteRestriction_measurable _) (MeasurableSet.of_discrete),
    ←Measure.map_apply (finiteRestriction_measurable _) (MeasurableSet.of_discrete)]
  have he:Measure.map (finiteRestriction V) ν=Measure.map (finiteRestriction V) μ:=by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply (finiteRestriction_measurable _) (measurableSet_singleton _),Measure.map_apply (finiteRestriction_measurable _) (measurableSet_singleton _)]
    obtain ⟨C,E,hCE,he⟩:=finiteRestriction_pattern V b
    rw [he]
    unfold ν
    rw [Measure.map_apply hf (patternEvent_measurable C E hCE)]
    unfold f
    have hd:Disjoint (C.map e.toEmbedding) (E.map e.toEmbedding):=by
      apply Finset.disjoint_left.mpr;intro x hx hy
      obtain ⟨i,hi,hix⟩:=Finset.mem_map.mp hx
      obtain ⟨j,hj,hjx⟩:=Finset.mem_map.mp hy
      have he:i=j:=e.injective (hix.trans hjx.symm)
      subst j;exact Finset.disjoint_left.mp hCE hi hj
    rw [linePermutation_pattern,patternMass ρ hρ hρ1 _ _ hd,patternMass ρ hρ hρ1 C E hCE,Finset.card_map,Finset.card_map]
  rw [he]
#print axioms lineCylinderSet_preimage
#print axioms lineCylinderSet_measurable
#print axioms lineCylinderGenerate
#print axioms lineCylinderPiSystem
#print axioms lineCylinderProbabilityExt
#print axioms finiteRestriction_pattern
#print axioms linePermutation_pattern
#print axioms linePermutation_preservesPalm
end
end ASEP1D
