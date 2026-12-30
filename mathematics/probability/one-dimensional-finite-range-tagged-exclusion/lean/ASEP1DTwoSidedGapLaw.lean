import ASEP1DGapPrefixLaw
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def reflectConfig (η:ℤ→Bool):ℤ→Bool:=fun x=>η (reflectRaw x)
def leftGapSequence (η:ℤ→Bool):ℕ→ℕ:=rightGapSequence (reflectConfig η)
theorem reflectConfig_measurable:Measurable reflectConfig:=
  measurable_pi_iff.mpr fun x=>measurable_pi_apply (reflectRaw x)
theorem leftGapSequence_measurable:Measurable leftGapSequence:=rightGapSequence_measurable.comp reflectConfig_measurable
theorem reflect_rightUnbounded (η:ℤ→Bool) (hu:∀k:ℤ,∃x≤k,η x=true):
    ∀k:ℤ,∃x≥k,reflectConfig η x=true:=by
  intro k
  obtain ⟨x,hx,he⟩:=hu (-1-k)
  refine ⟨-1-x,by omega,?_⟩
  change η (-1-(-1-x))=true
  convert he using 2 <;> omega
theorem twoSidedGapEvent_iff (η:ℤ→Bool) (g h:ℕ→ℕ) (m n:ℕ):
    η∈twoSidedGapEvent g h m n ↔ η∈gapPrefixEvent g m ∧ reflectConfig η∈gapPrefixEvent h n:=by
  constructor
  · rintro H
    refine ⟨⟨fun x hx=>H.1 x (Finset.mem_union_left _ hx),fun x hx=>H.2 x (Finset.mem_union_left _ hx)⟩,?_⟩
    constructor
    · intro x hx
      exact H.1 _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
    · intro x hx
      exact H.2 _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
  · rintro ⟨hR,hL⟩
    constructor
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hR.1 _ hx
      · obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
        exact hL.1 _ hy
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hR.2 _ hx
      · obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
        exact hL.2 _ hy
theorem actualTwoSidedGapPrefixLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (g h:ℕ→ℕ) (m n:ℕ):
    palmMeasure ρ hρ hρ1 {η|(∀i<m,rightGapSequence η i=g i) ∧ (∀i<n,leftGapSequence η i=h i)}=
     ENNReal.ofReal ((∏j∈Finset.range m,ρ*(1-ρ)^(g j))*(∏j∈Finset.range n,ρ*(1-ρ)^(h j))):=by
  have he:{η|(∀i<m,rightGapSequence η i=g i) ∧ (∀i<n,leftGapSequence η i=h i)}=ᵐ[palmMeasure ρ hρ hρ1] twoSidedGapEvent g h m n:=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hR hL
    exact propext ((twoSidedGapEvent_iff η g h m n).trans (and_congr (gapPrefix_iff η hR g m) (gapPrefix_iff (reflectConfig η) (reflect_rightUnbounded η hL) h n))).symm
  rw [measure_congr he,twoSidedGapProduct ρ hρ hρ1 g h m n]
theorem actualEnvTwoSidedGapPrefixLaw (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s:NNReal) (g h:ℕ→ℕ) (m n:ℕ):
    pathLaw S ρ hρ hρ1 p hp {a|(∀i<m,rightGapSequence (envAt S a s) i=g i) ∧ (∀i<n,leftGapSequence (envAt S a s) i=h i)}=
     ENNReal.ofReal ((∏j∈Finset.range m,ρ*(1-ρ)^(g j))*(∏j∈Finset.range n,ρ*(1-ρ)^(h j))):=by
  let A:Set (ℤ→Bool):={η|(∀i<m,rightGapSequence η i=g i) ∧ (∀i<n,leftGapSequence η i=h i)}
  have hf (f:(ℤ→Bool)→ℕ→ℕ) (hf:Measurable f) (w:ℕ→ℕ) (k:ℕ):MeasurableSet {η|∀i<k,f η i=w i}:=by
    have he:{η|∀i<k,f η i=w i}=⋂i:ℕ,if i<k then (fun η=>f η i)⁻¹'{w i} else Set.univ:=by
      ext η
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro H i;split_ifs with hi
        · exact H i hi
        · simp
      · intro H i hi;simpa [hi] using H i
    rw [he];apply MeasurableSet.iInter
    intro i;split_ifs
    · exact ((measurable_pi_apply i).comp hf) (measurableSet_singleton _)
    · exact MeasurableSet.univ
  have hm:MeasurableSet A:=(hf _ rightGapSequence_measurable g m).inter (hf _ leftGapSequence_measurable h n)
  change pathLaw S ρ hρ hρ1 p hp ((fun a=>envAt S a s)⁻¹'A)=_
  rw [←Measure.map_apply (envAt_measurable S s) hm,envAt_stationary S hS ρ hρ hρ1 p hp s]
  exact actualTwoSidedGapPrefixLaw ρ hρ hρ1 g h m n
#print axioms reflectConfig_measurable
#print axioms leftGapSequence_measurable
#print axioms reflect_rightUnbounded
#print axioms twoSidedGapEvent_iff
#print axioms actualTwoSidedGapPrefixLaw
#print axioms actualEnvTwoSidedGapPrefixLaw
end
end ASEP1D
