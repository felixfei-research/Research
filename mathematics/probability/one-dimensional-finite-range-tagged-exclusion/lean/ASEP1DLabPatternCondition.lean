import ASEP1DLinePalmProductMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labFillOrigin (b:Bool) (η:ℤ→Bool) (x:ℤ):Bool:=if x=0 then b else η (squeeze x)
theorem labFillOrigin_measurable (b:Bool):Measurable (labFillOrigin b):=by
  apply measurable_pi_lambda
  intro x
  unfold labFillOrigin
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
def squeezeErase (A:Finset ℤ):Finset ℤ:=(A.erase 0).image squeeze
theorem squeezeErase_card (A:Finset ℤ):(squeezeErase A).card=(A.erase 0).card:=by
  unfold squeezeErase
  apply Finset.card_image_of_injOn
  intro x hx y hy h
  exact squeeze_injective_nonzero (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1 h
theorem squeezeErase_disjoint (A B:Finset ℤ) (h:Disjoint A B):Disjoint (squeezeErase A) (squeezeErase B):=by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hw
  have hxy:=squeeze_injective_nonzero (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hx).1 he
  subst y
  exact Finset.disjoint_left.mp h (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2
theorem labFillOrigin_pattern (b:Bool) (A B:Finset ℤ):
    labFillOrigin b ⁻¹' patternEvent A B=
    if (0∈A→b=true)∧(0∈B→b=false) then patternEvent (squeezeErase A) (squeezeErase B) else ∅:=by
  ext η
  simp only [Set.mem_preimage]
  by_cases h:(0∈A→b=true)∧(0∈B→b=false)
  · rw [if_pos h]
    constructor
    · rintro ⟨hA,hB⟩
      refine ⟨?_,?_⟩
      · intro x hx
        obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
        simpa [labFillOrigin,(Finset.mem_erase.mp hu).1] using hA u (Finset.mem_erase.mp hu).2
      · intro x hx
        obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
        simpa [labFillOrigin,(Finset.mem_erase.mp hu).1] using hB u (Finset.mem_erase.mp hu).2
    · rintro ⟨hA,hB⟩
      refine ⟨?_,?_⟩
      · intro u hu
        by_cases h0:u=0
        · subst u;simpa [labFillOrigin] using h.1 hu
        · simpa [labFillOrigin,h0] using hA (squeeze u) (Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨h0,hu⟩,rfl⟩)
      · intro u hu
        by_cases h0:u=0
        · subst u;simpa [labFillOrigin] using h.2 hu
        · simpa [labFillOrigin,h0] using hB (squeeze u) (Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨h0,hu⟩,rfl⟩)
  · rw [if_neg h]
    refine ⟨?_,fun H=>False.elim H⟩
    rintro ⟨hA,hB⟩
    exact h ⟨fun hz=>by simpa [labFillOrigin] using hA 0 hz,fun hz=>by simpa [labFillOrigin] using hB 0 hz⟩
theorem labFillOrigin_patternMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (b:Bool) (A B:Finset ℤ) (hAB:Disjoint A B):
    Measure.map (labFillOrigin b) (palmMeasure ρ hρ hρ1) (patternEvent A B)=
    if (0∈A→b=true)∧(0∈B→b=false) then ENNReal.ofReal (ρ^(A.erase 0).card*(1-ρ)^(B.erase 0).card) else 0:=by
  rw [Measure.map_apply (labFillOrigin_measurable b) (patternEvent_measurable A B hAB),labFillOrigin_pattern]
  split_ifs
  · rw [patternMass ρ hρ hρ1 _ _ (squeezeErase_disjoint A B hAB),squeezeErase_card,squeezeErase_card]
  · exact measure_empty
#print axioms labFillOrigin_measurable
#print axioms squeezeErase_card
#print axioms squeezeErase_disjoint
#print axioms labFillOrigin_pattern
#print axioms labFillOrigin_patternMass
end
end ASEP1D
