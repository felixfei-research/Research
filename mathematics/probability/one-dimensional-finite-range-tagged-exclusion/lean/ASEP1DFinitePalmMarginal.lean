import ASEP1DStationaryPalm
import ASEPActualPalmBernoulliFiniteMarginal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def lineFinEquiv (S:Finset ℤ):{x:ℤ//x∈S}≃{z:Site//z∈embeddedSupport S}:=
  Equiv.ofBijective (fun x=>⟨lineSite x.1,Finset.mem_map.mpr ⟨x.1,x.2,rfl⟩⟩) (by
    constructor
    · intro a b h;apply Subtype.ext;exact lineSite_injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨x,hx,h⟩:=Finset.mem_map.mp z.2
      exact ⟨⟨x,hx⟩,Subtype.ext h⟩)
def finiteRestriction (S:Finset ℤ) (η:ℤ→Bool):{x:ℤ//x∈S}→Bool:=fun x=>η x.1
theorem finiteRestriction_measurable (S:Finset ℤ):Measurable (finiteRestriction S):=
  measurable_pi_iff.mpr fun x=>measurable_pi_apply x.1
theorem finiteMarginal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (a:{x:ℤ//x∈S}→Bool):
    Measure.map (finiteRestriction S) (palmMeasure ρ hρ hρ1) {a}=ENNReal.ofReal (actualBernoulliProductWeight ρ a):=by
  let b:{z:Site//z∈embeddedSupport S}→Bool:=a∘(lineFinEquiv S).symm
  unfold palmMeasure
  rw [Measure.map_map (finiteRestriction_measurable S) lineConfig_measurable]
  rw [Measure.map_apply ((finiteRestriction_measurable S).comp lineConfig_measurable) (measurableSet_singleton _)]
  have he:(finiteRestriction S∘lineConfig) ⁻¹' {a}=actualPalmFiniteRestriction (embeddedSupport S) ⁻¹' {b}:=by
    ext η
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h
      funext z
      obtain ⟨x,rfl⟩:∃x,lineFinEquiv S x=z:=(lineFinEquiv S).surjective z
      have hh:=congrFun h x
      simpa [finiteRestriction,lineConfig,actualPalmFiniteRestriction,lineFinEquiv,b] using hh
    · intro h
      funext x
      have hh:=congrFun h (lineFinEquiv S x)
      simpa [finiteRestriction,lineConfig,actualPalmFiniteRestriction,lineFinEquiv,b] using hh
  rw [he,←Measure.map_apply (actualPalmFiniteRestrictionMeasurable _) (measurableSet_singleton _),actualPalmBernoulliFiniteMarginal]
  congr 1
  unfold actualBernoulliProductWeight
  exact Fintype.prod_equiv (lineFinEquiv S).symm _ _ (fun z=>rfl)
#print axioms lineFinEquiv
#print axioms finiteRestriction_measurable
#print axioms finiteMarginal
end
end ASEP1D
