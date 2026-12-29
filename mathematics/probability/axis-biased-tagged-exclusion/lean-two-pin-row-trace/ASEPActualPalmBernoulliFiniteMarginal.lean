import ASEPActualPalmBernoulliMeasure
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def actualPalmFiniteRestriction (V:Finset Site) (η:Site→Bool):({x:Site//x∈V}→Bool):=fun x=>η x.1

theorem actualPalmFiniteRestrictionMeasurable (V:Finset Site):Measurable (actualPalmFiniteRestriction V):=
  measurable_pi_iff.mpr fun x=>measurable_pi_apply x.1

theorem actualPalmFiniteRestrictionMask (V:Finset Site) (a:({x:Site//x∈V}→Bool)):
    actualPalmFiniteRestriction V (actualCylinderMaskExtend V a)=a:=by
  funext x;unfold actualPalmFiniteRestriction actualCylinderMaskExtend;rw [dif_pos x.2]

theorem actualPalmBernoulliFiniteMarginal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (a:({x:Site//x∈V}→Bool)):
    Measure.map (actualPalmFiniteRestriction V) (actualPalmBernoulliMeasure ρ hρ hρ1) {a}=ENNReal.ofReal (actualBernoulliProductWeight ρ a):=by
  rw [Measure.map_apply (actualPalmFiniteRestrictionMeasurable V) (measurableSet_singleton _)]
  rw [actualPalmCylinderSetMassFiniteWeights ρ hρ hρ1 _ V]
  · simp_rw [Set.mem_preimage,actualPalmFiniteRestrictionMask,Set.mem_singleton_iff]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb;simp [hb]
    · simp
  · intro η ξ h
    have he:actualPalmFiniteRestriction V η=actualPalmFiniteRestriction V ξ:=by funext x;exact h x x.2
    rw [Set.mem_preimage,Set.mem_preimage,he]

theorem actualPalmBernoulliFiniteIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (F:({x:Site//x∈V}→Bool)→ℂ):
    (∫η,F (actualPalmFiniteRestriction V η) ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
      ∑a:({x:Site//x∈V}→Bool),(actualBernoulliProductWeight ρ a:ℂ)*F a:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let ν:=Measure.map (actualPalmFiniteRestriction V) μ
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  haveI:IsProbabilityMeasure ν:=⟨by unfold ν;rw [Measure.map_apply (actualPalmFiniteRestrictionMeasurable V) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have hF:Measurable F:=Measurable.of_discrete
  change (∫η,F (actualPalmFiniteRestriction V η) ∂μ)=_
  rw [←integral_map (actualPalmFiniteRestrictionMeasurable V).aemeasurable hF.stronglyMeasurable.aestronglyMeasurable]
  change (∫a,F a ∂ν)=_
  rw [integral_fintype F Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.real,show ν {a}=ENNReal.ofReal (actualBernoulliProductWeight ρ a) from actualPalmBernoulliFiniteMarginal ρ hρ hρ1 V a,
    ENNReal.toReal_ofReal (actualPalmBernoulliWeightNonneg ρ hρ.le hρ1.le a),Complex.real_smul]

theorem actualPalmBernoulliCylinderIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):
    (∫η,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=g ∅:=by
  let F:=fun a:({x:Site//x∈V}→Bool)=>actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g (actualCylinderMaskExtend V a)
  have h:∀η,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η=F (actualPalmFiniteRestriction V η):=by
    intro η
    unfold F actualPalmFiniteRestriction
    unfold actualCylinderEval
    apply Finset.sum_congr rfl
    intro B hB
    congr 1
    apply Finset.prod_congr rfl
    intro x hx
    have hxV:=Finset.mem_powerset.mp hB hx
    simp [actualCylinderMaskExtend,hxV]
  simp_rw [h]
  rw [actualPalmBernoulliFiniteIntegral]
  exact actualPalmCylinderMeanWeight ρ hρ hρ1 V g hg
#print axioms actualPalmFiniteRestrictionMeasurable
#print axioms actualPalmBernoulliFiniteMarginal
#print axioms actualPalmBernoulliFiniteIntegral
#print axioms actualPalmBernoulliCylinderIntegral
end
end ASEPTwoPin
