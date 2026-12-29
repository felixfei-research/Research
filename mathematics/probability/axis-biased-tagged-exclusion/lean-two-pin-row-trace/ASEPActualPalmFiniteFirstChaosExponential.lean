import ASEPActualPalmBernoulliLinearExponential
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCylinderFirstChaosEval (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠1→g B=0) (η:Site→Bool):
    (actualCylinderEval ρ s V g η).re=∑x∈V,(g {x}).re*actualBulkCentered ρ s (η x):=by
  unfold actualCylinderEval
  let S:=V.image (fun x=>({x}:Finset Site))
  have hS:S⊆V.powerset:=by intro B hB;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hB;exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx)
  have hsum:∑B∈S,g B*(∏x∈B,(actualBulkCentered ρ s (η x):ℂ))=
      ∑B∈V.powerset,g B*(∏x∈B,(actualBulkCentered ρ s (η x):ℂ)):=by
    apply Finset.sum_subset hS
    intro B hB hnot
    rw [hg B (by intro hc;obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp hc;exact hnot (Finset.mem_image.mpr ⟨x,Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hB),rfl⟩)),zero_mul]
  rw [←hsum]
  unfold S
  rw [Finset.sum_image (fun _ _ _ _ h=>Finset.singleton_inj.mp h),Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Complex.mul_re]

theorem actualPalmBernoulliFiniteRealIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (F:({x:Site//x∈V}→Bool)→ℝ):
    (∫η,F (actualPalmFiniteRestriction V η) ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
      ∑a:({x:Site//x∈V}→Bool),actualBernoulliProductWeight ρ a*F a:=by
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
    ENNReal.toReal_ofReal (actualPalmBernoulliWeightNonneg ρ hρ.le hρ1.le a),smul_eq_mul]

theorem actualPalmFirstChaosFiniteExponential (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠1→g B=0) (c:ℝ) (hc:∀x∈V,|c*(g {x}).re|≤Real.sqrt (ρ*(1-ρ))):
    (∫η,Real.exp (c*(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).re) ∂actualPalmBernoulliMeasure ρ hρ hρ1)≤
      Real.exp (∑x∈V,(c*(g {x}).re)^2):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  let x: {z:Site//z∈V}→ℝ:=fun a=>c*(g {a.val}).re
  let F:=fun a:({z:Site//z∈V}→Bool)=>Real.exp (∑i,x i*actualBulkCentered ρ s (a i))
  have H:∀η,Real.exp (c*(actualCylinderEval ρ s V g η).re)=F (actualPalmFiniteRestriction V η):=by
    intro η
    rw [actualPalmCylinderFirstChaosEval ρ s V g hg,mul_sum]
    unfold F x actualPalmFiniteRestriction
    congr 1
    rw [←Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro a _
    ring
  change (∫η,Real.exp (c*(actualCylinderEval ρ s V g η).re) ∂actualPalmBernoulliMeasure ρ hρ hρ1)≤_
  simp_rw [H]
  rw [actualPalmBernoulliFiniteRealIntegral]
  have h:=actualPalmBernoulliProductExponential ρ s hρ.le hρ1.le hs hχ x (fun i=>hc i.val i.2)
  have he: (∑ i:{z:Site//z∈V},(x i)^2)=∑z∈V,(c*(g {z}).re)^2:=Finset.sum_attach V (fun z=>(c*(g {z}).re)^2)
  rw [he] at h
  convert h using 1
  unfold F
  congr
  exact Subsingleton.elim _ _

#print axioms actualPalmCylinderFirstChaosEval
#print axioms actualPalmBernoulliFiniteRealIntegral
#print axioms actualPalmFirstChaosFiniteExponential
end
end ASEPTwoPin
