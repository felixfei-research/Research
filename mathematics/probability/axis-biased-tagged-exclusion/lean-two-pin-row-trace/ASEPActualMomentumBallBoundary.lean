import ASEPActualVacancyProjectionNorm
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus TopologicalSpace
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi):=⟨by positivity⟩

theorem actualCirclePuncturedNeBot:(nhdsWithin (0:UnitAddCircle) ({0}:Set UnitAddCircle)ᶜ).NeBot:=by
  let f:ℝ→UnitAddCircle:=fun x=>(x:UnitAddCircle)
  have hf:Continuous f:=AddCircle.continuous_mk' 1
  have ht:Tendsto f (nhdsWithin (0:ℝ) (Ioi 0)) (nhdsWithin 0 ({0}:Set UnitAddCircle)ᶜ):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with x hx hx'
      change f x≠0
      intro h
      have hx0:x=0:=(AddCircle.coe_eq_zero_iff_of_mem_Ico (show x∈Ico (0:ℝ) 1 from ⟨le_of_lt hx,hx'⟩)).mp h
      exact (ne_of_gt hx) hx0
  exact ht.neBot

theorem actualCircleLevelSqNull (t:ℝ):
    (volume:Measure UnitAddCircle) {z|actualPrincipalCoord z^2=t}=0:=by
  letI:(nhdsWithin (0:UnitAddCircle) ({0}:Set UnitAddCircle)ᶜ).NeBot:=actualCirclePuncturedNeBot
  letI:NoAtoms (volume:Measure UnitAddCircle):=Measure.IsAddHaarMeasure.noAtoms volume
  let q:=Real.sqrt t
  let A:UnitAddCircle:=unitToMomentum.symm (q:MomentumCircle)
  let B:UnitAddCircle:=unitToMomentum.symm ((-q):MomentumCircle)
  have hsub:{z:UnitAddCircle|actualPrincipalCoord z^2=t}⊆({A}:Set UnitAddCircle)∪{B}:=by
    intro z hz
    change actualPrincipalCoord z^2=t at hz
    have ht:0≤t:=hz ▸ sq_nonneg _
    have hq:q^2=t:=Real.sq_sqrt ht
    have hp:actualPrincipalCoord z=q∨actualPrincipalCoord z = -q:=sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hq.symm)
    rcases hp with hp|hp
    · apply Or.inl
      change z=A
      unfold A
      rw [←hp,actualPrincipalCoord_rep,Homeomorph.symm_apply_apply]
    · apply Or.inr
      change z=B
      change z=unitToMomentum.symm ((-q:ℝ):MomentumCircle)
      rw [←hp,actualPrincipalCoord_rep,Homeomorph.symm_apply_apply]
  have hA:(volume:Measure UnitAddCircle) {A}=0:=measure_singleton _
  have hB:(volume:Measure UnitAddCircle) {B}=0:=measure_singleton _
  exact le_antisymm ((measure_mono hsub).trans_eq (measure_union_null hA hB)) (zero_le _)

theorem actualTorusRadialBoundaryNull (δ:ℝ):
    (volume:Measure UnitTorus2) {z|physicalMomentumRadius z=δ}=0:=by
  let e:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>UnitAddCircle)
  let S:Set (UnitAddCircle×UnitAddCircle):={p|physicalMomentumRadius (e.symm p)=δ}
  have hS:MeasurableSet S:=(measurableSet_singleton δ).preimage (physicalMomentumRadius_continuous.measurable.comp e.symm.measurable)
  have hm:=measurePreserving_piFinTwo (fun _:Fin 2=>(volume:Measure UnitAddCircle))
  change MeasurePreserving e (volume:Measure UnitTorus2) ((volume:Measure UnitAddCircle).prod volume) at hm
  have he:e⁻¹' S={z:UnitTorus2|physicalMomentumRadius z=δ}:=by ext z;simp [S]
  rw [←he,hm.measure_preimage hS.nullMeasurableSet,Measure.prod_apply hS]
  have h (x:UnitAddCircle):(volume:Measure UnitAddCircle) (Prod.mk x ⁻¹' S)=0:=by
    have hs:(Prod.mk x ⁻¹' S)⊆{y:UnitAddCircle|actualPrincipalCoord y^2=δ^2-(actualPrincipalCoord x)^2}:=by
      intro y hy
      change physicalMomentumRadius (e.symm (x,y))=δ at hy
      have hh:=Real.sq_sqrt (show 0≤(actualPrincipalCoord x)^2+(actualPrincipalCoord y)^2 by positivity)
      change √((actualPrincipalCoord x)^2+(actualPrincipalCoord y)^2)=δ at hy
      rw [hy] at hh
      change actualPrincipalCoord y^2=_
      linarith
    exact le_antisymm ((measure_mono hs).trans_eq (actualCircleLevelSqNull _)) (zero_le _)
  simp_rw [h,lintegral_zero]

theorem actualFreeTotalRadiusBoundaryNull (n:ℕ) (hn:0<n) (δ:ℝ):
    ∀ᵐ z:FreeTupleTorus n ∂volume,physicalMomentumRadius (freeTotalMomentum z)≠δ:=by
  let μ:Measure UnitTorus2:=Measure.map (freeTotalMomentum (n:=n)) volume
  letI:μ.IsAddHaarMeasure:=Measure.isAddHaarMeasure_map volume (freeTotalMomentumHom n)
    (freeTotalMomentum_continuous n) (freeTotalMomentum_surjective n hn) (by rw [cocompact_eq_bot];exact tendsto_bot)
  letI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (freeTotalMomentum_continuous n).measurable.aemeasurable
  have h1:=Measure.addHaarMeasure_unique μ (⊤:PositiveCompacts UnitTorus2)
  have h2:=Measure.addHaarMeasure_unique (volume:Measure UnitTorus2) (⊤:PositiveCompacts UnitTorus2)
  simp only [PositiveCompacts.coe_top,measure_univ,one_smul] at h1 h2
  have hμ:μ=volume:=h1.trans h2.symm
  have hS:MeasurableSet {z:UnitTorus2|physicalMomentumRadius z=δ}:=(measurableSet_singleton δ).preimage physicalMomentumRadius_continuous.measurable
  have h0:(volume:Measure (FreeTupleTorus n)) ((freeTotalMomentum (n:=n))⁻¹'{z:UnitTorus2|physicalMomentumRadius z=δ})=0:=by
    rw [←Measure.map_apply (freeTotalMomentum_continuous n).measurable hS]
    change μ _=0
    rw [hμ]
    exact actualTorusRadialBoundaryNull δ
  exact measure_eq_zero_iff_ae_notMem.mp h0

#print axioms actualCircleLevelSqNull
#print axioms actualTorusRadialBoundaryNull
#print axioms actualFreeTotalRadiusBoundaryNull
end
end ASEPTwoPin
