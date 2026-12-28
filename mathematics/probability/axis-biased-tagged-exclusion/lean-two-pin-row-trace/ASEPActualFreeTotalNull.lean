import ASEPActualFreeLogWeight
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=by
  change Measure.IsAddHaarMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem unitTorus2_zero_punctured_neBot:(nhdsWithin (0:UnitTorus2) ({0}:Set UnitTorus2)ᶜ).NeBot:=by
  let f:ℝ→UnitTorus2:=fun x=>![((x:ℝ):UnitAddCircle),0]
  have hf:Continuous f:=by
    apply continuous_pi;intro j;fin_cases j
    · exact AddCircle.continuous_mk' 1
    · exact continuous_const
  have h0:f 0=0:=by funext j;fin_cases j <;> simp [f]
  have ht:Tendsto f (nhdsWithin (0:ℝ) (Ioi 0)) (nhdsWithin 0 ({0}:Set UnitTorus2)ᶜ):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · rw [←h0];exact (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with x hx hx'
      change f x≠0
      intro h
      have h1:(x:UnitAddCircle)=0:=congrFun h 0
      have hx0:x=0:=(AddCircle.coe_eq_zero_iff_of_mem_Ico (show x∈Ico (0:ℝ) 1 from ⟨le_of_lt hx,hx'⟩)).mp h1
      exact (ne_of_gt hx) hx0
  exact ht.neBot

def freeTotalMomentumHom (n:ℕ):FreeTupleTorus n→+UnitTorus2 where
  toFun:=freeTotalMomentum
  map_zero':=by funext j;simp [freeTotalMomentum]
  map_add' x y:=by funext j;simp [freeTotalMomentum,Finset.sum_add_distrib]

theorem freeTotalMomentum_surjective (n:ℕ) (hn:0<n):Function.Surjective (freeTotalMomentum (n:=n)):=by
  classical
  intro z
  let i:Fin n:=⟨0,hn⟩
  refine ⟨fun a=>if a.1=i then z a.2 else 0,?_⟩
  funext j
  unfold freeTotalMomentum
  simp

theorem freeTotalMomentum_zero_ae (n:ℕ) (hn:0<n):
    ∀ᵐ z:FreeTupleTorus n ∂volume,freeTotalMomentum z≠0:=by
  letI:(nhdsWithin (0:UnitTorus2) ({0}:Set UnitTorus2)ᶜ).NeBot:=unitTorus2_zero_punctured_neBot
  let μ:Measure UnitTorus2:=Measure.map (freeTotalMomentum (n:=n)) volume
  letI:μ.IsAddHaarMeasure:=Measure.isAddHaarMeasure_map volume (freeTotalMomentumHom n)
    (freeTotalMomentum_continuous n) (freeTotalMomentum_surjective n hn) (by rw [cocompact_eq_bot];exact tendsto_bot)
  letI:NoAtoms μ:=Measure.IsAddHaarMeasure.noAtoms μ
  have h:μ {0}=0:=measure_singleton _
  have he:(volume:Measure (FreeTupleTorus n)) ((freeTotalMomentum (n:=n)) ⁻¹' {0})=0:=by
    rw [←Measure.map_apply (freeTotalMomentum_continuous n).measurable (measurableSet_singleton _)]
    exact h
  exact measure_eq_zero_iff_ae_notMem.mp he

theorem physicalMomentumRadius_zero_imp (z:UnitTorus2) (h:physicalMomentumRadius z=0):z=0:=by
  have h0:(actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2=0:=by
    have hsq:=Real.sq_sqrt (show 0≤(actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2 by positivity)
    change √((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2)=0 at h
    rw [h] at hsq;simpa using hsq.symm
  have h1:actualPrincipalCoord (z 0)=0:=by nlinarith [sq_nonneg (actualPrincipalCoord (z 1))]
  have h2:actualPrincipalCoord (z 1)=0:=by nlinarith [sq_nonneg (actualPrincipalCoord (z 0))]
  rw [←actualPrincipalCoord_torus z,h1,h2]
  have hZ:unitToMomentum (0:UnitAddCircle)=0:=by simpa using unitToMomentum_mk 0
  have hS:unitToMomentum.symm (0:MomentumCircle)=0:=by rw [←hZ,Homeomorph.symm_apply_apply]
  funext i;fin_cases i <;> simpa [realToUnitTorus] using hS
theorem freeTotalMomentum_radius_ae (n:ℕ) (hn:0<n):
    ∀ᵐ z:FreeTupleTorus n ∂volume,physicalMomentumRadius (freeTotalMomentum z)≠0:=by
  filter_upwards [freeTotalMomentum_zero_ae n hn] with z hz h
  exact hz (physicalMomentumRadius_zero_imp _ h)

#print axioms freeTotalMomentum_radius_ae
end
end ASEPTwoPin
