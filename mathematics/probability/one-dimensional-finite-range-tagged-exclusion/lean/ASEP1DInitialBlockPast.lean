import ASEP1DInitialRayBlockMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
def lineFinitePast (V:Finset ℤ):MeasurableSpace (ℤ→Bool):=MeasurableSpace.comap (finiteRestriction V) inferInstance
theorem lineFinitePast_le (V:Finset ℤ):lineFinitePast V≤(inferInstance:MeasurableSpace (ℤ→Bool)):=(finiteRestriction_measurable V).comap_le
theorem lineFinitePast_mono {V W:Finset ℤ} (hVW:V⊆W):lineFinitePast V≤lineFinitePast W:=by
  intro B hB
  obtain ⟨C,hC,hEq⟩:=MeasurableSpace.measurableSet_comap.mp hB
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨(fun (x:W→Bool) (i:V)=>x ⟨i,hVW i.property⟩) ⁻¹' C,MeasurableSet.of_discrete,?_⟩
  rw [←hEq]
  rfl
theorem lineFinitePast_function (V:Finset ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (hFV:orderCylinderSupport V F):
    @StronglyMeasurable _ ℝ _ (lineFinitePast V) F:=by
  apply Measurable.stronglyMeasurable
  intro B hB
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨(F∘lineMaskExtend V)⁻¹'B,MeasurableSet.of_discrete,?_⟩
  ext η
  have H:F (lineMaskExtend V (finiteRestriction V η))=F η:=by
    apply hFV
    intro i hi
    simp [lineMaskExtend,finiteRestriction,hi]
  change F (lineMaskExtend V (finiteRestriction V η))∈B↔F η∈B
  rw [H]
theorem lineFinitePast_indicator_support (V:Finset ℤ) (B:Set (ℤ→Bool)) (hB:@MeasurableSet _ (lineFinitePast V) B):
    orderCylinderSupport V (B.indicator (fun _=>(1:ℝ))):=by
  obtain ⟨C,hC,hEq⟩:=MeasurableSpace.measurableSet_comap.mp hB
  intro η ξ he
  rw [←hEq]
  have H:finiteRestriction V η=finiteRestriction V ξ:=by
    funext i
    exact he i i.property
  simp [Set.indicator_apply,H]
theorem initialRayBlockSet_mono (positive:Bool) (l:ℕ):Monotone (initialRayBlockSet positive l):=by
  intro r s hrs
  change initialRayBlockSet positive l r⊆initialRayBlockSet positive l s
  unfold initialRayBlockSet
  rw [Finset.map_subset_map]
  intro j hj
  rw [Finset.mem_Ico] at hj ⊢
  exact ⟨hj.1,hj.2.trans_le hrs⟩
theorem initialRayBlock_pastZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (l r s:ℕ) (hlr:l≤r) (hrs:r≤s)
    (B:Set (ℤ→Bool)) (hB:@MeasurableSet _ (lineFinitePast (initialRayBlockSet positive l r)) B):
    (∫η in B,initialRayBlock ρ positive l s η-initialRayBlock ρ positive l r η∂palmMeasure ρ hρ hρ1)=0:=by
  let V:=initialRayBlockSet positive l r
  let W:=initialRayBlockSet positive r s
  let F:=B.indicator (fun _=>(1:ℝ))
  let G:=initialRayBlock ρ positive r s
  have hB':MeasurableSet B:=lineFinitePast_le V B hB
  have hF:Measurable F:=measurable_const.indicator hB'
  have hG:Measurable G:=initialRayBlock_measurable ρ positive r s
  have HI:=lineCylinder_disjointIndep ρ hρ hρ1 V W (initialRayBlockSet_disjoint positive l r s) F G hF hG (lineFinitePast_indicator_support V B hB) (initialRayBlock_support ρ positive r s)
  have H:=indepFun_integral_mul_real (palmMeasure ρ hρ hρ1) F G hF hG HI
  rw [initialRayBlock_mean ρ hρ hρ1 positive r s,mul_zero] at H
  have hEq:(fun η=>F η*G η)=B.indicator G:=by
    funext η
    unfold F
    by_cases h:η∈B <;> simp [Set.indicator_apply,h]
  rw [hEq,integral_indicator hB'] at H
  have e(η:ℤ→Bool):initialRayBlock ρ positive l s η-initialRayBlock ρ positive l r η=G η:=by unfold G;linarith [initialRayBlock_add ρ positive l r s hlr hrs η]
  simp_rw [e]
  exact H
#print axioms lineFinitePast_le
#print axioms lineFinitePast_mono
#print axioms lineFinitePast_function
#print axioms lineFinitePast_indicator_support
#print axioms initialRayBlockSet_mono
#print axioms initialRayBlock_pastZero
end
end ASEP1D
