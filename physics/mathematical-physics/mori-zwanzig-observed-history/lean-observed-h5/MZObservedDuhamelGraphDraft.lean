import MZObservedDuhamelContinuityDraft

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option maxHeartbeats 1400000 in
theorem observed_forcing_integrated_graph
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (h : ℝ → H) (t : ℝ) (ht : 0≤t) (hh : IntegrableOn h (Ioc 0 t)) :
    InGeneratorGraph U (primitive (MZRawDyson.forcingU U h) t)
      (MZRawDyson.forcingU U h t-primitive h t) := by
  by_cases ht0 : 0<t
  · let W := fun s => MZRawDyson.primitiveU U (t-s) (h s)
    let B := fun s => U (t-s) (h s)
    let μ : Measure ℝ := volume.restrict (Ioc 0 t)
    have hb : ∀ s∈Icc 0 t, ∀ v, ‖U s v‖ ≤ 1 * ‖v‖ :=
      fun s hs v=> by simpa using hc s hs.1 v
    obtain ⟨hW,_,hFE⟩ := MZRawDyson.duhamel_fubini U hU ht0 (show (0:ℝ)≤1 by norm_num) hb h hh
    have hB : Integrable B μ := by
      have hJ := MZRawDyson.joint_clamped U hU ht (show (0:ℝ)≤1 by norm_num) hb
      let D : ℝ → H := fun s => U (MZRawDyson.cutTime t (t-s)) (h s)
      have hDM : AEStronglyMeasurable D μ := hJ.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
      have hD : Integrable D μ := hh.norm.mono' hDM
        (Filter.Eventually.of_forall fun s => hc _ (observed_cutTime_mem t ht _).1 _)
      refine hD.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change U (MZRawDyson.cutTime t (t-s)) (h s)=U (t-s) (h s)
      rw [observed_cutTime_eq t _ ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩]
    have hA (s : ℝ) (hs : s∈Ioc 0 t) :
        InGeneratorGraph U (W s) (B s-h s) := by
      have hd := feedback_semigroup_primitive_graph U hU.1 hU.2.2 hU.2.1 (h s) (t-s) (sub_nonneg.mpr hs.2)
      have hW' : primitive (feedbackOrbit U (h s)) (t-s)=W s := by
        unfold primitive W MZRawDyson.primitiveU
        apply intervalIntegral.integral_congr
        intro x hx
        have hxp := (show x∈Icc 0 (t-s) by simpa only [uIcc_of_le (sub_nonneg.mpr hs.2)] using hx).1
        simp only [feedbackOrbit,max_eq_left hxp]
      rwa [hW'] at hd
    have hg := generatorGraph_integral U hU.1 hc hU.2.2 hU.2.1 W (B-h) hW
      (hB.sub hh) ((ae_restrict_mem measurableSet_Ioc).mono hA)
    have hEq : primitive (MZRawDyson.forcingU U h) t = ∫ s, W s ∂μ := by
      change MZRaw.prim (MZRawDyson.forcingU U h) t = _
      rw [hFE]
      exact intervalIntegral.integral_of_le ht
    have hV : MZRawDyson.forcingU U h t-primitive h t = ∫ s, (B-h) s ∂μ := by
      change _ = ∫ s, B s-h s ∂μ
      rw [integral_sub hB hh]
      simp only [MZRawDyson.forcingU,primitive,intervalIntegral.integral_of_le ht,B,μ]
    rwa [←hEq,←hV] at hg
  · have ht' : t=0 := le_antisymm (le_of_not_gt ht0) ht
    subst t
    simp only [primitive,MZRawDyson.forcingU,intervalIntegral.integral_same,sub_zero]
    unfold InGeneratorGraph
    simpa only [map_zero] using (hasDerivWithinAt_const (x:=0) (s:=Ici (0:ℝ)) (c:=(0:H)))

#print axioms observed_forcing_integrated_graph
end MZResidue
