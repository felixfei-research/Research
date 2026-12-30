import ASEP1DOrderArrowBranchPermutation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderArrowBranch (u z d:ℤ):Set (ℤ→Bool):=
  {η|labTwoSided η∧palmOccupation η u=true∧palmOccupation η (u+z)=false∧orderArrowShift (palmOccupation η) u z=d}
theorem labTwoSided_measurable:MeasurableSet {η:ℤ→Bool|labTwoSided η}:=by
  let R:=fun k:ℤ=>⋃x:ℤ,⋃(_ : k≤x),(fun η:ℤ→Bool=>η x) ⁻¹' {true}
  let L:=fun k:ℤ=>⋃x:ℤ,⋃(_ : x≤k),(fun η:ℤ→Bool=>η x) ⁻¹' {true}
  have he:{η:ℤ→Bool|labTwoSided η}=(⋂k:ℤ,R k)∩(⋂k:ℤ,L k):=by ext η;simp [labTwoSided,R,L]
  rw [he]
  exact (MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun x=>MeasurableSet.iUnion fun _=>(measurableSet_singleton _).preimage (measurable_pi_apply x)).inter
    (MeasurableSet.iInter fun k=>MeasurableSet.iUnion fun x=>MeasurableSet.iUnion fun _=>(measurableSet_singleton _).preimage (measurable_pi_apply x))
theorem orderArrowShift_measurable (u z:ℤ):Measurable (fun η:ℤ→Bool=>orderArrowShift (palmOccupation η) u z):=by
  intro A hA
  apply lineCylinderSet_measurable
  refine ⟨(Finset.Icc (min u (u+z)) (max u (u+z))).image squeeze,?_⟩
  intro η ξ h
  have H:∀x∈Finset.Icc (min u (u+z)) (max u (u+z)),palmOccupation η x=palmOccupation ξ x:=by
    intro x hx
    unfold palmOccupation
    by_cases h0:x=0
    · rw [if_pos h0,if_pos h0]
    · rw [if_neg h0,if_neg h0,h _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)]
  simp only [Set.mem_preimage,orderArrowShift_support _ _ _ _ H]
theorem orderArrowBranch_measurable (u z d:ℤ):MeasurableSet (orderArrowBranch u z d):=by
  exact labTwoSided_measurable.inter (((measurableSet_singleton _).preimage (palmOccupation_eval_measurable u)).inter
    (((measurableSet_singleton _).preimage (palmOccupation_eval_measurable (u+z))).inter
    ((measurableSet_singleton _).preimage (orderArrowShift_measurable u z))))
theorem orderArrowBranch_update_mem (u z d:ℤ) (η:ℤ→Bool) (h:η∈orderArrowBranch u z d):
    orderArrowUpdate η u z∈orderArrowBranch (u+z-d) (-z) (-d):=by
  obtain ⟨hη,hu,hv,hd⟩:=h
  have H:=orderArrowUpdate_inverse η u z hη hu hv
  dsimp only at H
  rw [hd] at H
  obtain ⟨h1,h2,h3,h4⟩:=H
  refine ⟨?_,h1,by simpa [show u+z-d+ -z=u-d by omega] using h2,h3⟩
  unfold orderArrowUpdate
  rw [if_pos ⟨hu,hv⟩]
  exact rootedEnv_twoSided _ _ (ordinaryJump_twoSided _ _ _ (palmOccupation_twoSided η hη))
theorem orderArrowBranch_preimage (u z d:ℤ):
    (fun η:ℤ→Bool=>η∘orderArrowBranchPerm u z d) ⁻¹' orderArrowBranch (u+z-d) (-z) (-d)=orderArrowBranch u z d:=by
  ext η
  constructor
  · intro h
    let θ:=η∘orderArrowBranchPerm u z d
    have hθ:θ∈orderArrowBranch (u+z-d) (-z) (-d):=h
    let ξ:=orderArrowUpdate θ (u+z-d) (-z)
    have hξ:=orderArrowBranch_update_mem (u+z-d) (-z) (-d) θ hθ
    rw [show u+z-d+ -z- -d=u by omega,neg_neg,neg_neg] at hξ
    have H:=orderArrowUpdate_inverse θ (u+z-d) (-z) hθ.1 hθ.2.1 hθ.2.2.1
    dsimp only at H
    rw [hθ.2.2.2,show u+z-d+ -z- -d=u by omega,neg_neg] at H
    have hback:orderArrowUpdate ξ u z=θ:=H.2.2.2
    have hperm:=orderArrowBranch_perm_exact ξ u z hξ.1 hξ.2.1 hξ.2.2.1
    rw [hξ.2.2.2,hback] at hperm
    have hEq:ξ=η:=by
      funext x
      have Hx:=congrFun hperm ((orderArrowBranchPerm u z d).symm x)
      simpa [θ,Function.comp_apply] using Hx.symm
    change ξ∈orderArrowBranch u z d at hξ
    rwa [hEq] at hξ
  · intro h
    have H:=orderArrowBranch_perm_exact η u z h.1 h.2.1 h.2.2.1
    rw [h.2.2.2] at H
    change (η∘orderArrowBranchPerm u z d)∈orderArrowBranch (u+z-d) (-z) (-d)
    rw [←H]
    exact orderArrowBranch_update_mem u z d η h
theorem orderArrowBranch_law (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u z d:ℤ):
    Measure.map (orderArrowUpdate · u z) ((palmMeasure ρ hρ hρ1).restrict (orderArrowBranch u z d))=
      (palmMeasure ρ hρ hρ1).restrict (orderArrowBranch (u+z-d) (-z) (-d)):=by
  let μ:=palmMeasure ρ hρ hρ1
  let E:=orderArrowBranch u z d
  let F:=orderArrowBranch (u+z-d) (-z) (-d)
  let P:=fun η:ℤ→Bool=>η∘orderArrowBranchPerm u z d
  have hP:Measurable P:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hE:MeasurableSet E:=orderArrowBranch_measurable _ _ _
  have hF:MeasurableSet F:=orderArrowBranch_measurable _ _ _
  have he:(orderArrowUpdate · u z)=ᵐ[μ.restrict E] P:=by
    filter_upwards [ae_restrict_mem hE] with η hη
    have H:=orderArrowBranch_perm_exact η u z hη.1 hη.2.1 hη.2.2.1
    rwa [hη.2.2.2] at H
  rw [Measure.map_congr he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hP hA,Measure.restrict_apply (hA.preimage hP),Measure.restrict_apply hA]
  rw [←show P⁻¹' F=E from orderArrowBranch_preimage u z d,←Set.preimage_inter,←Measure.map_apply hP (hA.inter hF)]
  rw [show Measure.map P μ=μ from linePermutation_preservesPalm ρ hρ hρ1 _]
#print axioms labTwoSided_measurable
#print axioms orderArrowShift_measurable
#print axioms orderArrowBranch_measurable
#print axioms orderArrowBranch_update_mem
#print axioms orderArrowBranch_preimage
#print axioms orderArrowBranch_law
end
end ASEP1D
