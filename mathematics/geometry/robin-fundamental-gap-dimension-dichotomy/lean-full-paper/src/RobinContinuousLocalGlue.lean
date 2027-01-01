import RobinLocalScalarPrimitive
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1000000
theorem continuous_ae_equal_on_open {U : Set ℝ} (hU : IsOpen U) {F G : ℝ→ℝ}
    (hF : Continuous F) (hG : Continuous G) (h : F=ᵐ[volume.restrict U] G) :
    EqOn F G U := by
  intro x hx
  by_contra he
  let S:=U∩{x|F x≠G x}
  have hS : IsOpen S:=hU.inter (isClosed_eq hF hG).isOpen_compl
  have hn : S.Nonempty:=⟨x,hx,he⟩
  have hp := hS.measure_pos (volume:Measure ℝ) hn
  have h0 : volume S=0 := by
    have H:=ae_iff.mp h
    change (volume.restrict U) ({x|F x≠G x})=0 at H
    have hm : MeasurableSet {x|F x≠G x}:=(isClosed_eq hF hG).isOpen_compl.measurableSet
    rw [Measure.restrict_apply hm,inter_comm] at H
    exact H
  rw [h0] at hp
  exact (lt_irrefl 0 hp)
theorem local_continuous_glue (I : Set ℝ) (hI : IsOpen I) (u : ℝ→ℝ)
    (U : I→Set ℝ) (hU : ∀ i,IsOpen (U i)) (hUi : ∀ i : I,(i:ℝ)∈U i)
    (hSub : ∀ i,U i⊆I) (f : I→ℝ→ℝ) (hf : ∀ i,Continuous (f i))
    (hAE : ∀ i,u=ᵐ[volume.restrict (U i)] f i) :
    ∃ F : ℝ→ℝ,ContinuousOn F I ∧ u=ᵐ[volume.restrict I] F ∧ ∀ i,EqOn F (f i) (U i) := by
  classical
  let F (x : ℝ) := if hx:x∈I then f ⟨x,hx⟩ x else 0
  have hEq (i : I) : EqOn F (f i) (U i) := by
    intro x hx
    have hxI:=hSub i hx
    let j:I:=⟨x,hxI⟩
    have H := continuous_ae_equal_on_open ((hU j).inter (hU i)) (hf j) (hf i)
      (show f j =ᵐ[volume.restrict (U j ∩ U i)] f i from
        (show u =ᵐ[volume.restrict (U j ∩ U i)] f j from ae_restrict_of_ae_restrict_of_subset inter_subset_left (hAE j)).symm.trans
          (show u =ᵐ[volume.restrict (U j ∩ U i)] f i from ae_restrict_of_ae_restrict_of_subset inter_subset_right (hAE i)))
    change F x=f i x
    rw [show F x=f j x by simp [F,j,hxI]]
    exact H ⟨hUi j,hx⟩
  have hCont : ContinuousOn F I := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply (hf ⟨x,hx⟩).continuousAt.congr
    filter_upwards [(hU ⟨x,hx⟩).eventually_mem (hUi ⟨x,hx⟩)] with z hz
    exact (hEq ⟨x,hx⟩ hz).symm
  have hL : IsLindelof I := by
    have H:=(isLindelof_univ (X:=I)).image (continuous_subtype_val (p:=(· ∈ I)))
    simpa only [Set.image_univ,Subtype.range_coe] using H
  have hCov : I⊆⋃ i,U i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hUi ⟨x,hx⟩⟩
  obtain ⟨r,hr,hCov'⟩:=hL.elim_countable_subcover U hU hCov
  have hEqI : I=⋃ i∈r,U i := subset_antisymm hCov' (by
    intro x hx
    obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hx
    exact hSub i hx)
  refine ⟨F,hCont,?_,hEq⟩
  rw [hEqI]
  change ∀ᵐ x ∂volume.restrict (⋃ i∈r,U i),u x=F x
  rw [ae_restrict_biUnion_iff U hr]
  intro i hi
  filter_upwards [hAE i,ae_restrict_mem (hU i).measurableSet] with x hx hX
  exact hx.trans (hEq i hX).symm
#print axioms continuous_ae_equal_on_open
#print axioms local_continuous_glue
end RobinFull
