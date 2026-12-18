import EndoCircle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.AddCircle.Real
noncomputable section
namespace EndoJordan
open Set Topology
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem loop_Ioo_embedding (f : ℝ→X) (hf : simpleLoop f) :
    IsEmbedding (fun t : Ioo (0:ℝ) 1 => f t.val) := by
  let L := AddCircle.liftIco (1:ℝ) 0 f
  have hL : Continuous L := AddCircle.liftIco_zero_continuous (p := (1:ℝ)) hf.2.2 hf.1
  have hLi : Function.Injective L := by
    intro x y he
    let E := AddCircle.equivIco (1:ℝ) 0
    have hx : (E x).val∈Ico (0:ℝ) 1 := by simpa using (E x).property
    have hy : (E y).val∈Ico (0:ℝ) 1 := by simpa using (E y).property
    have rx : ((E x).val : AddCircle (1:ℝ))=x := E.symm_apply_apply x
    have ry : ((E y).val : AddCircle (1:ℝ))=y := E.symm_apply_apply y
    have Hx : L x=f (E x).val :=
      (congrArg L rx.symm).trans (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (f:=f) hx)
    have Hy : L y=f (E y).val :=
      (congrArg L ry.symm).trans (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (f:=f) hy)
    exact E.injective (Subtype.ext (hf.2.1 hx hy (Hx.symm.trans (he.trans Hy))))
  have hCl : IsClosedEmbedding L :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨hL,hLi,(fun _ hs => (hs.isCompact.image hL).isClosed)⟩
  let e := AddCircle.openPartialHomeomorphCoe (1:ℝ) 0
  have hs : e.source = Ioo (0:ℝ) 1 := by simp [e]
  have hE : IsEmbedding (fun t : Ioo (0:ℝ) 1 => ((t.val:ℝ):AddCircle (1:ℝ))) := by
    let H : Ioo (0:ℝ) 1 ≃ₜ e.source := Homeomorph.setCongr hs.symm
    exact IsEmbedding.subtypeVal.comp (e.toHomeomorphSourceTarget.isEmbedding.comp H.isEmbedding)
  have heq : (fun t : Ioo (0:ℝ) 1 => f t.val) = L ∘ (fun t : Ioo (0:ℝ) 1 =>
      ((t.val:ℝ):AddCircle (1:ℝ))) := by
    funext t
    exact (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (f:=f) (Ioo_subset_Ico_self t.property)).symm
  rw [heq]
  exact hCl.isEmbedding.comp hE

theorem loop_arc_location {f : ℝ→X} (hf : simpleLoop f) {S : Set X}
    (hS : S⊆f '' Icc 0 1) (hC : IsCompact S) (hP : IsPreconnected S)
    (hne : S.Nonempty) (h0 : f 0∉S) :
    ∃ a b, 0<a ∧ a≤b ∧ b<1 ∧ f '' Icc a b = S ∧
      ∀ t∈Ioo (0:ℝ) 1, (f t∈S ↔ t∈Icc a b) := by
  let g : Ioo (0:ℝ) 1 → X := fun t => f t.val
  let T := g ⁻¹' S
  let V := (Subtype.val : Ioo (0:ℝ) 1 → ℝ) '' T
  have Srange : S ⊆ range g := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := hS hx
    have ht0 : 0<t := lt_of_le_of_ne ht.1 (by intro H; subst t; exact h0 hx)
    have ht1 : t<1 := lt_of_le_of_ne ht.2 (by intro H; subst t; exact h0 (hf.2.2 ▸ hx))
    exact ⟨⟨t,ht0,ht1⟩,rfl⟩
  have hTI : g '' T=S := image_preimage_eq_of_subset Srange
  have e : IsEmbedding g := loop_Ioo_embedding f hf
  have hVC : IsCompact V := ((e.isCompact_iff).mpr (hTI.symm ▸ hC)).image continuous_subtype_val
  have hVP : IsPreconnected V :=
    (e.isInducing.isPreconnected_image.mp (hTI.symm ▸ hP)).image _ continuous_subtype_val.continuousOn
  have hVN : V.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨t,ht⟩ := Srange hx
    exact ⟨t.val,t,show g t∈S by rw [ht]; exact hx,rfl⟩
  let a := sInf V
  let b := sSup V
  have ha := hVC.isLeast_sInf hVN
  have hb := hVC.isGreatest_sSup hVN
  have hVsub : V⊆Ioo 0 1 := by
    rintro t ⟨x,hx,rfl⟩
    exact x.property
  have EV : V=Icc a b := by
    have h₁ : V ⊆ Icc a b := fun t ht => ⟨ha.2 ht,hb.2 ht⟩
    apply Subset.antisymm h₁
    exact hVP.ordConnected.out ha.1 hb.1
  have hVF : f '' V = S := by
    rw [image_image]
    exact hTI
  rw [EV] at hVF
  refine ⟨a,b,(hVsub ha.1).1,ha.2 hb.1,(hVsub hb.1).2,hVF,?_⟩
  intro t ht
  constructor
  · intro H
    rw [← EV]
    exact ⟨⟨t,ht⟩,H,rfl⟩
  · intro H
    rw [← hVF]
    exact mem_image_of_mem _ H

#print axioms loop_arc_location
end EndoJordan
