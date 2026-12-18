import EndoJordanSplice
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X]
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def JordanImage (S : Set X) : Prop :=
  ∃ f : AddCircle (1:ℝ)→X, Continuous f ∧ Function.Injective f ∧ Set.range f=S

theorem simpleLoop_jordan_image (f : ℝ→X) (hf : simpleLoop f) :
    JordanImage (f '' Icc 0 1) := by
  let L := AddCircle.liftIco (1:ℝ) 0 f
  refine ⟨L,AddCircle.liftIco_zero_continuous (p := (1:ℝ)) hf.2.2 hf.1,?_ ,?_⟩
  · intro x y he
    let E := AddCircle.equivIco (1:ℝ) 0
    have hx : (E x).val∈Ico (0:ℝ) 1 := by simpa using (E x).property
    have hy : (E y).val∈Ico (0:ℝ) 1 := by simpa using (E y).property
    have rx : ((E x).val : AddCircle (1:ℝ))=x := E.symm_apply_apply x
    have ry : ((E y).val : AddCircle (1:ℝ))=y := E.symm_apply_apply y
    have Hx : L x=f (E x).val := by
      exact (congrArg L rx.symm).trans (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (f:=f) hx)
    have Hy : L y=f (E y).val := by
      exact (congrArg L ry.symm).trans (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (f:=f) hy)
    exact E.injective (Subtype.ext (hf.2.1 hx hy (Hx.symm.trans (he.trans Hy))))
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      let E := AddCircle.equivIco (1:ℝ) 0
      have hx : (E x).val∈Ico (0:ℝ) 1 := by simpa using (E x).property
      have rx : ((E x).val : AddCircle (1:ℝ))=x := E.symm_apply_apply x
      exact ⟨(E x).val,Ico_subset_Icc_self hx,by
        exact (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (f:=f) hx).symm.trans (congrArg L rx)⟩
    · rintro ⟨x,hx,rfl⟩
      by_cases e : x=1
      · subst x
        exact ⟨(0:ℝ), (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)).trans hf.2.2⟩
      · exact ⟨x,AddCircle.liftIco_zero_coe_apply (p := (1:ℝ)) ⟨hx.1,lt_of_le_of_ne hx.2 e⟩⟩

#print axioms simpleLoop_jordan_image
end EndoJordan
