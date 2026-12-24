import IwaniecActualExteriorCAR

/-! Actual Euclidean-to-torus periodization of compactly supported
coefficient fields inside a fundamental cube. The lift is continuous
on the quotient, since it agrees with the original field on the
compact closed cube and vanishes on every identified face. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d]
variable {U : Type*} [NormedAddCommGroup U]

def actualCircleRep (q : UnitAddCircle) : ℝ :=
  AddCircle.liftIco 1 (-1/2) id q

theorem actual_circle_rep_bounds (q : UnitAddCircle) :
    actualCircleRep q∈Ico (-1/2:ℝ) (1/2) := by
  obtain ⟨x,hx,hEq⟩ := actual_circle_representative q
  rw [←hEq]
  have he := AddCircle.liftIco_coe_apply (p:=(1:ℝ)) (a:=(-1/2:ℝ)) (f:=id)
    (show x∈Ico (-1/2:ℝ) (-1/2+1) from ⟨hx.1,by linarith only [hx.2]⟩)
  change actualCircleRep (x:UnitAddCircle)=x at he
  rwa [he]

theorem actual_circle_rep_coe (x : ℝ) (hx : x∈Ico (-1/2:ℝ) (1/2)) :
    actualCircleRep (x:UnitAddCircle)=x := by
  exact AddCircle.liftIco_coe_apply (p:=(1:ℝ)) (a:=(-1/2:ℝ)) (f:=id)
    ⟨hx.1,by linarith only [hx.2]⟩

theorem actual_circle_rep_fold (q : UnitAddCircle) : ((actualCircleRep q:ℝ):UnitAddCircle)=q := by
  obtain ⟨x,hx,hEq⟩ := actual_circle_representative q
  rw [←hEq,actual_circle_rep_coe _ hx]

theorem actual_circle_rep_right_face :
    actualCircleRep ((1/2:ℝ):UnitAddCircle)= -1/2 := by
  have he : ((1/2:ℝ):UnitAddCircle)=((-1/2:ℝ):UnitAddCircle) := by
    convert AddCircle.coe_add_period (1:ℝ) (-1/2:ℝ) using 1 <;> norm_num
  rw [he,actual_circle_rep_coe _ (by constructor <;> norm_num)]

def actualTorusRep (q : ActualTorus d) : d→ℝ := fun j=>actualCircleRep (q j)

theorem actual_torus_rep_fold (q : ActualTorus d) : actualTorusFold (actualTorusRep q)=q :=
  funext (fun j=>actual_circle_rep_fold (q j))

theorem actual_torus_fold_rep (x : d→ℝ) (hx : ∀ j,x j∈Ico (-1/2:ℝ) (1/2)) :
    actualTorusRep (actualTorusFold x)=x := funext (fun j=>actual_circle_rep_coe _ (hx j))

def actualPeriodize (F : (d→ℝ)→U) (q : ActualTorus d) : U := F (actualTorusRep q)

def ActualCubeSupport (c : ℝ) (F : (d→ℝ)→U) : Prop :=
  ∀ x, (∃ j, c≤|x j|)→F x=0

theorem actual_periodize_closed_cube (F : (d→ℝ)→U) (c : ℝ) (hc : c<1/2)
    (hF : ActualCubeSupport c F) (x : d→ℝ) (hx : ∀ j,x j∈Icc (-1/2:ℝ) (1/2)) :
    actualPeriodize F (actualTorusFold x)=F x := by
  by_cases h : ∀ j,x j∈Ico (-1/2:ℝ) (1/2)
  · unfold actualPeriodize
    rw [actual_torus_fold_rep x h]
  · push_neg at h
    obtain ⟨j,hj⟩ := h
    have hj' : x j=1/2 := by
      have hi := hx j
      simp only [Set.mem_Ico,not_and] at hj
      exact le_antisymm hi.2 (le_of_not_gt (hj hi.1))
    have h1 : F x=0 := hF x ⟨j,by rw [hj',abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]; exact hc.le⟩
    unfold actualPeriodize
    rw [h1]
    apply hF
    refine ⟨j,?_⟩
    change c≤|actualCircleRep ((x j:ℝ):UnitAddCircle)|
    rw [hj',actual_circle_rep_right_face,abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0)]
    linarith

theorem actual_periodize_continuous (F : (d→ℝ)→U) (c : ℝ) (hc : c<1/2)
    (hF : ActualCubeSupport c F) (hC : Continuous F) :
    Continuous (actualPeriodize F) := by
  classical
  let K := d→Icc (-1/2:ℝ) (1/2)
  let f (x : K) := actualTorusFold (fun j=>(x j:ℝ))
  have hCc : Continuous (fun x : K=>fun j=>(x j:ℝ)) :=
    continuous_pi (fun j=>continuous_subtype_val.comp (continuous_apply j))
  have hf : Continuous f := actualTorusFold_continuous.comp hCc
  have hs : Function.Surjective f := by
    intro q
    refine ⟨fun j=>⟨actualCircleRep (q j),Ico_subset_Icc_self (actual_circle_rep_bounds (q j))⟩,?_⟩
    exact actual_torus_rep_fold q
  have hq : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf hs
  apply hq.continuous_iff.mpr
  have he : actualPeriodize F ∘ f=fun x : K=>F (fun j=>(x j:ℝ)) := by
    funext x
    exact actual_periodize_closed_cube F c hc hF _ (fun j=>(x j).property)
  rw [he]
  exact hC.comp hCc

#print axioms IwaniecMartin.actual_torus_rep_fold
#print axioms IwaniecMartin.actual_torus_fold_rep
#print axioms IwaniecMartin.actual_periodize_closed_cube
#print axioms IwaniecMartin.actual_periodize_continuous
end IwaniecMartin
