import LondonActualGroupedChargeEnergy
import LondonActualUniformNeutralDefectBudgetReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {S T P:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype P][DecidableEq P]

def londonGroupedExternal (home:T→Option P):Finset (P⊕T):=Finset.univ.filter (londonDefectSelection (S:=P) home none)
def londonGroupedDefectSource (Y:P→E)(home:T→Option P)(j:P⊕T)(v:T→E):E:=
  londonDefectLocation Y (fun t=>(home t).elim 0 Y+v t) j
lemma london_grouped_external_mem (home:T→Option P)(j:P⊕T):
    j∈londonGroupedExternal home↔Sum.elim (fun _=>False) (fun t=>home t=none) j:=by simp [londonGroupedExternal,londonDefectSelection]
lemma london_grouped_external_card (home:T→Option P):
    (londonGroupedExternal home).card=Fintype.card {t:T//home t=none}:=by
  unfold londonGroupedExternal
  rw [←Fintype.card_subtype]
  exact Fintype.card_congr (londonDefectSelectedEquiv (S:=P) home none).symm
lemma london_grouped_defect_source_readout (Y:P→E)(home:T→Option P)(j:P⊕T)(q:(S⊕T)→E):
    londonGroupedDefectSource Y home j ((londonNeutralSpectatorSplit (E:=E) S T q).2)=
    londonDefectLocation Y (londonDefectAssignedPosition Y home q) j:=by cases j <;> rfl
lemma london_grouped_defect_source_data (Y:P→E)(home:T→Option P):
    (∀j,Measurable (londonGroupedDefectSource Y home j))∧
    (∀j,(∃v:E,londonGroupedDefectSource Y home j=fun _=>v)∨(∃k:T,∃a:E,londonGroupedDefectSource Y home j=fun v=>a+v k)):=by
  constructor
  · intro j;cases j with
    | inl i=>exact measurable_const
    | inr j=>exact measurable_const.add (measurable_pi_apply j)
  · intro j;cases j with
    | inl i=>exact Or.inl ⟨Y i,rfl⟩
    | inr t=>exact Or.inr ⟨t,(home t).elim 0 Y,rfl⟩

/-- The exact neutral/ionic separation and exterior support imply
both the R59 neutral-source geometry and R58 defect geometry. Each
radius is compared to the two local nearest distances. -/
theorem actual_london_grouped_defect_geometry (y:S→E)(Y:P→E)(home:T→Option P)
    (s:S→ℝ)(t:P→ℝ)(ell:S→ℝ)(ellI:P→ℝ){M L:ℝ}(hM:0<M)(hL:0<L)
    (hs:∀i,0<s i)(ht:∀i,0<t i)
    (hEn:∀i,L≤ell i)(hEi:∀i,L≤ellI i)
    (hSmallN:∀i,(M+1)*ell i+M*L≤s i/100)(hSmallI:∀i,(M+1)*ellI i+M*L≤t i/100)
    (hSepN:∀i j,s i≤dist (y i) (Y j))(hSepI:∀i j,t j≤dist (y i) (Y j))
    (Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hLoc:∀q σ,Ψ q σ≠0→∀j i,home j=some i→‖q (Sum.inr j)‖≤ellI i)
    (hOutN:∀q σ,Ψ q σ≠0→∀j,home j=none→∀i,ell i/2≤dist (y i) (q (Sum.inr j)))
    (hOutI:∀q σ,Ψ q σ≠0→∀j,home j=none→∀i,ellI i/2≤dist (Y i) (q (Sum.inr j))):
    let ex:=londonGroupedExternal home
    let z:=londonGroupedDefectSource Y home
    let r:=londonDefectRadius home (fun i=>M*ellI i) (M*L)
    (∀j,0<r j)∧(∀j∈ex,r j=M*L ∧ londonDefectWeight j= -1)∧
    (∀v:T→E,(∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0)∨
      (∀(i:S)(j:P⊕T), (j∉ex ∨ z j v∉ball (y i) (M*ell i+ell i+M*L)) → r j+M*ell i+ell i≤dist (y i) (z j v)))∧
    (∀v:T→E,(∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0)∨
      (∀i j,j∈ex→L/2≤dist (y i) (z j v)))∧
    (∀q σ,Ψ q σ≠0→∀j i,home j=some i→dist ((home j).elim 0 Y+q (Sum.inr j)) (Y i)≤ellI i)∧
    (∀q σ,Ψ q σ≠0→∀j,home j=none→∀i,L/2≤dist (Y i) ((home j).elim 0 Y+q (Sum.inr j))):=by
  intro ex z r
  have hN(i:S):0<ell i:=hL.trans_le (hEn i)
  have hI(i:P):0<ellI i:=hL.trans_le (hEi i)
  have hR:∀j,0<r j:=by
    intro j;cases j with
    | inl i=>exact mul_pos hM (hI i)
    | inr t=>
      cases h:home t <;> simp only [r,londonDefectRadius,Sum.elim_inr,h,Option.elim_none,Option.elim_some]
      · exact mul_pos hM hL
      · exact mul_pos hM (hI _)
  have hEx:∀j∈ex,r j=M*L ∧ londonDefectWeight j= -1:=by
    intro j hj
    rw [london_grouped_external_mem] at hj
    cases j with
    | inl i=>exact False.elim hj
    | inr k=>change home k=none at hj;simp [r,londonDefectRadius,hj,londonDefectWeight]
  have hFar(i:S)(k:P):
      M*ellI k+M*ell i+ell i+ellI k≤dist (y i) (Y k):=by
    have H1:=hSmallN i;have H2:=hSmallI k
    have H3:=hSepN i k;have H4:=hSepI i k
    have hML:0≤M*L:=mul_nonneg hM.le hL.le
    have hD:0≤dist (y i) (Y k):=dist_nonneg
    nlinarith only [H1,H2,H3,H4,hML,hD]
  refine ⟨hR,hEx,?_,?_,?_,?_⟩
  · intro v
    by_cases h:∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0
    · exact Or.inl h
    obtain ⟨x,hx⟩:=not_forall.mp h
    obtain ⟨σ,hx⟩:=not_forall.mp hx
    right;intro i j hj
    cases j with
    | inl k=>
      change M*ellI k+M*ell i+ell i≤dist (y i) (Y k)
      linarith only [hFar i k,hI k]
    | inr k=>
      by_cases hk:home k=none
      · have hExt:Sum.inr k∈ex:=(london_grouped_external_mem home _).2 hk
        have hf:=hj.resolve_left (not_not_intro hExt)
        rw [mem_ball,dist_comm,not_lt] at hf
        simpa [r,londonDefectRadius,hk,add_assoc,add_left_comm,add_comm] using hf
      · obtain ⟨j,hj'⟩:=Option.ne_none_iff_exists'.mp hk
        have H:=hLoc _ σ hx k j hj'
        change ‖v k‖≤ellI j at H
        have hTri:=dist_triangle (y i) (Y j+v k) (Y j)
        have hDistance:dist (Y j+v k) (Y j)=‖v k‖:=by rw [dist_eq_norm];simp
        rw [hDistance] at hTri
        simp only [r,z,londonDefectRadius,londonGroupedDefectSource,londonDefectLocation,Sum.elim_inr,hj',Option.elim_some]
        linarith only [hFar i j,hTri,H]
  · intro v
    by_cases h:∀(x:S→E)(σ:(S⊕T)→Fin 2),Ψ ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,v)) σ=0
    · exact Or.inl h
    obtain ⟨x,hx⟩:=not_forall.mp h
    obtain ⟨σ,hx⟩:=not_forall.mp hx
    right;intro i j hj
    rw [london_grouped_external_mem] at hj
    cases j with
    | inl k=>exact False.elim hj
    | inr k=>
      change home k=none at hj
      have H:=hOutN _ σ hx k hj i
      change ell i/2≤dist (y i) (v k) at H
      simp only [z,londonGroupedDefectSource,londonDefectLocation,Sum.elim_inr,hj,Option.elim_none,zero_add]
      linarith only [H,hEn i]
  · intro q σ h j i hj
    simp only [hj,Option.elim_some,dist_eq_norm,add_sub_cancel_left]
    exact hLoc q σ h j i hj
  · intro q σ h j hj i
    simp only [hj,Option.elim_none,zero_add]
    have H:=hOutI q σ h j hj i
    linarith only [H,hEi i]
#print axioms actual_london_grouped_defect_geometry
end
end LondonLower
