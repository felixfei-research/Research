import KlingerRayEnergy
import KlingerVirtualSurvival

noncomputable section
open Set
open scoped BigOperators NNReal ENNReal
namespace PushyBethe
variable {b k : ℕ}

def virtualLabelMass (D : ℕ) (η : Address ⊕ ℕ→Bool) (i : ℕ) (q : ℝ≥0) (hq : q≤1) : Address→ℝ
  | [] => 0
  | j::a => if j=i then abstractRayCurrent D (virtualRootField η i) q hq a else 0

theorem virtualLabelMass_nonneg (D : ℕ) (η : Address ⊕ ℕ→Bool) (i : ℕ) (q : ℝ≥0) (hq : q≤1)
    (a : Address) : 0≤virtualLabelMass D η i q hq a := by
  cases a with
  | nil => rfl
  | cons j a =>
    simp only [virtualLabelMass]
    split_ifs
    · exact abstractRayCurrent_nonneg _ _ _ _ _
    · exact le_rfl

theorem virtualLabelMass_conserve (D : ℕ) (η : Address ⊕ ℕ→Bool) (i : ℕ) (q : ℝ≥0) (hq : q≤1)
    (a : Address) (ha:a≠[]) :
    (∑ j∈Finset.range D,virtualLabelMass D η i q hq (a++[j]))=virtualLabelMass D η i q hq a := by
  cases a with
  | nil => contradiction
  | cons j a =>
    by_cases hji:j=i
    · subst j
      simp only [List.cons_append,virtualLabelMass,if_true]
      rw [←abstractRayCurrent_conserve D (virtualRootField η i) q hq a]
      unfold childAddress
      rw [Finset.sum_image]
      · exact fun x _ y _ he=>(List.singleton_inj.mp (List.append_cancel_left he))
    · simp [virtualLabelMass,hji]

theorem virtualLabelMass_zero_false (D : ℕ) (η : Address ⊕ ℕ→Bool) (i : ℕ) (q : ℝ≥0) (hq : q≤1)
    (a : Address) (hbit : η (Sum.inl a)=false) : virtualLabelMass D η i q hq a=0 := by
  cases a with
  | nil => rfl
  | cons j a =>
    by_cases hj:j=i
    · subst j
      simp only [virtualLabelMass,if_pos rfl]
      apply abstractRayCurrent_zero
      intro h
      have hh:=h.2 a.length le_rfl
      rw [List.take_length] at hh
      change η (Sum.inl (i::a))=true at hh
      rw [hbit] at hh
      contradiction
    · simp [virtualLabelMass,hj]

theorem virtualLabelMass_summable (D : ℕ) (η : Address ⊕ ℕ→Bool) (i : ℕ) (q : ℝ≥0) (hq : q≤1)
    (hq' : q<1) (h : 0<thinningMass D q hq (virtualRootField η i)) :
    Summable (fun a : Address=>(virtualLabelMass D η i q hq a)^2) := by
  classical
  let J := abstractRayCurrent D (virtualRootField η i) q hq
  have hJ := abstractRayCurrent_summable D (virtualRootField η i) q hq hq' h
  apply summable_of_sum_le (c:=∑' a,J a^2) (fun _=>sq_nonneg _)
  intro F
  let T := F.filter (fun a=>∃ w,a=i::w)
  have he : ∑ a∈F,(virtualLabelMass D η i q hq a)^2=
      ∑ a∈T,(virtualLabelMass D η i q hq a)^2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hn
    cases a with
    | nil => simp [virtualLabelMass]
    | cons j a =>
      have hj:j≠i := fun h=>hn (Finset.mem_filter.mpr ⟨ha,a,by rw [h]⟩)
      simp [virtualLabelMass,hj]
  rw [he]
  let G:=T.image List.tail
  have hh : ∑ a∈T,(virtualLabelMass D η i q hq a)^2=∑ a∈G,J a^2 := by
    unfold G
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨w,rfl⟩:=(Finset.mem_filter.mp ha).2
      simp [virtualLabelMass,J]
    · intro a ha b hb he
      obtain ⟨w,rfl⟩:=(Finset.mem_filter.mp ha).2
      obtain ⟨u,rfl⟩:=(Finset.mem_filter.mp hb).2
      simpa using he
  rw [hh]
  exact hJ.sum_le_tsum _ (fun _ _=>sq_nonneg _)

def virtualEdgeCurrent (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (i : ℕ)
    (q : ℝ≥0) (hq : q≤1) (e : (actualGeometry hb r (virtualPhysicalField hb r η)).Edge) : ℝ :=
  virtualLabelMass (b^(k+1)) η i q hq (virtualTokenLabel (actualChild hb r _ e))

theorem virtualEdgeCurrent_summable (hb : 0<b) (r : LocalRoute b k) (η : Address ⊕ ℕ→Bool) (i : ℕ)
    (q : ℝ≥0) (hq : q≤1) (hq' : q<1) (h : 0<thinningMass (b^(k+1)) q hq (virtualRootField η i)) :
    Summable (fun e =>(virtualEdgeCurrent hb r η i q hq e)^2) :=
  (virtualLabelMass_summable _ η i q hq hq' h).comp_injective
    ((virtualTokenLabel_injective hb r η).comp (actualChild_injective hb r _))

#print axioms virtualLabelMass_conserve
#print axioms virtualEdgeCurrent_summable
end PushyBethe
