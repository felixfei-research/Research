import FA1FRingRestricted
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] {B : Type*} [Fintype B]

def allBlocksNonempty (blocks : B→Finset V) (x : V→Bool) : Prop :=
  ∀ b, ∃ i∈blocks b, x i=true

def allBlocksTwoVacancies (blocks : B→Finset V) (x : V→Bool) : Prop :=
  ∀ b, ∃ i∈blocks b, ∃ j∈blocks b, i≠j ∧ x i=true ∧ x j=true

lemma two_to_one_after_single_site {blocks : B→Finset V} {x y : V→Bool} {i : V}
    (H : allBlocksTwoVacancies blocks x) (E : ∀ j, j≠i → y j=x j) :
    allBlocksNonempty blocks y := by
  intro b
  obtain ⟨u,hu,v,hv,HD,hU,hV⟩ := H b
  by_cases hi : u=i
  · exact ⟨v,hv,(E v (by intro q; exact HD (hi.trans q.symm))).trans hV⟩
  · exact ⟨u,hu,(E u hi).trans hU⟩

lemma twoVacancies_nonempty {blocks : B→Finset V} {x : V→Bool}
    (H : allBlocksTwoVacancies blocks x) : allBlocksNonempty blocks x :=
by
  intro b
  obtain ⟨i,hi,j,hj,hd,hi',hj'⟩ := H b
  exact ⟨i,hi,hi'⟩

def clipUpdate (S : (V→Bool)→Prop) (u : (V→Bool)→(V→Bool)) (x : V→Bool) : V→Bool :=
  if S x ∧ S (u x) then u x else x

lemma actual_ring_refresh_outside_site {m l : ℤ} (hm : 0<m)
    (i j : (cyclicSites m l : Type)) (b : Bool) (x : CyclicLayout m l) (hne : j≠i) :
    cyclicFiniteRefresh hm i b x j=x j := by simp [cyclicFiniteRefresh,hne]

theorem actual_ring_clipped_update_agrees_on_good_blocks {m l : ℤ} (hm : 0<m)
    (blocks : B→Finset (cyclicSites m l : Type))
    (i : (cyclicSites m l : Type)) (b : Bool) (x : CyclicLayout m l)
    (H : allBlocksTwoVacancies blocks x) :
    clipUpdate (allBlocksNonempty blocks) (cyclicFiniteRefresh hm i b) x =
      cyclicFiniteRefresh hm i b x := by
  unfold clipUpdate
  exact if_pos ⟨twoVacancies_nonempty H,
    two_to_one_after_single_site H (fun j=>actual_ring_refresh_outside_site hm i j b x)⟩

lemma actual_ring_refresh_eq_update {m l : ℤ} (hm : 0<m)
    (i : (cyclicSites m l : Type)) (b : Bool) (x : CyclicLayout m l) :
    cyclicFiniteRefresh hm i b x=if ringEnabled hm i x then Function.update x i b else x := by
  funext j
  by_cases E : j=i
  · subst j
    unfold cyclicFiniteRefresh
    rw [if_pos rfl]
    by_cases F : ringEnabled hm i x
    · rw [if_pos (show (x (cyclicRep m l hm (i.val-1)) || x (cyclicRep m l hm (i.val+1)))=true from F),if_pos F]
      simp
    · rw [if_neg (show ¬(x (cyclicRep m l hm (i.val-1)) || x (cyclicRep m l hm (i.val+1)))=true from F),if_neg F]
  · rw [show cyclicFiniteRefresh hm i b x j=x j from actual_ring_refresh_outside_site hm i j b x E]
    split <;> simp [Function.update_of_ne E]

lemma actual_ring_refresh_same_bit {m l : ℤ} (hm : 0<m)
    (i : (cyclicSites m l : Type)) (x : CyclicLayout m l) :
    cyclicFiniteRefresh hm i (x i) x=x := by
  rw [actual_ring_refresh_eq_update]
  split
  · exact Function.update_eq_self i x
  · rfl

lemma actual_ring_refresh_opposite_bit {m l : ℤ} (hm : 0<m)
    (i : (cyclicSites m l : Type)) (x : CyclicLayout m l) :
    cyclicFiniteRefresh hm i (!x i) x=if ringEnabled hm i x then toggle i x else x := by
  rw [actual_ring_refresh_eq_update]
  rfl

def finiteProposalGenerator (q : ℝ) (U : V→Bool→(V→Bool)→(V→Bool))
    (f : (V→Bool)→ℝ) (x : V→Bool) : ℝ :=
  ∑ i,∑ b : Bool,spinWeight q b*(f (U i b x)-f x)

theorem actual_restricted_ring_generator_literal {m l : ℤ} (hm : 0<m) (q : ℝ)
    (S : CyclicLayout m l→Prop) (f : CyclicLayout m l→ℝ) (x : CyclicLayout m l) :
    finiteProposalGenerator q (fun i b=>clipUpdate S (cyclicFiniteRefresh hm i b)) f x =
      ∑ i, allowedFlipRate q S (ringEnabled hm) i x*(f (toggle i x)-f x) := by
  unfold finiteProposalGenerator
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  have W := actual_ring_refresh_same_bit hm i x
  have N := actual_ring_refresh_opposite_bit hm i x
  have T : toggle i x i= !x i := by simp [toggle]
  by_cases H : ringEnabled hm i x
  · rw [if_pos H] at N
    cases E : x i <;> simp [E] at W N
    · simp [W,N,clipUpdate,allowedFlipRate,H,E,T]
      split <;> simp_all
    · simp [W,N,clipUpdate,allowedFlipRate,H,E,T]
      split <;> simp_all
  · rw [if_neg H] at N
    cases E : x i <;> simp [E] at W N <;> simp [W,N,clipUpdate,allowedFlipRate,H,E,T]

/-- The genuine restricted ring rates are the exact clipped physical refresh
rates, not a separate independent-block chain. -/
theorem actual_ring_generators_agree_on_good_blocks {m l : ℤ} (hm : 0<m) (q : ℝ)
    (blocks : B→Finset (cyclicSites m l : Type))
    (f : CyclicLayout m l→ℝ) (x : CyclicLayout m l) (H : allBlocksTwoVacancies blocks x) :
    finiteProposalGenerator q (fun i b=>clipUpdate (allBlocksNonempty blocks) (cyclicFiniteRefresh hm i b)) f x =
      finiteProposalGenerator q (cyclicFiniteRefresh hm) f x := by
  simp only [finiteProposalGenerator,actual_ring_clipped_update_agrees_on_good_blocks hm blocks _ _ x H]

#print axioms actual_restricted_ring_generator_literal
#print axioms actual_ring_generators_agree_on_good_blocks
end FA1FLine
