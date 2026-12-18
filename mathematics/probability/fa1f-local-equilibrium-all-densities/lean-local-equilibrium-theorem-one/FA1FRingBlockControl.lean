import FA1FRingBadDuhamel
open scoped BigOperators
noncomputable section
namespace FA1FLine
open Set
attribute [local instance] Classical.propDecidable

variable {B : Type*} [Fintype B]

def ballInBlock {m l : ℤ} (hm : 0<m) (block : Finset (cyclicSites m l : Type))
    (j : ℤ) (r : ℕ) : Prop :=
  ∀ i∈ballSites j r, i∈cyclicSites m l ∧ cyclicRep m l hm i∈block

private lemma ball_nonhealthy_has_vacancy (j : ℤ) (r : ℕ) (x : Layout)
    (H : ¬ballHealthy j r x) : ∃ i∈ballSites j r,x i=true := by
  unfold ballHealthy at H
  push_neg at H
  obtain ⟨i,hi,hy⟩ := H
  exact ⟨i,(mem_ballSites j i r).mpr hi,Bool.eq_true_of_not_eq_false hy⟩

private lemma ring_two_vacancies_from_two_balls {m l : ℤ} (hm : 0<m)
    (blocks : B→Finset (cyclicSites m l : Type)) (u v : B→ℤ) (r : ℕ)
    (U : ∀ b, ballInBlock hm (blocks b) (u b) r)
    (V : ∀ b, ballInBlock hm (blocks b) (v b) r)
    (D : ∀ b, Disjoint (ballSites (u b) r) (ballSites (v b) r))
    (x : CyclicLayout m l)
    (H : ∀ b, ¬ballHealthy (u b) r (cyclicLift m l hm x) ∧
      ¬ballHealthy (v b) r (cyclicLift m l hm x)) :
    allBlocksTwoVacancies blocks x := by
  intro b
  obtain ⟨i,hi,hi'⟩ := ball_nonhealthy_has_vacancy _ _ _ (H b).1
  obtain ⟨j,hj,hj'⟩ := ball_nonhealthy_has_vacancy _ _ _ (H b).2
  obtain ⟨hiC,hiB⟩ := U b i hi
  obtain ⟨hjC,hjB⟩ := V b j hj
  refine ⟨cyclicRep m l hm i,hiB,cyclicRep m l hm j,hjB,?_,hi',hj'⟩
  intro E
  have E' : i=j := by
    have K := congrArg Subtype.val E
    have A := congrArg Subtype.val (cyclicRep_of_mem hm (⟨i,hiC⟩ : (cyclicSites m l : Type)))
    have B := congrArg Subtype.val (cyclicRep_of_mem hm (⟨j,hjC⟩ : (cyclicSites m l : Type)))
    exact A.symm.trans (K.trans B)
  exact (Finset.disjoint_left.mp (D b) hi) (E'.symm ▸ hj)

theorem actual_ring_bad_blocks_union {m l : ℤ} (hm : 0<m) {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (blocks : B→Finset (cyclicSites m l : Type)) (u v : B→ℤ) (r : ℕ)
    (U : ∀ b, ballInBlock hm (blocks b) (u b) r)
    (V : ∀ b, ballInBlock hm (blocks b) (v b) r)
    (D : ∀ b, Disjoint (ballSites (u b) r) (ballSites (v b) r))
    (x : CyclicLayout m l) :
    proposalP q t (cyclicFiniteRefresh hm) (badBlockIndicator (allBlocksTwoVacancies blocks)) x ≤
      ∑ b, (cyclicHealthyBall hm q t x (u b) r + cyclicHealthyBall hm q t x (v b) r) := by
  letI : Nonempty (cyclicSites m l) := ⟨⟨l,mem_cyclicSites.mpr ⟨le_rfl,by omega⟩⟩⟩
  let H (j : ℤ) (z : CyclicLayout m l) := healthyObs (ballSites j r) (cyclicLift m l hm z)
  have P (j : ℤ) (z : CyclicLayout m l) : 0≤H j z := by dsimp [H]; rw [healthyObs_exact]; split <;> norm_num
  have W (z : CyclicLayout m l) : badBlockIndicator (allBlocksTwoVacancies blocks) z ≤
      ∑ b, (H (u b) z+H (v b) z) := by
    unfold badBlockIndicator
    split
    · exact Finset.sum_nonneg (fun b _=>add_nonneg (P _ z) (P _ z))
    · rename_i bad
      have Hbad : ∃ b, ballHealthy (u b) r (cyclicLift m l hm z) ∨
          ballHealthy (v b) r (cyclicLift m l hm z) := by
        by_contra no
        push_neg at no
        exact bad (ring_two_vacancies_from_two_balls hm blocks u v r U V D z no)
      obtain ⟨b,hb⟩ := Hbad
      refine (show 1≤H (u b) z+H (v b) z from ?_).trans
        (Finset.single_le_sum (fun k _=>add_nonneg (P _ z) (P _ z)) (Finset.mem_univ b))
      rcases hb with h|h
      · have H₁ : H (u b) z=1 := by dsimp [H]; rw [healthyObs_exact,if_pos h]
        rw [H₁]; linarith only [P (v b) z]
      · have H₁ : H (v b) z=1 := by dsimp [H]; rw [healthyObs_exact,if_pos h]
        rw [H₁]; linarith only [P (u b) z]
  refine (proposalP_mono hq hQ ht (cyclicFiniteRefresh hm) _ _ W x).trans_eq ?_
  have E : (fun z=>∑ b,(H (u b) z+H (v b) z)) = ∑ b,((H (u b)+H (v b)) : FiniteObs (CyclicLayout m l)) := by
    funext z; simp [Finset.sum_apply]
  rw [E,map_sum,Finset.sum_apply]
  simp only [map_add,Pi.add_apply]
  simp_rw [H,actual_ring_proposal_semigroup_exact hm,cyclicHealthyBall]

theorem actual_ring_restriction_TV_from_two_balls {m l : ℤ} (hm : 0<m) {q t ε : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hε : 0≤ε)
    (blocks : B→Finset (cyclicSites m l : Type)) (u v : B→ℤ) (r : ℕ)
    (U : ∀ b, ballInBlock hm (blocks b) (u b) r)
    (V : ∀ b, ballInBlock hm (blocks b) (v b) r)
    (D : ∀ b, Disjoint (ballSites (u b) r) (ballSites (v b) r))
    (x : CyclicLayout m l) (f : FiniteObs (CyclicLayout m l))
    (H : ∀ s∈Icc 0 t, ∀ b, cyclicHealthyBall hm q s x (u b) r≤ε ∧
      cyclicHealthyBall hm q s x (v b) r≤ε) :
    |proposalP q t (fun i b=>clipUpdate (allBlocksNonempty blocks) (cyclicFiniteRefresh hm i b)) f x
      - proposalP q t (cyclicFiniteRefresh hm) f x| ≤
     2*(Fintype.card (cyclicSites m l):ℝ)*‖f‖*t*((Fintype.card B:ℝ)*(2*ε)) := by
  letI : Nonempty (cyclicSites m l) := ⟨⟨l,mem_cyclicSites.mpr ⟨le_rfl,by omega⟩⟩⟩
  apply actual_proposal_TV_dominance_by_bad_occupation hq hQ ht (by positivity)
  · intro z hz i b
    exact (actual_ring_clipped_update_agrees_on_good_blocks hm blocks i b z hz).symm
  · intro s hs
    refine (actual_ring_bad_blocks_union hm hq hQ hs.1 blocks u v r U V D x).trans ?_
    have J := Finset.sum_le_sum (s:=Finset.univ) (fun b _=>add_le_add (H s hs b).1 (H s hs b).2)
    simpa only [←two_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using J

#print axioms actual_ring_restriction_TV_from_two_balls
end FA1FLine
