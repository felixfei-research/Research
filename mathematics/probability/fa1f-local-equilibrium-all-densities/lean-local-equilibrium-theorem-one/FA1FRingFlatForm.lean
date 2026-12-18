import FA1FRingBlockProduct
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def flatEnabled {w : ℕ} (p : Fin w) (z : Fin w→Bool) : Prop :=
  ∃ v : Fin w, (v.val+1=p.val ∨ p.val+1=v.val) ∧ z v=true

def blockOnlyEnabled (l : ℤ) (r k : ℕ) (i : (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type))
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) : Prop :=
  flatEnabled ((ringBlockSiteEquiv l r k).symm i).2
    ((ringBlockArrayEquiv l r k x) ((ringBlockSiteEquiv l r k).symm i).1)

lemma actual_flat_block_rate_is_ring_legal (l : ℤ) (r k : ℕ)
    (hm : 0<4*(ringQuarter r k:ℤ)) (i : (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type))
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) :
    blockOnlyEnabled l r k i x → ringEnabled hm i x := by
  obtain ⟨⟨b,p⟩,E⟩ := (ringBlockSiteEquiv l r k).surjective i
  subst i
  simp only [blockOnlyEnabled,Equiv.symm_apply_apply,flatEnabled]
  rintro ⟨v,hv,hx⟩
  have Hx : x (ringBlockSiteEquiv l r k (b,v))=true := hx
  unfold ringEnabled
  apply Bool.or_eq_true_iff.mpr
  have Hp := ringBlockSiteEquiv_val l r k b p
  have Hv := ringBlockSiteEquiv_val l r k b v
  rcases hv with H | H
  · left
    have E : (ringBlockSiteEquiv l r k (b,p)).val-1=(ringBlockSiteEquiv l r k (b,v)).val := by omega
    rwa [E,cyclicRep_of_mem]
  · right
    have E : (ringBlockSiteEquiv l r k (b,p)).val+1=(ringBlockSiteEquiv l r k (b,v)).val := by omega
    rwa [E,cyclicRep_of_mem]

lemma flat_block_array_toggle (l : ℤ) (r k : ℕ) (b : Fin k) (p : Fin (blockWidth r))
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) :
    ringBlockArrayEquiv l r k (toggle (ringBlockSiteEquiv l r k (b,p)) x) =
      Function.update (ringBlockArrayEquiv l r k x) b (toggle p ((ringBlockArrayEquiv l r k x) b)) := by
  funext c a
  by_cases h : c=b
  · subst c
    rw [Function.update_self]
    by_cases g : a=p
    · subst a; simp [ringBlockArrayEquiv,toggle]
    · have K : ringBlockSiteEquiv l r k (b,a)≠ringBlockSiteEquiv l r k (b,p) :=
        fun E=>g (congrArg Prod.snd ((ringBlockSiteEquiv l r k).injective E))
      simp [ringBlockArrayEquiv,toggle,Function.update_of_ne g,Function.update_of_ne K]
  · rw [Function.update_of_ne h]
    have K : ringBlockSiteEquiv l r k (c,a)≠ringBlockSiteEquiv l r k (b,p) :=
      fun E=>h (congrArg Prod.fst ((ringBlockSiteEquiv l r k).injective E))
    simp [ringBlockArrayEquiv,toggle,Function.update_of_ne K]

private lemma flat_block_clip_iff (l : ℤ) (r k : ℕ) (b : Fin k) (p : Fin (blockWidth r))
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) (S : allBlocksNonempty (equalRingBlock l r : Fin k→_) x) :
    allBlocksNonempty (equalRingBlock l r : Fin k→_)
      (toggle (ringBlockSiteEquiv l r k (b,p)) x) ↔
      flatNonempty (toggle p ((ringBlockArrayEquiv l r k x) b)) := by
  rw [actual_ring_block_product_membership,flat_block_array_toggle]
  constructor
  · intro H
    simpa [flatNonempty] using H b
  · intro H c
    by_cases E : c=b
    · subst c; simpa [flatNonempty] using H
    · rw [Function.update_of_ne E]
      exact (actual_ring_block_product_membership l r k x).mp S c

def flatProductWeight (q : ℝ) {r k : ℕ} (z : Fin k→Fin (blockWidth r)→Bool) : ℝ :=
  ∏ b,conditionedBernWeight q flatNonempty (z b)

def flatProductDirichlet (q : ℝ) {r k : ℕ} (F : (Fin k→Fin (blockWidth r)→Bool)→ℝ) : ℝ :=
  (1/2)*∑ z,∑ b,∑ p,flatProductWeight q z * allowedFlipRate q flatNonempty flatEnabled p (z b) *
    (F (Function.update z b (toggle p (z b)))-F z)^2

theorem actual_ring_independent_Dirichlet_is_flat_product (q : ℝ) (l : ℤ) (r k : ℕ)
    (f : FiniteObs (CyclicLayout (4*(ringQuarter r k:ℤ)) l)) :
    gatedDirichlet q (allBlocksNonempty (equalRingBlock l r : Fin k→_)) (blockOnlyEnabled l r k) f =
      flatProductDirichlet q (f ∘ (ringBlockArrayEquiv l r k).symm) := by
  unfold gatedDirichlet flatProductDirichlet
  rw [←((ringBlockArrayEquiv l r k).symm).sum_comp]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [←(ringBlockSiteEquiv l r k).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro p _
  let x := (ringBlockArrayEquiv l r k).symm z
  let i := ringBlockSiteEquiv l r k (b,p)
  let S := allBlocksNonempty (equalRingBlock l r : Fin k→_)
  have hz : ringBlockArrayEquiv l r k x=z := (ringBlockArrayEquiv l r k).apply_symm_apply _
  have HW : conditionedBernWeight q S x=flatProductWeight q z := by
    unfold S flatProductWeight
    rw [actual_ring_conditioned_is_block_product,hz]
  have HU : toggle i x=(ringBlockArrayEquiv l r k).symm
        (Function.update z b (toggle p (z b))) := by
    apply (ringBlockArrayEquiv l r k).injective
    rw [Equiv.apply_symm_apply]
    simpa only [i,hz] using flat_block_array_toggle l r k b p x
  change conditionedBernWeight q S x * allowedFlipRate q S (blockOnlyEnabled l r k) i x *
    (f (toggle i x)-f x)^2 = _
  by_cases H : S x
  · have Hb : flatNonempty (z b) := by
      simpa only [hz] using (actual_ring_block_product_membership l r k x).mp H b
    have C : S (toggle i x) ↔ flatNonempty (toggle p (z b)) := by
      simpa only [i,hz] using flat_block_clip_iff l r k b p x H
    have D : blockOnlyEnabled l r k i x ↔ flatEnabled p (z b) := by
      simp [i,blockOnlyEnabled,hz]
    have E : (toggle i x) i = (toggle p (z b)) p := by
      have K : x i=z b p := congrFun (congrFun hz b) p
      simp [toggle,K]
    rw [HW,HU]
    have L : allowedFlipRate q S (blockOnlyEnabled l r k) i x =
        allowedFlipRate q flatNonempty flatEnabled p (z b) := by
      simp only [allowedFlipRate,H,Hb,true_and,C,D,E]
    rw [L]
    rfl
  · have W : conditionedBernWeight q S x=0 := by simp [conditionedBernWeight,H]
    rw [W,zero_mul,zero_mul,←HW,W,zero_mul,zero_mul]

theorem actual_ring_restricted_form_dominates_flat_product {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (l : ℤ) (r k : ℕ) (hm : 0<4*(ringQuarter r k:ℤ))
    (f : FiniteObs (CyclicLayout (4*(ringQuarter r k:ℤ)) l)) :
    flatProductDirichlet q (f ∘ (ringBlockArrayEquiv l r k).symm) ≤
      gatedDirichlet q (allBlocksNonempty (equalRingBlock l r : Fin k→_)) (ringEnabled hm) f := by
  rw [←actual_ring_independent_Dirichlet_is_flat_product]
  exact restricted_dirichlet_domination hq hQ _ _ _
    (actual_flat_block_rate_is_ring_legal l r k hm) f

#print axioms actual_ring_restricted_form_dominates_flat_product
end FA1FLine
