import FA1FRingConditionalTV
import Mathlib.Logic.Equiv.Fin.Basic
open scoped BigOperators
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

private lemma ring_width_nat (r k : ℕ) : k*blockWidth r=4*ringQuarter r k := by
  unfold blockWidth ringQuarter
  ring

private def ringLabelEquiv (l : ℤ) (r k : ℕ) :
    Fin (k*blockWidth r) ≃ (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type) where
  toFun p := ⟨l+(p.val:ℤ),mem_cyclicSites.mpr ⟨by omega,by
    have H : p.val<4*ringQuarter r k := p.isLt.trans_le (ring_width_nat r k).le
    exact (add_lt_add_left (by exact_mod_cast H : (p.val:ℤ)<4*(ringQuarter r k:ℤ)) l)⟩⟩
  invFun i := ⟨(i.val-l).toNat,by
    have H := mem_cyclicSites.mp i.property
    rw [ring_width_nat]
    omega⟩
  left_inv p := by apply Fin.ext; change (l+(p.val:ℤ)-l).toNat=p.val; omega
  right_inv i := by
    apply Subtype.ext
    have H := mem_cyclicSites.mp i.property
    change l+(((i.val-l).toNat):ℤ)=i.val
    omega

def ringBlockSiteEquiv (l : ℤ) (r k : ℕ) :
    Fin k × Fin (blockWidth r) ≃ (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type) :=
  finProdFinEquiv.trans (ringLabelEquiv l r k)

lemma ringBlockSiteEquiv_val (l : ℤ) (r k : ℕ) (b : Fin k) (p : Fin (blockWidth r)) :
    (ringBlockSiteEquiv l r k (b,p)).val=blockStart l r b+p.val := by
  simp [ringBlockSiteEquiv,ringLabelEquiv,finProdFinEquiv,blockStart]
  ring

theorem equalRingBlock_membership_exact (l : ℤ) (r k : ℕ) (b c : Fin k)
    (p : Fin (blockWidth r)) :
    ringBlockSiteEquiv l r k (c,p)∈equalRingBlock l r b ↔ b=c := by
  rw [equalRingBlock,Finset.mem_filter,ringBlockSiteEquiv_val]
  simp only [Finset.mem_univ,true_and]
  have hp : (p.val:ℤ)<blockWidth r := by exact_mod_cast p.isLt
  have hp' : (0:ℤ)≤p.val := by positivity
  constructor
  · intro ⟨H1,H2⟩
    by_contra N
    have M : (b.val:ℤ)≠c.val := fun E=>N (Fin.ext (by exact_mod_cast E))
    rcases lt_or_gt_of_ne M with HB|HC
    · have A : (b.val:ℤ)+1≤c.val := by omega
      have F := mul_le_mul_of_nonneg_right A (show (0:ℤ)≤blockWidth r by positivity)
      unfold blockStart at H2
      linarith only [H2,F,hp']
    · have A : (c.val:ℤ)+1≤b.val := by omega
      have F := mul_le_mul_of_nonneg_right A (show (0:ℤ)≤blockWidth r by positivity)
      unfold blockStart at H1
      linarith only [H1,F,hp]
  · intro E
    subst c
    constructor <;> omega

def ringBlockArrayEquiv (l : ℤ) (r k : ℕ) :
    CyclicLayout (4*(ringQuarter r k:ℤ)) l ≃ (Fin k→Fin (blockWidth r)→Bool) where
  toFun x := fun b p=>x (ringBlockSiteEquiv l r k (b,p))
  invFun z := fun i=>z ((ringBlockSiteEquiv l r k).symm i).1 ((ringBlockSiteEquiv l r k).symm i).2
  left_inv x := by funext i; simp
  right_inv z := by funext b p; simp

lemma actual_ring_block_product_membership (l : ℤ) (r k : ℕ) (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) :
    allBlocksNonempty (equalRingBlock l r : Fin k→_) x ↔
      ∀ b, ∃ p, (ringBlockArrayEquiv l r k x) b p=true := by
  constructor
  · intro H b
    obtain ⟨i,hi,hv⟩ := H b
    obtain ⟨⟨c,p⟩,E⟩ := (ringBlockSiteEquiv l r k).surjective i
    subst i
    have EQ := (equalRingBlock_membership_exact l r k b c p).mp hi
    subst c
    exact ⟨p,hv⟩
  · intro H b
    obtain ⟨p,hp⟩ := H b
    exact ⟨ringBlockSiteEquiv l r k (b,p),(equalRingBlock_membership_exact l r k b b p).mpr rfl,hp⟩

lemma actual_ring_bernWeight_factors (q : ℝ) (l : ℤ) (r k : ℕ)
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) :
    bernWeight q x = ∏ b,bernWeight q ((ringBlockArrayEquiv l r k x) b) := by
  unfold bernWeight
  rw [←(ringBlockSiteEquiv l r k).prod_comp (fun i=>spinWeight q (x i)),Fintype.prod_prod_type]
  rfl

theorem actual_ring_block_card (l : ℤ) (r k : ℕ) (b : Fin k) :
    (equalRingBlock l r b).card=blockWidth r := by
  classical
  let f : Fin (blockWidth r) ↪ (cyclicSites (4*(ringQuarter r k:ℤ)) l : Type) :=
    ⟨fun p=>ringBlockSiteEquiv l r k (b,p),fun x y h=>
      congrArg Prod.snd ((ringBlockSiteEquiv l r k).injective h)⟩
  have H : equalRingBlock l r b=Finset.univ.map f := by
    ext i
    rw [Finset.mem_map]
    obtain ⟨⟨c,p⟩,E⟩ := (ringBlockSiteEquiv l r k).surjective i
    subst i
    rw [equalRingBlock_membership_exact]
    constructor
    · intro E; subst c; exact ⟨p,Finset.mem_univ _,rfl⟩
    · rintro ⟨a,_,ha⟩
      exact congrArg Prod.fst ((ringBlockSiteEquiv l r k).injective ha)
  rw [H,Finset.card_map,Finset.card_univ,Fintype.card_fin]

#print axioms actual_ring_bernWeight_factors
#print axioms actual_ring_block_card
def flatNonempty {w : ℕ} (x : Fin w→Bool) : Prop := ∃ p,x p=true

private def flatRawWeight (q : ℝ) {w : ℕ} (x : Fin w→Bool) : ℝ :=
  if flatNonempty x then bernWeight q x else 0

private lemma raw_ring_product (q : ℝ) (l : ℤ) (r k : ℕ)
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) :
    (if allBlocksNonempty (equalRingBlock l r : Fin k→_) x then bernWeight q x else 0) =
      ∏ b, flatRawWeight q ((ringBlockArrayEquiv l r k x) b) := by
  rw [actual_ring_block_product_membership]
  by_cases H : ∀ b, ∃ p,(ringBlockArrayEquiv l r k x) b p=true
  · rw [if_pos H,actual_ring_bernWeight_factors]
    apply Finset.prod_congr rfl
    intro b _
    exact (if_pos (H b)).symm
  · rw [if_neg H]
    push_neg at H
    obtain ⟨b,hb⟩ := H
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    exact if_neg (by rintro ⟨i,hi⟩; exact hb i hi)

private lemma raw_ring_normalizer_products (q : ℝ) (l : ℤ) (r k : ℕ) :
    (∑ x : CyclicLayout (4*(ringQuarter r k:ℤ)) l,
      if allBlocksNonempty (equalRingBlock l r : Fin k→_) x then bernWeight q x else 0) =
      ∏ _ : Fin k, (∑ z : Fin (blockWidth r)→Bool,flatRawWeight q z) := by
  simp only [raw_ring_product]
  rw [←((ringBlockArrayEquiv l r k).symm).sum_comp]
  simp only [Equiv.apply_symm_apply]
  exact (Fintype.prod_sum (fun (_ : Fin k) (z : Fin (blockWidth r)→Bool)=>flatRawWeight q z)).symm

private lemma conditioned_eq_div {V : Type*} [Fintype V] [DecidableEq V] (q : ℝ)
    (S : (V→Bool)→Prop) (y : V→Bool) :
    conditionedBernWeight q S y =
      (if S y then bernWeight q y else 0)/(∑ z,if S z then bernWeight q z else 0) := by
  by_cases h : S y <;> simp [conditionedBernWeight,h]

theorem actual_ring_conditioned_is_block_product (q : ℝ) (l : ℤ) (r k : ℕ)
    (x : CyclicLayout (4*(ringQuarter r k:ℤ)) l) :
    conditionedBernWeight q (allBlocksNonempty (equalRingBlock l r : Fin k→_)) x =
      ∏ b, conditionedBernWeight q flatNonempty ((ringBlockArrayEquiv l r k x) b) := by
  simp only [conditioned_eq_div]
  rw [raw_ring_normalizer_products,raw_ring_product,←Finset.prod_div_distrib]
  rfl

#print axioms actual_ring_conditioned_is_block_product
end FA1FLine
