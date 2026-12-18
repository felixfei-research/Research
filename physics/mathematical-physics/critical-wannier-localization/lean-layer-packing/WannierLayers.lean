import Mathlib.Order.Zorn
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
namespace WannierLayers
def span (i : ℤ × ℤ) : Set ℤ := Set.Icc i.1 i.2
def bad (H : ℤ → ℤ) (C : ℤ) (i : ℤ × ℤ) : Prop :=
  ∃ a ∈ span i, ∃ b ∈ span i, C < |H a-H b|
def minimalBad (H : ℤ → ℤ) (C : ℤ) (i : ℤ × ℤ) : Prop :=
  bad H C i ∧ ∀ j, bad H C j → span j ⊆ span i → i=j
theorem bad_order {H C i} (h : bad H C i) : i.1 ≤ i.2 := by
  obtain ⟨a,ha,_,_,_⟩ := h
  exact ha.1.trans ha.2
theorem minimal_bad_exists {H C i} (h : bad H C i) :
    ∃ j, minimalBad H C j ∧ span j ⊆ span i := by
  classical
  let P (n : ℕ) := ∃ j, bad H C j ∧ span j ⊆ span i ∧ (j.2-j.1).toNat=n
  have hp : ∃ n,P n := ⟨(i.2-i.1).toNat,i,h,Set.Subset.rfl,rfl⟩
  obtain ⟨j,hj,hji,hmin⟩ := Nat.find_spec hp
  refine ⟨j,⟨hj,fun k hk hkj => ?_⟩,hji⟩
  have hl := (hkj ⟨le_rfl,bad_order hk⟩).1
  have hu := (hkj ⟨bad_order hk,le_rfl⟩).2
  have ht := Nat.find_min' hp ⟨k,hk,hkj.trans hji,rfl⟩
  have hjo := bad_order hj
  have hko := bad_order hk
  change j.1 ≤ k.1 at hl
  change k.2 ≤ j.2 at hu
  change Nat.find hp ≤ (k.2-k.1).toNat at ht
  rw [← hmin] at ht
  apply Prod.ext <;> omega

def Family (H : ℤ → ℤ) (C : ℤ) (S : Set (ℤ×ℤ)) : Prop :=
  (∀ i ∈ S, minimalBad H C i) ∧ S.Pairwise (fun i j => Disjoint (span i) (span j))

theorem maximal_family (H : ℤ → ℤ) (C : ℤ) :
    ∃ S : Set (ℤ×ℤ), Family H C S ∧
      ∀ i, minimalBad H C i → ∃ j ∈ S, ¬ Disjoint (span i) (span j) := by
  classical
  let F : Set (Set (ℤ×ℤ)) := {S | Family H C S}
  have hu (c : Set (Set (ℤ×ℤ))) (hc : c ⊆ F)
      (hch : IsChain (fun s t => s ⊆ t) c) (_ : c.Nonempty) :
      ∃ u ∈ F, ∀ s ∈ c, s ⊆ u := by
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro i hi
      obtain ⟨s,hs,his⟩ := Set.mem_sUnion.mp hi
      exact (hc hs).1 i his
    · intro i hi j hj hij
      obtain ⟨s,hs,his⟩ := Set.mem_sUnion.mp hi
      obtain ⟨t,ht,hjt⟩ := Set.mem_sUnion.mp hj
      rcases hch.total hs ht with h | h
      · exact (hc ht).2 (h his) hjt hij
      · exact (hc hs).2 his (h hjt) hij
  obtain ⟨S,_,hS⟩ := zorn_subset_nonempty F hu ∅ (by simp [F,Family])
  refine ⟨S,hS.prop,fun i hi => ?_⟩
  by_contra! h
  have hnot : i ∉ S := by
    intro his
    obtain ⟨a,ha,_,_,_⟩ := hi.1
    exact Set.disjoint_left.mp (h i his) ha ha
  have hF' : insert i S ∈ F := by
    change Family H C (insert i S)
    refine ⟨fun j hj => ?_,?_⟩
    · rcases Set.mem_insert_iff.mp hj with rfl | hj
      · exact hi
      · exact hS.prop.1 _ hj
    · intro j hj k hk hjk
      rcases Set.mem_insert_iff.mp hj with hj' | hj'
      · rcases Set.mem_insert_iff.mp hk with hk' | hk'
        · exact (hjk (hj'.trans hk'.symm)).elim
        · rw [hj']; exact h _ hk'
      · rcases Set.mem_insert_iff.mp hk with hk' | hk'
        · rw [hk']; exact (h _ hj').symm
        · exact hS.prop.2 hj' hk' hjk
  exact hnot (hS.eq_of_subset hF' (Set.subset_insert i S) ▸ Set.mem_insert i S)

def Sparse (B : Set ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L → ∀ (a : ℤ)
    (D : Finset ℤ), (∀ x ∈ D, x ∈ B ∧ a ≤ x ∧ x < a+L) → (D.card:ℝ) ≤ ε * L

def PackingZero (H : ℤ → ℤ) (C : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ), L₀ ≤ L → ∀ (a : ℤ)
    (D : Finset (ℤ×ℤ)), (∀ i ∈ D, bad H C i ∧ a ≤ i.1 ∧ i.2 < a+L) →
    (↑D : Set (ℤ×ℤ)).Pairwise (fun i j => Disjoint (span i) (span j)) →
    (D.card:ℝ) ≤ ε * L

def Cuts (H : ℤ → ℤ) (C : ℤ) (B : Set ℤ) : Prop :=
  ∀ i, bad H C i → ∃ x ∈ B, x ∈ span i

theorem sparse_implies_packing {H C B} (hB : Sparse B) (hc : Cuts H C B) :
    PackingZero H C := by
  classical
  intro ε hε
  obtain ⟨L₀,h⟩ := hB ε hε
  refine ⟨L₀,fun L hL a D hD hd => ?_⟩
  let x (i : ℤ×ℤ) := if hi : i ∈ D then Classical.choose (hc i (hD i hi).1) else 0
  have hx (i) (hi : i ∈ D) : x i ∈ B ∧ x i ∈ span i := by
    simpa [x,hi] using Classical.choose_spec (hc i (hD i hi).1)
  have hcard : (D.image x).card = D.card := by
    apply Finset.card_image_iff.mpr
    intro i hi j hj hij
    by_contra hne
    exact Set.disjoint_left.mp (hd hi hj hne) (hx i hi).2 (hij ▸ (hx j hj).2)
  rw [← hcard]
  apply h L hL a
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(hx i hi).1,(hD i hi).2.1.trans (hx i hi).2.1,
    (hx i hi).2.2.trans_lt (hD i hi).2.2⟩

def Ends (S : Set (ℤ×ℤ)) : Set ℤ :=
  {x | ∃ i ∈ S, x=i.1 ∨ x=i.2}

theorem ends_cut {H C S} (hS : Family H C S)
    (hmax : ∀ i, minimalBad H C i → ∃ j ∈ S, ¬ Disjoint (span i) (span j)) :
    Cuts H C (Ends S) := by
  intro i hi
  obtain ⟨k,hk,hki⟩ := minimal_bad_exists hi
  obtain ⟨j,hjs,hj⟩ := hmax k hk
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp hj
  by_cases hl : k.1 ≤ j.1
  · exact ⟨j.1,⟨j,hjs,Or.inl rfl⟩,hki ⟨hl,hy.1.trans hx.2⟩⟩
  by_cases hr : j.2 ≤ k.2
  · exact ⟨j.2,⟨j,hjs,Or.inr rfl⟩,hki ⟨hx.1.trans hy.2,hr⟩⟩
  have hsub : span k ⊆ span j := fun z hz =>
    ⟨(le_of_not_ge hl).trans hz.1,hz.2.trans (le_of_not_ge hr)⟩
  have he := (hS.1 _ hjs).2 k hk.1 hsub
  exact (hl (by rw [he])).elim

theorem ends_sparse {H C S} (hf : Family H C S) (hp : PackingZero H C) :
    Sparse (Ends S) := by
  classical
  intro ε hε
  obtain ⟨L₀,hL₀⟩ := hp (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (8/ε)
  refine ⟨max L₀ N,fun L hL a D hD => ?_⟩
  let pick (x : ℤ) := if hx : x ∈ D then Classical.choose (hD x hx).1 else (0,0)
  have hPick (x) (hx : x ∈ D) :
      pick x ∈ S ∧ (x=(pick x).1 ∨ x=(pick x).2) := by
    simpa [pick,hx] using Classical.choose_spec (hD x hx).1
  let E := D.image pick
  have hE (i) (hi : i ∈ E) : i ∈ S ∧ ∃ x ∈ span i, a ≤ x ∧ x < a+L := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have h := hPick x hx
    have ho := bad_order (hf.1 _ h.1).1
    refine ⟨h.1,x,?_,(hD x hx).2⟩
    change (pick x).1 ≤ x ∧ x ≤ (pick x).2
    rcases h.2 with h | h <;> omega
  have hPair : (↑E : Set (ℤ×ℤ)).Pairwise (fun i j => Disjoint (span i) (span j)) :=
    fun i hi j hj hn => hf.2 (hE i hi).1 (hE j hj).1 hn
  have hDE : D.card ≤ 2*E.card := by
    have hc : D.card ≤ (E.product (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn (fun x => (pick x, decide (x=(pick x).1)))
      · intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_univ _⟩
      · intro x hx y hy he
        have hi := congrArg Prod.fst he
        have hk := congrArg Prod.snd he
        rcases (hPick x hx).2 with hl | hr
        · have hy' : y = (pick y).1 := of_decide_eq_true (hk.symm.trans (decide_eq_true hl))
          exact hl.trans ((congrArg Prod.fst hi).trans hy'.symm)
        · by_cases hx' : x=(pick x).1
          · have hy' : y = (pick y).1 := of_decide_eq_true (hk.symm.trans (decide_eq_true hx'))
            exact hx'.trans ((congrArg Prod.fst hi).trans hy'.symm)
          · have hy' : y ≠ (pick y).1 := fun h => hx' (of_decide_eq_true (hk.trans (decide_eq_true h)))
            have hyr := (hPick y hy).2.resolve_left hy'
            exact hr.trans ((congrArg Prod.snd hi).trans hyr.symm)
    simpa [Finset.card_product,Nat.mul_comm] using hc
  let Q := E.filter (fun i => a ≤ i.1 ∧ i.2 < a+L)
  let R := E.filter (fun i => ¬ (a ≤ i.1 ∧ i.2 < a+L))
  have hR : R.card ≤ 2 := by
    have hR' : R.card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℤ×ℤ => decide (i.1<a))
      · intro i hi; exact Finset.mem_univ _
      · intro i hi j hj hh
        by_contra hne
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        have hdis := Set.disjoint_left.mp (hPair hi'.1 hj'.1 hne)
        obtain ⟨_,⟨hi₁,hi₂⟩,hia,hib⟩ := (hE i hi'.1).2
        obtain ⟨_,⟨hj₁,hj₂⟩,hja,hjb⟩ := (hE j hj'.1).2
        by_cases hil : i.1<a
        · have hjl : j.1<a := by simpa [hil] using hh.symm
          exact hdis (show a ∈ span i from ⟨hil.le,by omega⟩)
            (show a ∈ span j from ⟨hjl.le,by omega⟩)
        · have hjl : ¬ j.1<a := by simpa [hil] using hh.symm
          exact hdis (show a+L-1 ∈ span i from ⟨by omega, by
              have : ¬ i.2 < a+L := fun h => hi'.2 ⟨le_of_not_gt hil,h⟩; omega⟩)
            (show a+L-1 ∈ span j from ⟨by omega, by
              have : ¬ j.2 < a+L := fun h => hj'.2 ⟨le_of_not_gt hjl,h⟩; omega⟩)
    simpa using hR'
  have hQR : Q.card + R.card = E.card :=
    by
      have hd : Disjoint Q R := Finset.disjoint_left.mpr (fun i hq hr =>
        (Finset.mem_filter.mp hr).2 ((Finset.mem_filter.mp hq).2))
      have he : Q ∪ R = E := by
        ext i
        simp only [Q,R,Finset.mem_union,Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hd, he]
  have hQ : (Q.card:ℝ) ≤ ε/4*L := by
    apply hL₀ L ((le_max_left _ _).trans hL) a
    · intro i hi
      have z := Finset.mem_filter.mp hi
      exact ⟨(hf.1 _ (hE i z.1).1).1,z.2⟩
    · intro i hi j hj hne
      exact hPair (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hne
  have hNL : (N:ℝ) ≤ L := by exact_mod_cast (le_max_right L₀ N).trans hL
  have h8 : 8 ≤ ε*(L:ℝ) := by
    have := (div_lt_iff₀ hε).mp (hN.trans_le hNL)
    nlinarith
  have hRr : (R.card:ℝ) ≤ 2 := by exact_mod_cast hR
  have hDEr : (D.card:ℝ) ≤ 2*(E.card:ℝ) := by exact_mod_cast hDE
  have hQRr : (Q.card:ℝ) + R.card = E.card := by exact_mod_cast hQR
  linarith

theorem packing_iff_sparse_cut (H : ℤ → ℤ) (C : ℤ) :
    PackingZero H C ↔ ∃ B : Set ℤ, Sparse B ∧ Cuts H C B := by
  constructor
  · intro h
    obtain ⟨S,hf,hm⟩ := maximal_family H C
    exact ⟨Ends S,ends_sparse hf h,ends_cut hf hm⟩
  · rintro ⟨B,hB,hc⟩
    exact sparse_implies_packing hB hc


def BoundedRemainingOscillation (H : ℤ → ℤ) (C : ℤ) (B : Set ℤ) : Prop :=
  ∀ i : ℤ×ℤ, Disjoint (span i) B →
    ∀ a ∈ span i, ∀ b ∈ span i, |H a-H b| ≤ C

theorem cuts_iff_remaining {H C B} :
    Cuts H C B ↔ BoundedRemainingOscillation H C B := by
  constructor
  · intro h i hd a ha b hb
    by_contra! hv
    obtain ⟨z,hzB,hzi⟩ := h i ⟨a,ha,b,hb,hv⟩
    exact Set.disjoint_left.mp hd hzi hzB
  · intro h i hi
    by_contra! hn
    have hd : Disjoint (span i) B :=
      Set.disjoint_left.mpr (fun x hx hB => hn x hB hx)
    obtain ⟨a,ha,b,hb,hv⟩ := hi
    exact (not_lt_of_ge (h i hd a ha b hb)) hv

/-- The layer-height criterion (5): sublinear bad-interval packing is
equivalent to uniformly sparse level deletion leaving bounded oscillation. -/
theorem layer_packing_iff_sparse_deletion (H : ℤ → ℤ) (C : ℤ) :
    PackingZero H C ↔ ∃ B : Set ℤ, Sparse B ∧ BoundedRemainingOscillation H C B := by
  rw [packing_iff_sparse_cut]
  simp_rw [cuts_iff_remaining]

end WannierLayers
#print axioms WannierLayers.layer_packing_iff_sparse_deletion
#print axioms WannierLayers.packing_iff_sparse_cut
