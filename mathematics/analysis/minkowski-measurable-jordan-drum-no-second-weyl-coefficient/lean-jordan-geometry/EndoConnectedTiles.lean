import EndoActualJordan
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.Topology
noncomputable section
namespace EndoJordan
open Set

theorem regular_union {X : Type*} [TopologicalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hrK : closure (interior K)=K) (hrL : closure (interior L)=L) :
    closure (interior (K∪L))=K∪L := by
  apply le_antisymm (closure_minimal interior_subset (hK.union hL))
  have h₁ : closure (interior K) ⊆ closure (interior (K∪L)) :=
    closure_mono (interior_mono subset_union_left)
  have h₂ : closure (interior L) ⊆ closure (interior (K∪L)) :=
    closure_mono (interior_mono subset_union_right)
  rw [hrK] at h₁
  rw [hrL] at h₂
  exact union_subset h₁ h₂

theorem regular_preconnected_union {X : Type*} [TopologicalSpace X] {K L : Set X}
    (hrK : closure (interior K)=K) (hrL : closure (interior L)=L)
    (hK : IsPreconnected (interior K)) (hL : IsPreconnected (interior L))
    {p : X} (hpK : p∈K) (hpL : p∈L) (hpU : p∈interior (K∪L)) :
    IsPreconnected (interior (K∪L)) := by
  have hCK : IsPreconnected (insert p (interior K)) :=
    hK.subset_closure (subset_insert _ _) (insert_subset (hrK.symm ▸ hpK) subset_closure)
  have hCL : IsPreconnected (insert p (interior L)) :=
    hL.subset_closure (subset_insert _ _) (insert_subset (hrL.symm ▸ hpL) subset_closure)
  apply (hCK.union p (mem_insert _ _) (mem_insert _ _) hCL).subset_closure
  · exact union_subset (insert_subset hpU (interior_mono subset_union_left))
      (insert_subset hpU (interior_mono subset_union_right))
  · apply interior_subset.trans
    have h₁ : closure (interior K) ⊆ closure (insert p (interior K) ∪ insert p (interior L)) :=
      closure_mono ((subset_insert _ _).trans subset_union_left)
    have h₂ : closure (interior L) ⊆ closure (insert p (interior K) ∪ insert p (interior L)) :=
      closure_mono ((subset_insert _ _).trans subset_union_right)
    rw [hrK] at h₁
    rw [hrL] at h₂
    exact union_subset h₁ h₂

theorem rect_open_preconnected (x y w h : ℝ) : IsPreconnected (interior (rect x y w h)) := by
  rw [closed_rect_inner_eq]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

theorem chainTile_regular (x a b : ℕ→ℝ) (hx : StrictMono x) (hY : ∀ i, a i<b i) (k : ℕ) :
    closure (interior (chainTile x a b k))=chainTile x a b k := by
  rw [chainTile_eq_rect]
  exact rect_regular (sub_pos.mpr (hx (Nat.lt_succ_self _))) (sub_pos.mpr (hY _))

theorem chainPrefix_regular (x a b : ℕ→ℝ) (hx : StrictMono x) (hY : ∀ i, a i<b i) (n : ℕ) :
    closure (interior (chainPrefix x a b n))=chainPrefix x a b n := by
  induction n with
  | zero => simp [chainPrefix]
  | succ n ih =>
    rw [chainPrefix_succ]
    exact regular_union (chainPrefix_closed _ _ _ _) (isClosed_Icc.prod isClosed_Icc)
      ih (chainTile_regular x a b hx hY n)

theorem chainPrefix_inner_connected (x a b : ℕ→ℝ) (hx : StrictMono x)
    (hY : ∀ i, a i<b i) (hNest : ∀ i,
      a i≤a (i+1) ∧ b (i+1)≤b i ∨ a (i+1)<a i ∧ b i<b (i+1)) (n : ℕ) :
    IsPreconnected (interior (chainPrefix x a b (n+1))) := by
  induction n with
  | zero =>
    rw [chainPrefix_succ,show chainPrefix x a b 0=∅ by simp [chainPrefix],empty_union,chainTile_eq_rect]
    exact rect_open_preconnected _ _ _ _
  | succ n ih =>
    rw [chainPrefix_succ]
    let lo := max (a n) (a (n+1))
    let hi := min (b n) (b (n+1))
    have hh : lo<hi := by
      rcases hNest n with ⟨hA,hB⟩|⟨hA,hB⟩
      · simpa [lo,hi,max_eq_right hA,min_eq_right hB] using hY (n+1)
      · simpa [lo,hi,max_eq_left hA.le,min_eq_left hB.le] using hY n
    let z := (x (n+1),(lo+hi)/2)
    have hz : z∈{x (n+1)}×ˢ Ioo lo hi := ⟨rfl,show lo<(lo+hi)/2 by linarith,show (lo+hi)/2<hi by linarith⟩
    have hL : Icc (x (n+1)-(x (n+1)-x n)) (x (n+1))×ˢ Icc lo hi ⊆
        chainPrefix x a b (n+1) := by
      rw [sub_sub_cancel,chainPrefix_succ]
      apply subset_union_of_subset_right
      exact prod_mono Subset.rfl (Icc_subset_Icc (le_max_left ..) (min_le_left ..))
    have hR : Icc (x (n+1)) (x (n+1)+(x (n+1+1)-x (n+1)))×ˢ Icc lo hi ⊆
        chainTile x a b (n+1) := by
      rw [add_sub_cancel]
      exact prod_mono Subset.rfl (Icc_subset_Icc (le_max_right ..) (min_le_right ..))
    have hL' : z∈_ := hL ⟨⟨by have H := hx (Nat.lt_succ_self n); linarith,le_rfl⟩,
      hz.2.1.le,hz.2.2.le⟩
    have hR' : z∈_ := hR ⟨⟨le_rfl,by have H := hx (Nat.lt_succ_self (n+1)); linarith⟩,
      hz.2.1.le,hz.2.2.le⟩
    have hI : z∈interior (chainPrefix x a b (n+1)∪chainTile x a b (n+1)) :=
      interior_mono (union_subset_union hL hR)
        (horizontal_open_join _ _ _ _ _ (sub_pos.mpr (hx (Nat.lt_succ_self n)))
          (sub_pos.mpr (hx (Nat.lt_succ_self (n+1)))) hz)
    exact regular_preconnected_union (chainPrefix_regular x a b hx hY _) (chainTile_regular x a b hx hY _)
      ih (by rw [chainTile_eq_rect]; exact rect_open_preconnected _ _ _ _) hL' hR' hI

theorem rowBody_regular (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    closure (interior (rowBody D q n A i))=rowBody D q n A i := by
  rw [rowBody_exact_chain]
  apply chainPrefix_regular _ _ _ (rowStripX_strictMono _ _ _ _)
  intro k
  unfold rowStripBottom rowStripTop
  split_ifs <;> linarith [radius_pos D q n,gap_pos D q n]

theorem rowBody_inner_connected (D : ℝ) (q n : ℕ) (A : Bool) (i : ℕ) :
    IsPreconnected (interior (rowBody D q n A i)) := by
  rw [rowBody_exact_chain]
  have H : 0<rows q n := by unfold rows; positivity
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*rows q n-1≠0 by omega)
  rw [hk]
  apply chainPrefix_inner_connected _ _ _ (rowStripX_strictMono _ _ _ _) _ (rowStrip_nesting _ _ _ _)
  intro k
  unfold rowStripBottom rowStripTop
  split_ifs <;> linarith [radius_pos D q n,gap_pos D q n]

#print axioms rowBody_inner_connected
end EndoJordan
