import GWWordHeight
import FringePruning
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkDecomp
import Mathlib.Combinatorics.SimpleGraph.Metric

open scoped BigOperators
open Finset SimpleGraph
noncomputable section
namespace GWCover
open GWFringe
attribute [local instance] Classical.propDecidable

private theorem walk_add_detour {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (w : G.Walk a a) (hb : b∈w.support) (he : G.Adj b c) :
    ∃ z : G.Walk a a, z.length=w.length+2 ∧ c∈z.support ∧
      ∀ v∈w.support,v∈z.support := by
  let exc : G.Walk b b := Walk.cons he (Walk.cons he.symm Walk.nil)
  let t := w.takeUntil b hb
  let u := w.dropUntil b hb
  let z := t.append (exc.append u)
  have hw : t.append u=w := Walk.take_spec _ _
  have hz : z.length=w.length+2 := by
    have h := congrArg Walk.length hw
    rw [Walk.length_append] at h
    simp only [z,Walk.length_append,exc,Walk.length_cons,Walk.length_nil]
    omega
  refine ⟨z,hz,?_,?_⟩
  · exact (Walk.mem_support_append_iff _ _).mpr (Or.inr
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl (by simp [exc]))))
  · intro v hv
    have hh : v∈(t.append u).support := by rwa [hw]
    rcases (Walk.mem_support_append_iff _ _).mp hh with h|h
    · exact (Walk.mem_support_append_iff _ _).mpr (Or.inl h)
    · exact (Walk.mem_support_append_iff _ _).mpr (Or.inr
        ((Walk.mem_support_append_iff _ _).mpr (Or.inr h)))

def wordTall {n : ℕ} (x : Fin (n+1)→ℕ) (r : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i=>r≤wordHeight x i

def keptNonrootPrefix {n : ℕ} (x : Fin (n+1)→ℕ) (r k : ℕ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i=>wordKeep x r i ∧ 0 < i.val ∧ i.val≤k

theorem wordTour_prefix {n : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x) (r : ℕ) :
    ∀ k≤n, ∃ w : (wordGraph x).Walk 0 0,
      w.length=2*(keptNonrootPrefix x r k).card ∧
      ∀ v : Fin (n+1), wordKeep x r v → v.val≤k → v∈w.support := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Walk.nil,?_,?_⟩
    · have he : keptNonrootPrefix x r 0=∅ := by
        ext i
        simp only [keptNonrootPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        omega
      simp [he]
    · intro v _ hv
      have hv' : v=0 := Fin.ext (by simpa using hv)
      simp [hv']
  | succ k ih =>
    intro hk
    have hl : k+1<n+1 := by omega
    let a : Fin (n+1) := ⟨k+1,hl⟩
    obtain ⟨w,hlen,his⟩ := ih (by omega)
    by_cases hkeep : wordKeep x r a
    · have he : keptNonrootPrefix x r (k+1)=insert a (keptNonrootPrefix x r k) := by
        ext i
        simp only [keptNonrootPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
        constructor
        · rintro ⟨hv,hv0,hvk⟩
          by_cases hh : i.val≤k
          · exact Or.inr ⟨hv,hv0,hh⟩
          · exact Or.inl (Fin.ext (by change i.val=k+1; omega))
        · rintro (rfl|⟨hi,hi0,hik⟩)
          · exact ⟨hkeep,by change 0<k+1; omega,le_rfl⟩
          · exact ⟨hi,hi0,by omega⟩
      have han : a∉keptNonrootPrefix x r k := by
        simp only [keptNonrootPrefix,Finset.mem_univ,Finset.mem_filter,true_and]
        change ¬ (wordKeep x r a ∧ 0<k+1 ∧ k+1≤k)
        omega
      obtain ⟨p,hp,hPE⟩ := parentNat_top_some x hg a (by change 0<k+1; omega)
      let b : Fin (n+1) := ⟨p,lt_trans hp a.isLt⟩
      have hlt : b.val < a.val := hp
      have hbk := keep_parent hPE hlt hkeep
      have hb : b∈w.support := his b hbk (by change p≤k; change p<k+1 at hp; omega)
      obtain ⟨z,hz,ha,hsub⟩ := walk_add_detour w hb
        (show (wordGraph x).Adj b a from ⟨fun hh=>by have := congrArg Fin.val hh; omega,Or.inr hPE⟩)
      refine ⟨z,by rw [hz,hlen,he,Finset.card_insert_of_notMem han]; omega,?_⟩
      intro v hv hvl
      by_cases ht : v.val≤k
      · exact hsub v (his v hv ht)
      · have hEq : v=a := Fin.ext (by change v.val=k+1; omega)
        exact hEq.symm ▸ ha
    · have he : keptNonrootPrefix x r (k+1)=keptNonrootPrefix x r k := by
        ext i
        simp only [keptNonrootPrefix,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨hi,hi0,hik⟩
          refine ⟨hi,hi0,?_⟩
          by_contra! hh
          have he' : i=a := Fin.ext (by change i.val=k+1; omega)
          exact hkeep (he' ▸ hi)
        · rintro ⟨hi,hi0,hik⟩
          exact ⟨hi,hi0,by omega⟩
      refine ⟨w,he.symm ▸ hlen,?_⟩
      intro v hv hvl
      apply his v hv
      by_contra! ht
      have he' : v=a := Fin.ext (by change v.val=k+1; omega)
      exact hkeep (he' ▸ hv)

theorem wordGraph_connected {n : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x) :
    (wordGraph x).Connected :=
  ⟨fun u v => (wordGraph_root_walk x hg u).symm.trans (wordGraph_root_walk x hg v)⟩

def wordCoverExists {n : ℕ} (x : Fin (n+1)→ℕ) (s : ℕ) :
    ∃ k, ∃ S : Finset (Fin (n+1)), S.card=k ∧
      ∀ v,∃ c∈S,(wordGraph x).dist c v≤s :=
  ⟨n+1,Finset.univ,by simp,fun v=>⟨v,Finset.mem_univ _,by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩⟩

def wordCoverNumber {n : ℕ} (x : Fin (n+1)→ℕ) (s : ℕ) : ℕ :=
  FringePruning.coverNumber (wordGraph x).dist s (wordCoverExists x s)

theorem word_cover_pruning {n : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (r : ℕ) (hr : 0<r) :
    r*wordCoverNumber x (2*r)≤r+2*(wordTall x r).card := by
  obtain ⟨w,hlen,hvis⟩ := wordTour_prefix x hg r n le_rfl
  have hL : (keptNonrootPrefix x r n).card≤(wordTall x r).card := by
    apply Finset.card_le_card
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases hv'.1 with h|h
    · subst v
      simp at hv'
    · exact h
  apply FringePruning.coverNumber_bound (wordGraph x).dist w.getVert (wordHeight x)
    (wordKeep x r) r (keptNonrootPrefix x r n).card (wordTall x r) hr hL
    (fun _=>SimpleGraph.dist_self) (fun _ _ _=> (wordGraph_connected x hg).dist_triangle)
  · intro k
    by_cases h : k<w.length
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (w.adj_getVert_succ h)).le
    · rw [w.getVert_of_length_le (by omega),w.getVert_of_length_le (by omega),SimpleGraph.dist_self]
      omega
  · intro v hv
    have hl : v.val≤n := by have := v.isLt; omega
    obtain ⟨j,he,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (hvis v hv hl)
    exact ⟨j,by omega,he⟩
  · intro v
    rcases word_fringe_attach x hg r v with H|⟨p,u,hp,he,ht,hd⟩
    · exact Or.inl H
    · exact Or.inr ⟨p,u,hp,(SimpleGraph.dist_eq_one_iff_adj.mpr he).le,ht,hd⟩

#print axioms wordTour_prefix
#print axioms word_cover_pruning
end GWCover
