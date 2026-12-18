import GWWordTree
import Mathlib.Combinatorics.SimpleGraph.Metric

open scoped BigOperators
open Finset SimpleGraph
noncomputable section
namespace GWCover
open GWFringe
attribute [local instance] Classical.propDecidable

inductive DownPath {n : ℕ} (x : Fin (n+1)→ℕ) :
    Fin (n+1)→Fin (n+1)→ℕ→Prop where
  | nil (s) : DownPath x s s 0
  | cons {s u v k} (h : parentNat (finWord x) u.val=some s.val)
      (h_lt : s.val < u.val) (w : DownPath x u v k) : DownPath x s v (k+1)

theorem downPath_index_le {n : ℕ} {x : Fin (n+1)→ℕ} {s v : Fin (n+1)} {k : ℕ}
    (h : DownPath x s v k) : s.val+k≤v.val := by
  induction h with
  | nil => omega
  | cons _ _ _ ih => omega

theorem DownPath.dist_le {n : ℕ} {x : Fin (n+1)→ℕ} {s v : Fin (n+1)} {k : ℕ}
    (h : DownPath x s v k) : (wordGraph x).dist s v≤k := by
  induction h with
  | nil s => simp
  | @cons s u v k hp hlt w ih =>
    have hE : (wordGraph x).Adj s u := ⟨fun he=>by have := congrArg Fin.val he; omega,Or.inr hp⟩
    have hw : ∃ p : (wordGraph x).Walk u v,p.length=k := by
      clear ih hE hp hlt s
      induction w with
      | nil u => exact ⟨Walk.nil,rfl⟩
      | @cons s u v k h hlt w ih =>
        obtain ⟨p,he⟩ := ih
        have hE : (wordGraph x).Adj s u := ⟨fun he=>by have := congrArg Fin.val he; omega,Or.inr h⟩
        exact ⟨Walk.cons hE p,by simp [he]⟩
    obtain ⟨p,he⟩ := hw
    exact (wordGraph x).dist_le (Walk.cons hE p) |>.trans (by simp [he])

theorem DownPath.snoc {n : ℕ} {x : Fin (n+1)→ℕ} {s u v : Fin (n+1)} {k : ℕ}
    (w : DownPath x s u k) (hp : parentNat (finWord x) v.val=some u.val) (hlt : u.val < v.val) :
    DownPath x s v (k+1) := by
  induction w with
  | nil => exact .cons hp hlt (.nil v)
  | cons hp' hlt' w ih => exact .cons hp' hlt' (ih hp hlt)

theorem root_downPath {n : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (i : Fin (n+1)) : ∃ k,DownPath x 0 i k := by
  generalize he : i.val=a
  induction a using Nat.strong_induction_on generalizing i with
  | h a ih =>
    by_cases hz : a=0
    · have hi : i=0 := Fin.ext (he.trans hz)
      subst i
      exact ⟨0,DownPath.nil _⟩
    · obtain ⟨p,hp,hE⟩ := parentNat_top_some x hg i (by omega)
      let j : Fin (n+1) := ⟨p,lt_trans hp i.isLt⟩
      obtain ⟨k,hk⟩ := ih p (by omega) j rfl
      exact ⟨k+1,hk.snoc hE hp⟩

def descendingLengths {n : ℕ} (x : Fin (n+1)→ℕ) (s : Fin (n+1)) : Finset ℕ :=
  (Finset.range (n+1)).filter fun k=>∃ v,DownPath x s v k

def wordHeight {n : ℕ} (x : Fin (n+1)→ℕ) (s : Fin (n+1)) : ℕ :=
  (descendingLengths x s).sup id

theorem downPath_height_le {n : ℕ} {x : Fin (n+1)→ℕ} {s v : Fin (n+1)} {k : ℕ}
    (p : DownPath x s v k) : k≤wordHeight x s := by
  have hk := downPath_index_le p
  apply Finset.le_sup (f:=id)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := v.isLt; omega),v,p⟩

theorem exists_wordHeight_path {n : ℕ} (x : Fin (n+1)→ℕ) (s : Fin (n+1)) :
    ∃ v,DownPath x s v (wordHeight x s) := by
  have he : (descendingLengths x s).Nonempty :=
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),s,DownPath.nil _⟩⟩
  obtain ⟨k,hk,hEq⟩ := Finset.exists_mem_eq_sup _ he id
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hk).2
  change wordHeight x s = k at hEq
  exact ⟨v,hEq.symm ▸ hv⟩

theorem wordHeight_parent_le {n : ℕ} {x : Fin (n+1)→ℕ} {s u : Fin (n+1)}
    (hp : parentNat (finWord x) u.val=some s.val) (hlt : s.val < u.val) :
    wordHeight x u+1≤wordHeight x s := by
  obtain ⟨v,hv⟩ := exists_wordHeight_path x u
  exact downPath_height_le (DownPath.cons hp hlt hv)

def wordKeep {n : ℕ} (x : Fin (n+1)→ℕ) (r : ℕ) (i : Fin (n+1)) : Prop :=
  i=0 ∨ r≤wordHeight x i

theorem keep_parent {n : ℕ} {x : Fin (n+1)→ℕ} {s u : Fin (n+1)} {r : ℕ}
    (hp : parentNat (finWord x) u.val=some s.val) (hlt : s.val < u.val)
    (h : wordKeep x r u) : wordKeep x r s := by
  rcases h with h|h
  · subst u
    simp at hlt
  · exact Or.inr (h.trans (Nat.le_of_succ_le (wordHeight_parent_le hp hlt)))

theorem word_fringe_attach {n : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (r : ℕ) (v : Fin (n+1)) :
    wordKeep x r v ∨
      ∃ p u,wordKeep x r p ∧ (wordGraph x).Adj p u ∧
        wordHeight x u<r ∧ (wordGraph x).dist u v≤wordHeight x u := by
  obtain ⟨k,w⟩ := root_downPath x hg v
  suffices H : ∀ s u k, DownPath x s u k → wordKeep x r s →
      wordKeep x r u ∨ ∃ p t,wordKeep x r p ∧ (wordGraph x).Adj p t ∧
        wordHeight x t<r ∧ (wordGraph x).dist t u≤wordHeight x t from H 0 v k w (Or.inl rfl)
  intro s u k w h
  induction w with
  | nil => exact Or.inl h
  | @cons s u v k hp hlt w ih =>
    by_cases hu : wordKeep x r u
    · exact ih hu
    · refine Or.inr ⟨s,u,h,⟨fun he=>by have := congrArg Fin.val he; omega,Or.inr hp⟩,?_ ,
        w.dist_le.trans (downPath_height_le w)⟩
      exact lt_of_not_ge fun hu'=>hu (Or.inr hu')

#print axioms word_fringe_attach
end GWCover
