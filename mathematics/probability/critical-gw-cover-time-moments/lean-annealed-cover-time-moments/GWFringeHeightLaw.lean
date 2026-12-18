import GWFringeLocality

open scoped BigOperators ENNReal
open Finset SimpleGraph GWFringe
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def embedBlock {n m : ℕ} (s : Fin (n+1)) (hm : s.val+(m+1)≤n+1)
    (i : Fin (m+1)) : Fin (n+1) :=
  ⟨s.val+i.val,by have := i.isLt; omega⟩

def blockWord {n m : ℕ} (x : Fin (n+1)→ℕ) (s : Fin (n+1))
    (hm : s.val+(m+1)≤n+1) : Fin (m+1)→ℕ := x ∘ embedBlock s hm

theorem shifted_block_parent {n m : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (s : Fin (n+1)) (hm : s.val+(m+1)≤n+1) (hM : FirstBlock (finWord x) s.val (m+1))
    (j : Fin (m+1)) (hj : 0<j.val) :
    parentNat (finWord x) (embedBlock s hm j).val =
      (parentNat (finWord (blockWord x s hm)) j.val).map (s.val+·) := by
  have hRun : depthRun (fun i=>finWord x (s.val+i)) 0 j.val [none] =
      depthRun (finWord (blockWord x s hm)) 0 j.val [none] := by
    apply depthRun_ext
    intro k hk
    simp only [zero_add]
    unfold blockWord finWord
    congr 1
    apply Fin.ext
    change (s.val+k)%(n+1)=s.val+k%(m+1)
    have hK : k<m+1 := lt_trans hk j.isLt
    rw [Nat.mod_eq_of_lt hK,Nat.mod_eq_of_lt (by omega)]
  rw [show (embedBlock s hm j).val=s.val+j.val by rfl,
    parent_in_fringe_shift hM hj j.isLt (good_pending_exists x hg s)]
  unfold parentNat
  rw [hRun]

theorem block_path_lift {n m : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (s : Fin (n+1)) (hm : s.val+(m+1)≤n+1) (hM : FirstBlock (finWord x) s.val (m+1))
    {a b : Fin (m+1)} {k : ℕ} (w : DownPath (blockWord x s hm) a b k) :
    DownPath x (embedBlock s hm a) (embedBlock s hm b) k := by
  induction w with
  | nil => exact DownPath.nil _
  | @cons a u b k hp hlt w ih =>
    have he := shifted_block_parent x hg s hm hM u (by omega)
    rw [hp] at he
    exact DownPath.cons he (by change s.val+a.val<s.val+u.val; omega) ih

def projectBlock {n m : ℕ} (s : Fin (n+1)) (a : Fin (n+1))
    (h : a.val < s.val+(m+1)) : Fin (m+1) :=
  ⟨a.val-s.val,by omega⟩

theorem block_path_descend {n m : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (s : Fin (n+1)) (hm : s.val+(m+1)≤n+1) (hM : FirstBlock (finWord x) s.val (m+1))
    {a b : Fin (n+1)} {k : ℕ} (w : DownPath x a b k)
    (ha : s.val≤a.val) (ha' : a.val < s.val+(m+1)) :
    DownPath (blockWord x s hm) (projectBlock s a ha')
      (projectBlock s b (fringe_downPath_stays hg hM w ha ha')) k := by
  induction w with
  | nil => exact DownPath.nil _
  | @cons a u b k hp hlt w ih =>
    have hSu : s.val≤u.val := by omega
    have hU : u.val<s.val+(m+1) := by
      by_contra! hh
      exact no_parent_after_fringe hM (good_pending_exists x hg s) hh ha ha' hp
    let i := projectBlock s a ha'
    let j := projectBlock s u hU
    have hei : embedBlock s hm i=a := by apply Fin.ext; change s.val+(a.val-s.val)=a.val; omega
    have hej : embedBlock s hm j=u := by apply Fin.ext; change s.val+(u.val-s.val)=u.val; omega
    have hJL : i.val<j.val := by change a.val-s.val<u.val-s.val; omega
    have he := shifted_block_parent x hg s hm hM j (by omega)
    rw [hej,hp,←hei] at he
    have hLocal : parentNat (finWord (blockWord x s hm)) j.val = some i.val := by
      cases hec : parentNat (finWord (blockWord x s hm)) j.val with
      | none => simp [hec] at he
      | some q =>
        have hq : s.val+i.val=s.val+q := Option.some.inj (by simpa only [hec,Option.map_some] using he)
        congr 1
        omega
    exact DownPath.cons hLocal hJL (ih hSu hU)

theorem actual_fringe_height {n m : ℕ} (x : Fin (n+1)→ℕ) (hg : GoodWord x)
    (s : Fin (n+1)) (hm : s.val+(m+1)≤n+1) (hM : FirstBlock (finWord x) s.val (m+1)) :
    wordHeight x s=wordHeight (blockWord x s hm) 0 := by
  have he : embedBlock s hm (0 : Fin (m+1))=s := Fin.ext (by simp [embedBlock])
  apply le_antisymm
  · obtain ⟨v,w⟩ := exists_wordHeight_path x s
    have hh : s.val<s.val+(m+1) := by omega
    have dl := block_path_descend x hg s hm hM w le_rfl hh
    have hl : projectBlock s s hh=(0 : Fin (m+1)) := Fin.ext (by simp [projectBlock])
    rw [hl] at dl
    exact downPath_height_le dl
  · obtain ⟨v,w⟩ := exists_wordHeight_path (blockWord x s hm) 0
    have dl := block_path_lift x hg s hm hM w
    rw [he] at dl
    exact downPath_height_le dl

#print axioms actual_fringe_height
end GWCover
