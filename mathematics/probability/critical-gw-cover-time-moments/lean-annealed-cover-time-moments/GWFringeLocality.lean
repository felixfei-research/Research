import GWTourPrune

open scoped BigOperators
open Finset SimpleGraph GWFringe
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

theorem depthRun_comp (x : ℕ→ℕ) (s j k : ℕ) (L : List (Option ℕ)) :
    depthRun x s (j+k) L=depthRun x (s+j) k (depthRun x s j L) := by
  induction k with
  | zero => simp [depthRun]
  | succ k ih =>
    rw [show j+(k+1)=(j+k)+1 by omega,depthRun,depthRun,ih]
    rw [Nat.add_assoc]

theorem depthRun_ext (x y : ℕ→ℕ) (s k : ℕ) (L : List (Option ℕ))
    (h : ∀ j<k,x (s+j)=y (s+j)) :
    depthRun x s k L=depthRun y s k L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [depthRun,depthRun,h k (by omega),ih (fun j hj=>h j (by omega))]

def shiftSlots (s : ℕ) (L : List (Option ℕ)) : List (Option ℕ) :=
  L.map (Option.map (s+·))

theorem shift_run (x : ℕ→ℕ) (s k : ℕ) (L : List (Option ℕ)) :
    shiftSlots s (depthRun (fun j=>x (s+j)) 0 k L)=depthRun x s k (shiftSlots s L) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [depthRun,depthRun,←ih]
    cases h : depthRun (fun j=>x (s+j)) 0 k L with
    | nil => rfl
    | cons a as => simp [shiftSlots,depthStep]

theorem depthRun_singleton_independent (x : ℕ→ℕ) (s k : ℕ) (hk : 0<k) (a b : Option ℕ) :
    depthRun x s k [a]=depthRun x s k [b] := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [show j.succ=1+j by omega,depthRun_comp,depthRun_comp]
  rfl

theorem parent_in_fringe_shift {x : ℕ→ℕ} {s m j : ℕ}
    (hM : FirstBlock x s m) (hj0 : 0<j) (hj : j<m)
    (hS : depthRun x 0 s [none]≠[]) :
    parentNat x (s+j) = (parentNat (fun v=>x (s+v)) j).map (s+·) := by
  have hx := depthRun_comp x 0 s j [none]
  simp only [zero_add] at hx
  unfold parentNat
  rw [hx]
  cases h : depthRun x 0 s [none] with
  | nil => exact False.elim (hS h)
  | cons a as =>
    obtain ⟨cur,hcur,hRun⟩ := (firstBlock_preserves_waiting_slots hM a as).2 j hj
    rw [hRun]
    have he := depthRun_before_context (x:=x) (s:=s) (m:=j) (a:=[a]) (b:=as)
      (fun k hk=> (firstBlock_stack_empty (parent:=a) hM).2 k (lt_trans hk hj))
    change depthRun x s j (a :: as)=depthRun x s j [a] ++ as at he
    rw [hRun] at he
    have hcur' : cur = depthRun x s j [a] := List.append_cancel_right he
    rw [hcur',depthRun_singleton_independent x s j hj0 a none]
    have hh := shift_run x s j [none]
    have hh' : shiftSlots s [none]=[none] := rfl
    rw [hh'] at hh
    rw [←hh]
    have hC : depthRun x s j [none] ≠ [] := (firstBlock_stack_empty (parent:=none) hM).2 j hj
    have hShift : shiftSlots s (depthRun (fun v=>x (s+v)) 0 j [none])≠[] := by rwa [hh]
    cases hSub : depthRun (fun v=>x (s+v)) 0 j [none] with
    | nil => exact False.elim (hShift (by rw [hSub]; rfl))
    | cons b bs => simp [shiftSlots]

theorem depthRun_allowed (x : ℕ→ℕ) (s k : ℕ) (L : List (Option ℕ))
    (P : Option ℕ→Prop) (hL : ∀ p∈L, P p) (hP : ∀ i<k,P (some (s+i))) :
    ∀ p∈depthRun x s k L,P p := by
  induction k with
  | zero => exact hL
  | succ k ih =>
    intro p hp
    rw [depthRun] at hp
    have hl := ih (fun i hi=>hP i (by omega))
    cases h : depthRun x s k L with
    | nil => simp [h,depthStep] at hp
    | cons a as =>
      rw [h] at hp
      change p ∈ List.replicate (x (s+k)) (some (s+k)) ++ as at hp
      rcases List.mem_append.mp hp with hp|hp
      · rw [List.eq_of_mem_replicate hp]
        exact hP k (by omega)
      · exact hl p (by rw [h]; simp [hp])

theorem no_parent_after_fringe {x : ℕ→ℕ} {s m j a : ℕ} (hM : FirstBlock x s m)
    (hS : depthRun x 0 s [none]≠[]) (hj : s+m≤j) (ha : s≤a) (ha' : a<s+m) :
    parentNat x j ≠ some a := by
  intro he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hBase := depthRun_comp x 0 s m [none]
  have hNext := depthRun_comp x 0 (s+m) k [none]
  simp only [zero_add] at hBase hNext
  have hP : ∀ p∈depthRun x 0 s [none], p≠some a := by
    apply depthRun_allowed
    · intro p hp
      simp at hp
      simp [hp]
    · intro i hi hid
      exact (show i≠a by omega) ((by simpa using Option.some.inj hid))
  unfold parentNat at he
  rw [hNext,hBase] at he
  cases h : depthRun x 0 s [none] with
  | nil => exact False.elim (hS h)
  | cons p ps =>
    rw [h,(firstBlock_preserves_waiting_slots hM p ps).1] at he
    have hQ : ∀ p∈depthRun x (s+m) k ps, p≠some a := by
      apply depthRun_allowed
      · intro q hq
        apply hP q
        rw [h]
        simp [hq]
      · intro i hi hid
        exact (show s+m+i≠a by omega) ((by simpa using Option.some.inj hid))
    cases h2 : depthRun x (s+m) k ps with
    | nil => simp [h2] at he
    | cons q qs =>
      have hh := hQ q (by rw [h2]; simp)
      rw [h2] at he
      exact hh he

theorem fringe_downPath_stays {n : ℕ} {x : Fin (n+1)→ℕ} {s : Fin (n+1)}
    (hg : GoodWord x) {m : ℕ} (hM : FirstBlock (finWord x) s.val m)
    {a b : Fin (n+1)} {k : ℕ} (w : DownPath x a b k)
    (ha : s.val≤a.val) (ha' : a.val < s.val+m) : b.val < s.val+m := by
  induction w with
  | nil => exact ha'
  | @cons a u b k hp hlt w ih =>
    have hu : u.val < s.val+m := by
      by_contra! he
      exact no_parent_after_fringe hM (good_pending_exists x hg s) he ha ha' hp
    exact ih (by omega) hu

#print axioms parent_in_fringe_shift
#print axioms fringe_downPath_stays
end GWCover
