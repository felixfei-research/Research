import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
open Matrix Finset
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev WalkState (V : Type*) := V × Finset V

def degree (adj : V→V→Bool) (x : V) : ℕ :=
  (Finset.univ.filter fun y=>adj x y).card

def walkProb (adj : V→V→Bool) (x y : V) : ℝ :=
  if adj x y then (degree adj x : ℝ)⁻¹ else 0

def reached (returnTo : Option V) (z : WalkState V) : Prop :=
  z.2=Finset.univ ∧ ∀ r∈returnTo,z.1=r

def visit (z : WalkState V) (y : V) : WalkState V := (y,insert y z.2)

def killed (adj : V→V→Bool) (returnTo : Option V) : Matrix (WalkState V) (WalkState V) ℝ :=
  fun z a=>if ¬reached returnTo z ∧ a=visit z a.1 then walkProb adj z.1 a.1 else 0

def tail (adj : V→V→Bool) (returnTo : Option V) (n : ℕ) (z : WalkState V) : ℝ :=
  ∑ a, (killed adj returnTo ^ n) z a * if reached returnTo a then 0 else 1

theorem reached_visit_cover (z : WalkState V) (y : V)
    (h : reached (none : Option V) z) : reached none (visit z y) := by
  have he := h.1
  simp [reached,visit,he]

theorem walkProb_nonneg (adj : V→V→Bool) (x y : V) : 0≤walkProb adj x y := by
  unfold walkProb
  split <;> positivity

theorem sum_walkProb (adj : V→V→Bool) (x : V) (hx : degree adj x≠0) :
    ∑ y,walkProb adj x y=1 := by
  unfold walkProb
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (degree adj x : ℝ)*(degree adj x : ℝ)⁻¹=1
  exact mul_inv_cancel₀ (by exact_mod_cast hx)

theorem killed_nonneg (adj : V→V→Bool) (r : Option V) (z a : WalkState V) :
    0≤killed adj r z a := by
  unfold killed
  split
  · exact walkProb_nonneg _ _ _
  · exact le_rfl

theorem killed_pow_nonneg (adj : V→V→Bool) (r : Option V) (n : ℕ) (z a : WalkState V) :
    0≤(killed adj r ^ n) z a := by
  induction n generalizing z a with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun d _=>mul_nonneg (ih z d) (killed_nonneg adj r d a)

theorem tail_zero (adj : V→V→Bool) (r : Option V) (z : WalkState V) :
    tail adj r 0 z=if reached r z then 0 else 1 := by
  unfold tail
  rw [pow_zero,Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    rw [Matrix.one_apply_ne (Ne.symm hb),zero_mul]
  · simp

theorem tail_concat (adj : V→V→Bool) (r : Option V) (m n : ℕ) (z : WalkState V) :
    tail adj r (m+n) z=∑ a, (killed adj r ^ m) z a * tail adj r n a := by
  unfold tail
  rw [pow_add]
  simp_rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem tail_succ (adj : V→V→Bool) (r : Option V) (n : ℕ) (z : WalkState V) :
    tail adj r (n+1) z =
      if reached r z then 0 else ∑ y,walkProb adj z.1 y * tail adj r n (visit z y) := by
  rw [show n+1=1+n by omega,tail_concat,pow_one]
  by_cases hz : reached r z
  · simp [killed,hz]
  · rw [if_neg hz,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single (insert y z.2)]
    · simp [killed,hz,visit]
    · intro w _ hw
      simp [killed,hz,visit,hw]
    · simp

theorem tail_nonneg (adj : V→V→Bool) (r : Option V) (n : ℕ) (z : WalkState V) :
    0≤tail adj r n z := by
  unfold tail
  refine Finset.sum_nonneg fun a _=>mul_nonneg (killed_pow_nonneg adj r n z a) ?_
  split <;> norm_num

theorem tail_antitone_time (adj : V→V→Bool) (r : Option V)
    (hd : ∀ x,degree adj x≠0) (z : WalkState V) :
    Antitone (fun n=>tail adj r n z) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing z with
  | zero =>
      rw [tail_succ,tail_zero]
      split
      · exact le_rfl
      · calc
          _ ≤ ∑ y,walkProb adj z.1 y * 1 := Finset.sum_le_sum fun y _=>
            mul_le_mul_of_nonneg_left (by rw [tail_zero]; split <;> norm_num) (walkProb_nonneg adj z.1 y)
          _ = 1 := by simp [sum_walkProb adj z.1 (hd z.1)]
  | succ n ih =>
      rw [tail_succ,tail_succ]
      split
      · exact le_rfl
      · exact Finset.sum_le_sum fun y _=>
          mul_le_mul_of_nonneg_left (ih _) (walkProb_nonneg _ _ _)

private theorem reached_mono (r : Option V) (x : V) {s t : Finset V} (h : s⊆t) :
    reached r (x,s) → reached r (x,t) := by
  rintro ⟨hs,hx⟩
  change s=Finset.univ at hs
  have ht : t=Finset.univ := by
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    simpa only [hs] using h
  exact ⟨ht,hx⟩

theorem tail_monotone_missing (adj : V→V→Bool) (r : Option V) (n : ℕ) (x : V)
    {s t : Finset V} (h : s⊆t) : tail adj r n (x,t)≤tail adj r n (x,s) := by
  induction n generalizing x s t with
  | zero =>
      rw [tail_zero,tail_zero]
      by_cases hs : reached r (x,s)
      · simp [hs,reached_mono r x h hs]
      · simp [hs]
        split <;> norm_num
  | succ n ih =>
      rw [tail_succ,tail_succ]
      by_cases ht : reached r (x,t)
      · rw [if_pos ht]
        split
        · exact le_rfl
        · exact Finset.sum_nonneg fun y _=>
            mul_nonneg (walkProb_nonneg _ _ _) (tail_nonneg _ _ _ _)
      · rw [if_neg ht,if_neg (fun hs=>ht (reached_mono r x h hs))]
        refine Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_left ?_ (walkProb_nonneg _ _ _)
        exact ih y (Finset.insert_subset_insert y h)

/-- Total weight of actual walks with no completed cover (and optional return) by time n. -/
def pathTail (adj : V→V→Bool) (r : Option V) : ℕ → WalkState V → ℝ
  | 0,z => if reached r z then 0 else 1
  | n+1,z => if reached r z then 0 else ∑ y,walkProb adj z.1 y*pathTail adj r n (visit z y)

theorem tail_eq_pathTail (adj : V→V→Bool) (r : Option V) (n : ℕ) (z : WalkState V) :
    tail adj r n z=pathTail adj r n z := by
  induction n generalizing z with
  | zero => exact tail_zero adj r z
  | succ n ih => rw [tail_succ,pathTail]; simp_rw [ih]

theorem tail_eq_zero_of_reached (adj : V→V→Bool) (r : Option V) {z : WalkState V}
    (hz : reached r z) (n : ℕ) : tail adj r n z=0 := by
  cases n with
  | zero => rw [tail_zero,if_pos hz]
  | succ n => rw [tail_succ,if_pos hz]

theorem tail_block (adj : V→V→Bool) (r : Option V) (m k : ℕ) (z : WalkState V)
    {c : ℝ} (hc : ∀ x,tail adj r k (x,{x})≤c)
    (hz : ∀ a : WalkState V, a.1∈a.2 →
      ∀ b : WalkState V, (killed adj r ^ m) a b≠0 → b.1∈b.2)
    (hz' : z.1∈z.2) :
    tail adj r (m+k) z≤c*tail adj r m z := by
  rw [tail_concat,tail,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _=>?_ 
  by_cases ha : (killed adj r ^ m) z a=0
  · simp [ha]
  · calc
      _ ≤ (killed adj r ^ m) z a * (c*(if reached r a then 0 else 1)) := by
        apply mul_le_mul_of_nonneg_left _ (killed_pow_nonneg _ _ _ _ _)
        split
        · rw [tail_eq_zero_of_reached adj r ‹_›,mul_zero]
        · rw [mul_one]
          exact (tail_monotone_missing adj r k a.1 (Finset.singleton_subset_iff.mpr (hz z hz' a ha))).trans (hc a.1)
      _ = _ := by ring

theorem killed_supplied_visited (adj : V→V→Bool) (r : Option V) (m : ℕ) :
    ∀ a : WalkState V, a.1∈a.2 →
      ∀ b : WalkState V, (killed adj r ^ m) a b≠0 → b.1∈b.2 := by
  induction m with
  | zero =>
      intro a ha b hb
      rw [pow_zero,Matrix.one_apply] at hb
      by_contra H
      have hn : a≠b := fun eq=>H (eq ▸ ha)
      exact hb (if_neg hn)
  | succ m ih =>
      intro a ha b hb
      rw [pow_succ,Matrix.mul_apply] at hb
      obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
      have hk := (mul_ne_zero_iff.mp hj).2
      unfold killed at hk
      by_cases h : ¬reached r j ∧ b=visit j b.1
      · rcases h with ⟨_,h⟩
        conv => enter [1]; rw [h]
        have hh : (visit j b.1).1∈(visit j b.1).2 := by simp [visit]
        exact h ▸ hh
      · simp [h] at hk

theorem tail_blocks (adj : V→V→Bool) (r : Option V) (k j : ℕ) (z : WalkState V)
    (hz : z.1∈z.2) {c : ℝ} (hc0 : 0≤c) (hc : ∀ x,tail adj r k (x,{x})≤c) :
    tail adj r (j*k) z≤c^j := by
  induction j with
  | zero => rw [zero_mul,tail_zero,pow_zero]; split <;> norm_num
  | succ j ih =>
      rw [Nat.succ_mul,pow_succ']
      exact (tail_block adj r (j*k) k z hc (killed_supplied_visited adj r (j*k)) hz).trans
        (mul_le_mul_of_nonneg_left ih hc0)

#print axioms tail_succ
#print axioms tail_eq_pathTail
#print axioms tail_blocks
end GWCover
