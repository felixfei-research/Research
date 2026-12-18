import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Abel
open scoped BigOperators
namespace WilsonTorus
section
variable {A : Type*} [AddCommGroup A]

def succ (L i : ℕ) := if i+1 < L then i+1 else 0
def partialSum (f : ℕ → A) (i : ℕ) := ∑ k ∈ Finset.range i, f k
def row (L : ℕ) (B : ℕ → ℕ → A) (y : ℕ) := partialSum (fun x => B x y) L

theorem prefix_zero (f : ℕ → A) : partialSum f 0 = 0 := by simp [partialSum]
theorem prefix_succ (f : ℕ → A) (i : ℕ) :
    partialSum f (i+1) = partialSum f i + f i := by
  exact Finset.sum_range_succ f i

/-- Cyclic difference of a partialSum: the seam carries the total-sum correction. -/
theorem prefix_delta (L i : ℕ) (f : ℕ → A) (hi : i < L) :
    partialSum f (succ L i) - partialSum f i = f i - (if i+1=L then partialSum f L else 0) := by
  by_cases h : i+1 < L
  · have he : i+1 ≠ L := by omega
    rw [succ,if_pos h,if_neg he,prefix_succ]
    abel
  · have he : i+1 = L := by omega
    rw [succ,if_neg h,if_pos he,prefix_zero, ← he, prefix_succ]
    abel

def hField (L : ℕ) (B : ℕ → ℕ → A) (p : A) (x y : ℕ) :=
  if x+1=L then p - partialSum (row L B) y else 0

def vField (L : ℕ) (B : ℕ → ℕ → A) (q : A) (x y : ℕ) :=
  partialSum (fun k => B k y) x + (if y+1=L then q else 0)

def curl (L : ℕ) (H V : ℕ → ℕ → A) (x y : ℕ) :=
  H x y + V (succ L x) y - H x (succ L y) - V x y

def periodH (L : ℕ) (H : ℕ → ℕ → A) := partialSum (fun x => H x 0) L
def periodV (L : ℕ) (V : ℕ → ℕ → A) := partialSum (fun y => V 0 y) L

theorem h_delta (L x y : ℕ) (B : ℕ → ℕ → A) (p : A) (hy : y < L)
    (hB : partialSum (row L B) L = 0) :
    hField L B p x y - hField L B p x (succ L y) =
      if x+1=L then row L B y else 0 := by
  have h := prefix_delta L y (row L B) hy
  by_cases hx : x+1=L
  · simp only [hField,if_pos hx]
    rw [show p-partialSum (row L B) y - (p-partialSum (row L B) (succ L y)) =
        partialSum (row L B) (succ L y)-partialSum (row L B) y by abel, h, hB]
    split <;> simp
  · simp [hField,hx]

theorem v_delta (L x y : ℕ) (B : ℕ → ℕ → A) (q : A) (hx : x < L) :
    vField L B q (succ L x) y - vField L B q x y =
      B x y - (if x+1=L then row L B y else 0) := by
  unfold vField
  rw [show (partialSum (fun k => B k y) (succ L x) + (if y+1=L then q else 0)) -
      (partialSum (fun k => B k y) x + (if y+1=L then q else 0)) =
       partialSum (fun k => B k y) (succ L x) - partialSum (fun k => B k y) x by abel]
  exact prefix_delta L x _ hx

theorem curl_lift (L x y : ℕ) (B : ℕ → ℕ → A) (p q : A)
    (hx : x < L) (hy : y < L) (hB : partialSum (row L B) L = 0) :
    curl L (hField L B p) (vField L B q) x y = B x y := by
  unfold curl
  rw [show hField L B p x y + vField L B q (succ L x) y -
      hField L B p x (succ L y) - vField L B q x y =
      (hField L B p x y - hField L B p x (succ L y)) +
      (vField L B q (succ L x) y - vField L B q x y) by abel,
      h_delta L x y B p hy hB, v_delta L x y B q hx]
  abel

theorem seam_sum (L : ℕ) (hL : 0 < L) (p : A) :
    partialSum (fun i => if i+1=L then p else 0) L = p := by
  obtain ⟨n,rfl⟩ : ∃ n, L=n+1 := ⟨L-1, by omega⟩
  rw [prefix_succ,if_pos rfl]
  have h0 : partialSum (fun i => if i+1=n+1 then p else 0) n = 0 := by
    unfold partialSum
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [if_neg (by omega)]
  rw [h0,zero_add]

theorem periodH_lift (L : ℕ) (B : ℕ → ℕ → A) (p : A) (hL : 0 < L) :
    periodH L (hField L B p) = p := by
  simpa [periodH,hField,prefix_zero] using seam_sum L hL p
theorem periodV_lift (L : ℕ) (B : ℕ → ℕ → A) (q : A) (hL : 0 < L) :
    periodV L (vField L B q) = q := by
  simpa [periodV,vField,prefix_zero] using seam_sum L hL q

theorem lift_surjective (L : ℕ) (hL : 2 ≤ L) (B : ℕ → ℕ → A) (p q : A)
    (hB : (∑ y ∈ Finset.range L, ∑ x ∈ Finset.range L, B x y) = 0) :
    ∃ H V : ℕ → ℕ → A,
      (∀ x y, x<L → y<L → curl L H V x y = B x y) ∧
      periodH L H = p ∧ periodV L V = q := by
  exact ⟨hField L B p, vField L B q, fun x y hx hy => curl_lift L x y B p q hx hy hB,
    periodH_lift L B p (by omega), periodV_lift L B q (by omega)⟩
theorem succ_lt (L i : ℕ) (h : i<L) : succ L i<L := by
  unfold succ
  split <;> omega
def succFin {L : ℕ} (i : Fin L) : Fin L := ⟨succ L i, succ_lt L i i.isLt⟩

def extend2 {L : ℕ} (B : Fin L → Fin L → A) (x y : ℕ) : A :=
  if hx : x<L then if hy : y<L then B ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0

theorem finite_torus_lift {L : ℕ} (hL : 2 ≤ L) (B : Fin L → Fin L → A) (p q : A)
    (hB : (∑ y ∈ Finset.range L, ∑ x ∈ Finset.range L, extend2 B x y) = 0) :
    ∃ H V : Fin L → Fin L → A,
      (∀ x y, H x y + V (succFin x) y - H x (succFin y) - V x y = B x y) ∧
      periodH L (extend2 H) = p ∧ periodV L (extend2 V) = q := by
  let H : ℕ → ℕ → A := hField L (extend2 B) p
  let V : ℕ → ℕ → A := vField L (extend2 B) q
  let HF : Fin L → Fin L → A := fun x y => H x y
  let VF : Fin L → Fin L → A := fun x y => V x y
  refine ⟨HF,VF,?_,?_,?_⟩
  · intro x y
    simpa [HF,VF,H,V,succFin,curl,extend2,x.isLt,y.isLt] using
      curl_lift L x y (extend2 B) p q x.isLt y.isLt hB
  · trans periodH L H
    · unfold periodH partialSum
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx' := Finset.mem_range.mp hx
      have h0 : 0 < L := by omega
      simp [extend2,HF,hx',h0]
    · exact periodH_lift L _ p (by omega)
  · trans periodV L V
    · unfold periodV partialSum
      refine Finset.sum_congr rfl (fun y hy => ?_)
      have hy' := Finset.mem_range.mp hy
      have h0 : 0 < L := by omega
      simp [extend2,VF,hy',h0]
    · exact periodV_lift L _ q (by omega)
end
#print axioms finite_torus_lift
#print axioms lift_surjective
end WilsonTorus
