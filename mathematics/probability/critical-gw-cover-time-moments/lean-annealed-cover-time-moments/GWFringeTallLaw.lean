import GWFringeHeightLaw
import FringeEndpoint
import Mathlib.MeasureTheory.Measure.Count

open scoped BigOperators ENNReal
open Finset SimpleGraph GWFringe MeasureTheory
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

def tallReward (r : ℕ) {m : ℕ} (y : Fin (m+1)→ℕ) : ℝ≥0∞ :=
  if r≤wordHeight y 0 then 1 else 0

theorem firstBlock_length_unique {x : ℕ→ℕ} {s a b : ℕ}
    (ha : FirstBlock x s a) (hb : FirstBlock x s b) : a=b := by
  by_contra h
  rcases lt_or_gt_of_ne h with hab|hba
  · have hk := hb.2.2 a hab
    rw [ha.2.1] at hk
    omega
  · have hk := ha.2.2 b hba
    rw [hb.2.1] at hk
    omega

theorem blockWord_eq_initial_rotated {n m : ℕ} (x : Fin (n+1)→ℕ) (s : Fin (n+1))
    (hm : s.val+(m+1)≤n+1) (hml : m<n+1) :
    blockWord x s hm=initialBlock ⟨m,hml⟩ (rotate x s) := by
  funext j
  unfold blockWord initialBlock rotate
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  change s.val+j.val=(s.val+j.val)%(n+1)
  exact (Nat.mod_eq_of_lt (by have := j.isLt; omega)).symm

theorem summed_head_tall {n : ℕ} (x : Fin (n+1)→ℕ) (hx : Total x) (hg : GoodWord x)
    (r : ℕ) (s : Fin (n+1)) :
    (∑ m : Fin (n+1), headRewardAt m (tallReward r) (rotate x s)) =
      if r≤wordHeight x s then 1 else 0 := by
  obtain ⟨l,⟨hb,hh,_⟩,_⟩ := actual_preorder_vertex_fringe hx hg s
  have hl := hh.1
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  subst l
  let j : Fin (n+1) := ⟨m,by omega⟩
  have hB : s.val+(m+1)≤n+1 := by omega
  have hM := (firstBlock_at_rotated_head s hb).mp hh
  rw [Finset.sum_eq_single j]
  · rw [headRewardAt_firstDescent,restrictWord,if_pos hh]
    rw [←blockWord_eq_initial_rotated x s hB j.isLt]
    unfold tallReward
    rw [←actual_fringe_height x hg s hB hM]
  · intro b _ hb
    rw [headRewardAt_firstDescent,restrictWord]
    apply if_neg
    intro H
    apply hb
    exact Fin.ext (by have := firstBlock_length_unique H hh; change b.val=m; omega)
  · simp

theorem orbit_tall_count {n : ℕ} (x : Fin (n+1)→ℕ) (hx : Total x) (hg : GoodWord x)
    (r : ℕ) :
    orbitSum (fun y=>∑ m,headRewardAt m (tallReward r) y) x=(wordTall x r).card := by
  unfold orbitSum
  simp_rw [summed_head_tall x hx hg r]
  unfold wordTall
  rw [←Finset.sum_filter]
  simp

def treeSampleWeight {n : ℕ} (p : ℕ→ℝ≥0∞) (x : Fin (n+1)→ℕ) : ℝ≥0∞ :=
  wordWeight p x*restrictWord (fun y=>Total y ∧ GoodWord y) (fun _=>1) x / treeMass (n:=n) p

theorem actual_tall_expectation {n : ℕ} (p : ℕ→ℝ≥0∞) (r : ℕ) :
    (∑' x : Fin (n+1)→ℕ,treeSampleWeight p x*(wordTall x r).card) =
      conditionedFringeExpectation (n:=n) p (fun y=>∑ m,headRewardAt m (tallReward r) y) := by
  unfold conditionedFringeExpectation weighted
  rw [div_eq_mul_inv,←ENNReal.tsum_mul_right]
  apply tsum_congr
  intro x
  unfold treeSampleWeight restrictWord
  by_cases hx : Total x ∧ GoodWord x
  · simp [hx,orbit_tall_count x hx.1 hx.2,div_eq_mul_inv]
    ac_rfl
  · simp [hx]

#print axioms actual_tall_expectation
end GWCover
