import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open scoped BigOperators
namespace Membrane
def mean {Ω : Type*} [Fintype Ω] (w g : Ω → ℝ) := ∑ x, w x*g x
def active {Ω : Type*} (J : Ω → ℕ) (g : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) :=
  if j < J x then g j x else 0
theorem active_duration {Ω : Type*} (J : Ω → ℕ) (r d : ℕ → Ω → ℝ)
    (ρ p : ℝ) (hp : p < 1) (x : Ω) (j : ℕ)
    (hr : j < J x → 0 < r j x ∧ r j x ≤ ρ) (hd : j < J x → d j x ≤ r j x) :
    active J d j x ≤ ρ^(1-p)*active J (fun j x => r j x^p) j x := by
  by_cases hj : j < J x
  · simp only [active,if_pos hj]
    obtain ⟨hr0,hr1⟩ := hr hj
    have he : r j x = r j x^(1-p)*r j x^p := by
      rw [← Real.rpow_add hr0,sub_add_cancel, Real.rpow_one]
    calc
      _ ≤ r j x := hd hj
      _ = _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hr0.le hr1 (by linarith)) (Real.rpow_nonneg hr0.le p)
  · simp [active,hj]
theorem stopped_duration {Ω : Type*} (J : Ω → ℕ) (r d : ℕ → Ω → ℝ)
    (ρ p : ℝ) (hp : p < 1) (x : Ω)
    (hr : ∀ j < J x, 0 < r j x ∧ r j x ≤ ρ)
    (hd : ∀ j < J x, d j x ≤ r j x) :
    (∑ j ∈ Finset.range (J x), d j x) ≤
      ρ^(1-p)*(∑ j ∈ Finset.range (J x), r j x^p) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h := Finset.mem_range.mp hj
  simpa [active,h] using active_duration J r d ρ p hp x j (hr j) (hd j)
theorem stopped_budget {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hwn : ∑ x, w x = 1)
    (N : ℕ) (J : Ω → ℕ) (hJ : ∀ x, J x ≤ N) (r d F : ℕ → Ω → ℝ)
    (ρ p m K c : ℝ) (hρ : 0 < ρ) (hp : p < 1) (hm : 0 < m) (hc : 0 < c)
    (hsteps : ∀ j x, j < J x → m ≤ r j x ∧ r j x < ρ ∧
      r j x / 2 ≤ d j x ∧ d j x ≤ r j x)
    (hclip : ∀ j x, 0 ≤ F j x ∧ F j x ≤ K*ρ^p)
    (hgain : ∀ j < N, c*mean w (active J (fun j x => r j x^p) j)
      ≤ mean w (F (j+1))-mean w (F j)) :
    mean w (fun x => ∑ j ∈ Finset.range (J x), d j x) ≤ K*ρ/c := by
  classical
  let R := fun j => mean w (active J (fun j x => r j x^p) j)
  have hmean0 : 0 ≤ mean w (F 0) := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hclip 0 x).1
  have hmeanN : mean w (F N) ≤ K*ρ^p := by
    unfold mean
    calc
      _ ≤ ∑ x, w x*(K*ρ^p) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hclip N x).2 (hw x)
      _ = _ := by rw [← Finset.sum_mul,hwn,one_mul]
  have htel : (∑ j ∈ Finset.range N, (mean w (F (j+1))-mean w (F j))) =
      mean w (F N)-mean w (F 0) := by
    have h := Finset.sum_range_sub' (fun j => -mean w (F j)) N
    simpa only [neg_sub_neg] using h
  have hpow : c*(∑ j ∈ Finset.range N, R j) ≤ K*ρ^p := by
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (s := Finset.range N) (fun j hj => hgain j (Finset.mem_range.mp hj))
    linarith
  have hdj (j : ℕ) : mean w (active J d j) ≤ ρ^(1-p)*R j := by
    unfold R
    unfold mean
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_assoc, mul_comm (ρ^(1-p)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw x)
    exact active_duration J r d ρ p hp x j
      (fun hj => ⟨hm.trans_le (hsteps j x hj).1,(hsteps j x hj).2.1.le⟩)
      (fun hj => (hsteps j x hj).2.2.2)
  have hmask (x : Ω) : (∑ j ∈ Finset.range N, active J d j x) =
      ∑ j ∈ Finset.range (J x), d j x := by
    calc
      _ = ∑ j ∈ Finset.range (J x), active J d j x := (Finset.sum_subset (Finset.range_mono (hJ x))
        (fun j _ hj => by simp [active,show ¬ j < J x by simpa using hj])).symm
      _ = _ := Finset.sum_congr rfl (fun j hj => by simp [active,Finset.mem_range.mp hj])
  have hex : mean w (fun x => ∑ j ∈ Finset.range (J x), d j x) =
      ∑ j ∈ Finset.range N, mean w (active J d j) := by
    unfold mean
    simp_rw [← hmask, Finset.mul_sum]
    rw [Finset.sum_comm]
  calc
    _ = _ := hex
    _ ≤ ρ^(1-p)*(∑ j ∈ Finset.range N, R j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hdj j
    _ ≤ ρ^(1-p)*(K*ρ^p/c) := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ hc).2 (by simpa [mul_comm] using hpow)) (Real.rpow_nonneg hρ.le _)
    _ = _ := by
      calc
        _ = K*(ρ^(1-p)*ρ^p)/c := by ring
        _ = _ := by rw [← Real.rpow_add hρ,sub_add_cancel,Real.rpow_one]
end Membrane
#print axioms Membrane.stopped_duration
#print axioms Membrane.stopped_budget
