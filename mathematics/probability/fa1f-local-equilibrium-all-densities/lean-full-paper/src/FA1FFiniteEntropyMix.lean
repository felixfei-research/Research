import FA1FFiniteLogSum
noncomputable section
open scoped BigOperators
namespace FA1FLine

def weightedEntropy {X : Type*} [Fintype X] (π f : X→ℝ) : ℝ :=
  (∑ x,π x*(f x*Real.log (f x))) -
    (∑ x,π x*f x)*Real.log (∑ x,π x*f x)

theorem weightedEntropy_mix {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X→ℝ) (ρ : Y→ℝ) (F : X→Y→ℝ)
    (hπ : ∀ x,0≤π x) (hρ : ∀ y,0≤ρ y) (hF : ∀ x y,0≤F x y) :
    weightedEntropy π (fun x=>∑ y,ρ y*F x y) ≤
      ∑ y,ρ y*weightedEntropy π (fun x=>F x y) := by
  let m (y : Y) := ∑ x,π x*F x y
  let A (x : X) := ∑ y,ρ y*F x y
  let B := ∑ y,ρ y*m y
  have m0 (y : Y) : 0≤m y := Finset.sum_nonneg fun x _=>mul_nonneg (hπ x) (hF x y)
  have E : ∑ x,π x*A x=B := by
    dsimp only [A,B,m]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro y _
    apply Finset.sum_congr rfl;intro x _
    ring
  have zero_of_mean (x : X) (hx : 0<π x) (y : Y) (hy : m y=0) : F x y=0 := by
    have S : π x*F x y≤m y :=
      Finset.single_le_sum (f:=fun z=>π z*F z y) (fun z _=>mul_nonneg (hπ z) (hF z y)) (Finset.mem_univ x)
    rw [hy] at S
    exact le_antisymm ((nonpos_of_mul_nonpos_right S hx)) (hF x y)
  have P (x : X) : π x*(A x*Real.log (A x)-A x*Real.log B) ≤
      π x*∑ y,ρ y*(F x y*Real.log (F x y)-F x y*Real.log (m y)) := by
    by_cases hx : 0<π x
    · have Hzero (y : Y) (hy : ρ y*m y=0) : ρ y*F x y=0 := by
        rcases mul_eq_zero.mp hy with a|b
        · simp [a]
        · rw [zero_of_mean x hx y b,mul_zero]
      have J := finite_log_sum (fun y=>ρ y*F x y) (fun y=>ρ y*m y)
        (fun y=>mul_nonneg (hρ y) (hF x y)) (fun y=>mul_nonneg (hρ y) (m0 y)) Hzero
      change A x*Real.log (A x)-A x*Real.log B≤_ at J
      simp_rw [weighted_log_rescale _ _ _ (hρ _) (hF x _) (m0 _) (zero_of_mean x hx _)] at J
      exact mul_le_mul_of_nonneg_left J hx.le
    · have hx0 : π x=0 := le_antisymm (le_of_not_gt hx) (hπ x)
      simp [hx0]
  have L : ∑ x,π x*(A x*Real.log (A x)-A x*Real.log B) = weightedEntropy π A := by
    unfold weightedEntropy
    rw [E]
    calc
      _ = ∑ x,(π x*(A x*Real.log (A x))-(π x*A x)*Real.log B) := by
        apply Finset.sum_congr rfl;intro x _;ring
      _ = _ := by rw [Finset.sum_sub_distrib,←Finset.sum_mul,E]
  have R : ∑ x,π x*(∑ y,ρ y*(F x y*Real.log (F x y)-F x y*Real.log (m y))) =
      ∑ y,ρ y*weightedEntropy π (fun x=>F x y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro y _
    calc
      _ = ρ y*∑ x,(π x*(F x y*Real.log (F x y))-(π x*F x y)*Real.log (m y)) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;ring
      _ = _ := by rw [Finset.sum_sub_distrib,←Finset.sum_mul];rfl
  have K := Finset.sum_le_sum (s:=Finset.univ) (fun x _=>P x)
  rw [L,R] at K
  exact K

#print axioms weightedEntropy_mix
end FA1FLine
