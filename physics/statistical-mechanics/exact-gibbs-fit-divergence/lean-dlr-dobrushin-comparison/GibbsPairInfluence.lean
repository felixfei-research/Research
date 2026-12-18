import GibbsLogistic
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary
variable {k n : ℕ}
local notation "N" => n+k+1
noncomputable def finitePairPotential (a : Fin (k+1)→ℝ) : Block k→ℝ :=
  fun b => ∑ r, a r*bond r b
theorem cyclic_finitePair_energy_linear (a : Fin (k+1)→ℝ) (x : Word (Fin N)) :
    cyclicEnergy (finitePairPotential a) x = ∑ r, a r * cyclicEnergy (bond r) x := by
  unfold cyclicEnergy finitePairPotential
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
theorem actual_finitePair_logistic (a : Fin (k+1)→ℝ) (ha : a 0=0)
    (x : Word (Fin N)) (i : Fin N) :
    plusKernel (thermalWeight (finitePairPotential a) n) i x =
      logistic (∑ r, 2*a r*(GibbsFlip.spin (x (i+bondOffset r)) + GibbsFlip.spin (x (i-bondOffset r)))) := by
  rw [actual_thermal_logistic_conditional,logistic_inverse_equiv,cyclic_finitePair_energy_linear,
    cyclic_finitePair_energy_linear,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r=0
  · rw [hr,ha]
    ring
  · have hrpos : 0<r.val := by
      by_contra! h
      exact hr (Fin.ext (by simpa using h))
    rw [← mul_sub,cyclic_bond_energy_difference x i r hrpos]
    ring
theorem spin_abs_le_one (b : Bool) : |GibbsFlip.spin b|≤1 := by
  cases b <;> norm_num [GibbsFlip.spin]
theorem spin_difference_exact (b c : Bool) :
    |GibbsFlip.spin b - GibbsFlip.spin c| = if b≠c then (2:ℝ) else 0 := by
  cases b <;> cases c <;> norm_num [GibbsFlip.spin]
noncomputable def pairInfluence (a : Fin (k+1)→ℝ) (i j : Fin N) : ℝ :=
  ∑ r, ((if j=i+bondOffset r then |a r| else 0)+(if j=i-bondOffset r then |a r| else 0))
theorem pairInfluence_nonneg (a : Fin (k+1)→ℝ) (i j : Fin N) :
    0≤pairInfluence a i j := by
  unfold pairInfluence
  apply Finset.sum_nonneg
  intro r _
  exact add_nonneg (by split; exact abs_nonneg _; exact le_rfl)
    (by split; exact abs_nonneg _; exact le_rfl)
theorem pairInfluence_sum (a : Fin (k+1)→ℝ) (i : Fin N) :
    (∑ j, pairInfluence a i j) = 2 * ∑ r, |a r| := by
  unfold pairInfluence
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [two_mul]
noncomputable def pairField (a : Fin (k+1)→ℝ) (x : Word (Fin N)) (i : Fin N) : ℝ :=
  ∑ r, 2*a r*(GibbsFlip.spin (x (i+bondOffset r)) + GibbsFlip.spin (x (i-bondOffset r)))
theorem pairField_change_coeff (a b : Fin (k+1)→ℝ) (x : Word (Fin N)) (i : Fin N) :
    |pairField a x i-pairField b x i|≤4*∑ r, |a r-b r| := by
  unfold pairField
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
  let S := GibbsFlip.spin (x (i+bondOffset r)) + GibbsFlip.spin (x (i-bondOffset r))
  change |2*a r*S-2*b r*S| ≤ _
  rw [show 2*a r*S-2*b r*S=2*(a r-b r)*S by ring,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hS : |S|≤2 := by
    exact (abs_add_le _ _).trans (by
      have h₁ := spin_abs_le_one (x (i+bondOffset r))
      have h₂ := spin_abs_le_one (x (i-bondOffset r))
      linarith)
  calc
    _ ≤ 2*|a r-b r| *2 := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

theorem pairInfluence_disagree_sum (a : Fin (k+1)→ℝ) (x y : Word (Fin N)) (i : Fin N) :
    (∑ j : Fin N, if x j≠y j then pairInfluence a i j else 0) =
      ∑ r, ((if x (i+bondOffset r)≠y (i+bondOffset r) then |a r| else 0)
          +(if x (i-bondOffset r)≠y (i-bondOffset r) then |a r| else 0)) := by
  classical
  unfold pairInfluence
  have hs (j : Fin N) :
    (if x j≠y j then (∑ r, ((if j=i+bondOffset r then |a r| else 0)+(if j=i-bondOffset r then |a r| else 0))) else 0) =
      ∑ r, (if x j≠y j then ((if j=i+bondOffset r then |a r| else 0)+(if j=i-bondOffset r then |a r| else 0)) else 0) := by
    by_cases h : x j≠y j <;> simp [h]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hz (j : Fin N) (α β : ℝ) : (if x j≠y j then α+β else 0) =
      (if x j≠y j then α else 0)+(if x j≠y j then β else 0) := by
    by_cases h : x j≠y j <;> simp [h]
  simp_rw [hz,Finset.sum_add_distrib]
  have h (s : Fin N) : (∑ j : Fin N, if x j ≠ y j then (if j=s then |a r| else 0) else 0) =
      (if x s ≠ y s then |a r| else 0) := by
    calc
      _ = ∑ j : Fin N, if j=s then (if x j≠y j then |a r| else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=s <;> simp [hj]
      _ = _ := by simp
  rw [h,h]

theorem pairField_change_word (a : Fin (k+1)→ℝ) (x y : Word (Fin N)) (i : Fin N) :
    |pairField a x i-pairField a y i|≤4*(∑ j : Fin N, if x j≠y j then pairInfluence a i j else 0) := by
  classical
  rw [pairInfluence_disagree_sum,Finset.mul_sum]
  unfold pairField
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
  let s := i + bondOffset r
  let t := i - bondOffset r
  let ds := GibbsFlip.spin (x s)-GibbsFlip.spin (y s)
  let dt := GibbsFlip.spin (x t)-GibbsFlip.spin (y t)
  have hentry :
      2*a r*(GibbsFlip.spin (x s)+GibbsFlip.spin (x t)) -
      2*a r*(GibbsFlip.spin (y s)+GibbsFlip.spin (y t)) = 2*a r*(ds+dt) := by dsimp [ds,dt]; ring
  change |_ - _| ≤ 4*((if x s≠y s then |a r| else 0)+(if x t≠y t then |a r| else 0))
  rw [hentry,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ds dt) (by positivity)).trans_eq ?_
  dsimp only [ds,dt]
  rw [spin_difference_exact,spin_difference_exact]
  split <;> split <;> ring

theorem actual_pair_influence_input (a b : Fin (k+1)→ℝ) (ha : a 0=0) (hb : b 0=0)
    (x y : Word (Fin N)) (i : Fin N) :
    |plusKernel (thermalWeight (finitePairPotential a) n) i x -
      plusKernel (thermalWeight (finitePairPotential b) n) i y| ≤
      (∑ r, |a r-b r|)+∑ j : Fin N, if x j≠y j then pairInfluence a i j else 0 := by
  rw [actual_finitePair_logistic a ha,actual_finitePair_logistic b hb]
  change |logistic (pairField a x i)-logistic (pairField b y i)| ≤ _
  have hf (s t u : ℝ) : |s-u| ≤ |s-t|+|t-u| := by
    simpa using abs_add_le (s-t) (t-u)
  calc
    _ ≤ _ := logistic_diff_le _ _
    _ ≤ (1/4)*(|pairField a x i-pairField a y i|+|pairField a y i-pairField b y i|) :=
      mul_le_mul_of_nonneg_left (hf _ _ _) (by norm_num)
    _ ≤ (1/4)*(4*(∑ j : Fin N, if x j≠y j then pairInfluence a i j else 0)+
      4*∑ r, |a r-b r|) :=
      mul_le_mul_of_nonneg_left (add_le_add (pairField_change_word a x y i)
        (pairField_change_coeff a b y i)) (by norm_num)
    _ = _ := by ring
#print axioms actual_pair_influence_input
end GibbsFit.Binary

