import GibbsPairInfluence
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary
variable {k n : ℕ}
local notation "N" => n+k+1

theorem periodicGibbsFlow_eq_average_word_mass (f : Block k→ℝ) (b : Block k) :
    periodicGibbsFlow f n b =
      (∑ i : Fin N, marginalWordMass (fun r : Fin (k+1) => i+bondOffset r)
        b (thermalWeight f n)) / (N:ℝ) := by
  classical
  have hW : periodicGibbsFlow f n b = ∑ u : Fin N → Bool,
      thermalWeight f n u * sampleFlow (cyclicWindow u) b := by
    unfold periodicGibbsFlow cycExpectation thermalWeight
    simp_rw [div_mul_eq_mul_div]
    rw [Finset.sum_div]
  rw [hW]
  let d : ℝ := ((N:ℕ):ℝ)
  have hd : d = (N:ℝ) := by simp [d]
  rw [← hd]
  have hS (u : Fin N→Bool) : sampleFlow (cyclicWindow u) b =
      (∑ i : Fin N, if cyclicWindow u i=b then (1:ℝ) else 0)/d := by
    unfold sampleFlow
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : cyclicWindow u i=b <;> simp [h]
  simp_rw [hS,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold marginalWordMass
  apply Finset.sum_congr rfl
  intro u _
  have he : cyclicWindow u i = u ∘ (fun r => i+bondOffset r) :=
    funext (cyclicWindow_eval_add u i)
  rw [he]
  by_cases h : u ∘ (fun r => i+bondOffset r) = b <;> simp [h]

theorem actual_periodic_pair_cylinder_continuity (a b : Fin (k+1)→ℝ)
    (ha : a 0=0) (hb : b 0=0) (hθ : 2*(∑ r, |a r|)<1)
    {J : Type*} [Fintype J] (map : J→Fin N) (w : J→Bool) :
    |marginalWordMass map w (thermalWeight (finitePairPotential a) n) -
      marginalWordMass map w (thermalWeight (finitePairPotential b) n)| ≤
      Fintype.card J * ((∑ r, |a r-b r|)/(1-2*∑ r, |a r|)) := by
  have hp (f : Block k→ℝ) (u : Word (Fin N)) : 0<thermalWeight f n u :=
    div_pos (Real.exp_pos _) (cycZ_pos (cyclicEnergy f (n:=n)))
  exact exact_finite_cylinder_heat_bath_comparison _ _ (hp _) (hp _)
    (thermalWeight_sum _ n) (thermalWeight_sum _ n) (pairInfluence a) _ _
    (pairInfluence_nonneg a) (Finset.sum_nonneg (fun _ _=>abs_nonneg _)) hθ
    (fun i => (pairInfluence_sum a i).le) (fun i x y => actual_pair_influence_input a b ha hb x y i)
    map w

theorem actual_periodic_pair_flow_continuity (a b : Fin (k+1)→ℝ)
    (ha : a 0=0) (hb : b 0=0) (hθ : 2*(∑ r, |a r|)<1) (w : Block k) :
    |periodicGibbsFlow (finitePairPotential a) n w - periodicGibbsFlow (finitePairPotential b) n w|
      ≤ (k+1:ℕ) * ((∑ r, |a r-b r|)/(1-2*∑ r, |a r|)) := by
  rw [periodicGibbsFlow_eq_average_word_mass,periodicGibbsFlow_eq_average_word_mass,
    ← sub_div,abs_div,abs_of_nonneg (by positivity : 0≤(N:ℝ)),← Finset.sum_sub_distrib]
  have hN : 0<(N:ℝ) := by positivity
  apply (div_le_iff₀ hN).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin N) _ =>
    actual_periodic_pair_cylinder_continuity (n:=n) a b ha hb hθ
      (fun r : Fin (k+1) => i+bondOffset r) w)
  simpa [mul_comm (N:ℝ)] using hh
#print axioms actual_periodic_pair_cylinder_continuity
#print axioms actual_periodic_pair_flow_continuity
end GibbsFit.Binary

