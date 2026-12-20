import FermionicRecovery.ActualCoulombFirstPair
import FermionicCompactness.PureConstrainedLiminf

/-!
# The true sum of all repulsive Coulomb pair forms
The relative derivative bound only needs the first pair. Permutation of
particle slots preserves physical Lebesgue measure and configuration
probability; the permutations do not need to transport derivatives.
-/
open MeasureTheory Set Filter Function
open scoped BigOperators
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir

variable {n : ℕ}

noncomputable def literalWholeCoulombInteraction (X : PhysicalConfig 2 (n+1)) : ℝ :=
  physicalPairInteraction literalCoulombKernel X

theorem literalWholeCoulombInteraction_measurable :
    Measurable (literalWholeCoulombInteraction (n := n)) :=
  physicalPairInteraction_measurable literalCoulombKernel literalCoulombKernel_measurable

theorem literalWholeCoulombInteraction_nonneg (X : PhysicalConfig 2 (n+1)) :
    0 ≤ literalWholeCoulombInteraction X :=
  physicalPairInteraction_nonneg literalCoulombKernel literalCoulombKernel_nonneg X

private theorem zero_ne_one : (0 : Fin (n+2)) ≠ 1 := by
  intro h
  have h' := congrArg Fin.val h
  simpa using h'

private theorem pair_permutation (i j : Fin (n+2)) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n+2)), σ 0 = i ∧ σ 1 = j := by
  let S : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 i
  have hS₀ : S 0 = i := Equiv.swap_apply_left _ _
  have hS₁ : i ≠ S 1 := by
    intro hEq
    apply zero_ne_one
    exact S.injective (hS₀.trans hEq)
  refine ⟨S.trans (Equiv.swap (S 1) j),?_,?_⟩
  · rw [Equiv.trans_apply,hS₀,Equiv.swap_apply_of_ne_of_ne hS₁ hij]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

private theorem physical_relabel_preserving (σ : Equiv.Perm (Fin (n+2))) :
    MeasurePreserving (fun X : PhysicalConfig 2 (n+1) => X ∘ σ)
      (volume : Measure (PhysicalConfig 2 (n+1))) volume ∧
    MeasurableEmbedding (fun X : PhysicalConfig 2 (n+1) => X ∘ σ) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+2) => PhysicalPoint 2) σ.symm
  have hE := volume_measurePreserving_piCongrLeft (fun _ : Fin (n+2) => PhysicalPoint 2) σ.symm
  have hEq : (fun X : PhysicalConfig 2 (n+1) => E X) = fun X => X ∘ σ := by
    funext X j
    have h := MeasurableEquiv.piCongrLeft_apply_apply σ.symm
      (β := fun _ : Fin (n+2) => PhysicalPoint 2) X (σ j)
    simpa only [E,Equiv.symm_apply_apply,Function.comp_apply] using h
  rw [← hEq]
  exact ⟨hE,E.measurableEmbedding⟩

theorem literal_all_physical_collision_diagonals_null :
    ∀ᵐ X : PhysicalConfig 2 (n+1) ∂volume, ∀ i j, i ≠ j → X i ≠ X j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall (fun _ hNe => (hNe hij).elim)
  · obtain ⟨σ,hσ₀,hσ₁⟩ := pair_permutation i j hij
    obtain ⟨hσ,_⟩ := physical_relabel_preserving σ
    have hFirst := hσ.quasiMeasurePreserving.ae
      (literal_first_physical_collision_diagonal_null (n := n))
    filter_upwards [hFirst] with X hX
    intro _
    change X (σ 0) ≠ X (σ 1) at hX
    rwa [hσ₀,hσ₁] at hX

theorem literal_distinct_pair_form_eq_first
    (ψ : PhysicalConfig 2 (n+1) → ℂ) (hA : complexSpinlessAntisymmetric ψ)
    (i j : Fin (n+2)) (hij : i ≠ j)
    (hFirst : Integrable (fun X => literalFirstCoulomb X * complexConfigurationProbability ψ X)
      volume) :
    Integrable (fun X => literalCoulombKernel (X i-X j)*complexConfigurationProbability ψ X) volume ∧
    (∫ X, literalCoulombKernel (X i-X j)*complexConfigurationProbability ψ X) =
      ∫ X, literalFirstCoulomb X * complexConfigurationProbability ψ X := by
  obtain ⟨σ,hσ₀,hσ₁⟩ := pair_permutation i j hij
  obtain ⟨hσ,hσE⟩ := physical_relabel_preserving σ
  let f (X : PhysicalConfig 2 (n+1)) := literalFirstCoulomb X * complexConfigurationProbability ψ X
  let g (X : PhysicalConfig 2 (n+1)) :=
    literalCoulombKernel (X i-X j) * complexConfigurationProbability ψ X
  have hAQ : (fun X => f (X ∘ σ)) =ᵐ[volume] g := by
    filter_upwards [complexConfigurationProbability_permute ψ hA σ] with X hX
    change literalCoulombKernel (X (σ 0)-X (σ 1)) *
      complexConfigurationProbability ψ (X ∘ σ) =
        literalCoulombKernel (X i-X j)*complexConfigurationProbability ψ X
    rw [hσ₀,hσ₁,hX]
  exact ⟨(hσ.integrable_comp_of_integrable hFirst).congr hAQ,
    (integral_congr_ae hAQ.symm).trans (hσ.integral_comp hσE f)⟩

private theorem relative_kinetic_pointwise_bound
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ) (X : PhysicalConfig 2 (n+1)) :
    literalRelativeKinetic q X ≤ (1/2:ℝ) * ∑ p, Complex.normSq (q p X) := by
  let F (j : Fin (n+2)) := ∑ i : Fin 3, Complex.normSq (q (j,i) X)
  have hOne (i : Fin 3) :
      (((1/2:ℝ)*((q (0,i) X).re-(q (1,i) X).re))^2+
       ((1/2:ℝ)*((q (0,i) X).im-(q (1,i) X).im))^2) ≤
        (1/2:ℝ) * (Complex.normSq (q (0,i) X)+Complex.normSq (q (1,i) X)) := by
    simp only [Complex.normSq_apply,← pow_two]
    nlinarith [sq_nonneg ((q (0,i) X).re+(q (1,i) X).re),
      sq_nonneg ((q (0,i) X).im+(q (1,i) X).im)]
  have hSum : F 0+F 1 ≤ ∑ j, F j := by
    have hh : (∑ j ∈ ({0,1} : Finset (Fin (n+2))), F j) ≤ ∑ j, F j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    have hNo : (0 : Fin (n+2)) ∉ ({1} : Finset (Fin (n+2))) := by
      simpa only [Finset.mem_singleton] using (zero_ne_one (n := n))
    rwa [Finset.sum_insert hNo,Finset.sum_singleton] at hh
  calc
    _ ≤ ∑ i : Fin 3, (1/2:ℝ) * (Complex.normSq (q (0,i) X)+Complex.normSq (q (1,i) X)) :=
      Finset.sum_le_sum (fun i _ => hOne i)
    _ = (1/2:ℝ)*(F 0+F 1) := by simp only [F,← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ (1/2:ℝ)*∑ j, F j := mul_le_mul_of_nonneg_left hSum (by norm_num)
    _ = _ := by simp only [F,Fintype.sum_prod_type]

theorem literal_relative_kinetic_le_half_true_kinetic
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hK : Integrable (literalRelativeKinetic q) volume)
    (hq : ∀ p, Integrable (complexConfigurationProbability (q p)) volume) :
    (∫ X, literalRelativeKinetic q X) ≤ (1/2:ℝ)*actualComplexKinetic q := by
  have hSum : Integrable (fun X => ∑ p, Complex.normSq (q p X)) volume :=
    integrable_finset_sum Finset.univ (fun p _ => hq p)
  calc
    _ ≤ ∫ X, (1/2:ℝ) * ∑ p, Complex.normSq (q p X) :=
      integral_mono hK (hSum.const_mul _) (relative_kinetic_pointwise_bound q)
    _ = _ := by rw [integral_const_mul,integral_finset_sum _ (fun p _ => hq p),actualComplexKinetic]

/-- Every actual physical finite-energy spinless state gives an integrable many-pair
repulsive interaction. This fixed-`N` bound is not sharp in (N). -/
theorem literal_whole_coulomb_actual_form
    (ψ : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun X => literalWholeCoulombInteraction X *
      complexConfigurationProbability ψ X) volume ∧
    (∫ X, literalWholeCoulombInteraction X * complexConfigurationProbability ψ X) ≤
      ((n+2:ℕ):ℝ)^2 * (τ*(∫ X, complexConfigurationProbability ψ X) +
        (3/2:ℝ)*actualComplexKinetic q/τ) := by
  obtain ⟨hFirst,hBound⟩ := literal_first_pair_coulomb_form ψ q hψ hP hA hq hτ
  obtain ⟨hK,_⟩ := literal_physical_odd_collision_cube_kinetic_bound ψ q hψ hP hA hq
  have hRel := literal_relative_kinetic_le_half_true_kinetic q hK (fun p => (hq p).2.1)
  let B := τ*(∫ X, complexConfigurationProbability ψ X) +
    (3/2:ℝ)*actualComplexKinetic q/τ
  have hB : 0 ≤ B := by
    unfold B actualComplexKinetic
    exact add_nonneg
      (mul_nonneg hτ.le (integral_nonneg (fun _ => Complex.normSq_nonneg _)))
      (div_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => Complex.normSq_nonneg _)))) hτ.le)
  have hFirstB : (∫ X, literalFirstCoulomb X * complexConfigurationProbability ψ X) ≤ B :=
    hBound.trans <| add_le_add_left (div_le_div_of_nonneg_right
      (by nlinarith only [hRel]) hτ.le) _
  let f (i j : Fin (n+2)) (X : PhysicalConfig 2 (n+1)) :=
    (if i < j then literalCoulombKernel (X i-X j) else 0) * complexConfigurationProbability ψ X
  have hTerm (i j : Fin (n+2)) :
      Integrable (f i j) volume ∧ (∫ X, f i j X) ≤ B := by
    by_cases hij : i < j
    · obtain ⟨hI,hEq⟩ := literal_distinct_pair_form_eq_first ψ hA i j hij.ne hFirst
      simpa only [f,if_pos hij] using And.intro hI (hEq.trans_le hFirstB)
    · simp [f,hij,hB]
  have hOuter (i : Fin (n+2)) : Integrable (fun X => ∑ j, f i j X) volume :=
    integrable_finset_sum Finset.univ (fun j _ => (hTerm i j).1)
  have hRewrite :
      (fun X => literalWholeCoulombInteraction X * complexConfigurationProbability ψ X) =
        fun X => ∑ i, ∑ j, f i j X := by
    funext X
    simp only [literalWholeCoulombInteraction,physicalPairInteraction,Finset.sum_mul,f]
  rw [hRewrite]
  refine ⟨integrable_finset_sum Finset.univ (fun i _ => hOuter i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hOuter i)]
  calc
    _ = ∑ i : Fin (n+2), ∑ j : Fin (n+2), ∫ X, f i j X := by
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_finset_sum _ (fun j _ => (hTerm i j).1)
    _ ≤ ∑ _i : Fin (n+2), ∑ _j : Fin (n+2), B :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (hTerm i j).2))
    _ = _ := by
      change (∑ _i : Fin (n+2), ∑ _j : Fin (n+2), B) = ((n+2:ℕ):ℝ)^2*B
      simp [nsmul_eq_mul,Fintype.card_fin,pow_two,mul_assoc]

end FermionicRecovery
