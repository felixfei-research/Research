import FermionicRecovery.ActualCoulombPairSum
import FermionicRecovery.ActualOneBodyWeakAxisTools
import FermionicRecovery.ActualWeightedPhysicalH1Cost

/-!
# Repulsive Coulomb form and full physical cost along the actual strong H¹ lift

The weak derivative of a difference is justified by the actual real and imaginary
weak tests, not a supplied kinetic continuity assumption. Applying the real
Coulomb form bound to that genuine difference gives strong weighted L².
-/
open MeasureTheory Set Filter Function
open scoped BigOperators Topology InnerProductSpace
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir

variable {n : ℕ}

structure LiteralWeakPhysicalCoulombState
    (u : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ) : Prop where
  measurable_state : Measurable u
  square_integrable : Integrable (complexConfigurationProbability u) volume
  antisymmetric : complexSpinlessAntisymmetric u
  weak_derivatives : ∀ p, Measurable (q p) ∧
    Integrable (complexConfigurationProbability (q p)) volume ∧
    complexPhysicalWeakDerivative p u (q p)

private theorem actual_probability_integrable_of_memL2
    (f : PhysicalConfig 2 (n+1) → ℂ) (h : MemLp f 2 volume) :
    Integrable (complexConfigurationProbability f) volume := by
  change Integrable (fun X => Complex.normSq (f X)) volume
  simp_rw [Complex.normSq_eq_norm_sq]
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem literal_weak_physical_coulomb_state_sub
    (u v : PhysicalConfig 2 (n+1) → ℂ)
    (q r : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hu : LiteralWeakPhysicalCoulombState u q) (hv : LiteralWeakPhysicalCoulombState v r) :
    LiteralWeakPhysicalCoulombState (fun X => u X-v X) (fun p X => q p X-r p X) := by
  have huL := actual_complex_power_memLp u hu.measurable_state hu.square_integrable
  have hvL := actual_complex_power_memLp v hv.measurable_state hv.square_integrable
  refine ⟨hu.measurable_state.sub hv.measurable_state,
    actual_probability_integrable_of_memL2 _ (huL.sub hvL),?_,?_⟩
  · intro σ
    filter_upwards [hu.antisymmetric σ,hv.antisymmetric σ] with X hU hV
    change u (X ∘ σ)-v (X ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ)*(u X-v X)
    rw [hU,hV,mul_sub]
  · intro p
    obtain ⟨hqm,hq₂,hqu⟩ := hu.weak_derivatives p
    obtain ⟨hrm,hr₂,hrv⟩ := hv.weak_derivatives p
    have hqL := actual_complex_power_memLp _ hqm hq₂
    have hrL := actual_complex_power_memLp _ hrm hr₂
    let w := latticeCoordinateDirection p.1 p.2
    refine ⟨hqm.sub hrm,actual_probability_integrable_of_memL2 _ (hqL.sub hrL),?_,?_⟩
    · simpa only [Complex.sub_re,one_mul,neg_one_mul,sub_eq_add_neg] using
        literal_weak_test_affine_combination w
          (fun X => (u X).re) (fun X => (v X).re) (fun X => (q p X).re) (fun X => (r p X).re)
          huL.re hvL.re hqL.re hrL.re 1 (-1) hqu.1 hrv.1
    · simpa only [Complex.sub_im,one_mul,neg_one_mul,sub_eq_add_neg] using
        literal_weak_test_affine_combination w
          (fun X => (u X).im) (fun X => (v X).im) (fun X => (q p X).im) (fun X => (r p X).im)
          huL.im hvL.im hqL.im hrL.im 1 (-1) hqu.2 hrv.2

theorem literal_weak_physical_coulomb_probability_integrable
    (u : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hu : LiteralWeakPhysicalCoulombState u q) :
    Integrable (fun X => literalWholeCoulombInteraction X * Complex.normSq (u X)) volume :=
  (literal_whole_coulomb_actual_form u q hu.measurable_state hu.square_integrable
    hu.antisymmetric hu.weak_derivatives zero_lt_one).1

noncomputable def literalCoulombWeightedState (u : PhysicalConfig 2 (n+1) → ℂ)
    (X : PhysicalConfig 2 (n+1)) : ℂ :=
  (Real.sqrt (literalWholeCoulombInteraction X) : ℂ) * u X

private theorem literal_coulomb_weighted_probability
    (u : PhysicalConfig 2 (n+1) → ℂ) (X : PhysicalConfig 2 (n+1)) :
    Complex.normSq (literalCoulombWeightedState u X) =
      literalWholeCoulombInteraction X * Complex.normSq (u X) := by
  rw [literalCoulombWeightedState,Complex.normSq_mul,Complex.normSq_ofReal,
    Real.mul_self_sqrt (literalWholeCoulombInteraction_nonneg X)]

private theorem literal_coulomb_weighted_sub
    (u v : PhysicalConfig 2 (n+1) → ℂ) (X : PhysicalConfig 2 (n+1)) :
    literalCoulombWeightedState u X-literalCoulombWeightedState v X =
      literalCoulombWeightedState (fun Y => u Y-v Y) X := by
  simp only [literalCoulombWeightedState,mul_sub]

private theorem literal_coulomb_weighted_memLp
    (u : PhysicalConfig 2 (n+1) → ℂ)
    (q : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hu : LiteralWeakPhysicalCoulombState u q) :
    MemLp (literalCoulombWeightedState u) 2 volume := by
  have hM : Measurable (literalCoulombWeightedState u) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp literalWholeCoulombInteraction_measurable)).mul
      hu.measurable_state
  refine actual_complex_power_memLp _ hM ?_
  change Integrable (fun X => Complex.normSq (literalCoulombWeightedState u X)) volume
  simp_rw [literal_coulomb_weighted_probability]
  exact literal_weak_physical_coulomb_probability_integrable u q hu

private theorem coulomb_actual_Lp_mass
    (f : PhysicalConfig 2 (n+1) → ℂ) (h : MemLp f 2 volume) :
    ‖h.toLp f‖^2 = ∫ X, Complex.normSq (f X) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with X hX
  simpa only [hX,real_inner_self_eq_norm_sq,Complex.normSq_eq_norm_sq]

theorem literal_coulomb_interaction_continuous_under_actual_H1
    (u : ℕ → PhysicalConfig 2 (n+1) → ℂ) (v : PhysicalConfig 2 (n+1) → ℂ)
    (q : ℕ → PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (r : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hu : ∀ k, LiteralWeakPhysicalCoulombState (u k) (q k))
    (hv : LiteralWeakPhysicalCoulombState v r)
    (hH : Tendsto (fun k => actualPureH1DiffSq (u k) v (q k) r) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ X, literalWholeCoulombInteraction X * Complex.normSq (u k X)) atTop
      (𝓝 (∫ X, literalWholeCoulombInteraction X * Complex.normSq (v X))) := by
  let C : ℝ := ((n+2:ℕ):ℝ)^2
  have hC₀ : 0 ≤ C := sq_nonneg _
  have hBound (k : ℕ) :
      (∫ X, Complex.normSq (literalCoulombWeightedState (u k) X-literalCoulombWeightedState v X))
        ≤ C*((3/2:ℝ)*actualPureH1DiffSq (u k) v (q k) r) := by
    let a (X : PhysicalConfig 2 (n+1)) := u k X-v X
    let b (p : PhysicalAxis 2 (n+1)) (X : PhysicalConfig 2 (n+1)) := q k p X-r p X
    have hab : LiteralWeakPhysicalCoulombState a b :=
      literal_weak_physical_coulomb_state_sub (u k) v (q k) r (hu k) hv
    have hF := (literal_whole_coulomb_actual_form a b hab.measurable_state
      hab.square_integrable hab.antisymmetric hab.weak_derivatives zero_lt_one).2
    simp only [literal_coulomb_weighted_sub,literal_coulomb_weighted_probability]
    change (∫ X, literalWholeCoulombInteraction X * Complex.normSq (a X)) ≤ _
    refine hF.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
    have hM : 0 ≤ ∫ X, Complex.normSq (a X) := integral_nonneg (fun _ => Complex.normSq_nonneg _)
    change 1*(∫ X, Complex.normSq (a X)) + (3/2:ℝ)*actualComplexKinetic b/1 ≤
      (3/2:ℝ)*((∫ X, Complex.normSq (a X))+actualComplexKinetic b)
    simp only [one_mul,div_one]
    linarith only [hM]
  have hT : Tendsto (fun k => ∫ X, Complex.normSq
      (literalCoulombWeightedState (u k) X-literalCoulombWeightedState v X)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => Complex.normSq_nonneg _) hBound
    simpa only [mul_zero] using (hH.const_mul (3/2:ℝ)).const_mul C
  have hLP := actual_square_norm_conv_to_strongLp
    (fun k => literalCoulombWeightedState (u k)) (literalCoulombWeightedState v)
    (fun k => literal_coulomb_weighted_memLp _ _ (hu k))
    (literal_coulomb_weighted_memLp v r hv)
    (by simpa only [Complex.normSq_eq_norm_sq] using hT)
  simpa only [coulomb_actual_Lp_mass,literal_coulomb_weighted_probability] using (hLP.norm.pow 2)

theorem literal_coulomb_total_cost_continuous_under_actual_H1
    (u : ℕ → PhysicalConfig 2 (n+1) → ℂ) (v : PhysicalConfig 2 (n+1) → ℂ)
    (q : ℕ → PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (r : PhysicalAxis 2 (n+1) → PhysicalConfig 2 (n+1) → ℂ)
    (hu : ∀ k, LiteralWeakPhysicalCoulombState (u k) (q k))
    (hv : LiteralWeakPhysicalCoulombState v r)
    (hH : Tendsto (fun k => actualPureH1DiffSq (u k) v (q k) r) atTop (𝓝 0)) :
    Tendsto (fun k => actualPureCost literalWholeCoulombInteraction (u k) (q k)) atTop
      (𝓝 (actualPureCost literalWholeCoulombInteraction v r)) := by
  have hK := literal_actual_localization_H1_cost_converges 0 u q v r
    (fun k => actual_complex_power_memLp _ (hu k).measurable_state (hu k).square_integrable)
    (actual_complex_power_memLp _ hv.measurable_state hv.square_integrable)
    (fun k p => actual_complex_power_memLp _
      ((hu k).weak_derivatives p).1 ((hu k).weak_derivatives p).2.1)
    (fun p => actual_complex_power_memLp _ (hv.weak_derivatives p).1 (hv.weak_derivatives p).2.1) hH
  have hK' : Tendsto (fun k => actualComplexKinetic (q k)) atTop (𝓝 (actualComplexKinetic r)) := by
    simpa [actualComplexLocalizationH1] using hK
  exact hK'.add (literal_coulomb_interaction_continuous_under_actual_H1 u v q r hu hv hH)

end FermionicRecovery
