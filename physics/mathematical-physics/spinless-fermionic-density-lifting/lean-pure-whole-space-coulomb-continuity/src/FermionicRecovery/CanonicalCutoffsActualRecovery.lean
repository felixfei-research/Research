import FermionicRecovery.ActualPureCollisionCutoffs
import FermionicRecovery.TrueComplexH1FromComponents

/-!
# Canonical physical collision cutoffs for one fixed pure source state
The outputs are the literal rational-gate states. Both actual weak
kinetic families are returned, and the lost mass is little-o of the
squared localization radius. The latter is required for the reservoir
energy, not implied by mere strong H¹ convergence.
-/
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ContDiff
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1250000

variable {d n : ℕ}

theorem literal_canonical_keep_lost_collision_convergence
    (ψ : PhysicalConfig d (n+1) → ℂ) (q : PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ)
    (hψ : Measurable ψ) (hP : Integrable (complexConfigurationProbability ψ) volume)
    (hA : complexSpinlessAntisymmetric ψ)
    (hq : ∀ p, Measurable (q p) ∧ Integrable (complexConfigurationProbability (q p)) volume ∧
      complexPhysicalWeakDerivative p ψ (q p))
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδ₀ : Tendsto δ atTop (𝓝 0)) :
    let Q (k : ℕ) (X : PhysicalConfig d (n+1)) := (rationalCollisionKeep (δ k) X : ℂ)*ψ X
    let S (k : ℕ) (X : PhysicalConfig d (n+1)) := (rationalCollisionLost (δ k) X : ℂ)*ψ X
    (∀ k, Measurable (Q k) ∧ Integrable (complexConfigurationProbability (Q k)) volume ∧
      Measurable (S k) ∧ Integrable (complexConfigurationProbability (S k)) volume) ∧
    ∃ qQ qS : ℕ → PhysicalAxis d (n+1) → PhysicalConfig d (n+1) → ℂ,
      (∀ k p, Measurable (qQ k p) ∧ Integrable (complexConfigurationProbability (qQ k p)) volume ∧
        complexPhysicalWeakDerivative p (Q k) (qQ k p)) ∧
      (∀ k p, Measurable (qS k p) ∧ Integrable (complexConfigurationProbability (qS k p)) volume ∧
        complexPhysicalWeakDerivative p (S k) (qS k p)) ∧
      Tendsto (fun k => actualPureH1DiffSq (Q k) ψ (qQ k) q) atTop (𝓝 0) ∧
      Tendsto (fun k => actualPureH1DiffSq (S k) (fun _ => 0) (qS k) (fun _ _ => 0)) atTop (𝓝 0) ∧
      Tendsto (fun k => (∫ X, complexConfigurationProbability (S k) X)/(δ k)^2) atTop (𝓝 0) := by
  let Q (k : ℕ) (X : PhysicalConfig d (n+1)) := (rationalCollisionKeep (δ k) X : ℂ)*ψ X
  let S (k : ℕ) (X : PhysicalConfig d (n+1)) := (rationalCollisionLost (δ k) X : ℂ)*ψ X
  obtain ⟨C,hC,hD⟩ := literal_collision_cutoff_fderiv_support_and_bound (d := d) (N := n+2)
  have hKeep₀ (k : ℕ) (X : PhysicalConfig d (n+1)) : 0 ≤ rationalCollisionKeep (δ k) X := by
    unfold rationalCollisionKeep rationalKeepGate collisionGateParameter
    exact div_nonneg (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _)) (by positivity)
  have hKeepNear (k : ℕ) (X : PhysicalConfig d (n+1)) : |rationalCollisionKeep (δ k) X-1|≤1 := by
    have h := (rationalCollision_gate_bounds (δ k) X).1
    rw [abs_of_nonneg (hKeep₀ k X)] at h
    apply abs_le.mpr
    exact ⟨by linarith only [hKeep₀ k X],by linarith only [h]⟩
  have hQ := literal_complex_collision_cutoff_strongH1 ψ q hψ hP hA hq δ hδ hδ₀
    (fun k => rationalCollisionKeep (δ k)) 1 C hC
    (fun k => (rationalCollision_gates_smooth (δ k)).1)
    (fun k X => (rationalCollision_gate_bounds (δ k) X).1)
    (fun k X v => (hD (δ k) (hδ k) X v).1.1)
    (fun k X v hx => ((hD (δ k) (hδ k) X v).2 hx).1) hKeepNear
  have hS := literal_complex_collision_cutoff_strongH1 ψ q hψ hP hA hq δ hδ hδ₀
    (fun k => rationalCollisionLost (δ k)) 0 C hC
    (fun k => (rationalCollision_gates_smooth (δ k)).2)
    (fun k X => (rationalCollision_gate_bounds (δ k) X).2)
    (fun k X v => (hD (δ k) (hδ k) X v).1.2)
    (fun k X v hx => ((hD (δ k) (hδ k) X v).2 hx).2)
    (fun k X => by rw [sub_zero]; exact (rationalCollision_gate_bounds (δ k) X).2)
  obtain ⟨hQM,qQ,hQQ,hQT⟩ := hQ
  obtain ⟨hSM,qS,hQS,hST⟩ := hS
  refine ⟨fun k => ⟨(hQM k).1,(hQM k).2,(hSM k).1,(hSM k).2⟩,qQ,qS,hQQ,hQS,?_,?_,?_⟩
  · simpa only [Complex.ofReal_one,one_mul] using hQT
  · simpa only [Complex.ofReal_zero,zero_mul] using hST
  have hLittle := literal_spinless_common_collision_mass_is_little_o_sq ψ q hψ hP hA hq δ hδ hδ₀
  apply squeeze_zero (fun k => div_nonneg (integral_nonneg (fun _ => Complex.normSq_nonneg _)) (sq_nonneg _)) _ hLittle
  intro k
  let B := actualCollisionBall (d := d) (n := n) (2*δ k)
  have hBM : MeasurableSet B := actualCollisionBall_measurable _
  have hPoint (X : PhysicalConfig d (n+1)) :
      complexConfigurationProbability (S k) X ≤ B.indicator (complexConfigurationProbability ψ) X := by
    by_cases hx : X∈B
    · rw [indicator_of_mem hx]
      change Complex.normSq ((rationalCollisionLost (δ k) X : ℂ)*ψ X) ≤ Complex.normSq (ψ X)
      rw [Complex.normSq_mul,Complex.normSq_ofReal,← pow_two]
      have hG := rationalCollision_exact_partition (δ k) X
      have hB : (rationalCollisionLost (δ k) X)^2 ≤ 1 :=
        by linarith only [hG,sq_nonneg (rationalCollisionKeep (δ k) X)]
      exact (mul_le_mul_of_nonneg_right hB (Complex.normSq_nonneg _)).trans_eq (one_mul _)
    · rw [indicator_of_notMem hx]
      have hO : 2*δ k < collisionDistance X := lt_of_not_ge hx
      change Complex.normSq ((rationalCollisionLost (δ k) X : ℂ)*ψ X) ≤ 0
      rw [(rationalCollision_gates_outer (hδ k) X hO.le).2,Complex.ofReal_zero,zero_mul,Complex.normSq_zero]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← integral_indicator hBM]
  exact integral_mono (hSM k).2 (hP.indicator hBM) hPoint

end FermionicRecovery
