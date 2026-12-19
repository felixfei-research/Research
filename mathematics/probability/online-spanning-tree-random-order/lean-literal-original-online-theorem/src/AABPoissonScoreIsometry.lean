import AABPoissonProofJoins
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
set_option maxHeartbeats 1500000

theorem poisson_product_clock_law {Y : Type*} [MeasurableSpace Y]
    (μ : Measure ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] :
    (μ.prod ν).map (Prod.fst : ℝ × Y → ℝ) = μ :=
  (measurePreserving_fst (μ:=μ) (ν:=ν)).map_eq

theorem genuine_poisson_predictable_score_isometry {Y : Type*} [MeasurableSpace Y]
    [DecidableEq (ℝ×Y)] (r : ℝ≥0) (μ : Measure ℝ) (ν : Measure Y)
    [IsProbabilityMeasure μ] [NoAtoms μ] [IsProbabilityMeasure ν]
    (score : (ℝ×Y) → Finset (ℝ×Y) → ℝ) {B : ℝ} (hB : 0≤B)
    (hscore : ∀ z past, ‖score z past‖≤B)
    (hm : ∀ k, Measurable (fun p : (ℝ×Y) × (Fin k → ℝ×Y) =>
      score p.1 (strictMarkedHistory Prod.fst p.2 p.1.1)))
    (hG : ∀ k, Measurable (poissonMixedScore r (μ.prod ν) Prod.fst score k)) :
    poissonRectangleExpected r (μ.prod ν) (fun k x =>
      ((∑ i : Fin k,score (x i) (strictMarkedHistory Prod.fst x (x i).1)) -
        (r:ℝ)*∫ z,score z (strictMarkedHistory Prod.fst x z.1) ∂μ.prod ν)^2) =
      poissonRectangleExpected r (μ.prod ν) (fun k x =>
        ∑ i : Fin k,(score (x i) (strictMarkedHistory Prod.fst x (x i).1))^2) := by
  let ξ := μ.prod ν
  let G := poissonMixedScore r ξ Prod.fst score
  let Z (k : ℕ) (x : Fin k → ℝ×Y) (z : ℝ×Y) := score z (strictMarkedHistory Prod.fst x z.1)
  let U (k : ℕ) (x : Fin k → ℝ×Y) := ∑ i : Fin k,G k (x i,x)
  let V (k : ℕ) (x : Fin k → ℝ×Y) := (r:ℝ)*∫ z,G k (z,x) ∂ξ
  let Q (k : ℕ) (x : Fin k → ℝ×Y) := ∑ i : Fin k,(Z k x (x i))^2
  let S (k : ℕ) (x : Fin k → ℝ×Y) := ((∑ i : Fin k,Z k x (x i)) - (r:ℝ)*∫ z,Z k x z ∂ξ)^2
  let m (k : ℕ) := Measure.pi (fun _ : Fin k => ξ)
  let C := B^2*(1+(r:ℝ))
  have hC : 0≤C := by dsimp [C]; positivity
  have hr : (0:ℝ)≤r := r.coe_nonneg
  have hGB (k : ℕ) (p : (ℝ×Y) × (Fin k → ℝ×Y)) : ‖G k p‖≤C*((k:ℝ)+1) :=
    poisson_mixed_score_bound r ξ Prod.fst score hB hscore k p
  have bQ (k : ℕ) (x : Fin k → ℝ×Y) : ‖Q k x‖≤B^2*((k:ℝ)+1)^2 := by
    unfold Q
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _ : Fin k => B^2) (fun i _ => ?_)).trans ?_)
    · calc
        ‖Z k x (x i)^2‖ = ‖Z k x (x i)‖^2 := norm_pow _ _
        _ ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) (hscore _ _) _
    · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hk : 0≤(k:ℝ) := by positivity
      have hk2 : 0≤B^2*(k:ℝ)*(k:ℝ) := by positivity
      have hk1 : 0≤B^2*(k:ℝ) := by positivity
      nlinarith only [hk2,hk1,sq_nonneg B]
  have bU (k : ℕ) (x : Fin k → ℝ×Y) : ‖U k x‖≤C*((k:ℝ)+1)^2 := by
    unfold U
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hGB k (x i,x))).trans ?_)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have H : 0≤C*((k:ℝ)+1) := by positivity
    nlinarith only [H]
  have bV (k : ℕ) (x : Fin k → ℝ×Y) : ‖V k x‖≤((r:ℝ)*C)*((k:ℝ)+1)^2 := by
    unfold V
    rw [norm_mul,Real.norm_of_nonneg hr]
    have hi : ‖∫ z,G k (z,x) ∂ξ‖ ≤ C*((k:ℝ)+1) := by
      simpa [Measure.real] using norm_integral_le_of_norm_le_const
        (ae_of_all ξ (fun z => hGB k (z,x)))
    refine (mul_le_mul_of_nonneg_left hi hr).trans ?_
    have H : 0≤(r:ℝ)*C*((k:ℝ)+1)*(k:ℝ) := by positivity
    nlinarith only [H]
  have iQ (k : ℕ) : Integrable (Q k) (m k) := by
    apply Integrable.of_bound _ _ (ae_of_all (m k) (bQ k))
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    have hpair : Measurable (fun x : Fin k → ℝ×Y => (x i,x)) :=
      (measurable_pi_apply i).prodMk measurable_id
    have hzi : Measurable (fun x : Fin k → ℝ×Y => Z k x (x i)) := (hm k).comp hpair
    exact hzi.pow_const 2
  have iU (k : ℕ) : Integrable (U k) (m k) := by
    apply Integrable.of_bound _ _ (ae_of_all (m k) (bU k))
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ => (hG k).comp ((measurable_pi_apply i).prodMk measurable_id))
  have iG (k : ℕ) : Integrable (G k) (ξ.prod (m k)) :=
    Integrable.of_bound (hG k).aestronglyMeasurable _ (ae_of_all _ (hGB k))
  have iV (k : ℕ) : Integrable (V k) (m k) := (iG k).integral_prod_right.const_mul _
  have sQ := poissonRectangle_quadratic_series r ξ Q (sq_nonneg B) (fun k => ae_of_all _ (bQ k))
  have sU := poissonRectangle_quadratic_series r ξ U hC (fun k => ae_of_all _ (bU k))
  have sV := poissonRectangle_quadratic_series r ξ V (mul_nonneg hr hC) (fun k => ae_of_all _ (bV k))
  have hUV : poissonRectangleExpected r ξ U = poissonRectangleExpected r ξ V :=
    genuine_poisson_mixed_past_cancellation r ξ Prod.fst score hB hscore hG
  have hS (k : ℕ) : ∀ᵐ x ∂m k,S k x = Q k x + 2*U k x - 2*V k x := by
    letI : NoAtoms (ξ.map (Prod.fst : ℝ×Y → ℝ)) := by rw [poisson_product_clock_law]; infer_instance
    filter_upwards [iid_atomless_clock_strict_order (E:=Fin k) ξ Prod.fst measurable_fst] with x hx
    let b (a : ℝ) := (r:ℝ)*∫ y,Z k x (a,y) ∂ν
    have hz : Integrable (Z k x) ξ := Integrable.of_bound
      ((hm k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (ae_of_all ξ (fun z => hscore _ _))
    have hb : Integrable b μ := hz.integral_prod_left.const_mul _
    have hix : Function.Injective x := fun i j h => hx (congrArg Prod.fst h)
    have H := actual_path_compensated_square μ b hb (fun i => (x i).1) (fun i => Z k x (x i)) hx
    have hI : ∫ a,b a ∂μ = (r:ℝ)*∫ z,Z k x z ∂ξ := by
      rw [integral_prod _ hz]
      exact integral_const_mul _ _
    have hg (z : ℝ×Y) :
        G k (z,x) = (beforeJumpSum (fun i => (x i).1) (fun i => Z k x (x i)) z.1 -
          strictPrimitive μ b z.1) * Z k x z := by
      change (strictScoreSum Prod.fst score (strictMarkedHistory Prod.fst x z.1) -
        strictScoreCompensator r ξ Prod.fst score z.1 (strictMarkedHistory Prod.fst x z.1)) *
          Z k x z = _
      rw [strictScoreSum_beforeJump Prod.fst score x hix,
        strictScoreCompensator_as_cut_flux r μ ν score x z.1 hz]
    have huv : U k x = ∑ i : Fin k,
        (beforeJumpSum (fun i => (x i).1) (fun i => Z k x (x i)) (x i).1 -
          strictPrimitive μ b (x i).1) * Z k x (x i) := by
      unfold U
      simp_rw [hg]
    have hvv : V k x = ∫ a,
        (beforeJumpSum (fun i => (x i).1) (fun i => Z k x (x i)) a - strictPrimitive μ b a) * b a ∂μ := by
      unfold V
      have hi : Integrable (fun z => G k (z,x)) ξ :=
        Integrable.of_bound ((hG k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
          (ae_of_all ξ (fun z => hGB k (z,x)))
      rw [integral_prod _ hi,← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro a
      simp_rw [hg]
      rw [integral_const_mul]
      unfold b
      ring
    unfold S Q
    rw [huv,hvv,← hI]
    exact H
  exact poissonRectangle_square_expectation r ξ S Q U V iQ iU iV sQ sU sV hS hUV

#print axioms genuine_poisson_predictable_score_isometry
end AABFluid
