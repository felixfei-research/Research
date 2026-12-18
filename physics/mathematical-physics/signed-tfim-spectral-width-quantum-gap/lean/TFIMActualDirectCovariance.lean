import TFIMActualObservableGradient

namespace SignedTFIM
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

theorem gaussianSlice_directCovariance_decay (B h : N → ℝ) (δ C D η : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (F G : (N → Bool) → ℝ)
    (hF : ∀ a, |F a| ≤ C) (hG : ∀ a, |G a| ≤ D)
    (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k j : ZMod M) (hne : k ≠ j) :
    |gaussianObservableMean B h δ (fun σ => timeSliceObservable k F σ * timeSliceObservable j G σ) x -
      gaussianObservableMean B h δ (timeSliceObservable k F) x *
      gaussianObservableMean B h δ (timeSliceObservable j G) x| ≤
      (Fintype.card (N → Bool × Bool) : ℝ) * ((C*D) *
        ((Fintype.card N : ℝ) * (Real.exp (-2*η*((j-k).val*δ))+
          Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)))/4)) := by
  let w := gaussianPairWeight B h δ x k j
  let H := fun z : N → Bool × Bool => F (fun i => (z i).1) * G (fun i => (z i).2)
  have hH (z) : |H z| ≤ C*D := by
    dsimp [H]
    rw [abs_mul]
    exact mul_le_mul (hF _) (hG _) (abs_nonneg _) hC
  have hraw := directConditional_productCovariance_bound w
    (gaussianPairWeight_pos B h δ x k j) H (C*D) hH (mul_nonneg hC hD)
  let E := Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ))
  have hCov (t : N) : |binaryPairCovariance (w t)| ≤ E := by
    have ht := trotterCycleSpinCovariance_bound (B t) η δ hη (hB t) hδ
      (fun l => δ*h t+Real.sqrt δ*x (t,l)) k j
    rwa [cycleSpinCovariance,if_neg hne] at ht
  have hS : (∑ t : N, |binaryPairCovariance (w t)|) ≤ (Fintype.card N : ℝ)*E := by
    calc
      _ ≤ ∑ _ : N, E := Finset.sum_le_sum (fun t _ => hCov t)
      _ = _ := by simp
  change |gaussianObservableMean B h δ (fun σ => H (fun i => (σ (i,k),σ (i,j)))) x -
    gaussianObservableMean B h δ (fun σ => F (fun i => ((σ (i,k),σ (i,j)) : Bool × Bool).1)) x *
    gaussianObservableMean B h δ (fun σ => G (fun i => ((σ (i,k),σ (i,j)) : Bool × Bool).2)) x| ≤ _
  rw [gaussianEndpoint_mean B h δ x k j hne H,
    gaussianEndpoint_mean B h δ x k j hne (fun z => F (fun i => (z i).1)),
    gaussianEndpoint_mean B h δ x k j hne (fun z => G (fun i => (z i).2)),
    ← productPairExpectation_factor w F G, ← Finset.sum_sub_distrib]
  have hh : |∑ z, ((∏ i, pairProbability (w i) (z i))*H z -
      (∏ i, productPairMarginals (w i) (z i))*H z)| ≤
      (Fintype.card (N → Bool × Bool) : ℝ)*(C*D*((∑ i, |binaryPairCovariance (w i)|)/4)) := by
    convert hraw using 1
    swap
    · simp only [← Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS (by norm_num))
        (mul_nonneg hC hD)) (by positivity)

#print axioms gaussianSlice_directCovariance_decay
end SignedTFIM
