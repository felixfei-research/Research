import TFIMActualDirectCovariance

namespace SignedTFIM
open MeasureTheory Filter
open scoped InnerProductSpace
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

theorem gaussianObservableMean_continuous (B h : N → ℝ) (δ : ℝ)
    (F : (N × ZMod M → Bool) → ℝ) :
    Continuous (gaussianObservableMean B h δ F) := by
  unfold gaussianObservableMean affineSpinMean
  have w (σ : N × ZMod M → Bool) :
      Continuous (fun x => affineSpinWeight (gaussianGlobalOffset B h δ) (gaussianGlobalFeature δ) x σ) :=
    Real.continuous_exp.comp (continuous_const.add (continuous_const.inner continuous_id))
  apply Continuous.div
  · exact continuous_finset_sum _ (fun σ _ => (w σ).mul continuous_const)
  · exact continuous_finset_sum _ (fun σ _ => w σ)
  · exact fun x => (affineSpinZ_pos _ _ x).ne'

/-- The direct term in the covariance split survives averaging with no loss of its
time exponent. The remaining term is the covariance of the two conditional means. -/
theorem gaussianSlice_covarianceSplit_remainder (B h : N → ℝ) (δ C D η : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (F G : (N → Bool) → ℝ)
    (hF : ∀ a, |F a| ≤ C) (hG : ∀ a, |G a| ≤ D)
    (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ)
    (ν : Measure (EuclideanSpace ℝ (N × ZMod M))) [IsProbabilityMeasure ν]
    (k j : ZMod M) (hne : k ≠ j) :
    let f := gaussianObservableMean B h δ (timeSliceObservable k F)
    let g := gaussianObservableMean B h δ (timeSliceObservable j G)
    let J := gaussianObservableMean B h δ
      (fun σ => timeSliceObservable k F σ * timeSliceObservable j G σ)
    |((∫ x, J x ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)) -
      ((∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν))| ≤
      (Fintype.card (N → Bool × Bool) : ℝ) * ((C*D) *
        ((Fintype.card N : ℝ) * (Real.exp (-2*η*((j-k).val*δ))+
          Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)))/4)) := by
  dsimp only
  let f := gaussianObservableMean B h δ (timeSliceObservable k F)
  let g := gaussianObservableMean B h δ (timeSliceObservable j G)
  let J := gaussianObservableMean B h δ
      (fun σ => timeSliceObservable k F σ * timeSliceObservable j G σ)
  change |((∫ x, J x ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)) -
      ((∫ x, f x * g x ∂ν) - (∫ x, f x ∂ν) * (∫ x, g x ∂ν))| ≤ _
  have bF : ∀ x, |f x| ≤ C := fun x => gaussianObservableMean_abs_le B h δ C _ (fun _ => hF _) x
  have bG : ∀ x, |g x| ≤ D := fun x => gaussianObservableMean_abs_le B h δ D _ (fun _ => hG _) x
  have bJ : ∀ x, |J x| ≤ C*D := by
    intro x
    apply gaussianObservableMean_abs_le
    intro σ
    rw [abs_mul]
    exact mul_le_mul (hF _) (hG _) (abs_nonneg _) hC
  have iJ : Integrable J ν := (integrable_const (C*D)).mono'
    (show Continuous J from gaussianObservableMean_continuous B h δ _).aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using bJ x))
  have iFG : Integrable (fun x => f x*g x) ν := (integrable_const (C*D)).mono'
    ((show Continuous f from gaussianObservableMean_continuous B h δ _).mul
      (show Continuous g from gaussianObservableMean_continuous B h δ _)).aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul (bF x) (bG x) (abs_nonneg _) hC))
  rw [sub_sub_sub_cancel_right, ← integral_sub iJ iFG, ← Real.norm_eq_abs]
  have H := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => J x - f x * g x)
    (Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs, f, g, J] using
        gaussianSlice_directCovariance_decay B h δ C D η hC hD F G hF hG hη hB hδ x k j hne))
  simpa [Measure.real] using H

#print axioms gaussianSlice_covarianceSplit_remainder
end SignedTFIM
