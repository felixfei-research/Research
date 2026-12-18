import TFIMActualObservableGradient
namespace SignedTFIM
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
variable {N : Type*} [Fintype N] [DecidableEq N] {M : ℕ} [NeZero M]

theorem gaussianSliceObservable_positiveWeightedGradient_L2 (B h : N → ℝ) (δ C η γ : ℝ)
    (hC : 0 ≤ C) (F : (N → Bool) → ℝ) (hF : ∀ a, |F a| ≤ C)
    (hη : 0 < η) (hB : ∀ i, η ≤ B i) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hγlt : γ < 2*η)
    (x : EuclideanSpace ℝ (N × ZMod M)) (k : ZMod M) (i : N) :
    (∑ j : ZMod M, (dirD (EuclideanSpace.single (i,j) (1:ℝ))
      (gaussianObservableMean B h δ (timeSliceObservable k F)) x)^2 *
        Real.exp (2*cycleWeightLog k γ δ j)) ≤
      (2*actualSliceDerivativeConstant N C)^2 *
        cycleWeightedRow (2*η) (2*γ) δ := by
  let g := fun j : ZMod M => dirD (EuclideanSpace.single (i,j) (1:ℝ))
      (gaussianObservableMean B h δ (timeSliceObservable k F)) x
  let E := fun k j : ZMod M => Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ))
  let D := actualSliceDerivativeConstant N C
  have hD : 0 ≤ D := by unfold D actualSliceDerivativeConstant; positivity
  have H (j : ZMod M) : |g j| ≤ Real.sqrt δ * D * E k j := by
    have hE : 0 ≤ E k j := by unfold E; positivity
    by_cases he : k = j
    · subst j
      have h1 : 1 ≤ E k k := by simp [E]; positivity
      have h2 : 2*C ≤ D := by unfold D actualSliceDerivativeConstant; exact le_add_of_nonneg_right (by positivity)
      exact (gaussianSliceObservable_uniformAbsDerivative B h δ C hC F hF x k i).trans (by
        nlinarith [mul_nonneg (Real.sqrt_nonneg δ) (mul_nonneg hD (sub_nonneg.mpr h1)),
          mul_nonneg (Real.sqrt_nonneg δ) (sub_nonneg.mpr h2)])
    · have hj := gaussianSliceObservable_actualDerivative_bound_distinct B h δ C hC F hF x k j he i
      have hCov (t : N) : |binaryPairCovariance (gaussianPairWeight B h δ x k j t)| ≤ E k j := by
        have ht := trotterCycleSpinCovariance_bound (B t) η δ hη (hB t) hδ
          (fun l => δ*h t+Real.sqrt δ*x (t,l)) k j
        rwa [cycleSpinCovariance,if_neg he] at ht
      have hS : (∑ t : N, |binaryPairCovariance (gaussianPairWeight B h δ x k j t)|) ≤
          (Fintype.card N : ℝ) * E k j := by
        calc
          _ ≤ ∑ _ : N, E k j := Finset.sum_le_sum (fun t _ => hCov t)
          _ = _ := by simp
      refine hj.trans ?_
      dsimp [D,actualSliceDerivativeConstant]
      conv_rhs => rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg δ)
      calc
        _ ≤ (Fintype.card (N → Bool × Bool) : ℝ) * (C*((Fintype.card N : ℝ)*E k j)/4) := by
          gcongr
          have hS4 := div_le_div_of_nonneg_right hS (show (0:ℝ) ≤ 4 by norm_num)
          simpa only [mul_div_assoc, Finset.sum_div] using mul_le_mul_of_nonneg_left hS4 hC
        _ ≤ _ := by
          have hterm : 0 ≤ 2*C*E k j := by positivity
          nlinarith
  have hg (j : ZMod M) : (g j)^2 ≤ δ*D^2*(E k j)^2 := by
    have hU : 0 ≤ Real.sqrt δ*D*E k j := by unfold E; positivity
    have hs : (g j)^2 ≤ (Real.sqrt δ*D*E k j)^2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hU]; exact H j)
    calc
      _ ≤ (Real.sqrt δ*D*E k j)^2 := hs
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hδ.le]
  have hE (j : ZMod M) : |E k j| ≤ Real.exp (-2*η*((j-k).val*δ))+
      Real.exp (-2*η*((M-(j-k).val : ℕ)*δ)) := by
    rw [abs_of_nonneg (by unfold E; positivity)]
  have hBnd := cycleCovariance_square_sum η γ δ hη hγ hγlt hδ E k hE
  change (∑ j, (g j)^2*Real.exp (2*cycleWeightLog k γ δ j)) ≤ _
  calc
    _ ≤ ∑ j, (δ*D^2*(E k j)^2)*Real.exp (2*cycleWeightLog k γ δ j) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hg j) (Real.exp_pos _).le)
    _ = D^2*(δ*(∑ j, (E k j)^2*Real.exp (2*cycleWeightLog k γ δ j))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hBnd (sq_nonneg D)
      convert hh using 1
      unfold D
      ring

#print axioms gaussianSliceObservable_positiveWeightedGradient_L2
end SignedTFIM
