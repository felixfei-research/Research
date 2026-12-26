import ScottSmoothedPairingIBP
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace ScottFourier
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def tagBasis : Fin 3 → Space := EuclideanSpace.basisFun (Fin 3) ℝ

def realNegLap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : Space → V) (x : Space) : V :=
  -∑ i : Fin 3, realDirDeriv (realDirDeriv G (tagBasis i)) (tagBasis i) x

def realGradientSq (G : Space → V) (x : Space) : ℝ :=
  ∑ i : Fin 3, ‖realDirDeriv G (tagBasis i) x‖^2

def tagLaplacian (v : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, realDirDeriv (realDirDeriv v (tagBasis i)) (tagBasis i) x

theorem realNegLap_continuous (G : Space → V) (hG : ContDiff ℝ 2 G) :
    Continuous (realNegLap G) := by
  apply Continuous.neg
  apply continuous_finset_sum _ _
  intro i hi
  unfold realDirDeriv
  exact ((smooth_realDirDeriv_contDiff G hG (tagBasis i)).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem smooth_pairing_three_directions (G : Space → V) (v : Space → ℝ)
    (hG : ContDiff ℝ 2 G) (hS : HasCompactSupport G) (hv : ContDiff ℝ 2 v) :
    (∫ x : Space, ⟪v x • G x, realNegLap G x⟫_ℝ) =
      (∫ x : Space, v x * realGradientSq G x) -
      (1/2) * (∫ x : Space, tagLaplacian v x * ‖G x‖^2) := by
  let e := tagBasis
  let D := fun i : Fin 3 => realDirDeriv G (e i)
  let DD := fun i : Fin 3 => realDirDeriv (D i) (e i)
  let ddv := fun i : Fin 3 => realDirDeriv (realDirDeriv v (e i)) (e i)
  have hI1 (i : Fin 3) : Integrable (fun x : Space => ⟪v x • G x, -DD i x⟫_ℝ) := by
    have hDD : Continuous (DD i) := ((smooth_realDirDeriv_contDiff G hG (e i)).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hF : Continuous (fun x : Space => v x • G x) := hv.continuous.smul hG.continuous
    apply (hF.inner hDD.neg).integrable_of_hasCompactSupport
    exact hS.mono' (fun x hx => by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
  have hI2 (i : Fin 3) : Integrable (fun x : Space => v x * ‖D i x‖^2) := by
    have hDi := smooth_realDirDeriv_contDiff G hG (e i)
    have hDS := smooth_realDirDeriv_support G hS (e i)
    apply (hv.continuous.mul (hDi.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    exact hDS.mono' (fun x hx => by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
  have hI3 (i : Fin 3) : Integrable (fun x : Space => ddv i x * ‖G x‖^2) := by
    have hddv : Continuous (ddv i) := ((smooth_realDirDeriv_contDiff v hv (e i)).continuous_fderiv (by norm_num)).clm_apply continuous_const
    apply (hddv.mul (hG.continuous.norm.pow 2)).integrable_of_hasCompactSupport
    exact hS.mono' (fun x hx => by apply subset_tsupport; intro hz; exact hx (by simp [hz]))
  change (∫ x : Space, ⟪v x • G x, -(∑ i : Fin 3, DD i x)⟫_ℝ) =
    (∫ x : Space, v x * (∑ i : Fin 3, ‖D i x‖^2)) -
    (1/2)*(∫ x : Space, (∑ i : Fin 3, ddv i x)*‖G x‖^2)
  simp_rw [← Finset.sum_neg_distrib, inner_sum, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => hI1 i), integral_finset_sum _ (fun i _ => hI2 i),
      integral_finset_sum _ (fun i _ => hI3 i)]
  simp_rw [show ∀ i : Fin 3, (∫ x : Space, ⟪v x • G x, -DD i x⟫_ℝ) =
    (∫ x : Space, v x * ‖D i x‖^2) - (1/2)*(∫ x : Space, ddv i x * ‖G x‖^2)
    from fun i => smooth_pairing_one_direction G v hG hS hv (e i)]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]

theorem smooth_superharmonic_pairing_nonneg (G : Space → V) (v : Space → ℝ)
    (hG : ContDiff ℝ 2 G) (hS : HasCompactSupport G) (hv : ContDiff ℝ 2 v)
    (hvpos : ∀ x, 0 ≤ v x) (hLap : ∀ x, tagLaplacian v x ≤ 0) :
    0 ≤ ∫ x : Space, ⟪v x • G x, realNegLap G x⟫_ℝ := by
  rw [smooth_pairing_three_directions G v hG hS hv]
  have h1 : 0 ≤ ∫ x : Space, v x * realGradientSq G x :=
    integral_nonneg fun x => mul_nonneg (hvpos x) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h2 : (∫ x : Space, tagLaplacian v x * ‖G x‖^2) ≤ 0 :=
    integral_nonpos fun x => mul_nonpos_of_nonpos_of_nonneg (hLap x) (sq_nonneg _)
  linarith

end
end ScottFourier
#print axioms ScottFourier.smooth_pairing_three_directions
#print axioms ScottFourier.smooth_superharmonic_pairing_nonneg
