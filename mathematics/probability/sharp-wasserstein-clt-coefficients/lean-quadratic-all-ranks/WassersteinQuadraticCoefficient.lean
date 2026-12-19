import WassersteinGaussianContraction
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
namespace WassersteinHermite
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cubicHS₂ (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) : ℝ :=
  ∑ k, ∑ i, ∑ j, (K.form (b i) (b j) (b k))^2

lemma hermite_coordinate (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E) (x : E) (k : ι) :
    inner ℝ (K.hermiteField (K.traceIn b) x) (b k) =
      (1/6)*qpoly b (fun i j => K.form (b i) (b j) (b k)) x := by
  have he := b.sum_repr' x
  have hform : K.form x x (b k) =
      ∑ i, ∑ j, (K.form (b i) (b j) (b k)) * (b.repr x i * b.repr x j) := by
    conv_lhs => rw [← he]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [K.symm12 (b j) (b i), b.repr_apply_apply, b.repr_apply_apply]
    ring
  unfold CubicTensor.hermiteField
  rw [real_inner_smul_left,inner_sub_left,K.inner_bilin,hform]
  simp only [CubicTensor.traceIn,sum_inner,K.inner_bilin,qpoly,eta,mul_sub,Finset.sum_sub_distrib]
  have ht : (∑ i, ∑ j, K.form (b i) (b j) (b k)*dlt i j) =
      ∑ i, K.form (b i) (b i) (b k) := by
    simp [dlt,mul_ite,eq_comm]
  rw [ht]

variable [IsProbabilityMeasure (standardGaussianMeasure E)]

theorem original_hermite_quadratic_energy (K : CubicTensor E) (b : OrthonormalBasis ι ℝ E)
    (h : GaussianRawMoments b) :
    (∫ x, ‖K.hermiteField (K.traceIn b) x‖^2 ∂standardGaussianMeasure E)=cubicHS₂ K b / 18 := by
  let C := fun k i j => K.form (b i) (b j) (b k)
  let F := fun k x => (1/36:ℝ) * qpoly b (C k) x ^2
  have hF (k : ι) : Integrable (F k) (standardGaussianMeasure E) :=
    (qpoly_sq_int h (C k)).const_mul _
  have he (x : E) : ‖K.hermiteField (K.traceIn b) x‖^2 = ∑ k,F k x := by
    let z := K.hermiteField (K.traceIn b) x
    change ‖z‖^2 = _
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
    apply Finset.sum_congr rfl
    intro k _
    calc inner ℝ z (b k) * inner ℝ (b k) z = inner ℝ z (b k) * inner ℝ z (b k) :=
      congrArg (fun y : ℝ => inner ℝ z (b k)*y) (real_inner_comm _ _)
    _ = F k x := by
      simp only [z,F,C,hermite_coordinate]
      ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun k _ => hF k)]
  have hq (k : ι) : (∫ x, qpoly b (C k) x ^2 ∂standardGaussianMeasure E) =
      2*(∑ i,∑ j,(C k i j)^2) := qpoly_square h _ (fun i j => K.symm12 (b i) (b j) _)
  simp only [F,integral_const_mul,hq]
  unfold cubicHS₂
  simp only [C,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← Finset.sum_mul]
  ring
end
end WassersteinHermite
