import ASEPGenericFiniteWeakCharacteristic
import Mathlib.Probability.Distributions.Gaussian.Real
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepFiniteLinearGaussianMap {I J:Type*} [Fintype J] (L:I→J→ℝ):C(J→ℝ,I→ℝ):=
  ⟨fun x i=>∑j:J,L i j*x j,continuous_pi fun i=>continuous_finset_sum _ fun j _=>continuous_const.mul (continuous_apply j)⟩
def asepFiniteLinearGaussian {I J:Type*} [Fintype I] [Fintype J] (L:I→J→ℝ):Measure (I→ℝ):=
  Measure.map (asepFiniteLinearGaussianMap L) (Measure.pi fun _ : J=>gaussianReal 0 1)
instance asepFiniteLinearGaussianProbability {I J:Type*} [Fintype I] [Fintype J] (L:I→J→ℝ):IsProbabilityMeasure (asepFiniteLinearGaussian L):=by
  constructor
  unfold asepFiniteLinearGaussian
  rw [Measure.map_apply (asepFiniteLinearGaussianMap L).continuous.measurable MeasurableSet.univ,preimage_univ,measure_univ]
theorem asepFiniteLinearGaussianCharacteristic {I J:Type*} [Fintype I] [Fintype J] (L:I→J→ℝ)(k:I→ℝ):
    (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂asepFiniteLinearGaussian L)=
      (Real.exp (-(∑j:J,(∑i:I,k i*L i j)^2)/2):ℂ):=by
  let c:=fun j=>∑i:I,k i*L i j
  have hMeas:Measurable (fun x:I→ℝ=>asepCharacteristicPhase (∑i:I,k i*x i)):=by
    apply Continuous.measurable
    unfold asepCharacteristicPhase
    fun_prop
  unfold asepFiniteLinearGaussian
  rw [integral_map (asepFiniteLinearGaussianMap L).continuous.measurable.aemeasurable hMeas.aestronglyMeasurable]
  have he(x:J→ℝ):asepCharacteristicPhase (∑i:I,k i*(asepFiniteLinearGaussianMap L x) i)=∏j:J,asepCharacteristicPhase (c j*x j):=by
    have H:(∑i:I,k i*(asepFiniteLinearGaussianMap L x) i)=∑j:J,c j*x j:=by
      change (∑i:I,k i*(∑j:J,L i j*x j))=_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      unfold c
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi;ring
    rw [H]
    unfold asepCharacteristicPhase
    push_cast
    rw [Finset.sum_mul,Complex.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : J=>gaussianReal 0 1) (fun j x=>asepCharacteristicPhase (c j*x))]
  have hG(j:J):(∫x,asepCharacteristicPhase (c j*x) ∂gaussianReal 0 1)=(Real.exp (-(c j)^2/2):ℂ):=by
    have H:=charFun_gaussianReal (μ:=0) (v:=1) (c j)
    rw [charFun_apply] at H
    have e:∀x:ℝ,Complex.exp (↑(inner ℝ x (c j))*Complex.I)=asepCharacteristicPhase (c j*x):=by
      intro x
      unfold asepCharacteristicPhase
      congr 1
    simp_rw [e] at H
    simpa [neg_div] using H
  simp_rw [hG]
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2
  rw [←Finset.sum_div,Finset.sum_neg_distrib]
#print axioms asepFiniteLinearGaussianProbability
#print axioms asepFiniteLinearGaussianCharacteristic
end
end ASEPTwoPin
