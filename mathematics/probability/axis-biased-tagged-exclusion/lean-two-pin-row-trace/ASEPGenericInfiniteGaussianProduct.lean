import Mathlib.Probability.Independence.InfinitePi
import ASEPGenericTwoAxisGaussianBlocks
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepInfiniteGaussian (I:Type*):Measure (I→ℝ):=Measure.infinitePi (fun _ : I=>gaussianReal 0 1)
instance asepInfiniteGaussianProbability (I:Type*):IsProbabilityMeasure (asepInfiniteGaussian I):=by unfold asepInfiniteGaussian;infer_instance
theorem asepInfiniteGaussianCoordinateMemLp (I:Type*) (i:I) (p:NNReal):
    MemLp (fun z:I→ℝ=>z i) p (asepInfiniteGaussian I):=by
  have h:=measurePreserving_eval_infinitePi (fun _ : I=>gaussianReal 0 1) i
  exact (memLp_id_gaussianReal (μ:=0) (v:=1) p).comp_measurePreserving h
theorem asepInfiniteGaussianFiniteCharacteristic {I:Type*} (s:Finset I) (k:I→ℝ):
    (∫z,asepCharacteristicPhase (∑i∈s,k i*z i) ∂asepInfiniteGaussian I)=(Real.exp (-(∑i∈s,(k i)^2)/2):ℂ):=by
  let f:=fun x:(i:s)→ℝ=>∏i:s,asepCharacteristicPhase (k i.val*x i)
  have hf:Continuous f:=by unfold f asepCharacteristicPhase;fun_prop
  have H:=integral_restrict_infinitePi (μ:=fun _ : I=>gaussianReal 0 1) (s:=s) (f:=f) hf.measurable.aestronglyMeasurable
  have he(z:I→ℝ):f (s.restrict z)=asepCharacteristicPhase (∑i∈s,k i*z i):=by
    unfold f asepCharacteristicPhase
    rw [←Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul,←Finset.sum_attach s]
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  simp_rw [he] at H
  unfold asepInfiniteGaussian
  rw [H]
  unfold f
  rw [integral_fintype_prod_eq_prod (μ:=fun _ : s=>gaussianReal 0 1) (fun i x=>asepCharacteristicPhase (k i.val*x))]
  have hG(i:s):(∫x,asepCharacteristicPhase (k i.val*x) ∂gaussianReal 0 1)=(Real.exp (-(k i.val)^2/2):ℂ):=by
    have HH:=charFun_gaussianReal (μ:=0) (v:=1) (k i.val)
    rw [charFun_apply] at HH
    have e:∀x:ℝ,Complex.exp (↑(inner ℝ x (k i.val))*Complex.I)=asepCharacteristicPhase (k i.val*x):=by intro x;unfold asepCharacteristicPhase;congr 1
    simp_rw [e] at HH
    simpa [neg_div] using HH
  simp_rw [hG]
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2
  rw [←Finset.sum_div,Finset.sum_neg_distrib]
  change (-(∑i∈s.attach,(k i.val)^2))/2=_
  rw [Finset.sum_attach s (fun i=>(k i)^2)]
#print axioms asepInfiniteGaussianProbability
#print axioms asepInfiniteGaussianCoordinateMemLp
#print axioms asepInfiniteGaussianFiniteCharacteristic
end
end ASEPTwoPin
