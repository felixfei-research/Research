import ASEPGenericBrownianVectorContinuousLaw
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
theorem asepBrownianVectorDyadicCharacteristic (A B C:ℝ)(n:ℕ)(k: Fin (2^n)×Fin 2→ℝ):
    (∫x,asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n x i) ∂asepBrownianVectorLaw A B C)=
      (Real.exp (-(∑i:Fin (2^n),((2:ℝ)^n)⁻¹*((A*k (i,0)+B*k (i,1))^2+(C*k (i,1))^2))/2):ℂ):=by
  let a:ℕ→Fin 2→ℝ:=fun j l=>if h:j<2^n then asepDyadicScale n*(if l=0 then A*k (⟨j,h⟩,0)+B*k (⟨j,h⟩,1) else C*k (⟨j,h⟩,1)) else 0
  have hm(i:Fin (2^n)×Fin 2):Measurable (fun x:ASEPBrownianVectorPath=>asepBrownianVectorDyadicIncrement n x i):=by
    unfold asepBrownianVectorDyadicIncrement
    by_cases h:i.2=0
    · simp only [h,if_true]
      exact ((continuous_eval_const _).measurable.comp measurable_fst).sub ((continuous_eval_const _).measurable.comp measurable_fst)
    · simp only [h,if_false]
      exact ((continuous_eval_const _).measurable.comp measurable_snd).sub ((continuous_eval_const _).measurable.comp measurable_snd)
  have hc:Measurable (fun x:ASEPBrownianVectorPath=>asepCharacteristicPhase (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n x i)):=by
    apply (show Continuous asepCharacteristicPhase by unfold asepCharacteristicPhase;fun_prop).measurable.comp
    exact Finset.measurable_sum _ (fun i _=>measurable_const.mul (hm i))
  unfold asepBrownianVectorLaw
  rw [integral_map (asepBrownianVectorFromNoiseMeasurable A B C).aemeasurable hc.aestronglyMeasurable]
  have H:∀ᵐz∂asepInfiniteGaussian (ℕ×Fin 2),
      (∑i:Fin (2^n)×Fin 2,k i*asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z) i)=
      ∑l:Fin 2,∑j∈Finset.range (2^n),a j l*asepDyadicGaussianIncrement (fun i=>z (i,l)) n j:=by
    filter_upwards [asepBrownianVectorDyadicIncrementAE A B C n] with z hz
    rw [Fintype.sum_prod_type]
    have hsum(l:Fin 2):(∑j∈Finset.range (2^n),a j l*asepDyadicGaussianIncrement (fun i=>z (i,l)) n j)=
      ∑i:Fin (2^n),a i.val l*asepDyadicGaussianIncrement (fun j=>z (j,l)) n i.val:=(Fin.sum_univ_eq_sum_range _ _).symm
    simp_rw [hsum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Fin.sum_univ_two,Fin.sum_univ_two,(hz i).1,(hz i).2]
    simp [a,i.isLt,show (1:Fin 2)≠0 by decide]
    ring
  rw [integral_congr_ae (H.mono fun z hz=>congrArg asepCharacteristicPhase hz),asepDyadicJointGaussian]
  congr 2
  have hsum(l:Fin 2):(∑j∈Finset.range (2^n),(a j l)^2)=∑i:Fin (2^n),(a i.val l)^2:=(Fin.sum_univ_eq_sum_range _ _).symm
  simp_rw [hsum]
  rw [Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fin.sum_univ_two]
  simp [a,i.isLt,show (1:Fin 2)≠0 by decide,mul_pow,asepDyadicScaleSquared]
  ring
#print axioms asepBrownianVectorDyadicCharacteristic
end
end ASEPTwoPin
