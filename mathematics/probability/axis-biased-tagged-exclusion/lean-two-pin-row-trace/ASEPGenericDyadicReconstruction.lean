import ASEPGenericBrownianVectorDyadicWeak
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianPath := borel _
local instance : BorelSpace ASEPBrownianPath := ⟨rfl⟩
set_option maxHeartbeats 5000000
def asepDyadicRampMap (n:ℕ)(j:Fin (2^n)):ASEPBrownianPath:=
  ⟨fun t=>asepDyadicRamp ((2:ℝ)^n*t.val-j.val),by unfold asepDyadicRamp;fun_prop⟩
def asepDyadicReconstructAxis (n:ℕ)(x:Fin (2^n)×Fin 2→ℝ)(k:Fin 2):ASEPBrownianPath:=
  ∑j:Fin (2^n),x (j,k) • asepDyadicRampMap n j
def asepDyadicReconstruct (n:ℕ)(x:Fin (2^n)×Fin 2→ℝ):ASEPBrownianVectorPath:=
  (asepDyadicReconstructAxis n x 0,asepDyadicReconstructAxis n x 1)
theorem asepDyadicReconstructContinuous (n:ℕ):Continuous (asepDyadicReconstruct n):=by
  unfold asepDyadicReconstruct asepDyadicReconstructAxis
  exact (continuous_finset_sum _ (fun j _=>(continuous_apply (j,0)).smul continuous_const)).prodMk
    (continuous_finset_sum _ (fun j _=>(continuous_apply (j,1)).smul continuous_const))
theorem asepDyadicReconstructBrownianAE (A B C:ℝ):
    ∀ᵐz∂asepInfiniteGaussian (ℕ×Fin 2),
      Tendsto (fun n=>asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z))) atTop
        (𝓝 (asepBrownianVectorFromNoise A B C z)):=by
  have H:∀ᵐz∂asepInfiniteGaussian (ℕ×Fin 2),∀n,∀i:Fin (2^n),
      asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z) (i,0)=
        asepDyadicScale n*(A*asepDyadicGaussianIncrement (fun j=>z (j,0)) n i.val) ∧
      asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z) (i,1)=
        asepDyadicScale n*(B*asepDyadicGaussianIncrement (fun j=>z (j,0)) n i.val+C*asepDyadicGaussianIncrement (fun j=>z (j,1)) n i.val):=by
    rw [ae_all_iff];exact asepBrownianVectorDyadicIncrementAE A B C
  filter_upwards [H,asepBrownianBothGoodNoiseAE] with z hz hg
  have hG:z∈asepBrownianBothGoodNoise:=hg
  have he(n:ℕ):asepDyadicReconstruct n (asepBrownianVectorDyadicIncrement n (asepBrownianVectorFromNoise A B C z))=
      (A•asepDyadicPolygonMap (fun j=>z (j,0)) n,B•asepDyadicPolygonMap (fun j=>z (j,0)) n+C•asepDyadicPolygonMap (fun j=>z (j,1)) n):=by
    apply Prod.ext
    · ext t
      simp only [asepDyadicReconstruct,asepDyadicReconstructAxis,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      simp_rw [(hz n _).1]
      simp only [asepDyadicRampMap,ContinuousMap.coe_mk,asepDyadicPolygonMap,asepDyadicPolygon]
      rw [←Fin.sum_univ_eq_sum_range]
      simp_rw [mul_assoc]
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    · ext t
      simp only [asepDyadicReconstruct,asepDyadicReconstructAxis,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply]
      simp_rw [(hz n _).2]
      simp only [asepDyadicRampMap,ContinuousMap.coe_mk,asepDyadicPolygonMap,asepDyadicPolygon]
      rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro i hi;ring
  simp_rw [he]
  simp only [asepBrownianVectorFromNoise,if_pos hG,asepBrownianNoiseAxis]
  exact ((asepBrownianPathFromNoiseLimit _ (hg 0)).const_smul A).prodMk_nhds
    (((asepBrownianPathFromNoiseLimit _ (hg 0)).const_smul B).add ((asepBrownianPathFromNoiseLimit _ (hg 1)).const_smul C))
#print axioms asepDyadicReconstructContinuous
#print axioms asepDyadicReconstructBrownianAE
end
end ASEPTwoPin
