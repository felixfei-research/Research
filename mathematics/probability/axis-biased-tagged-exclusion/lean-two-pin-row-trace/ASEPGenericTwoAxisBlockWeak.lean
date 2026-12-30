import ASEPGenericScaledBlockMomentBound
import ASEPGenericTwoAxisGaussianBlocks
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000
theorem asepGenericTwoAxisBlockWeak {Ω E:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (F:Fin 2→NNReal→Ω→ℝ)
    (hF:∀k t,MemLp (F k t) 2 μ) (h0:∀k,∀ᵐz∂μ,F k 0 z=0)
    (c:Fin 2→ℝ) (hc:∀k,0≤c k) (hM:∀k,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F k T z)^2 ∂μ)) atTop (𝓝 (c k)))
    (U V:E) (A B C:ℝ) (hGram:∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•V‖^2)
    (hChar:∀m:ℕ,∀a b:ℕ→ℝ,∀w:ℕ→NNReal,(∀i,w i≤1)→
        let T:=fun i=>∑j∈Finset.range i,w j
        Tendsto (fun n:ℝ=>∫z,asepCharacteristicPhase (n⁻¹*(∑i∈Finset.range m,
          (a i*(F 0 ((n^2).toNNReal*T (i+1)) z-F 0 ((n^2).toNNReal*T i) z)+
           b i*(F 1 ((n^2).toNNReal*T (i+1)) z-F 1 ((n^2).toNNReal*T i) z)))) ∂μ) atTop
          (𝓝 (Real.exp (-(∑i∈Finset.range m,(w i:ℝ)*‖(a i:ℂ)•U+(b i:ℂ)•V‖^2)/2):ℂ)))
    (m:ℕ) (w:ℕ→NNReal) (hw:∀i,w i≤1) (f:C(Fin m×Fin 2→ℝ,ℂ)) (B0:ℝ) (hB0:0≤B0) (hf:∀x,‖f x‖≤B0):
    let T:=fun i=>∑j∈Finset.range i,w j
    Tendsto (fun n:ℝ=>∫z,f (asepScaledBlockIncrement F T m n z) ∂μ) atTop
      (𝓝 (∫x,f x ∂asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun i:Fin m=>w i.val)))):=by
  dsimp only
  let T:=fun i=>∑j∈Finset.range i,w j
  let X:=asepScaledBlockIncrement F T m
  let ν:=asepFiniteLinearGaussian (asepTwoAxisGaussianBlockMatrix A B C (fun i:Fin m=>w i.val))
  obtain ⟨hL,C0,hC0,hMom⟩:=asepScaledBlockIncrementMomentBound μ F hF h0 c hc hM m T
  have hChar':∀k:Fin m×Fin 2→ℝ,Tendsto (fun n:ℝ=>∫z,asepCharacteristicPhase (∑i:Fin m×Fin 2,k i*X n z i) ∂μ) atTop (𝓝 (∫x,asepCharacteristicPhase (∑i:Fin m×Fin 2,k i*x i) ∂ν)):=by
    intro k
    let a:=fun i:ℕ=>if hi:i<m then k (⟨i,hi⟩,0) else 0
    let b:=fun i:ℕ=>if hi:i<m then k (⟨i,hi⟩,1) else 0
    have H:=hChar m a b w hw
    dsimp only at H
    have hEq(n:ℝ)(z:Ω):(∑i:Fin m×Fin 2,k i*X n z i)=n⁻¹*(∑i∈Finset.range m,(a i*(F 0 ((n^2).toNNReal*T (i+1)) z-F 0 ((n^2).toNNReal*T i) z)+b i*(F 1 ((n^2).toNNReal*T (i+1)) z-F 1 ((n^2).toNNReal*T i) z))):=by
      rw [Fintype.sum_prod_type,Finset.mul_sum,←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Fin.sum_univ_two]
      simp only [a,b,i.isLt,dite_true,X,asepScaledBlockIncrement]
      ring
    have hEq2:(∑i:Fin m,(w i.val:ℝ)*‖(k (i,0):ℂ)•U+(k (i,1):ℂ)•V‖^2)=∑i∈Finset.range m,(w i:ℝ)*‖(a i:ℂ)•U+(b i:ℂ)•V‖^2:=by
      rw [←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      simp [a,b,i.isLt]
    simp_rw [hEq]
    rw [asepTwoAxisGaussianBlocksCharacteristic U V A B C hGram, hEq2]
    exact H
  exact asepGenericFiniteRVWeak atTop μ ν X hL hChar' C0 hC0 hMom f B0 hB0 hf
#print axioms asepGenericTwoAxisBlockWeak
end
end ASEPTwoPin
