import ASEPActualPalmMarkedMartingaleJumpSquareMajorant
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def actualPalmRealLeftValue (M:NNReal→ℝ) (t:NNReal):ℝ:=
  limUnder (𝓝[<] (t:ℝ)) (fun v:ℝ=>M v.toNNReal)

def actualPalmRealJump (M:NNReal→ℝ) (t:NNReal):ℝ:=M t-actualPalmRealLeftValue M t

theorem actualPalmRealLeftValueTendsto (M:NNReal→ℝ) (t:NNReal)
    (h:∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 L)):
    Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 (actualPalmRealLeftValue M t)):=by
  obtain ⟨L,hL⟩:=h
  unfold actualPalmRealLeftValue
  rw [hL.limUnder_eq]
  exact hL

theorem actualPalmRealJumpSub (M C:NNReal→ℝ) (t:NNReal)
    (hM:∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 L))
    (hC:∃L:ℝ,Tendsto (fun v:ℝ=>C v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 L)):
    actualPalmRealJump (fun t=>M t-C t) t=actualPalmRealJump M t-actualPalmRealJump C t:=by
  have h:actualPalmRealLeftValue (fun t=>M t-C t) t=actualPalmRealLeftValue M t-actualPalmRealLeftValue C t:=
    ((actualPalmRealLeftValueTendsto M t hM).sub (actualPalmRealLeftValueTendsto C t hC)).limUnder_eq
  unfold actualPalmRealJump
  rw [h]
  ring

def actualPalmLargeJumpSquareSum (M:NNReal→ℝ) (T:NNReal) (δ:ℝ):ℝ≥0∞:=
  ∑'t:NNReal,if 0<t∧t≤T∧δ < |actualPalmRealJump M t| then ENNReal.ofReal ((actualPalmRealJump M t)^2) else 0

theorem actualPalmLargeJumpSquareMajorant (M C:NNReal→ℝ) (T:NNReal) (N:ℕ) (hN:T≤N) (δ K:ℝ)
    (hK:0≤K) (hδ:2*K<δ)
    (hMR:∀t:NNReal,0<t→Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[≥] (t:ℝ)) (𝓝 (M t)))
    (hCR:∀t:NNReal,0<t→Tendsto (fun v:ℝ=>C v.toNNReal) (𝓝[≥] (t:ℝ)) (𝓝 (C t)))
    (hML:∀t:NNReal,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 L))
    (hCL:∀t:NNReal,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>C v.toNNReal) (𝓝[<] (t:ℝ)) (𝓝 L))
    (hBound:∀t:NNReal,0<t→|actualPalmRealJump C t|≤K):
    actualPalmLargeJumpSquareSum M T δ≤4*
      liminf (fun m:ℕ=>ENNReal.ofReal (∑i∈Finset.range (N*(m+1)),
        ((M (actualPalmMarkedClippedMeshTime T (m+1) (i+1))-C (actualPalmMarkedClippedMeshTime T (m+1) (i+1)))-
         (M (actualPalmMarkedClippedMeshTime T (m+1) i)-C (actualPalmMarkedClippedMeshTime T (m+1) i)))^2)) atTop:=by
  unfold actualPalmLargeJumpSquareSum
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let U:=S.filter (fun t=>0<t∧t≤T∧δ < |actualPalmRealJump M t|)
  have hU:∀t∈U,0<t∧t≤T∧δ < |actualPalmRealJump M t|:=fun t ht=>(Finset.mem_filter.mp ht).2
  let D:=fun t=>M t-C t
  have hterm(t:NNReal) (ht:t∈U):(actualPalmRealJump M t)^2≤4*(actualPalmRealJump D t)^2:=by
    have hJ:=actualPalmRealJumpSub M C t (hML t (hU t ht).1) (hCL t (hU t ht).1)
    change actualPalmRealJump D t=_ at hJ
    have H:=abs_sub_le (actualPalmRealJump M t) (actualPalmRealJump C t) 0
    have H':|actualPalmRealJump M t|≤|actualPalmRealJump D t|+|actualPalmRealJump C t|:=by
      rw [hJ]
      simpa using H
    have hC:=hBound t (hU t ht).1
    have hD:|actualPalmRealJump M t|≤2*|actualPalmRealJump D t|:=by
      linarith [(hU t ht).2.2]
    nlinarith [abs_nonneg (actualPalmRealJump M t),abs_nonneg (actualPalmRealJump D t),sq_abs (actualPalmRealJump M t),sq_abs (actualPalmRealJump D t)]
  rw [←Finset.sum_filter]
  change (∑t∈U,ENNReal.ofReal ((actualPalmRealJump M t)^2))≤_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  have h1:(∑t∈U,(actualPalmRealJump M t)^2)≤4*(∑t∈U,(actualPalmRealJump D t)^2):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  apply (ENNReal.ofReal_le_ofReal h1).trans
  rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat]
  apply mul_le_mul_left'
  exact actualPalmFiniteJumpSquareMajorized D (actualPalmRealLeftValue D) T N hN U (fun t ht=>⟨(hU t ht).1,(hU t ht).2.1⟩)
    (fun t ht=>(hMR t (hU t ht).1).sub (hCR t (hU t ht).1))
    (fun t ht=>actualPalmRealLeftValueTendsto D t ⟨_,(actualPalmRealLeftValueTendsto M t (hML t (hU t ht).1)).sub (actualPalmRealLeftValueTendsto C t (hCL t (hU t ht).1))⟩)
#print axioms actualPalmRealLeftValueTendsto
#print axioms actualPalmRealJumpSub
#print axioms actualPalmLargeJumpSquareMajorant
end
end ASEPTwoPin
