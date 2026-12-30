import ASEPGenericBrownianContinuousPath
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicNode (n j:ℕ) (hj:j≤2^n):ASEPBrownianInterval:=
  ⟨(j:ℝ)/(2:ℝ)^n,⟨by positivity,(div_le_one (by positivity)).2 (by exact_mod_cast hj)⟩⟩
theorem asepDyadicRampNat (j k:ℕ):asepDyadicRamp ((j:ℝ)-k)=if k<j then 1 else 0:=by
  unfold asepDyadicRamp
  by_cases h:k<j
  · have H:(k:ℝ)+1≤j:=by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [if_pos h,min_eq_left (by linarith:1≤(j:ℝ)-k),max_eq_right (by norm_num)]
  · have H:(j:ℝ)≤k:=by exact_mod_cast le_of_not_gt h
    rw [if_neg h,min_eq_right (by linarith:(j:ℝ)-k≤1),max_eq_left (by linarith)]
theorem asepDyadicPolygonNodeValue (z:ℕ→ℝ)(n j:ℕ)(hj:j≤2^n):
    asepDyadicPolygonMap z n (asepDyadicNode n j hj)=asepDyadicScale n*(∑k∈Finset.range j,asepDyadicGaussianIncrement z n k):=by
  change asepDyadicPolygon z n ((j:ℝ)/(2:ℝ)^n)=_
  unfold asepDyadicPolygon
  have H:(2:ℝ)^n*((j:ℝ)/(2:ℝ)^n)=(j:ℝ):=by field_simp
  rw [H]
  simp_rw [asepDyadicRampNat,mul_ite,mul_one,mul_zero]
  congr 1
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h=>h.2,fun h=>⟨h.trans_le hj,h⟩⟩
theorem asepDyadicNodeRefine (n j:ℕ)(hj:j≤2^n):
    asepDyadicNode (n+1) (2*j) (by rw [pow_succ];omega)=asepDyadicNode n j hj:=by
  apply Subtype.ext
  change (((2*j:ℕ):ℝ)/(2:ℝ)^(n+1))=(j:ℝ)/(2:ℝ)^n
  push_cast
  rw [pow_succ]
  ring_nf
theorem asepDyadicPolygonRefinedNodeStable (z:ℕ→ℝ)(n j:ℕ)(hj:j≤2^n):
    asepDyadicPolygonMap z (n+1) (asepDyadicNode n j hj)=asepDyadicPolygonMap z n (asepDyadicNode n j hj):=by
  apply sub_eq_zero.mp
  change asepDyadicPolygon z (n+1) ((j:ℝ)/(2:ℝ)^n)-asepDyadicPolygon z n ((j:ℝ)/(2:ℝ)^n)=0
  rw [asepDyadicPolygonRefinement]
  have H:(2:ℝ)^n*((j:ℝ)/(2:ℝ)^n)=(j:ℝ):=by field_simp
  rw [H]
  have hh(k:ℕ):asepDyadicHat ((j:ℝ)-k)=0:=by
    apply asepDyadicHatSupport
    intro hx
    have H:k<j:=by exact_mod_cast (show (k:ℝ)<j by linarith)
    have H':(k:ℝ)+1≤j:=by exact_mod_cast (Nat.succ_le_of_lt H)
    linarith
  simp [hh]
theorem asepDyadicPolygonNodeStable (z:ℕ→ℝ)(n j:ℕ)(hj:j≤2^n)(m:ℕ):
    asepDyadicPolygonMap z (n+m) (asepDyadicNode n j hj)=asepDyadicPolygonMap z n (asepDyadicNode n j hj):=by
  have hidx:∀m,j*2^m≤2^(n+m):=by intro m;rw [pow_add];exact Nat.mul_le_mul_right _ hj
  have ht:∀m,asepDyadicNode (n+m) (j*2^m) (hidx m)=asepDyadicNode n j hj:=by
    intro m
    apply Subtype.ext
    change ((j*2^m:ℕ):ℝ)/(2:ℝ)^(n+m)=(j:ℝ)/(2:ℝ)^n
    push_cast;rw [pow_add];field_simp
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show n+(m+1)=n+m+1 by omega,←ht m,asepDyadicPolygonRefinedNodeStable,ht m,ih]
theorem asepBrownianNodeValue (z:ℕ→ℝ)(hz:z∈asepBrownianGoodNoise)(n j:ℕ)(hj:j≤2^n):
    asepBrownianPathFromNoise z (asepDyadicNode n j hj)=asepDyadicPolygonMap z n (asepDyadicNode n j hj):=by
  have H:∀m,asepDyadicPolygonMap z (m+n) (asepDyadicNode n j hj)=asepDyadicPolygonMap z n (asepDyadicNode n j hj):=by intro m;rw [Nat.add_comm m n];exact asepDyadicPolygonNodeStable z n j hj m
  have hL: Tendsto (fun m=>asepDyadicPolygonMap z (m+n) (asepDyadicNode n j hj)) atTop (𝓝 (asepBrownianPathFromNoise z (asepDyadicNode n j hj))):=
    (continuous_eval_const (asepDyadicNode n j hj)).continuousAt.tendsto.comp ((asepBrownianPathFromNoiseLimit z hz).comp (tendsto_add_atTop_nat n))
  simp_rw [H] at hL
  exact tendsto_nhds_unique hL tendsto_const_nhds
theorem asepBrownianDyadicIncrement (z:ℕ→ℝ)(hz:z∈asepBrownianGoodNoise)(n k:ℕ)(hk:k<2^n):
    asepBrownianPathFromNoise z (asepDyadicNode n (k+1) (Nat.succ_le_of_lt hk))-
      asepBrownianPathFromNoise z (asepDyadicNode n k hk.le)=asepDyadicScale n*asepDyadicGaussianIncrement z n k:=by
  rw [asepBrownianNodeValue z hz,asepBrownianNodeValue z hz,asepDyadicPolygonNodeValue,asepDyadicPolygonNodeValue,Finset.sum_range_succ]
  ring
#print axioms asepDyadicPolygonNodeValue
#print axioms asepDyadicNodeRefine
#print axioms asepDyadicPolygonRefinedNodeStable
#print axioms asepDyadicPolygonNodeStable
#print axioms asepBrownianNodeValue
#print axioms asepBrownianDyadicIncrement
end
end ASEPTwoPin
