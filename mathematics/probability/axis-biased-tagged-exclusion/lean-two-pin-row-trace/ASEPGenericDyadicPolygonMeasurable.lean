import ASEPGenericGaussianDyadicTail
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepDyadicGaussianIncrementContinuous (n k:ℕ):Continuous (fun z:ℕ→ℝ=>asepDyadicGaussianIncrement z n k):=by
  induction n generalizing k with
  | zero=>exact continuous_apply 0
  | succ n ih=>
    simp only [asepDyadicGaussianIncrement]
    exact ((ih _).add (continuous_const.mul (continuous_apply _))).div_const _
theorem asepDyadicPolygonMapContinuous (n:ℕ):Continuous (fun z:ℕ→ℝ=>asepDyadicPolygonMap z n):=by
  let R:=fun k:ℕ=>(⟨fun t:Set.Icc (0:ℝ) 1=>asepDyadicRamp ((2:ℝ)^n*t.val-(k:ℝ)),by unfold asepDyadicRamp;fun_prop⟩:C(Set.Icc (0:ℝ) 1,ℝ))
  have he:∀z:ℕ→ℝ,asepDyadicPolygonMap z n=asepDyadicScale n • (∑k∈Finset.range (2^n),asepDyadicGaussianIncrement z n k • R k):=by
    intro z
    ext t
    simp [asepDyadicPolygonMap,asepDyadicPolygon,R,smul_eq_mul]
  simp_rw [he]
  exact continuous_const.smul (continuous_finset_sum _ fun k _=>(asepDyadicGaussianIncrementContinuous n k).smul continuous_const)
theorem asepDyadicPolygonMapCauchy (z:ℕ→ℝ)
    (hZ:∀ᶠn:ℕ in atTop,∀k<2^n,|z (2^n+k)|≤asepDyadicThresholdBase^n):CauchySeq (asepDyadicPolygonMap z):=by
  obtain ⟨N,hN⟩:=eventually_atTop.1 hZ
  let q:= (Real.sqrt 2)⁻¹*asepDyadicThresholdBase
  have hq0:0≤q:=by unfold q asepDyadicThresholdBase;positivity
  have hq1:q<1:=by
    have h1:1<Real.sqrt 2:=by
      have hS:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
      nlinarith [Real.sqrt_nonneg 2]
    have h2:asepDyadicThresholdBase<Real.sqrt 2:=by
      unfold asepDyadicThresholdBase
      have hS:=Real.sq_sqrt (Real.sqrt_nonneg 2)
      nlinarith [Real.sqrt_nonneg (Real.sqrt 2),sq_nonneg (Real.sqrt (Real.sqrt 2)-1)]
    unfold q
    rw [inv_mul_eq_div]
    exact (div_lt_one (by positivity)).2 h2
  apply (cauchySeq_shift N).1
  apply cauchySeq_of_dist_le_of_summable (fun n=>q^(n+N)/2) _ ((summable_nat_add_iff N).2 ((summable_geometric_of_lt_one hq0 hq1).div_const 2))
  intro n
  rw [dist_eq_norm,norm_sub_rev]
  have H:=asepDyadicPolygonMapDifference z (n+N) _ (by have H:=asepDyadicThresholdBasePos;positivity) (hN _ (by omega))
  have he:(asepDyadicScale (n+N))/2*asepDyadicThresholdBase^(n+N)=q^(n+N)/2:=by unfold q asepDyadicScale;rw [mul_pow];ring
  rw [he] at H
  rw [show n.succ+N=n+N+1 by omega];exact H
#print axioms asepDyadicGaussianIncrementContinuous
#print axioms asepDyadicPolygonMapContinuous
#print axioms asepDyadicPolygonMapCauchy
end
end ASEPTwoPin
