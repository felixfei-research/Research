import ASEPGenericDyadicGaussianCoefficients
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepDyadicScale (n:ℕ):ℝ:=(Real.sqrt 2)⁻¹^n
def asepDyadicRamp (x:ℝ):ℝ:=max 0 (min 1 x)
theorem asepDyadicRampNonneg (x:ℝ):0≤asepDyadicRamp x:=le_max_left _ _
theorem asepDyadicRampLeOne (x:ℝ):asepDyadicRamp x≤1:=max_le (by norm_num) (min_le_left _ _)
theorem asepDyadicRampSplit (x:ℝ):asepDyadicRamp (2*x)+asepDyadicRamp (2*x-1)=2*asepDyadicRamp x:=by
  unfold asepDyadicRamp
  rcases le_total x 0 with hx|hx
  · rw [min_eq_right (by linarith:2*x≤1),min_eq_right (by linarith:2*x-1≤1),min_eq_right (by linarith:x≤1)]
    rw [max_eq_left (by linarith:2*x≤0),max_eq_left (by linarith:2*x-1≤0),max_eq_left hx];ring
  rcases le_total x (1/2) with h|h
  · rw [min_eq_right (by linarith:2*x≤1),min_eq_right (by linarith:2*x-1≤1),min_eq_right (by linarith:x≤1)]
    rw [max_eq_right (by linarith:0≤2*x),max_eq_left (by linarith:2*x-1≤0),max_eq_right hx];ring
  rcases le_total x 1 with h1|h1
  · rw [min_eq_left (by linarith:1≤2*x),min_eq_right (by linarith:2*x-1≤1),min_eq_right h1]
    rw [max_eq_right (by norm_num:0≤(1:ℝ)),max_eq_right (by linarith:0≤2*x-1),max_eq_right hx];ring
  · rw [min_eq_left (by linarith:1≤2*x),min_eq_left (by linarith:1≤2*x-1),min_eq_left h1]
    rw [max_eq_right (by norm_num:0≤(1:ℝ))];ring
def asepDyadicHat (x:ℝ):ℝ:=asepDyadicRamp (2*x)-asepDyadicRamp (2*x-1)
theorem asepDyadicHatBound (x:ℝ):0≤asepDyadicHat x∧asepDyadicHat x≤1:=by
  have h:asepDyadicRamp (2*x-1)≤asepDyadicRamp (2*x):=max_le_max le_rfl (min_le_min le_rfl (by linarith))
  exact ⟨sub_nonneg.mpr h,by unfold asepDyadicHat;linarith [asepDyadicRampLeOne (2*x),asepDyadicRampNonneg (2*x-1)]⟩
theorem asepDyadicHatSupport (x:ℝ)(hx:¬(0<x∧x<1)):asepDyadicHat x=0:=by
  push_neg at hx
  by_cases h:x≤0
  · unfold asepDyadicHat asepDyadicRamp
    rw [min_eq_right (by linarith:2*x≤1),min_eq_right (by linarith:2*x-1≤1),max_eq_left (by linarith:2*x≤0),max_eq_left (by linarith:2*x-1≤0)]
    ring
  · have h1:=hx (lt_of_not_ge h)
    unfold asepDyadicHat asepDyadicRamp
    rw [min_eq_left (by linarith:1≤2*x),min_eq_left (by linarith:1≤2*x-1)]
    ring
def asepDyadicPolygon (z:ℕ→ℝ) (n:ℕ)(t:ℝ):ℝ:=
  asepDyadicScale n*(∑k∈Finset.range (2^n),asepDyadicGaussianIncrement z n k*asepDyadicRamp ((2:ℝ)^n*t-(k:ℝ)))
theorem asepDyadicPolygonContinuous (z:ℕ→ℝ)(n:ℕ):Continuous (asepDyadicPolygon z n):=by
  unfold asepDyadicPolygon asepDyadicRamp
  fun_prop
theorem asepDyadicPolygonRefinement (z:ℕ→ℝ)(n:ℕ)(t:ℝ):
    asepDyadicPolygon z (n+1) t-asepDyadicPolygon z n t=
      asepDyadicScale n/2*(∑k∈Finset.range (2^n),z (2^n+k)*asepDyadicHat ((2:ℝ)^n*t-(k:ℝ))):=by
  unfold asepDyadicPolygon
  rw [pow_succ (2:ℕ),mul_comm (2^n),asepSumRangeDouble,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [asepDyadicGaussianIncrementEven,asepDyadicGaussianIncrementOdd]
  have h1:((2:ℝ)^(n+1)*t-((2*k:ℕ):ℝ))=2*((2:ℝ)^n*t-(k:ℝ)):=by push_cast;rw [pow_succ];ring
  have h2:((2:ℝ)^(n+1)*t-((2*k+1:ℕ):ℝ))=2*((2:ℝ)^n*t-(k:ℝ))-1:=by push_cast;rw [pow_succ];ring
  rw [h1,h2]
  unfold asepDyadicScale asepDyadicHat
  rw [pow_succ]
  let x:ℝ:=(2:ℝ)^n*t-(k:ℝ)
  have H:=asepDyadicRampSplit x
  change _=_ 
  have hsq:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  have hne:Real.sqrt 2≠0:=Real.sqrt_ne_zero'.2 (by norm_num)
  field_simp [hne]
  rw [hsq]
  have HH:=congrArg (fun y=>2*asepDyadicGaussianIncrement z n k*y) H
  dsimp [x] at HH
  nlinarith only [HH]
#print axioms asepDyadicRampSplit
#print axioms asepDyadicHatBound
#print axioms asepDyadicHatSupport
#print axioms asepDyadicPolygonContinuous
#print axioms asepDyadicPolygonRefinement
end
end ASEPTwoPin
