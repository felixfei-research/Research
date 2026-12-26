import LondonActualPointNeutralDefectComparison
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1000000
variable {X:Type*}[MeasurableSpace X](ν:Measure X)
variable {S J:Type*}[Fintype S][Fintype J]

/-- Integrate finite literal cross energy sums with a single common
weighted mass penalty. Absolute integrability is checked termwise. -/
theorem actual_london_finite_cross_integral (A:S→X→ℝ)(B:S→J→X→ℝ)(m:X→ℝ)(c:ℝ)
    (hA:∀i,Integrable (A i) ν)(hB:∀i j,Integrable (B i j) ν)(hm:Integrable m ν)
    (hPoint:∀ᵐq:X ∂ν,(∑i:S,A i q)-c*m q≤∑i:S,∑j:J,B i j q):
    (∑i:S,∫q:X,A i q ∂ν)-c*(∫q:X,m q ∂ν)≤∑i:S,∑j:J,∫q:X,B i j q ∂ν:=by
  let AA:=fun q:X=>∑i:S,A i q
  let BB:=fun i:S=>fun q:X=>∑j:J,B i j q
  have hAA:Integrable AA ν:=integrable_finset_sum _ (fun i _=>hA i)
  have hBB(i:S):Integrable (BB i) ν:=integrable_finset_sum _ (fun j _=>hB i j)
  have H:=integral_mono_ae (hAA.sub (hm.const_mul c)) (integrable_finset_sum _ (fun i _=>hBB i)) hPoint
  have HS:=integral_sub hAA (hm.const_mul c)
  change (∫q:X,AA q-c*m q ∂ν)=_ at HS
  change (∫q:X,AA q-c*m q ∂ν)≤(∫q:X,∑i:S,BB i q ∂ν) at H
  rw [HS,integral_const_mul] at H
  have hAR:(∫q:X,AA q ∂ν)=∑i:S,∫q:X,A i q ∂ν:=integral_finset_sum _ (fun i _=>hA i)
  have hBR(i:S):(∫q:X,BB i q ∂ν)=∑j:J,∫q:X,B i j q ∂ν:=integral_finset_sum _ (fun j _=>hB i j)
  rw [hAR,integral_finset_sum _ (fun i _=>hBB i)] at H
  simp_rw [hBR] at H
  exact H
#print axioms actual_london_finite_cross_integral
end
end LondonLower
