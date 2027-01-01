import RobinStripIntegralReadout
import RobinStripPhysicalMoments
import RobinStripTrialLimits
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem strip_axial_readout (J:Set ℝ) (a b k:ℝ) (X:Lp ℝ 2 (volume:Measure (Point 2))) (A B:ℝ→ℝ)
    (hA:MemLp A 2 volume) (hB:MemLp B 2 volume)
    (hMom:∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      (∫ y in Ioo (0:ℝ) 1,stripCos k y*X (stripCoordinates a b (x,y)))=stripCosMass k*B x ∧
      (∫ y in Ioo (0:ℝ) 1,deriv (stripCos k) y*X (stripCoordinates a b (x,y)))=
        -a*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos k) y)^2)*A x)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hgS:tsupport g⊆J)
    (hI1:Integrable (fun z=>(limitStrip J a b).indicator (fun z=>deriv g (euclideanX z)*stripCos k (euclideanY z-(a*euclideanX z+b))) z*X z) volume)
    (hI2:Integrable (fun z=>(limitStrip J a b).indicator (fun z=>g (euclideanX z)*deriv (stripCos k) (euclideanY z-(a*euclideanX z+b))) z*X z) volume):
    (∫ z,stripTrialAxial J a b k g z*X z)=
      stripCosMass k*(∫ x,deriv g x*B x)+a^2*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos k) y)^2)*(∫ x,g x*A x) := by
  let c:=∫ y in Ioo (0:ℝ) 1,(deriv (stripCos k) y)^2
  let H1:=fun z=>(limitStrip J a b).indicator (fun z=>deriv g (euclideanX z)*stripCos k (euclideanY z-(a*euclideanX z+b))) z*X z
  let H2:=fun z=>(limitStrip J a b).indicator (fun z=>g (euclideanX z)*deriv (stripCos k) (euclideanY z-(a*euclideanX z+b))) z*X z
  have hEq:(∫ z,stripTrialAxial J a b k g z*X z)=(∫ z,H1 z)-a*(∫ z,H2 z):=by
    rw [←integral_const_mul,←integral_sub hI1 (hI2.const_mul a)]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change stripTrialAxial J a b k g z*X z=(H1 z-a*H2 z)
      by_cases hZ:z∈limitStrip J a b
      · simp [stripTrialAxial,H1,H2,hZ,strip_cos_deriv,stripCos,stripMode]
        ring_nf
      · simp [stripTrialAxial,H1,H2,hZ]
  have hD:=hg.continuous_deriv (by simp)
  have hDc:HasCompactSupport (deriv g):=HasCompactSupport.of_support_subset_isCompact hgc support_deriv_subset
  have hdS:Function.support (deriv g)⊆J:=support_deriv_subset.trans hgS
  have h1:=strip_interval_moment_readout J a b X hD.measurable (hD.memLp_of_hasCompactSupport hDc) hdS (strip_cos_smooth k).continuous
  have h2:=strip_interval_moment_readout J a b X hg.continuous.measurable (hg.continuous.memLp_of_hasCompactSupport hgc)
    ((subset_tsupport _).trans hgS) ((strip_cos_smooth k).continuous_deriv (by simp))
  have hR1:(∫ z,H1 z)=stripCosMass k*(∫ x,deriv g x*B x):=by
    change _= _
    rw [show (∫ z,H1 z)=_ from h1,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hMom] with x hx
    by_cases hX:x∈J
    · rw [(hx hX).1];ring
    · have hd:deriv g x=0:=Function.notMem_support.mp (fun h=>hX (hdS h))
      simp [hd]
  have hR2:(∫ z,H2 z)= -a*c*(∫ x,g x*A x):=by
    rw [show (∫ z,H2 z)=_ from h2,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hMom] with x hx
    by_cases hX:x∈J
    · rw [(hx hX).2];ring
    · have hd:g x=0:=Function.notMem_support.mp (fun h=>hX (hgS (subset_tsupport _ h)))
      simp [hd]
  rw [hEq,hR1,hR2]
  unfold c
  ring
#print axioms strip_axial_readout
end RobinFull
