import RobinStripIntegralReadout
import RobinEndpointWeightConvergence
import RobinStripCosMoments
import RobinStripTrialLimits
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem strip_mass_moment_readout (J:Set ℝ) (a b k:ℝ) (V:Lp ℝ 2 (volume:Measure (Point 2))) (A:ℝ→ℝ)
    (hA:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)), V (stripCoordinates a b p)=A p.1*stripCosCut k p.2)
    {g ψ:ℝ→ℝ} (hg:Measurable g) (hgL:MemLp g 2 volume) (hgS:Function.support g⊆J) (hψ:Continuous ψ):
    (∫ z,(limitStrip J a b).indicator (fun z=>g (euclideanX z)*ψ (euclideanY z-(a*euclideanX z+b))) z*V z)=
      (∫ y in Ioo (0:ℝ) 1,ψ y*stripCos k y)*(∫ x,g x*A x) := by
  rw [strip_interval_moment_readout J a b V hg hgL hgS hψ,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hA] with x hx
  have hE:(∫ y in Ioo (0:ℝ) 1,ψ y*V (stripCoordinates a b (x,y)))=
      A x*(∫ y in Ioo (0:ℝ) 1,ψ y*stripCos k y):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_le_self (s:=Ioo (0:ℝ) 1)) hx,ae_restrict_mem measurableSet_Ioo] with y hy hY
    rw [hy,stripCosCut,indicator_of_mem hY]
    ring
  rw [hE]
  ring
theorem strip_endpoint_pair_readout (J:Set ℝ) (a b k:ℝ) (V Y:Lp ℝ 2 (volume:Measure (Point 2))) (A:ℝ→ℝ)
    (hA:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=A p.1*stripCosCut k p.2)
    (hYm:∀ᵐ x ∂(volume:Measure ℝ),x∈J→
      (∫ y in Ioo (0:ℝ) 1,(2*y-1)*Y (stripCoordinates a b (x,y)))=
        (2*cos (k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos k y))*A x)
    {g:ℝ→ℝ} (hg:Measurable g) (hgL:MemLp g 2 volume) (hgS:Function.support g⊆J):
    (∫ z,stripEndpointBulkWeight J a b g z*V z)+(∫ z,stripEndpointDerivWeight J a b g z*Y z)=
      2*cos (k/2)*(∫ x,g x*A x) := by
  have h1:=strip_mass_moment_readout J a b k V A hA hg hgL hgS (ψ:=fun _=>2) continuous_const
  have h2:=strip_interval_moment_readout J a b Y hg hgL hgS (ψ:=fun y=>2*y-1) (by fun_prop)
  have hB:(∫ z,stripEndpointBulkWeight J a b g z*V z)=2*(∫ y in Ioo (0:ℝ) 1,stripCos k y)*(∫ x,g x*A x):=by
    convert h1 using 1
    · apply integral_congr_ae
      exact ae_of_all _ fun z=>by by_cases hz:z∈limitStrip J a b <;> simp [stripEndpointBulkWeight,hz,mul_comm]
    · rw [integral_const_mul]
  have hD:(∫ z,stripEndpointDerivWeight J a b g z*Y z)=
      (2*cos (k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos k y))*(∫ x,g x*A x):=by
    change (∫ z,(limitStrip J a b).indicator (fun z=>g (euclideanX z)*(2*(euclideanY z-(a*euclideanX z+b))-1)) z*Y z)=_
    rw [h2,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hYm] with x hx
    by_cases hX:x∈J
    · rw [hx hX];ring
    · have h0:g x=0:=Function.notMem_support.mp (fun h=>hX (hgS h))
      simp [h0]
  rw [hB,hD]
  ring
#print axioms strip_mass_moment_readout
#print axioms strip_endpoint_pair_readout
end RobinFull
