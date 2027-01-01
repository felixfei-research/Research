import RobinStripAxialReadout
import RobinStripProfiles
import RobinStripSlab
import RobinWeakStrongInner
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2000000
theorem strip_local_axial_limit (s:StripLimitData) (B:ℝ→ℝ) (hB:MemLp B 2 volume) (i:Fin 2)
    (hMom:∀ᵐ x ∂(volume:Measure ℝ),x∈s.J→
      (∫ y in Ioo (0:ℝ) 1,stripCos s.k y*s.P 0 i (stripCoordinates s.a s.b (x,y)))=stripCosMass s.k*B x ∧
      (∫ y in Ioo (0:ℝ) 1,deriv (stripCos s.k) y*s.P 0 i (stripCoordinates s.a s.b (x,y)))=
        -s.a*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos s.k) y)^2)*s.A i x)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hgS:tsupport g⊆s.J)
    (v:∀ n,H1 (alignedRobinRegion (s.K n))) (W:Lp ℝ 2 (volume:Measure (Point 2)))
    (hW:(W:Point 2→ℝ)=ᵐ[volume] stripTrialAxial s.J s.a s.b s.k g)
    (hV:Tendsto (fun n=>globalPartial (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (v n)) 0) atTop (𝓝 W)):
    Tendsto (fun n=>⟪globalPartial (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (v n)) 0,
      globalPartial (localizedRegion (s.K n) (s.β n) (s.hβ n)) (localizedLift (s.K n) (s.β n) (s.hβ n) (s.u n i)) 0⟫_ℝ)
      atTop (𝓝 (stripCosMass s.k*(∫ x,deriv g x*B x)+s.a^2*(∫ y in Ioo (0:ℝ) 1,(deriv (stripCos s.k) y)^2)*(∫ x,g x*s.A i x))) := by
  have H:=real_weak_strong_inner _ _ W (s.P 0 i) s.C s.Cnonneg hV (s.hP 0 i)
    (fun n=>(global_partial_norm _ _ _).trans (s.hBound n i))
  have hD:Continuous (deriv g):=hg.continuous_deriv (by simp)
  have hDc:HasCompactSupport (deriv g):=HasCompactSupport.of_support_subset_isCompact hgc support_deriv_subset
  have h1:=strip_slab_weight_memLp s.J s.Jopen s.a s.b hD hDc (strip_cos_smooth s.k).continuous s.hSlab
  have h2:=strip_slab_weight_memLp s.J s.Jopen s.a s.b hg.continuous hgc ((strip_cos_smooth s.k).continuous_deriv (by simp)) s.hSlab
  have hEq:=strip_axial_readout s.J s.a s.b s.k (s.P 0 i) (s.A i) B (s.hALp i) hB hMom hg hgc hgS
    (h1.integrable_mul (Lp.memLp _)) (h2.integrable_mul (Lp.memLp _))
  have hInner:⟪W,s.P 0 i⟫_ℝ=∫ z,stripTrialAxial s.J s.a s.b s.k g z*s.P 0 i z:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hW] with z hz
    simp [hz,mul_comm]
  rwa [hInner,hEq] at H
#print axioms strip_local_axial_limit
end RobinFull
