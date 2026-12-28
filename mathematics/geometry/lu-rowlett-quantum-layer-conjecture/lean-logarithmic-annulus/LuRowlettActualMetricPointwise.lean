import LuRowlettActualMetricLimitTransfer
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem continuousOnEqOfAnnulusAE {U:Set ℂ} (hU:IsOpen U) (f g:ℂ→ℝ)
    (hf:ContinuousOn f U) (hg:ContinuousOn g U)
    (he:f=ᶠ[ae (volume.restrict U)] g) : EqOn f g U := by
  intro x hx
  by_contra hneq
  have hcont:ContinuousAt (fun w=>f w-g w) x:=(hf.continuousAt (hU.mem_nhds hx)).sub (hg.continuousAt (hU.mem_nhds hx))
  have hn:∀ᶠ w in 𝓝 x,f w-g w≠0:=hcont.eventually_ne (sub_ne_zero.mpr hneq)
  obtain ⟨ρ,hρ,hball⟩:=Metric.mem_nhds_iff.mp (hn.and (show ∀ᶠ w in 𝓝 x,w∈U from hU.mem_nhds hx))
  have hsubset:ball x ρ⊆U:=fun w hw=>(hball hw).2
  have hsub:ball x ρ⊆{w | ¬f w=g w}:=fun w hw=>sub_ne_zero.mp (hball hw).1
  have hzero:(volume.restrict U) (ball x ρ)=0:=measure_mono_null hsub (ae_iff.mp he)
  rw [Measure.restrict_apply isOpen_ball.measurableSet,inter_eq_left.mpr hsubset] at hzero
  exact (ne_of_gt (IsOpen.measure_pos volume isOpen_ball ⟨x,mem_ball_self hρ⟩)) hzero

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong local gradient convergence plus the actual annular metric limit
recovers the pointwise metric of continuous limiting derivatives. -/
theorem actualMetricPairingPointwise (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (U:Set ℂ) (hU:U⊆annulus) (hUo:IsOpen U)
    {ι:Type*} (l:Filter ι) [l.NeBot] (rad:ι→{r:ℝ // 0<r}) (hrad:Tendsto rad l positiveRadiusFilter)
    (u v:ι→ℂ→E) (u' v':ℂ→E)
    (hu:∀ r,MemLp (u r) 2 (volume.restrict U))
    (hv:∀ r,MemLp (v r) 2 (volume.restrict U))
    (hu':MemLp u' 2 (volume.restrict U)) (hv':MemLp v' 2 (volume.restrict U))
    (huC:ContinuousOn u' U) (hvC:ContinuousOn v' U)
    (hut:Tendsto (fun r=>∫ w in U,‖u r w-u' w‖^2) l (𝓝 0))
    (hvt:Tendsto (fun r=>∫ w in U,‖v r w-v' w‖^2) l (𝓝 0))
    (c:ℝ)
    (hpair:∀ r,∀ᵐ w∂(volume.restrict U),⟪u r w,v r w⟫_ℝ=c*unsmoothedNormalizedMetric μ h f γ (rad r).val w)
    (hvnorm:∀ r,∀ᵐ w∂(volume.restrict U),‖v r w‖^2=unsmoothedNormalizedMetric μ h f γ (rad r).val w) :
    ∀ w∈U,⟪u' w,v' w⟫_ℝ=c*‖w‖^(2*γ) := by
  have hP:=actualMetricPairingAE μ h0 R hμ h f hm hc fm fc hf0 γ hγ U hU hUo.measurableSet l rad hrad u v u' v' hu hv hu' hv' hut hvt c hpair hvnorm
  have hW:ContinuousOn (fun w:ℂ=>c*‖w‖^(2*γ)) U:=by
    apply continuousOn_const.mul
    intro w hw
    have hn:‖w‖≠0:=by linarith [(hU hw).1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hn)).comp continuous_norm.continuousAt |>.continuousWithinAt
  exact continuousOnEqOfAnnulusAE hUo _ _ (huC.inner hvC) hW hP

#print axioms continuousOnEqOfAnnulusAE
#print axioms actualMetricPairingPointwise
end
end LuRowlettLogPotential
