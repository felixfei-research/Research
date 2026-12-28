import LuRowlettActualStrongMetricProducts
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

instance : positiveRadiusFilter.NeBot := by
  unfold positiveRadiusFilter
  apply Filter.comap_neBot
  intro t ht
  letI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r,hr,hrpos⟩:=((show ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),x∈t from ht).and
    (show ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ),x∈Ioi 0 from self_mem_nhdsWithin)).exists
  exact ⟨⟨r,hrpos⟩,hr⟩

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem innerIntegrable {α:Type*} [MeasurableSpace α] {m:Measure α}
    (u v:α→E) (hu:MemLp u 2 m) (hv:MemLp v 2 m) :
    Integrable (fun x=>⟪u x,v x⟫_ℝ) m:=
  (hu.norm.integrable_mul hv.norm).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))

theorem localActualMetricL1 (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (U:Set ℂ) (hU:U⊆annulus) :
    (∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>|unsmoothedNormalizedMetric μ h f γ r.val w-‖w‖^(2*γ)|) U volume) ∧
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ w in U,|unsmoothedNormalizedMetric μ h f γ r.val w-‖w‖^(2*γ)|)
      positiveRadiusFilter (𝓝 0) := by
  obtain ⟨hi,ht⟩:=unsmoothedNormalizedMetricLp μ h0 R hμ h f hm hc fm fc hf0 γ hγ 1 le_rfl
  simp only [Real.rpow_one] at hi ht
  refine ⟨hi.mono (fun r hr=>hr.mono_set hU),?_⟩
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall (fun _=>integral_nonneg (fun _=>abs_nonneg _))
  · filter_upwards [hi] with r hr
    exact integral_mono_measure (Measure.restrict_mono hU le_rfl) (Eventually.of_forall (fun _=>abs_nonneg _)) hr

/-- The actual metric identity passes through strong local L² derivative
convergence, with no pointwise convergence of the approximating derivatives. -/
theorem actualMetricPairingAE (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (U:Set ℂ) (hU:U⊆annulus) (hUm:MeasurableSet U)
    {ι:Type*} (l:Filter ι) [l.NeBot] (rad:ι→{r:ℝ // 0<r}) (hrad:Tendsto rad l positiveRadiusFilter)
    (u v:ι→ℂ→E) (u' v':ℂ→E)
    (hu:∀ r,MemLp (u r) 2 (volume.restrict U))
    (hv:∀ r,MemLp (v r) 2 (volume.restrict U))
    (hu':MemLp u' 2 (volume.restrict U)) (hv':MemLp v' 2 (volume.restrict U))
    (hut:Tendsto (fun r=>∫ w in U,‖u r w-u' w‖^2) l (𝓝 0))
    (hvt:Tendsto (fun r=>∫ w in U,‖v r w-v' w‖^2) l (𝓝 0))
    (c:ℝ)
    (hpair:∀ r,∀ᵐ w∂(volume.restrict U),⟪u r w,v r w⟫_ℝ=c*unsmoothedNormalizedMetric μ h f γ (rad r).val w)
    (hvnorm:∀ r,∀ᵐ w∂(volume.restrict U),‖v r w‖^2=unsmoothedNormalizedMetric μ h f γ (rad r).val w) :
    ∀ᵐ w∂(volume.restrict U),⟪u' w,v' w⟫_ℝ=c*‖w‖^(2*γ) := by
  let m:Measure ℂ:=volume.restrict U
  have hUf:volume U≠⊤:=ne_of_lt (measure_lt_top_of_subset hU annulusFinite)
  letI:IsFiniteMeasure m:=⟨by simpa [m,Measure.restrict_apply MeasurableSet.univ] using hUf.lt_top⟩
  have hW:Integrable (fun w=>‖w‖^(2*γ)) m:=by
    apply (integrable_const 1).mono' (show Measurable (fun w:ℂ=>‖w‖^(2*γ)) from by fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hUm] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (hU hw).1.le (by linarith)
  obtain ⟨heI₀,heT₀⟩:=localActualMetricL1 μ h0 R hμ h f hm hc fm fc hf0 γ hγ U hU
  have heI:=hrad.eventually heI₀
  have heT:=heT₀.comp hrad
  let M:ℝ := 1+m.real univ
  have hVb:∀ᶠ r:ι in l,(∫ w in U,‖v r w‖^2)≤M:=by
    filter_upwards [heI,heT.eventually_lt_const (show 0<(1:ℝ) by norm_num)] with r hrI hrT
    have hVi:Integrable (fun w=>‖v r w‖^2) m:=by
      simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (hv r).integrable_norm_rpow (by norm_num) (by norm_num)
    have hi:Integrable (unsmoothedNormalizedMetric μ h f γ (rad r).val) m:=hVi.congr (hvnorm r)
    have hb:∀ᵐ w∂m,unsmoothedNormalizedMetric μ h f γ (rad r).val w≤|unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)|+1:=by
      filter_upwards [ae_restrict_mem hUm] with w hw
      linarith [le_abs_self (unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)),Real.rpow_le_one_of_one_le_of_nonpos (hU hw).1.le (show 2*γ≤0 by linarith)]
    calc
      _=∫ w in U,unsmoothedNormalizedMetric μ h f γ (rad r).val w:=integral_congr_ae (hvnorm r)
      _≤∫ w in U,|unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)|+1:=integral_mono_ae hi (hrI.add (integrable_const _)) hb
      _≤_:=by rw [integral_add hrI (integrable_const _),integral_const,smul_eq_mul,mul_one]; exact add_le_add_right hrT.le _
  have hprod:=strongL2InnerL1 u v u' v' hu hv hu' hv' hut hvt M hVb
  let J:=fun w=>|⟪u' w,v' w⟫_ℝ-c*‖w‖^(2*γ)|
  have hJ:Integrable J m:=((innerIntegrable u' v' hu' hv').sub (hW.const_mul c)).abs
  have hJ0:∀ᵐ w∂m,0≤J w:=Eventually.of_forall (fun _=>abs_nonneg _)
  have hb:∀ᶠ r:ι in l,(∫ w,J w ∂m)≤
      (∫ w in U,|⟪u r w,v r w⟫_ℝ-⟪u' w,v' w⟫_ℝ|)+
      |c| *(∫ w in U,|unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)|):=by
    filter_upwards [heI] with r hr
    have hP:Integrable (fun w=>|⟪u r w,v r w⟫_ℝ-⟪u' w,v' w⟫_ℝ|) m:=
      (l2InnerDifferenceBound _ _ _ _ (hu r) (hv r) hu' hv').1
    have hbound:∀ᵐ w∂m,J w≤|⟪u r w,v r w⟫_ℝ-⟪u' w,v' w⟫_ℝ|+
      |c| *|unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)|:=by
      filter_upwards [hpair r] with w hw
      unfold J
      rw [show ⟪u' w,v' w⟫_ℝ-c*‖w‖^(2*γ)= -(⟪u r w,v r w⟫_ℝ-⟪u' w,v' w⟫_ℝ)+c*(unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)) by rw [hw]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_mul])
    exact (integral_mono_ae hJ (hP.add (hr.const_mul |c|)) hbound).trans_eq
      (by
        simpa only [Pi.add_apply,integral_const_mul] using integral_add hP (hr.const_mul |c|))
  have ht:Tendsto (fun r:ι=> (∫ w in U,|⟪u r w,v r w⟫_ℝ-⟪u' w,v' w⟫_ℝ|)+
      |c| *(∫ w in U,|unsmoothedNormalizedMetric μ h f γ (rad r).val w-‖w‖^(2*γ)|)) l (𝓝 0):=by
    simpa using hprod.add (tendsto_const_nhds.mul heT)
  have hzero:(∫ w,J w ∂m)=0:=by
    apply le_antisymm _ (integral_nonneg (fun _=>abs_nonneg _))
    exact ge_of_tendsto ht hb
  have hJzero: J=ᶠ[ae m] 0:=(integral_eq_zero_iff_of_nonneg_ae hJ0 hJ).mp hzero
  filter_upwards [hJzero] with w hw
  exact sub_eq_zero.mp (abs_eq_zero.mp hw)

#print axioms localActualMetricL1
#print axioms actualMetricPairingAE
end
end LuRowlettLogPotential
