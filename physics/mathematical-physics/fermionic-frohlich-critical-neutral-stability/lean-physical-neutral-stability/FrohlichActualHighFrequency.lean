import FrohlichActualKernel
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def actualLTAverage (u:(κ→PhysSpace)→E)(i:κ)(r:ℝ)(X:κ→PhysSpace):E:=
  ∫ z,actualLTKernel z • u (X+r•particleProbeInsertion i z)

def actualLTHigh (u:(κ→PhysSpace)→E)(i:κ)(r:ℝ)(X:κ→PhysSpace):E:=
  u X-actualLTAverage u i r X

theorem actual_kernel_weighted_integrable {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
    (v:PhysSpace→F)(hv:Continuous v):Integrable (fun z=>actualLTKernel z • v z) volume:=
  (actual_lt_kernel_cont.smul hv).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact actual_lt_kernel_compact.isCompact (fun z hz=>
      subset_tsupport _ (fun h=>hz (by simp [h]))))

theorem actual_average_joint_continuous (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(i:κ):
    Continuous (fun p:ℝ×(κ→PhysSpace)=>actualLTAverage u i p.1 p.2):=by
  obtain ⟨C,hC⟩ : BddAbove ((fun X=>‖u X‖) '' tsupport u) := hc.isCompact.bddAbove_image hu.norm.continuousOn
  let D:=max C 0
  have hD(X:κ→PhysSpace):‖u X‖≤D:=by
    by_cases hx:X∈tsupport u
    · exact (hC ⟨_,hx,rfl⟩).trans (le_max_left _ _)
    · have H:u X=0:=by by_contra h;exact hx (subset_tsupport _ h)
      simp [H,D]
  unfold actualLTAverage
  apply continuous_of_dominated (bound:=fun z=>D*‖actualLTKernel z‖)
  · intro p
    exact (actual_kernel_weighted_integrable _ (hu.comp (continuous_const.add
      (continuous_const.smul (particleProbeInsertion i).continuous)))).aestronglyMeasurable
  · intro p
    exact Eventually.of_forall (fun z=>by
      rw [norm_smul,mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))
  · exact (actual_lt_kernel_cont.integrable_of_hasCompactSupport actual_lt_kernel_compact).norm.const_mul D
  · exact Eventually.of_forall (fun z=>continuous_const.smul
      (hu.comp (continuous_snd.add (continuous_fst.smul continuous_const))))

theorem actual_high_joint_continuous (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(i:κ):
    Continuous (fun p:ℝ×(κ→PhysSpace)=>actualLTHigh u i p.1 p.2):=
  (hu.comp continuous_snd).sub (actual_average_joint_continuous u hu hc i)

theorem actual_average_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(i:κ)(r:ℝ):
    HasCompactSupport (actualLTAverage u i r):=by
  let K:=(fun p:(κ→PhysSpace)×PhysSpace=>p.1-r•particleProbeInsertion i p.2) ''
    (tsupport u ×ˢ tsupport actualLTKernel)
  have hK:IsCompact K:=(hc.isCompact.prod actual_lt_kernel_compact.isCompact).image
    (continuous_fst.sub (continuous_const.smul ((particleProbeInsertion i).continuous.comp continuous_snd)))
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro X hX
  by_contra H
  have hz(z:PhysSpace):actualLTKernel z • u (X+r•particleProbeInsertion i z)=0:=by
    by_cases hg:actualLTKernel z=0
    · simp [hg]
    · have hu:u (X+r•particleProbeInsertion i z)=0:=by
        by_contra h
        apply H
        exact ⟨(X+r•particleProbeInsertion i z,z),⟨subset_tsupport _ h,subset_tsupport _ hg⟩,by simp⟩
      simp [hu]
  exact hX (by simp [actualLTAverage,hz])
theorem actual_high_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(i:κ)(r:ℝ):
    HasCompactSupport (actualLTHigh u i r):=hc.sub (actual_average_compact u hc i r)

/-- The exact real-space high-wave energy is dominated by the centered
second difference averaged against the even, unit-mass kernel. -/
theorem actual_high_pointwise_bound (u:(κ→PhysSpace)→E)(hu:Continuous u)(i:κ)(r:ℝ)(X:κ→PhysSpace):
    ‖actualLTHigh u i r X‖^2≤(1/4)*(∫ z,actualLTKernel z*‖actualSecondDiff u (particleProbeInsertion i z) r X‖^2):=by
  let g:=actualLTKernel
  let p:=fun z:PhysSpace=>u (X+r•particleProbeInsertion i z)
  let m:=fun z:PhysSpace=>u (X-r•particleProbeInsertion i z)
  let d:=fun z:PhysSpace=>actualSecondDiff u (particleProbeInsertion i z) r X
  have hp:Continuous p:=hu.comp (continuous_const.add (continuous_const.smul (particleProbeInsertion i).continuous))
  have hm:Continuous m:=hu.comp (continuous_const.sub (continuous_const.smul (particleProbeInsertion i).continuous))
  have hd:Continuous d:=(hp.sub continuous_const).sub (continuous_const.sub hm)
  have hpi:=actual_kernel_weighted_integrable p hp
  have hmi:=actual_kernel_weighted_integrable m hm
  have hdi:=actual_kernel_weighted_integrable d hd
  have hc:=actual_kernel_weighted_integrable (fun _:PhysSpace=>u X) continuous_const
  have hdi2:Integrable (fun z=>g z*‖d z‖^2) volume:=by
    exact actual_kernel_weighted_integrable (fun z=>‖d z‖^2) (hd.norm.pow 2)
  have Hmean:=actual_weighted_mean_sq (μ:=volume) g d
    (actual_lt_kernel_cont.integrable_of_hasCompactSupport actual_lt_kernel_compact)
    actual_lt_kernel_nonneg actual_lt_kernel_norm hdi hdi2
  have hpm:(∫ z,g z • m z)=(∫ z,g z • p z):=by
    rw [←integral_neg_eq_self (fun z=>g z • p z) volume]
    apply integral_congr_ae
    exact Eventually.of_forall (fun z=>by simp [g,p,m,actual_lt_kernel_even,sub_eq_add_neg])
  have he:(∫ z,g z • d z)=(-2:ℝ) • actualLTHigh u i r X:=by
    simp only [d,actualSecondDiff,smul_sub]
    have hpi0:Integrable (fun z=>g z • p z) volume:=hpi
    have hmi0:Integrable (fun z=>g z • m z) volume:=hmi
    have hc0:Integrable (fun z=>g z • u X) volume:=hc
    calc
      _=(∫ z,g z • p z)-(∫ z,g z • u X)-((∫ z,g z • u X)-(∫ z,g z • m z)):=by
        rw [integral_sub (f:=fun z=>g z • p z-g z • u X) (g:=fun z=>g z • u X-g z • m z) (hpi0.sub hc0) (hc0.sub hmi0),integral_sub hpi0 hc0,integral_sub hc0 hmi0]
      _=_:=by
        rw [hpm]
        have hconst:(∫ z,g z • u X)=u X:=by rw [integral_smul_const,actual_lt_kernel_norm,one_smul]
        rw [hconst]
        change _=(-2:ℝ) • (u X-(∫ z,g z • p z))
        module
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow] at Hmean
  norm_num at Hmean
  linarith only [Hmean]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_high_joint_continuous
#print axioms NeutralFrohlichFock.actual_high_compact
#print axioms NeutralFrohlichFock.actual_high_pointwise_bound
