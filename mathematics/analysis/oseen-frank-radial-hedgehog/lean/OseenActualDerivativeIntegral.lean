import OseenActualCompactLipschitz
open Real Set Filter MeasureTheory
noncomputable section
namespace OseenRecovery

theorem compactLocalLipIntegralDerivativeZero (g:Vec3→ℝ) (v:Vec3)
    (hlip:∀ x,LocalLipAt g x) (hc:HasCompactSupport g) (hd:∀ᵐ x ∂volume,DifferentiableAt ℝ g x) :
    Integrable (fun x=>fderiv ℝ g x v) volume ∧ (∫ x, fderiv ℝ g x v)=0 := by
  have hg:Continuous g:=continuous_iff_continuousAt.mpr (fun x=>localLipContinuous (hlip x))
  obtain ⟨R,hR⟩:=hc.isBounded.subset_closedBall 0
  let S:=Metric.closedBall (0:Vec3) (max 0 R+‖v‖+1)
  have hS:IsCompact S:=isCompact_closedBall _ _
  obtain ⟨K,δ,hδ,hK⟩:=localLipCompactSmallPairs hlip hS
  let F:=fun t:ℝ=>fun x:Vec3=>t⁻¹*(g (x+t • v)-g x)
  let B:=S.indicator (fun _:Vec3=>(K:ℝ)*‖v‖)
  have hB:Integrable B volume := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    (integrableOn_const hS.measure_lt_top.ne)
  have hF (t:ℝ):AEStronglyMeasurable (F t) volume := by
    apply Continuous.aestronglyMeasurable
    exact continuous_const.mul ((hg.comp (continuous_add_right _)).sub hg)
  have hdist (x:Vec3) (t:ℝ):dist x (x+t • v)=|t| *‖v‖ := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  have hg0 (x:Vec3) (hx:x∉tsupport g) : g x=0 := by
    have he: g =ᶠ[nhds x] 0:=notMem_tsupport_iff_eventuallyEq.mp hx
    exact he.eq_of_nhds
  have hbound:∀ᶠ t in nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ),∀ x,‖F t x‖≤B x := by
    have hε:0<min 1 (δ/(‖v‖+1)):=lt_min (by norm_num) (div_pos hδ (by positivity))
    have hn : ∀ᶠ t in nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ),|t| <min 1 (δ/(‖v‖+1)) :=
      mem_nhdsWithin_of_mem_nhds (by simpa only [Real.norm_eq_abs,Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0:ℝ) hε)
    have ht0 : ∀ᶠ t in nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ), t≠0:=self_mem_nhdsWithin
    filter_upwards [hn,ht0] with t ht ht0
    intro x
    have ht1:=ht.trans_le (min_le_left _ _)
    have htδ:=ht.trans_le (min_le_right _ _)
    have htd:|t| *‖v‖<δ := by
      have h:= (lt_div_iff₀ (by positivity : 0<‖v‖+1)).mp htδ
      nlinarith only [h,abs_nonneg t]
    by_cases hx:x∈S
    · have hgdist:=hK x hx (x+t • v) (by rw [hdist]; exact htd)
      rw [show B x=(K:ℝ)*‖v‖ by simp [B,hx]]
      change ‖t⁻¹*(g (x+t • v)-g x)‖≤_
      rw [Real.norm_eq_abs,abs_mul,abs_inv]
      rw [dist_comm,Real.dist_eq,hdist] at hgdist
      have hpos:=abs_pos.mpr ht0
      calc
        _ ≤ |t|⁻¹*((K:ℝ)*(|t| *‖v‖)):=mul_le_mul_of_nonneg_left hgdist (inv_nonneg.mpr hpos.le)
        _ = _ := by field_simp [hpos.ne']
    · have hnorm : max 0 R+‖v‖+1<‖x‖ := by
        change ¬dist x 0≤_ at hx
        rwa [dist_zero_right,not_le] at hx
      have hxt : R<‖x+t • v‖ := by
        have htriangle : ‖x‖≤‖x+t • v‖+‖t • v‖ := by
          convert norm_sub_le (x+t • v) (t • v) using 1
          rw [add_sub_cancel_right]
        rw [norm_smul,Real.norm_eq_abs] at htriangle
        have hmul := mul_le_mul_of_nonneg_right ht1.le (norm_nonneg v)
        nlinarith only [htriangle,hnorm,hmul,le_max_right (0:ℝ) R]
      have h0:g x=0 := hg0 x (fun hx'=>by
        have hh:=hR hx'; rw [Metric.mem_closedBall,dist_zero_right] at hh
        linarith only [hh,hnorm,le_max_right (0:ℝ) R,norm_nonneg v])
      have h1:g (x+t • v)=0 := hg0 _ (fun hx'=>by
        have hh:=hR hx';rw [Metric.mem_closedBall,dist_zero_right] at hh
        exact (not_le.mpr hxt) hh)
      simp [F,B,hx,h0,h1]
  have hlim:∀ᵐ x ∂volume,Tendsto (fun t=>F t x) (nhdsWithin (0:ℝ) ({0}ᶜ : Set ℝ)) (nhds (fderiv ℝ g x v)) := by
    filter_upwards [hd] with x hx
    have hp:HasDerivAt (fun t:ℝ=>x+t • v) v 0 := by
      convert (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id 0).smul_const v) using 1
      simp
    have hh:=hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
    simpa [F,smul_eq_mul] using hh.tendsto_slope_zero
  have hdconv:=tendsto_integral_filter_of_dominated_convergence B (Filter.Eventually.of_forall hF) (hbound.mono (fun t ht=>Filter.Eventually.of_forall ht)) hB hlim
  have hzero(t:ℝ):∫ x,F t x ∂volume=0 := by
    unfold F
    rw [integral_const_mul,integral_sub]
    · rw [integral_add_right_eq_self]; ring
    · apply Continuous.integrable_of_hasCompactSupport
      · exact hg.comp (continuous_add_right _)
      · exact hc.comp_homeomorph (Homeomorph.addRight (t • v))
    · exact hg.integrable_of_hasCompactSupport hc
  simp_rw [hzero] at hdconv
  refine ⟨hB.mono' ?_ ?_,tendsto_nhds_unique hdconv tendsto_const_nhds⟩
  · exact ((show Continuous (fun L:Vec3→L[ℝ]ℝ=>L v) by fun_prop).measurable.comp (measurable_fderiv ℝ g)).aestronglyMeasurable
  · filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.norm (hbound.mono (fun t ht=>ht x))

#print axioms compactLocalLipIntegralDerivativeZero
end OseenRecovery
