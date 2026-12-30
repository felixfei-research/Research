import ASEP1DLabFieldAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labFieldRateRadius (S D:Finset ℤ):ℤ:=(∑u∈D,|u|)+(∑z∈S,|z|)
theorem labFieldRateRadius_nonneg (S D:Finset ℤ):0≤labFieldRateRadius S D:=add_nonneg (Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
theorem labFieldRate_support (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ):
    labPhysicalSupport (labFieldRateRadius S D) (labFieldRate S D p q):=by
  intro η ξ he
  unfold labFieldRate
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro u hu
  have hU:|u|≤∑u∈D,|u|:=Finset.single_le_sum (fun _ _=>abs_nonneg _) hu
  have hZ:|i.val.1|≤∑z∈S,|z|:=Finset.single_le_sum (fun _ _=>abs_nonneg _) (embeddedDirection_mem S i)
  have hu':|u|≤labFieldRateRadius S D:=by unfold labFieldRateRadius;linarith [Finset.sum_nonneg (s:=S) (fun z _=>abs_nonneg z)]
  have hz':|u+i.val.1|≤labFieldRateRadius S D:=(abs_add_le _ _).trans (add_le_add hU hZ)
  unfold labArrowGateReal labOccReal
  rw [he u hu',he (u+i.val.1) hz']
def labFieldDriftAdapted (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  labTrajectoryIntegral 0 t (labFieldRate S D p q) (labTrajectory S a)
theorem labFieldDriftAdapted_measurable (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (labFieldDriftAdapted S D p q t):=
  ((labTrajectoryIntegral_past 0 t (zero_le _) _ (labFieldRate_measurable S D p q)).comp (labTrajectory_past S t)).stronglyMeasurable
theorem labFieldDriftAdapted_exactAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,labFieldDriftAdapted S D p q t a=
      ∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal):=by
  let F:=labFieldRate S D p q
  filter_upwards [actualLabCylinder_locallyRegAE S hS ρ hρ hρ1 p hp (labFieldRateRadius S D) F (labFieldRate_support S D p q)] with a ha
  intro t
  apply labTrajectoryIntegral_exact 0 t (zero_le _) F (labFieldRate_measurable S D p q) (labFieldRateBound S D p C) (labFieldRate_bound S D D p hp q hq C hC hBq)
  exact ha.2
theorem labFieldDriftAdapted_bound (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    |labFieldDriftAdapted S D p q t a|≤labFieldRateBound S D p C*(t:ℝ):=by
  simpa only [NNReal.coe_zero,sub_zero] using labTrajectoryIntegral_bound 0 t (zero_le _) (labFieldRate S D p q) (labFieldRateBound S D p C) (labFieldRate_bound S D D p hp q hq C hC hBq) (labTrajectory S a)
def labFieldMartingale (S D:Finset ℤ) (p:ℤ→ℝ) (q:ℤ→ℤ→ℝ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  labFieldAdapted S q t a-labFieldDriftAdapted S D p q t a
theorem labFieldMartingale_exactAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,labFieldMartingale S D p q t a=
      labFieldJumpTotal S D q a 0 t-∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal):=by
  filter_upwards [labFieldAdapted_exactAE S D hS ρ hρ hρ1 p hp q hq,labFieldDriftAdapted_exactAE S D hS ρ hρ hρ1 p hp q hq C hC hBq] with a ha hd
  intro t
  unfold labFieldMartingale
  rw [ha t,hd t]
theorem labFieldMartingale_natural (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:ℤ→ℤ→ℝ) (hq:∀u∉D,∀z,q u z=0) (C:ℝ) (hC:0≤C) (hBq:∀u z,|q u z|≤C):
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) (labFieldMartingale S D p q):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hAM:∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (labFieldMartingale S D p q t):=
    fun t=>(labFieldAdapted_measurable S q t).sub (labFieldDriftAdapted_measurable S D p q t)
  have hI:∀t,Integrable (labFieldMartingale S D p q t) μ:=by
    intro t
    have hU:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) Set.univ:=MeasurableSet.univ
    have hJ:Integrable (labFieldAdapted S q t) μ:=by
      apply (labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq 0 t (zero_le _) Set.univ hU).1.congr
      filter_upwards [labFieldAdapted_exactAE S D hS ρ hρ hρ1 p hp q hq] with a ha
      exact (ha t).symm
    have hD:Integrable (labFieldDriftAdapted S D p q t) μ:=by
      apply Integrable.of_bound ((labFieldDriftAdapted_measurable S D p q t).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).aestronglyMeasurable (labFieldRateBound S D p C*(t:ℝ))
      exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labFieldDriftAdapted_bound S D p hp q hq C hC hBq t a
    exact hJ.sub hD
  refine ⟨hAM,hI,?_⟩
  intro s t hst B hB
  have H:=(labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq s t hst B hB).2
  have he:(fun a=>labFieldMartingale S D p q t a-labFieldMartingale S D p q s a)=ᵐ[μ]
    (fun a=>labFieldJumpTotal S D q a s t-∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)):=by
    filter_upwards [labFieldMartingale_exactAE S D hS ρ hρ hρ1 p hp q hq C hC hBq,labFieldJumpTotal_addAE S D hS ρ hρ hρ1 p hp q] with a hm ha
    rw [hm t,hm s]
    let f:=fun v:ℝ=>labFieldRate S D p q (actualLabOccupation S a v.toNNReal)
    have hF(r u:NNReal):IntervalIntegrable f volume (r:ℝ) (u:ℝ):=labActualInterval_integrable S (labFieldRate S D p q) (labFieldRate_measurable S D p q) (labFieldRateBound S D p C) (labFieldRate_bound S D D p hp q hq C hC hBq) a r u
    have HI:=intervalIntegral.integral_add_adjacent_intervals (hF 0 s) (hF s t)
    simp only [NNReal.coe_zero] at HI
    change labFieldJumpTotal S D q a 0 t-(∫v in (0:ℝ)..(t:ℝ),f v)-(labFieldJumpTotal S D q a 0 s-(∫v in (0:ℝ)..(s:ℝ),f v))=labFieldJumpTotal S D q a s t-(∫v in (s:ℝ)..(t:ℝ),f v)
    linarith only [HI,ha 0 s t (zero_le _) hst]
  have h0:(∫a in B,labFieldMartingale S D p q t a-labFieldMartingale S D p q s a∂μ)=0:=by
    rw [integral_congr_ae he.restrict]
    have hJI:Integrable (fun a=>labFieldJumpTotal S D q a s t) μ:=(labFieldJumpTotal_compensation S D hS ρ hρ hρ1 p hp hpos q hq C hC hBq s t hst B hB).1
    have hRI:Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),labFieldRate S D p q (actualLabOccupation S a v.toNNReal)) μ:=by
      let g:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal)=>labFieldRate S D p q (actualLabOccupation S a v)
      have hF:Measurable (Function.uncurry g):=(labFieldRate_measurable S D p q).comp (actualLabOccupation_jointMeasurable S)
      change Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal) μ
      apply Integrable.of_bound (jointlyMeasurable_intervalIntegral g hF s t hst).stronglyMeasurable.aestronglyMeasurable (labFieldRateBound S D p C*|(t:ℝ)-(s:ℝ)|)
      exact Eventually.of_forall fun a=>intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv=>by rw [Real.norm_eq_abs];exact labFieldRate_bound S D D p hp q hq C hC hBq _)
    rw [integral_sub hJI.integrableOn hRI.integrableOn,H,sub_self]
  rw [integral_sub (hI t).integrableOn (hI s).integrableOn] at h0
  exact sub_eq_zero.mp h0
#print axioms labFieldRateRadius_nonneg
#print axioms labFieldRate_support
#print axioms labFieldDriftAdapted_measurable
#print axioms labFieldDriftAdapted_exactAE
#print axioms labFieldDriftAdapted_bound
#print axioms labFieldMartingale_exactAE
#print axioms labFieldMartingale_natural
end
end ASEP1D
