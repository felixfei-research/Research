import RobinPlanarInteriorRep
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology ContDiff
namespace RobinFull
open SemidiskPhysical
set_option maxHeartbeats 2000000

theorem planar_mass_lp_inj_zero (K : Region 2) (u : H1 K)
    (h : planarMassLp K u=0) : u=0 := by
  have H := planar_mass_lp_ae K u
  rw [h] at H
  have h0 : planarZeroMass K u=ᵐ[volume](0:(ℝ×ℝ)→ℝ) := H.symm.trans (Lp.coeFn_zero _ _ _)
  have h1 := robin_plane_volumePreserving.quasiMeasurePreserving.ae h0
  have h2 : K.carrier.indicator (fun z=>H1Mass K u z)=ᵐ[volume] (0:Point 2→ℝ) := by
    filter_upwards [h1] with z hz
    simpa [planarZeroMass,ContinuousLinearEquiv.symm_apply_apply] using hz
  apply actual_H1_mass_zero K
  change H1Mass K u=0
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_restrict_of_ae h2,ae_restrict_mem K.open_carrier.measurableSet] with z hz hZ
  rwa [indicator_of_mem hZ] at hz

theorem robin_radial_kernel_positive {R : ℝ} (hR : 0<R) (z : ℝ×ℝ) (hz : ‖z‖<R/2) :
    0<radialKernel R z := by
  have h:‖z.1‖<R/2 ∧ ‖z.2‖<R/2 := by simpa [Prod.norm_def,max_lt_iff] using hz
  have h1:z.1^2<(R/2)^2:=by simpa [Real.norm_eq_abs,sq_abs] using pow_lt_pow_left₀ (h.1) (norm_nonneg _) (by decide : (2:ℕ)≠0)
  have h2:z.2^2<(R/2)^2:=by simpa [Real.norm_eq_abs,sq_abs] using pow_lt_pow_left₀ (h.2) (norm_nonneg _) (by decide : (2:ℕ)≠0)
  apply Real.smoothTransition.pos_of_pos
  have H:(z.1^2+z.2^2)/R^2<1:=(div_lt_one (sq_pos_of_pos hR)).mpr (by nlinarith)
  linarith

theorem robin_rep_zero_neighborhood (K : CenteredRegion 2) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) (hlam : 0≤lam)
    (hpos : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region u z)
    {x : ℝ×ℝ} (hx : x∈planarRegion K.region) (h0 : robinInteriorRep K u x=0) :
    ∃ r : ℝ,0<r ∧ ball x r⊆planarRegion K.region ∧ ∀ y∈ball x r,robinInteriorRep K u y=0 := by
  obtain ⟨R,hR,hsmall,hB⟩:=robin_rep_radius K hx lam
  have hs:closedBall x (2*R)⊆planarRegion K.region:=(closedBall_subset_closedBall (by linarith)).trans hB
  have hmean:=robin_interior_rep_mean K hu hlam x hR hsmall hs
  rw [h0] at hmean
  have hF:0<radialFactor (Real.sqrt lam) R:=radialFactor_pos (Real.sqrt_nonneg _) hR hsmall
  have hconv:smoothConvolution (radialKernel R) (planarMassLp K.region u) x=0 :=
    (div_eq_zero_iff.mp hmean.symm).resolve_right hF.ne'
  let F : (ℝ×ℝ)→ℝ:=fun z=>radialKernel R (x-z)*robinInteriorRep K u z
  have hF0:0≤F:=fun z=>mul_nonneg (radialKernel_nonneg _ _) (robin_rep_nonnegative K hu hlam hpos z)
  have hAE:F=ᵐ[(volume:Measure (ℝ×ℝ))] fun z=>radialKernel R (x-z)*planarMassLp K.region u z := by
    filter_upwards [robin_rep_ae K hu hlam] with z hz; dsimp [F];rw [hz]
  have hFi:Integrable F := by
    apply Integrable.congr _ hAE.symm
    exact (((reflect_test_smooth (radialKernel_smooth R) x).continuous.memLp_of_hasCompactSupport
      (reflect_test_support (radialKernel_compact hR) x)):MemLp (fun z=>radialKernel R (x-z)) 2 volume).integrable_mul (q:=2)
      (Lp.memLp (planarMassLp K.region u))
  have hI:(∫ z,F z)=0 := by
    rw [integral_congr_ae hAE,←hconv,smoothConvolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have hzero:∀ᵐ z ∂(volume:Measure (ℝ×ℝ)),F z=0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hF0) hFi).mp hI
  refine ⟨R/2,by positivity,?_ ,?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hB
  · intro y hy
    have hyΩ: y∈planarRegion K.region := hB (ball_subset_closedBall (show y∈ball x (4*R) from (ball_subset_ball (by linarith)) hy))
    have hyR:‖x-y‖<R/2:=by rw [←dist_eq_norm,dist_comm];exact hy
    have hp:0<radialKernel R (x-y):=robin_radial_kernel_positive hR _ hyR
    by_contra hne
    have hpU:0 < robinInteriorRep K u y:=lt_of_le_of_ne (robin_rep_nonnegative K hu hlam hpos y) (Ne.symm hne)
    have hFpos:0<F y:=mul_pos hp hpU
    have hFc:ContinuousOn F (planarRegion K.region) :=
      ((radialKernel_smooth R).continuous.comp (continuous_const.sub continuous_id)).continuousOn.mul
      (robin_rep_smooth K hu hlam).continuousOn
    have hcont:ContinuousAt F y := hFc.continuousAt ((planar_region_open K.region).mem_nhds hyΩ)
    have hN:∀ᶠ z in 𝓝 y,0<F z := hcont.eventually (eventually_gt_nhds hFpos)
    obtain ⟨ε,hε,hs'⟩:=Metric.mem_nhds_iff.mp hN
    have hN0:∀ᵐ z ∂(volume:Measure (ℝ×ℝ)),z∉ball y ε := by
      filter_upwards [hzero] with z hz hz'
      exact (hs' hz').ne' hz
    exact (ne_of_gt (measure_ball_pos volume y hε)) (by simpa using ae_iff.mp hN0)

theorem robin_planar_positive (K : CenteredRegion 2) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) (hlam : 0≤lam) (hU : u≠0)
    (hpos : ∀ᵐ z ∂BulkMeasure K.region.carrier,0≤H1Mass K.region u z)
    (x : ℝ×ℝ) (hx : x∈planarRegion K.region) :
    0<robinInteriorRep K u x := by
  by_contra! h
  have h0:robinInteriorRep K u x=0:=le_antisymm h (robin_rep_nonnegative K hu hlam hpos x)
  let Ω:=planarRegion K.region
  let Z: Set (ℝ×ℝ):={y|y∈Ω ∧ robinInteriorRep K u y=0}
  let P: Set (ℝ×ℝ):={y|y∈Ω ∧ 0<robinInteriorRep K u y}
  have hZ:IsOpen Z:=Metric.isOpen_iff.mpr (by
    intro y hy
    obtain ⟨r,hr,hsub,hz⟩:=robin_rep_zero_neighborhood K hu hlam hpos hy.1 hy.2
    exact ⟨r,hr,fun z hz'=>⟨hsub hz',hz z hz'⟩⟩)
  have hP:IsOpen P:=by
    rw [show P=Ω∩robinInteriorRep K u ⁻¹' Ioi 0 from rfl]
    exact (robin_rep_smooth K hu hlam).continuousOn.isOpen_inter_preimage (planar_region_open K.region) isOpen_Ioi
  have hcov:Ω=Z∪P:=by
    ext y;constructor
    · intro hy
      by_cases hz:robinInteriorRep K u y=0
      · exact Or.inl ⟨hy,hz⟩
      · exact Or.inr ⟨hy,lt_of_le_of_ne (robin_rep_nonnegative K hu hlam hpos y) (Ne.symm hz)⟩
    · rintro (hy|hy);exact hy.1;exact hy.1
  have hdis:Disjoint Z P:=by rw [Set.disjoint_left];intro y hy hp;have H:0 < robinInteriorRep K u y:=hp.2;rw [hy.2] at H;exact (lt_irrefl _ H)
  have hzNon:Z.Nonempty:=⟨x,hx,h0⟩
  have hpNon:P.Nonempty := by
    by_contra he
    have hzero:∀ y,robinInteriorRep K u y=0:=by
      intro y
      by_cases hy:y∈Ω
      · have H:y∉P:=fun hp=>he ⟨y,hp⟩
        change ¬(y∈Ω ∧ 0 < robinInteriorRep K u y) at H
        exact le_antisymm (le_of_not_gt (fun h=>H ⟨hy,h⟩)) (robin_rep_nonnegative K hu hlam hpos y)
      · exact robin_interior_rep_zero K u y hy
    have hm:planarMassLp K.region u=0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [robin_rep_ae K hu hlam] with z hz
      exact hz.symm.trans (hzero z)
    exact hU (planar_mass_lp_inj_zero K.region u hm)
  have hConv : Convex ℝ Ω := K.region.convex.linear_preimage robinPlaneCLE.symm.toLinearMap
  have H:=hConv.isPreconnected
  have hZsub:Z⊆Ω:=fun y hy=>hy.1
  have hPsub:P⊆Ω:=fun y hy=>hy.1
  obtain ⟨y,hy⟩:=H Z P hZ hP (by rw [←hcov]) (by simpa [inter_eq_right.mpr hZsub] using hzNon)
    (by simpa [inter_eq_right.mpr hPsub] using hpNon)
  exact (Set.disjoint_left.mp hdis) hy.2.1 hy.2.2

#print axioms planar_mass_lp_inj_zero
#print axioms robin_planar_positive
end RobinFull
