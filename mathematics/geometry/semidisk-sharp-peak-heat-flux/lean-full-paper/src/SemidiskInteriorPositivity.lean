import SemidiskInteriorRepresentative
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem radialKernel_pos_of_small {R:ℝ} (hR:0<R) (z:Point) (hz:‖z‖<R/2) : 0<radialKernel R z := by
  have h:‖z.1‖<R/2 ∧ ‖z.2‖<R/2 := by simpa [Prod.norm_def,max_lt_iff] using hz
  have h1:z.1^2<(R/2)^2:=by simpa [Real.norm_eq_abs,sq_abs] using pow_lt_pow_left₀ (h.1) (norm_nonneg _) (by decide : (2:ℕ)≠0)
  have h2:z.2^2<(R/2)^2:=by simpa [Real.norm_eq_abs,sq_abs] using pow_lt_pow_left₀ (h.2) (norm_nonneg _) (by decide : (2:ℕ)≠0)
  apply Real.smoothTransition.pos_of_pos
  have H:(z.1^2+z.2^2)/R^2<1:=(div_lt_one (sq_pos_of_pos hR)).mpr (by nlinarith)
  linarith

theorem interior_zero_neighborhood {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) {x:Point} (hx:x∈Ω) (h0:interiorRep u x=0) :
    ∃ r:ℝ,0<r ∧ ball x r⊆Ω ∧ ∀ y∈ball x r,interiorRep u y=0 := by
  obtain ⟨R,hR,hsmall,hB⟩:=interiorRep_radius ho hx
  have hs:closedBall x (2*R)⊆Ω:=(closedBall_subset_closedBall (by linarith)).trans hB
  have hmean:=interiorRep_local_mean ho hb hn u hu x hR hsmall hs
  rw [h0] at hmean
  have hF:0<radialFactor (groundFrequency Ω) R:=radialFactor_pos (Real.sqrt_nonneg _) hR hsmall
  have hconv:smoothConvolution (radialKernel R) (mass Ω u) x=0 := (div_eq_zero_iff.mp hmean.symm).resolve_right hF.ne'
  let F:Point→ℝ:=fun z=>radialKernel R (x-z)*interiorRep u z
  have hF0:0≤F:=fun z=>mul_nonneg (radialKernel_nonneg _ _) (interiorRep_uniform ho hb hn u hu z).1
  have hAE:F=ᵐ[(volume:Measure Point)] fun z=>radialKernel R (x-z)*mass Ω u z := by
    filter_upwards [interiorRep_ae ho hb hn u hu] with z hz; dsimp [F];rw [hz]
  have hFi:Integrable F := by
    apply Integrable.congr _ hAE.symm
    exact (((reflect_test_smooth (radialKernel_smooth R) x).continuous.memLp_of_hasCompactSupport
      (reflect_test_support (radialKernel_compact hR) x)):MemLp (fun z=>radialKernel R (x-z)) 2 volume).integrable_mul (q:=2) (Lp.memLp (mass Ω u))
  have hI:(∫ z,F z)=0 := by
    rw [integral_congr_ae hAE,←hconv,smoothConvolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    ring
  have hzero:∀ᵐ z ∂(volume:Measure Point),F z=0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hF0) hFi).mp hI
  refine ⟨R/2,by positivity,?_ ,?_⟩
  · exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hB
  · intro y hy
    have hyΩ: y∈Ω := hB (ball_subset_closedBall (show y∈ball x (4*R) from (ball_subset_ball (by linarith)) hy))
    have hyR:‖x-y‖<R/2:=by rw [←dist_eq_norm,dist_comm];exact hy
    have hp:0<radialKernel R (x-y):=radialKernel_pos_of_small hR _ hyR
    by_contra hne
    have hpU:0 < interiorRep u y:=lt_of_le_of_ne (interiorRep_uniform ho hb hn u hu y).1 (Ne.symm hne)
    have hFpos:0<F y:=mul_pos hp hpU
    have hFc:ContinuousOn F Ω := ((radialKernel_smooth R).continuous.comp (continuous_const.sub continuous_id)).continuousOn.mul
      (interiorRep_smooth ho hb hn u hu).continuousOn
    have hcont:ContinuousAt F y := hFc.continuousAt (ho.mem_nhds hyΩ)
    have hN:∀ᶠ z in 𝓝 y,0<F z := hcont.eventually (eventually_gt_nhds hFpos)
    have hB0:∃ ε>0,ball y ε⊆{z|0<F z}:=Metric.mem_nhds_iff.mp hN
    obtain ⟨ε,hε,hs'⟩:=hB0
    have hN0:∀ᵐ z ∂(volume:Measure Point),z∉ball y ε := by
      filter_upwards [hzero] with z hz hz'
      exact (hs' hz').ne' hz
    exact (ne_of_gt (measure_ball_pos volume y hε)) (by simpa using ae_iff.mp hN0)

theorem interiorRep_positive_iff {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (x:Point) :
    0 < interiorRep u x↔x∈Ω := by
  constructor
  · intro H
    by_contra hx
    rw [interiorRep_zero u x hx] at H
    exact (lt_irrefl _ H)
  · intro hx
    by_contra! h
    have h0:interiorRep u x=0:=le_antisymm h (interiorRep_uniform ho hb hn u hu x).1
    let Z: Set Point:={y|y∈Ω ∧ interiorRep u y=0}
    let P: Set Point:={y|y∈Ω ∧ 0 < interiorRep u y}
    have hZ:IsOpen Z:=Metric.isOpen_iff.mpr (by
      intro y hy
      obtain ⟨r,hr,hsub,hz⟩:=interior_zero_neighborhood ho hb hn u hu hy.1 hy.2
      exact ⟨r,hr,fun z hz'=>⟨hsub hz',hz z hz'⟩⟩)
    have hP:IsOpen P:=by
      rw [show P=Ω∩interiorRep u ⁻¹' Ioi 0 from rfl]
      exact (interiorRep_smooth ho hb hn u hu).continuousOn.isOpen_inter_preimage ho isOpen_Ioi
    have hcov:Ω=Z∪P:=by
      ext y;constructor
      · intro hy
        by_cases hz:interiorRep u y=0
        · exact Or.inl ⟨hy,hz⟩
        · exact Or.inr ⟨hy,lt_of_le_of_ne (interiorRep_uniform ho hb hn u hu y).1 (Ne.symm hz)⟩
      · rintro (hy|hy);exact hy.1;exact hy.1
    have hdis:Disjoint Z P:=by rw [Set.disjoint_left];intro y hy hp;have H:0 < interiorRep u y:=hp.2;rw [hy.2] at H;exact (lt_irrefl _ H)
    have hzNon:Z.Nonempty:=⟨x,hx,h0⟩
    have hpNon:P.Nonempty := by
      by_contra he
      have hzero:∀ y,interiorRep u y=0:=by
        intro y
        by_cases hy:y∈Ω
        · have H:y∉P:=fun hp=>he ⟨y,hp⟩
          change ¬(y∈Ω ∧ 0 < interiorRep u y) at H
          exact le_antisymm (le_of_not_gt (fun h=>H ⟨hy,h⟩)) (interiorRep_uniform ho hb hn u hu y).1
        · exact interiorRep_zero u y hy
      have hm:mass Ω u=0 := by
        rw [Lp.eq_zero_iff_ae_eq_zero]
        filter_upwards [interiorRep_ae ho hb hn u hu] with z hz
        exact hz.symm.trans (hzero z)
      have H:=hu.1
      rw [hm,norm_zero] at H
      exact zero_ne_one H
    have H:=hconv.isPreconnected
    have hZsub:Z⊆Ω:=fun y hy=>hy.1
    have hPsub:P⊆Ω:=fun y hy=>hy.1
    obtain ⟨y,hy⟩:=H Z P hZ hP (by rw [←hcov]) (by simpa [inter_eq_right.mpr hZsub] using hzNon) (by simpa [inter_eq_right.mpr hPsub] using hpNon)
    exact (Set.disjoint_left.mp hdis) hy.2.1 hy.2.2

#print axioms interior_zero_neighborhood
#print axioms interiorRep_positive_iff
end SemidiskPhysical
