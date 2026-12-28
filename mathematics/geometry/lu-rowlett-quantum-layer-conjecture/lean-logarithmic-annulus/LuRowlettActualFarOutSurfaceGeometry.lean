import LuRowlettActualCoordinateCircleLoop
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem normalProjectionNonexpansive {E Q:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (n:E) (hn:‖n‖=1)
    (I:Q→ₗᵢ[ℝ]E) (pr:E→L[ℝ]Q)
    (hpr:∀ v,I (pr v)=normalProjectionCLM n v):
    ∀ v,‖pr v‖≤‖v‖:=by
  intro v
  have he:=normalProjectionSquare n v hn
  rw [←normalProjectionCLM_apply,←hpr v,I.norm_map] at he
  nlinarith [norm_nonneg (pr v),norm_nonneg v,sq_nonneg ⟪v,n⟫_ℝ]

theorem farOutNormalCloseness {P E:Type*} [MetricSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N:P→E) (b:P) (L B:ℝ) (hB:0≤B) (hsmall:B*(4*L+2)≤1/2)
    (hGeod:∀ u∈closedBall b (4*L+2),∃ (path:ℝ→P) (D:ℝ→E),
      path 0=b ∧ path (dist u b)=u ∧
      (∀ t∈Icc (0:ℝ) (dist u b),HasDerivWithinAt (N ∘ path) (D t) (Icc 0 (dist u b)) t) ∧
      (∀ t∈Icc (0:ℝ) (dist u b),‖D t‖≤B)):
    ∀ u∈closedBall b (4*L+2),‖N b-N u‖≤1/2:=by
  intro u hu
  obtain ⟨path,D,h0,h1,hD,hNorm⟩:=hGeod u hu
  have h:=normalVariationAlongSegment (N ∘ path) D (dist u b) B dist_nonneg hD hNorm
  change ‖N (path (dist u b))-N (path 0)‖≤_ at h
  rw [h0,h1,norm_sub_rev] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hu hB).trans hsmall)

/-- Far-out essential loop geometry from the actual chart circle, original
intrinsic length property, properness and the normal derivative bound along
intrinsic minimizing geodesics. The actual pointwise inverses and winding
obstruction are constructed. Remaining inputs are the geometric realization
of conformal compactification and ordinary embedded-surface chart, length,
geodesic and curvature facts. -/
theorem farOutCircleGeometry {P E Q:Type*} [MetricSpace P] [ProperSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [CompleteSpace Q]
    (emb:P→E) (hlen:IntrinsicLengthControlled emb)
    (hEmb:∀ p q,dist (emb p) (emb q)≤dist p q)
    (chart:OpenPartialHomeomorph P ℂ)
    (μ:SignedMeasure ℂ) (h f v:ℂ→ℝ) (γ r ρ:ℝ) (hr:0<r) (hρ:0<ρ)
    (hChart:∀ θ∈Icc (-Real.pi) Real.pi,r • polarPoint ρ θ∈chart.target)
    (hAd:∀ z∈chart.target,DifferentiableAt ℝ (emb ∘ chart.symm) z)
    (hAc:ContinuousOn (fderiv ℝ (emb ∘ chart.symm)) chart.target)
    (hConf:∀ θ∈Icc (-Real.pi) Real.pi,∀ u,‖fderiv ℝ (emb ∘ chart.symm) (r • polarPoint ρ θ) u‖=
        Real.exp (v (r • polarPoint ρ θ))*‖u‖)
    (hv:∀ θ∈Ioo (-Real.pi) Real.pi,v (r • polarPoint ρ θ)=
      conformalLogFactor μ h γ ((r:ℂ)*polarPoint ρ θ)-f ((r:ℂ)*polarPoint ρ θ))
    (L:ℝ) (hL:0≤L) (hLen:physicalCircleLength μ h f γ r ρ≤ENNReal.ofReal L)
    (N:P→E) (B:ℝ) (hB:0≤B) (hsmall:B*(4*L+2)≤1/2)
    (b:P) (hb:b=chart.symm (originalCirclePoint r ρ 0))
    (hunit:‖N b‖=1)
    (I:Q→ₗᵢ[ℝ]E) (pr:E→L[ℝ]Q) (hpr:∀ w,I (pr w)=normalProjectionCLM (N b) w)
    (hEnd:closedBall b (2*L)⊆chart.source)
    (hPunct:∀ z∈chart.target,z≠0)
    (hGeod:∀ u∈closedBall b (4*L+2),∃ (path:ℝ→P) (D:ℝ→E),
      path 0=b ∧ path (dist u b)=u ∧
      (∀ t∈Icc (0:ℝ) (dist u b),HasDerivWithinAt (N ∘ path) (D t) (Icc 0 (dist u b)) t) ∧
      (∀ t∈Icc (0:ℝ) (dist u b),‖D t‖≤B))
    (hLocal:∀ x∈closedBall b (4*L+1),∃ C:OpenPartialHomeomorph P Q,
      x∈C.source ∧ C.source⊆closedBall b (4*L+2) ∧
      (∀ z∈C.target,ContDiffAt ℝ 1 (emb ∘ C.symm) z) ∧
      (∀ z∈C.target,Function.Injective (fderiv ℝ (emb ∘ C.symm) z)) ∧
      (∀ z∈C.target,∀ v,⟪(fderiv ℝ (emb ∘ C.symm) z) v,N (C.symm z)⟫_ℝ=0)):
    Nonempty (EssentialCircleGeometry P Q L):=by
  obtain ⟨loop,param,hlc,hlip,hl0,hl1,hpc,hpU,hp0,hp1,hCircle⟩:=actualCoordinateCircleLoop emb hlen chart μ h f v γ r ρ hr hρ
    hChart hAd hAc hConf hv L hL hLen
  change loop 0=chart.symm (originalCirclePoint r ρ 0) at hl0
  change loop 1=chart.symm (originalCirclePoint r ρ 0) at hl1
  rw [←hb] at hl0 hl1
  let F:=pr ∘ emb
  have hF:∀ p q,dist (F p) (F q)≤dist p q:=by
    intro p q
    unfold F
    rw [Function.comp_apply,Function.comp_apply,dist_eq_norm,←map_sub]
    exact (normalProjectionNonexpansive (N b) hunit I pr hpr _).trans (by rw [←dist_eq_norm];exact hEmb p q)
  have hFc:Continuous F:=by
    apply LipschitzWith.continuous (K:=1)
    rw [lipschitzWith_iff_dist_le_mul]
    simpa using hF
  have hClose:=farOutNormalCloseness N b L B hB hsmall hGeod
  have hInv:∀ x∈closedBall b (4*L+1),Nonempty (PointInverseChart F x):=by
    intro x hx
    obtain ⟨C,hxC,hCball,hCA,hCImm,hCTan⟩:=hLocal x hx
    apply intrinsicProjectionPointInverseChart emb hlen F I N (N b) hunit C x hxC
    · intro z hz;exact (hCA z hz).differentiableAt (by norm_num)
    · intro z hz
      exact pr.contDiff.contDiffAt.comp z (hCA z hz)
    · exact hCImm
    · exact hCTan
    · intro z hz;exact hClose _ (hCball (C.map_target hz))
    · intro z hz;exact (hpr _).symm
  have hEssential:essentialInBall b (2*L) loop:=by
    apply essentialCircleFromPuncturedCoordinate b L (r*ρ) (mul_pos hr hρ) loop (fun p=>-chart p)
      ((chart.continuousOn.mono hEnd).neg) _ _ param hpc hpU hp0 hp1 hCircle
    · intro p hp;exact neg_ne_zero.mpr (hPunct _ (chart.map_source (hEnd hp)))
    · have he:=hCircle 0 (by norm_num)
      rw [hp0,hl0,show unitWindingCircle 0=1 by simp [unitWindingCircle],mul_one] at he
      exact he
  exact ⟨⟨b,loop,F,hlip,hl0,hl1,(fun t _ u _=>hF (loop t) (loop u)),hFc,hFc.comp hlc,
    isCompact_closedBall b _,hInv,hEssential⟩⟩

#print axioms normalProjectionNonexpansive
#print axioms farOutNormalCloseness
#print axioms farOutCircleGeometry
end
end LuRowlettLogPotential
