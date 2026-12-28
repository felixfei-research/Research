import LuRowlettActualTangentPlaneCoordinates
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem physicalCircleCoordinateNorm (r ρ θ:ℝ) (hr:0<r) (hρ:0<ρ):
    ‖r • polarPoint ρ θ‖=r*ρ:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  unfold polarPoint
  rw [Complex.norm_polarCoord_symm,abs_of_pos hρ]

theorem punctureUniformCircleEscape {P:Type*} [MetricSpace P] [ProperSpace P]
    (chart:OpenPartialHomeomorph P ℂ) (o:P)
    (hEscape:Tendsto chart.symm (𝓝[({0}:Set ℂ)ᶜ] 0) (cocompact P)) (M:ℝ):
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ ρ∈annularRadialSet,
      M<dist (chart.symm (originalCirclePoint r.val ρ 0)) o:=by
  have he:=hEscape.eventually (show ∀ᶠ p in cocompact P,p∈(closedBall o M)ᶜ from (isCompact_closedBall o M).compl_mem_cocompact)
  obtain ⟨ε,hε,hU⟩:=Metric.mem_nhdsWithin_iff.mp he
  filter_upwards [positiveRadiusTendsto.eventually_lt_const (show 0<ε/2 by linarith)] with r hr
  intro ρ hρ
  have hp:0<ρ:=zero_lt_one.trans hρ.1
  have hn:‖originalCirclePoint r.val ρ 0‖=r.val*ρ:=physicalCircleCoordinateNorm _ _ _ r.property hp
  have ht:originalCirclePoint r.val ρ 0∈ball (0:ℂ) ε∩({0}:Set ℂ)ᶜ:=by
    constructor
    · rw [mem_ball,dist_zero_right,hn]
      nlinarith [mul_le_mul_of_nonneg_left hρ.2.le r.property.le]
    · change originalCirclePoint r.val ρ 0∉({0}:Set ℂ)
      rw [mem_singleton_iff]
      intro hbad
      rw [hbad,norm_zero] at hn
      exact (mul_pos r.property hp).ne' hn.symm
  exact lt_of_not_ge (hU ht)

theorem punctureUniformCircleChart {P:Type*} [MetricSpace P]
    (chart:OpenPartialHomeomorph P ℂ) (ε:ℝ) (hε:0<ε)
    (hTarget:∀ z:ℂ,0<‖z‖→‖z‖<ε→z∈chart.target):
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ ρ∈annularRadialSet,
      ∀ θ∈Icc (-Real.pi) Real.pi,r.val • polarPoint ρ θ∈chart.target:=by
  filter_upwards [positiveRadiusTendsto.eventually_lt_const (show 0<ε/2 by linarith)] with r hr
  intro ρ hρ θ _
  have hp:0<ρ:=zero_lt_one.trans hρ.1
  rw [show r.val • polarPoint ρ θ=(r.val:ℂ)*polarPoint ρ θ from by rw [Complex.real_smul]]
  apply hTarget
  · rw [←Complex.real_smul,physicalCircleCoordinateNorm _ _ _ r.property hp]
    exact mul_pos r.property hp
  · rw [←Complex.real_smul,physicalCircleCoordinateNorm _ _ _ r.property hp]
    nlinarith [mul_le_mul_of_nonneg_left hρ.2.le r.property.le]

/-- The raw far-out witness is now constructed from the punctured chart's
cocompact escape, asymptotic curvature decay, an actual embedded chart atlas
and the minimizing-geodesic normal derivative relation. Local charts are
shrunk inside the controlled ball; the tangent plane coordinates are
constructed in dimension three. -/
theorem originalFarOutCircleData {P E:Type*} [MetricSpace P] [CompleteSpace P] [LocallyCompactSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hdim:Module.finrank ℝ E=3)
    (hsplit:GeodesicDistanceSplit P) (emb:P→E) (N:P→E)
    (chart:OpenPartialHomeomorph P ℂ) (o:P)
    (μ:SignedMeasure ℂ) (h f v:ℂ→ℝ) (γ:ℝ)
    (hEscape:Tendsto chart.symm (𝓝[({0}:Set ℂ)ᶜ] 0) (cocompact P))
    (ε:ℝ) (hε:0<ε) (hTarget:∀ z:ℂ,0<‖z‖→‖z‖<ε→z∈chart.target)
    (hPunct:∀ z∈chart.target,z≠0)
    (Rend:ℝ) (hEnd:∀ p:P,Rend<dist p o→p∈chart.source)
    (hAd:∀ z∈chart.target,DifferentiableAt ℝ (emb ∘ chart.symm) z)
    (hAc:ContinuousOn (fderiv ℝ (emb ∘ chart.symm)) chart.target)
    (hConf:∀ z∈chart.target,∀ u,‖fderiv ℝ (emb ∘ chart.symm) z u‖=Real.exp (v z)*‖u‖)
    (hLog:∀ z∈chart.target,v z=conformalLogFactor μ h γ z-f z)
    (hUnit:∀ p,‖N p‖=1)
    (κ:P→ℝ) (hDecay:∀ B:ℝ,0<B→∃ R:ℝ,∀ p:P,R<dist p o→κ p≤B)
    (hGeod:∀ b u:P,∃ (path:ℝ→P) (D:ℝ→E),
      path 0=b ∧ path (dist u b)=u ∧
      (∀ t∈Icc (0:ℝ) (dist u b),dist (path t) b≤t) ∧
      (∀ t∈Icc (0:ℝ) (dist u b),HasDerivWithinAt (N ∘ path) (D t) (Icc 0 (dist u b)) t) ∧
      (∀ t∈Icc (0:ℝ) (dist u b),‖D t‖≤κ (path t)))
    (hAtlas:∀ x:P,∃ C:OpenPartialHomeomorph P ℂ,x∈C.source ∧
      (∀ z∈C.target,ContDiffAt ℝ 1 (emb ∘ C.symm) z) ∧
      (∀ z∈C.target,Function.Injective (fderiv ℝ (emb ∘ C.symm) z)) ∧
      (∀ z∈C.target,∀ u,⟪(fderiv ℝ (emb ∘ C.symm) z) u,N (C.symm z)⟫_ℝ=0)):
    ∀ L:ℝ,0≤L→∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ ρ∈annularRadialSet,
      Nonempty (FarOutCircleData (Q:=ℂ) emb chart μ h f v γ r.val ρ L N):=by
  letI:ProperSpace P:=properFromCompleteLocalCompactGeodesic hsplit
  intro L hL
  let B:ℝ:=1/(2*(4*L+2))
  have hB:0<B:=by unfold B;positivity
  have hBsmall:B*(4*L+2)≤1/2:=by
    unfold B
    have he:4*L+2≠0:=by linarith
    have hh:1/(2*(4*L+2))*(4*L+2)=1/2:=by field_simp
    rw [hh]
  obtain ⟨Rc,hK⟩:=hDecay B hB
  filter_upwards [punctureUniformCircleEscape chart o hEscape (max Rend Rc+4*L+3),
    punctureUniformCircleChart chart ε hε hTarget] with r hfar hchart
  intro ρ hρ
  let b:=chart.symm (originalCirclePoint r.val ρ 0)
  have hbase:max Rend Rc+4*L+3<dist b o:=hfar ρ hρ
  have hfarball:∀ p∈closedBall b (4*L+2),Rend<dist p o ∧ Rc<dist p o:=by
    intro p hp
    have hpb:dist p b≤4*L+2:=hp
    have htri:=dist_triangle b p o
    rw [dist_comm b p] at htri
    constructor <;> linarith [le_max_left Rend Rc,le_max_right Rend Rc]
  obtain ⟨I,pr,hpr⟩:=dimensionThreeTangentPlaneCoordinates hdim (N b) (hUnit b)
  refine ⟨⟨hchart ρ hρ,hAd,hAc,?_,?_,B,hB.le,hBsmall,hUnit b,I,pr,hpr,?_,hPunct,?_,?_⟩⟩
  · intro θ hθ u;exact hConf _ (hchart ρ hρ θ hθ) u
  · intro θ hθ
    rw [←Complex.real_smul]
    exact hLog _ (hchart ρ hρ θ ⟨hθ.1.le,hθ.2.le⟩)
  · intro p hp
    exact hEnd _ (hfarball p (closedBall_subset_closedBall (by linarith) hp)).1
  · intro u hu
    obtain ⟨path,D,h0,h1,hDist,hDeriv,hNorm⟩:=hGeod b u
    refine ⟨path,D,h0,h1,hDeriv,?_⟩
    intro t ht
    have hu':dist u b≤4*L+2:=hu
    have hPath:dist (path t) b≤4*L+2:=(hDist t ht).trans (ht.2.trans hu')
    exact (hNorm t ht).trans (hK _ (hfarball _ hPath).2)
  · intro x hx
    obtain ⟨C,hxC,hCA,hCImm,hCTan⟩:=hAtlas x
    let D:=C.restr (ball x (1/2))
    refine ⟨D,?_,?_,?_,?_,?_⟩
    · rw [show D.source=C.source∩interior (ball x (1/2)) from OpenPartialHomeomorph.restr_source _ _,
        isOpen_ball.interior_eq]
      exact ⟨hxC,mem_ball_self (by norm_num)⟩
    · intro p hp
      have hu:p∈ball x (1/2):=by
        rw [show D.source=C.source∩interior (ball x (1/2)) from OpenPartialHomeomorph.restr_source _ _,isOpen_ball.interior_eq] at hp
        exact hp.2
      have hp':dist p x<1/2:=hu
      have hx':dist x b≤4*L+1:=hx
      change dist p b≤4*L+2
      linarith [dist_triangle p x b]
    · intro z hz
      have hzC:z∈C.target:=by rw [show D.target=C.target∩C.symm ⁻¹' interior (ball x (1/2)) from OpenPartialHomeomorph.restr_target _ _] at hz;exact hz.1
      exact hCA z hzC
    · intro z hz
      have hzC:z∈C.target:=by rw [show D.target=C.target∩C.symm ⁻¹' interior (ball x (1/2)) from OpenPartialHomeomorph.restr_target _ _] at hz;exact hz.1
      exact hCImm z hzC
    · intro z hz u
      have hzC:z∈C.target:=by rw [show D.target=C.target∩C.symm ⁻¹' interior (ball x (1/2)) from OpenPartialHomeomorph.restr_target _ _] at hz;exact hz.1
      exact hCTan z hzC u

#print axioms punctureUniformCircleEscape
#print axioms originalFarOutCircleData
end
end LuRowlettLogPotential
