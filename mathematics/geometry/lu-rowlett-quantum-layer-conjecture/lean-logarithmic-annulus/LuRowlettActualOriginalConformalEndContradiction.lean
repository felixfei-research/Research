import LuRowlettActualOriginalCoordinateBinding
open Set Filter Metric Real MeasureTheory ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

/-- Actual weak coordinate Hessian input on an original conformal annulus.
The derivative representatives and mixed equality are the W²,p regularity
and weak derivative facts supplied by the conformal chart. -/
structure OriginalConformalHessianData (X N:Fin 3→ℂ→ℝ) (H v:ℂ→ℝ) (r:ℝ) where
  U : Fin 3→ℂ→ℝ
  W : Fin 3→ℂ→ℝ
  xL2 : ∀ i,MemLp (U i) 2 (volume.restrict (r • annulus))
  yL2 : ∀ i,MemLp (W i) 2 (volume.restrict (r • annulus))
  second : ∀ᵐ z∂volume.restrict (r • annulus),
      ∃ DA DB:ℂ→L[ℝ]Vector3,
        HasFDerivAt (fun z=>actualClassicalGradientVector X 1 z) DA z ∧
        HasFDerivAt (fun z=>actualClassicalGradientVector X Complex.I z) DB z ∧
        (∀ i,(DA 1) i=U i z) ∧ (∀ i,(DB Complex.I) i=W i z) ∧
        ((fun w=>⟪actualClassicalGradientVector X 1 w,actualClassicalGradientVector X 1 w⟫_ℝ)=ᶠ[𝓝 z]
          (fun w=>⟪actualClassicalGradientVector X Complex.I w,actualClassicalGradientVector X Complex.I w⟫_ℝ)) ∧
        ((fun w=>⟪actualClassicalGradientVector X 1 w,actualClassicalGradientVector X Complex.I w⟫_ℝ)=ᶠ[𝓝 z](fun _=>0)) ∧
        DA Complex.I=DB 1 ∧ actualClassicalGradientVector X 1 z≠0 ∧ actualClassicalGradientVector X Complex.I z≠0 ∧
        ‖(WithLp.toLp 2 (fun i=>N i z):Vector3)‖=1 ∧
        ⟪actualClassicalGradientVector X 1 z,WithLp.toLp 2 (fun i=>N i z)⟫_ℝ=0 ∧
        ⟪actualClassicalGradientVector X Complex.I z,WithLp.toLp 2 (fun i=>N i z)⟫_ℝ=0 ∧
        ⟪WithLp.toLp 2 (fun i=>N i z),DA 1+DB Complex.I⟫_ℝ=2*H z*Real.exp (2*v z)
  weakX : ∀ (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in r • annulus,complexPartial (X i) 1 z*originalChartTestX r T z)=
      -(∫ z in r • annulus,U i z*originalChartTest r T z)
  weakY : ∀ (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in r • annulus,complexPartial (X i) Complex.I z*originalChartTestY r T z)=
      -(∫ z in r • annulus,W i z*originalChartTest r T z)

theorem originalConformalHessianDataCurvatureIdentity (X N:Fin 3→ℂ→ℝ) (H v:ℂ→ℝ)
    (r:ℝ) (hr:0<r) (D:OriginalConformalHessianData X N H v r):
    ∀ (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in r • annulus,complexPartial (X i) 1 z*originalChartTestX r T z)+
      (∫ z in r • annulus,complexPartial (X i) Complex.I z*originalChartTestY r T z)=
      (-2)*(∫ z in r • annulus,H z*N i z*originalChartTest r T z*Real.exp (2*v z)):=
  actualWeakConformalCurvatureVectorIdentity X N H v r hr D.U D.W D.xL2 D.yL2 D.second D.weakX D.weakY

/-- Coherent original-end contradiction, rather than a normalized annular
surrogate. A compatible sequence, critical scale, zero-extended C¹ normal
and its measurability, and the weak curvature-vector identity are constructed.
The original conformal compactification/log representation, surface chart
and local normal representation, actual weak-Hessian data, Weingarten frame,
and pullback exterior H¹ inequality are the explicit remaining geometric
and cited inputs. The theorem is not the full original manifold statement. -/
theorem actualOriginalConformalEndContradiction {P:Type*} [MetricSpace P] [CompleteSpace P] [LocallyCompactSpace P]
    (hsplit:GeodesicDistanceSplit P) (emb:P→Vector3) (normal:P→Vector3)
    (hlen:IntrinsicLengthControlled emb) (hEmb:∀ p q,dist (emb p) (emb q)≤dist p q)
    (chart:OpenPartialHomeomorph P ℂ) (o:P)
    (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f v H:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    (hEscape:Tendsto chart.symm (𝓝[({0}:Set ℂ)ᶜ] 0) (cocompact P))
    (ε:ℝ) (hε:0<ε) (hTarget:∀ z:ℂ,0<‖z‖→‖z‖<ε→z∈chart.target)
    (hPunct:∀ z∈chart.target,z≠0)
    (Rend:ℝ) (hEnd:∀ p:P,Rend<dist p o→p∈chart.source)
    (κ:P→ℝ) (hDecay:∀ B:ℝ,0<B→∃ R:ℝ,∀ p:P,R<dist p o→κ p≤B)
    (hGeod:∀ b u:P,∃ (path:ℝ→P) (D:ℝ→Vector3),
      path 0=b ∧ path (dist u b)=u ∧
      (∀ t∈Icc (0:ℝ) (dist u b),dist (path t) b≤t) ∧
      (∀ t∈Icc (0:ℝ) (dist u b),HasDerivWithinAt (normal ∘ path) (D t) (Icc 0 (dist u b)) t) ∧
      (∀ t∈Icc (0:ℝ) (dist u b),‖D t‖≤κ (path t)))
    (hAtlas:∀ x:P,∃ C:OpenPartialHomeomorph P ℂ,x∈C.source ∧
      (∀ z∈C.target,ContDiffAt ℝ 1 (emb ∘ C.symm) z) ∧
      (∀ z∈C.target,Function.Injective (fderiv ℝ (emb ∘ C.symm) z)) ∧
      (∀ z∈C.target,∀ u,⟪(fderiv ℝ (emb ∘ C.symm) z) u,normal (C.symm z)⟫_ℝ=0))
    (X N₀:Fin 3→ℂ→ℝ)
    (hXlink:∀ z∈chart.target,∀ i,X i z=(emb (chart.symm z)) i)
    (hNlink:∀ z∈chart.target,∀ i,N₀ i z=(normal (chart.symm z)) i)
    (hA:∀ z∈chart.target,ContDiffAt ℝ 1 (emb ∘ chart.symm) z)
    (hNormal:∀ z∈chart.target,∃ (X₀:Fin 3→ℂ→ℝ) (φ:ℂ→ℂ) (σ:ℝ),
      ContDiffAt ℝ 1 φ z ∧ (∀ i,ContDiffAt ℝ 2 (X₀ i) (φ z)) ∧
      (∀ α β:ℝ,(∀ i,α*complexPartial (X₀ i) 1 (φ z)+β*complexPartial (X₀ i) Complex.I (φ z)=0)→α=0∧β=0) ∧
      (σ=1∨σ= -1) ∧
      (∀ i,N₀ i=ᶠ[𝓝 z](fun w=>σ*originalUnitNormal X₀ i (φ w))))
    (hLog:∀ z∈chart.target,v z=conformalLogFactor μ h γ z-f z)
    (hConf:∀ z∈chart.target,∀ e,‖fderiv ℝ (emb ∘ chart.symm) z e‖=Real.exp (v z)*‖e‖)
    (hUnit:∀ p:P,‖normal p‖=1)
    (B:ℝ) (hFrame:∀ z∈chart.target,∃ U V:Vector3,∃ b11 b12 b21 b22:ℝ,
      ‖U‖=1 ∧ ‖V‖=1 ∧ ⟪U,V⟫_ℝ=0 ∧
      actualClassicalGradientVector N₀ 1 z=Real.exp (v z) • (b11 • U+b12 • V) ∧
      actualClassicalGradientVector N₀ Complex.I z=Real.exp (v z) • (b21 • U+b22 • V) ∧
      b11^2+b12^2+b21^2+b22^2≤B^2)
    (hHessian:∀ (r:ℝ), 0 < r → r • closedAnnulus⊆chart.target →
      Nonempty (OriginalConformalHessianData X (surfaceNormalZeroExtension chart.target N₀) H v r))
    (ω:ℕ→ℝ) (hω:Tendsto ω atTop (𝓝 0)) (hω0:∀ k,0≤ω k)
    (hexterior:∀ (k:ℕ) (r:ℝ),0<r→ r • closedAnnulus⊆chart.target→
      (∀ z∈r • closedAnnulus,(k:ℝ)<dist (chart.symm z) o)→
      ∀ S:AnnularSmoothTest,|chartSignedFunctional H v r S|≤ω k*Real.sqrt (chartH1Energy v r S)):
    False:=by
  letI:ProperSpace P:=properFromCompleteLocalCompactGeodesic hsplit
  have hAd:∀ z∈chart.target,DifferentiableAt ℝ (emb ∘ chart.symm) z:=fun z hz=>(hA z hz).differentiableAt (by norm_num)
  have hAc:ContinuousOn (fderiv ℝ (emb ∘ chart.symm)) chart.target:=fun z hz=>
    ((hA z hz).fderiv_right (show (0:WithTop ℕ∞)+1≤1 by norm_num)).continuousAt.continuousWithinAt
  have hFar:=originalFarOutCircleData (show Module.finrank ℝ Vector3=3 by rw [finrank_euclideanSpace];decide)
    hsplit emb normal chart o μ h f v γ hEscape ε hε hTarget hPunct Rend hEnd hAd hAc hConf hLog hUnit κ hDecay hGeod hAtlas
  obtain ⟨rad,hrad,hChart,hOutside⟩:=actualExteriorAnnulusSequence chart o hEscape ε hε hTarget
  let N:=surfaceNormalZeroExtension chart.target N₀
  have hNReg:=actualConformalNormalZeroExtensionRegular chart.target chart.open_target N₀ hNormal
  have hX:∀ z∈chart.target,∀ i,ContDiffAt ℝ 1 (X i) z:=fun z hz=>chartCoordinateC1Binding (emb ∘ chart.symm) X chart.target chart.open_target z hz (hA z hz) hXlink
  have hMet:=fun z hz=>actualCoordinateConformalMetricBinding (emb ∘ chart.symm) X chart.target chart.open_target z hz ((hA z hz).differentiableAt (by norm_num)) hXlink (v z) (hConf z hz)
  have hXm:=fun k i=>c1NormalRegularOnClosedAnnuli (X i) chart.target (fun z hz=>hX z hz i) (rad k).val (hChart k)
  have hNm:=fun k i=>c1NormalRegularOnClosedAnnuli (N i) chart.target (hNReg i).2.1 (rad k).val (hChart k)
  have hN₀eq:∀ z∈chart.target,∀ i,N i z=N₀ i z:=fun z hz i=>indicator_of_mem hz _
  have hN₀deq:∀ z∈chart.target,∀ i,fderiv ℝ (N i) z=fderiv ℝ (N₀ i) z:=by
    intro z hz i
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [show ∀ᶠ w in 𝓝 z,w∈chart.target from chart.open_target.mem_nhds hz] with w hw
    exact hN₀eq w hw i
  have hV:∀ e z,z∈chart.target→actualClassicalGradientVector N e z=actualClassicalGradientVector N₀ e z:=by
    intro e z hz
    unfold actualClassicalGradientVector
    congr 1
    funext i
    unfold complexPartial
    rw [hN₀deq z hz i]
  have hPull:∀ k,∀ᵐ w∂annulusMeasure,(rad k).val • w∈chart.target:=by
    intro k
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
    exact hChart k (smul_mem_smul_set (annulusSubsetClosedAnnulus hw))
  apply actualOriginalChartContradiction (P:=P) (Q:=ℂ) μ h0 R hμ h f v H hm hc fm fc hf0 γ hlo hhi
    _ rad hrad X N
    (fun k i=>(hXm k i).1) (fun k i=>(hXm k i).2.1) (fun k i=>(hXm k i).2.2)
    (fun k i=>(hNm k i).1) (fun k i=>(hNm k i).2.1) (fun k i=>(hNm k i).2.2)
    _ _ _ _ _ _ _ _ B _ (-2) ω hω hω0 _ _
  · intro _ L hL
    filter_upwards [hFar L hL] with r hr
    intro ρ hρ hLen
    obtain ⟨G⟩:=hr ρ hρ
    exact farOutCircleDataEssentialGeometry emb hlen hEmb chart μ h f v γ r.val ρ L r.property (zero_lt_one.trans hρ.1) hL normal G hLen
  · intro k i
    exact (hNReg i).1.comp (continuous_const.smul continuous_id).measurable
  · intro k i
    exact ((ContinuousLinearMap.apply ℝ ℝ (1:ℂ)).measurable).comp (measurable_fderiv ℝ _)
  · intro k i
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).measurable).comp (measurable_fderiv ℝ _)
  · intro k
    filter_upwards [hPull k] with w hw
    rw [←Complex.real_smul]
    exact hLog _ hw
  · exact fun k=>(hPull k).mono (fun w hw=> (hMet _ hw).1)
  · exact fun k=>(hPull k).mono (fun w hw=> (hMet _ hw).2.1)
  · exact fun k=>(hPull k).mono (fun w hw=> (hMet _ hw).2.2)
  · intro k
    filter_upwards [hPull k] with w hw
    have he:(fun i=>N i ((rad k).val • w))=fun i=>N₀ i ((rad k).val • w):=funext (fun i=>hN₀eq _ hw i)
    rw [he]
    have hN_eq:(WithLp.toLp 2 (fun i=>N₀ i ((rad k).val • w)):Vector3)=normal (chart.symm ((rad k).val • w)):=by
      rw [←WithLp.toLp_ofLp 2 (normal (chart.symm ((rad k).val • w)))]
      congr 1
      funext i
      exact hNlink _ hw i
    rw [hN_eq]
    exact hUnit _
  · intro k
    filter_upwards [hPull k] with w hw
    rw [hV 1 _ hw,hV Complex.I _ hw]
    exact hFrame _ hw
  · intro k i T
    obtain ⟨D⟩:=hHessian (rad k).val (rad k).property (hChart k)
    exact originalConformalHessianDataCurvatureIdentity X N H v (rad k).val (rad k).property D i T
  · intro k S
    exact hexterior k (rad k).val (rad k).property (hChart k) (hOutside k) S

#print axioms originalConformalHessianDataCurvatureIdentity
#print axioms actualOriginalConformalEndContradiction
end
end LuRowlettLogPotential
