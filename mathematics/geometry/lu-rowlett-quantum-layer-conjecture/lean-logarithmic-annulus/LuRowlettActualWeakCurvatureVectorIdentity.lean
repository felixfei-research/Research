import LuRowlettActualConformalLaplacianGeometry
open Set Filter Metric Real MeasureTheory ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

theorem originalChartTestMemLp (r:ℝ) (hr:0<r) (T:AnnularSmoothTest):
    MemLp (originalChartTest r T) 2 (volume.restrict (r • annulus)):=by
  have hM:MemLp (onComplex T.φ) 2 volume:=T.φL2.comp_measurePreserving Complex.volume_preserving_equiv_real_prod
  let c:=ENNReal.ofReal |(((r⁻¹)^(Module.finrank ℝ ℂ))⁻¹:ℝ)|
  have hmap:Measure.map (fun w:ℂ=>r⁻¹ • w) volume=c • volume:=Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')
  have hMP:MeasurePreserving (fun w:ℂ=>r⁻¹ • w) volume (c • volume):=⟨by fun_prop,hmap⟩
  exact ((hM.smul_measure (by simp [c])).comp_measurePreserving hMP).mono_measure Measure.restrict_le_self

/-- The original-coordinate mean-curvature vector identity is derived from
differentiated conformality, the mixed Hessian equality and normal trace,
together with the defining weak derivatives of the two first derivatives.
In the W²,p conformal chart, the weak Hessian and its almost-everywhere
classical representative are precisely the remaining regularity inputs;
the signed curvature-vector distributional identity is not assumed. -/
theorem actualWeakConformalCurvatureVectorIdentity (X N:Fin 3→ℂ→ℝ) (H v:ℂ→ℝ)
    (r:ℝ) (hr:0<r) (U W:Fin 3→ℂ→ℝ)
    (hU:∀ i,MemLp (U i) 2 (volume.restrict (r • annulus)))
    (hW:∀ i,MemLp (W i) 2 (volume.restrict (r • annulus)))
    (hSecond:∀ᵐ z∂volume.restrict (r • annulus),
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
        ⟪WithLp.toLp 2 (fun i=>N i z),DA 1+DB Complex.I⟫_ℝ=2*H z*Real.exp (2*v z))
    (hWeakX:∀ (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in r • annulus,complexPartial (X i) 1 z*originalChartTestX r T z)=
      -(∫ z in r • annulus,U i z*originalChartTest r T z))
    (hWeakY:∀ (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in r • annulus,complexPartial (X i) Complex.I z*originalChartTestY r T z)=
      -(∫ z in r • annulus,W i z*originalChartTest r T z)):
    ∀ (i:Fin 3) (T:AnnularSmoothTest),
      (∫ z in r • annulus,complexPartial (X i) 1 z*originalChartTestX r T z)+
      (∫ z in r • annulus,complexPartial (X i) Complex.I z*originalChartTestY r T z)=
      (-2)*(∫ z in r • annulus,H z*N i z*originalChartTest r T z*Real.exp (2*v z)) := by
  intro i T
  have hUT:IntegrableOn (fun z=>U i z*originalChartTest r T z) (r • annulus) volume:=(hU i).integrable_mul (originalChartTestMemLp r hr T)
  have hWT:IntegrableOn (fun z=>W i z*originalChartTest r T z) (r • annulus) volume:=(hW i).integrable_mul (originalChartTestMemLp r hr T)
  have hAE:∀ᵐ z∂volume.restrict (r • annulus),U i z+W i z=2*H z*Real.exp (2*v z)*N i z:=by
    filter_upwards [hSecond] with z hz
    obtain ⟨DA,DB,hDA,hDB,hDAt,hDBt,hEq,hCross,hMix,hA0,hB0,hN,hAN,hBN,hTrace⟩:=hz
    have he:=conformalMeanCurvatureVectorAt _ _ DA DB z hDA hDB hEq hCross hMix _ hA0 hB0 hN hAN hBN _ _ hTrace
    have h:=congrArg (fun a:Vector3=>a i) he
    change (DA 1) i+(DB Complex.I) i=2*H z*Real.exp (2*v z)*N i z at h
    rw [hDAt i,hDBt i] at h
    exact h
  rw [hWeakX i T,hWeakY i T,←neg_add,←integral_add hUT hWT,←integral_const_mul]
  -- direct equality with the negative density
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards [hAE] with z hz
  change -(U i z*originalChartTest r T z+W i z*originalChartTest r T z)=_
  rw [←add_mul,hz]
  ring

#print axioms originalChartTestMemLp
#print axioms actualWeakConformalCurvatureVectorIdentity
end
end LuRowlettLogPotential
