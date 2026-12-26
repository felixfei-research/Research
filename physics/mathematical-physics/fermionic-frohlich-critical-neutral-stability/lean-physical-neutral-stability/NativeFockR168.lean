import NativeFockR167
noncomputable section
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable (X:Type*)[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable (V:Type*)[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure][μ.Regular]

def physicalPartialReflection (z:X×V):X×V:=(z.1,-z.2)

theorem physical_partial_reflection_preserving:
    MeasurePreserving (physicalPartialReflection X V) (μ.prod volume) (μ.prod volume):=
  (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume:Measure V))

def physicalPartialReflectionLp:JointComplexL2 X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ:=
  Lp.compMeasurePreservingₗᵢ ℂ (physicalPartialReflection X V) (physical_partial_reflection_preserving X V μ)

def physicalPartialInverseIsometry:JointComplexL2 X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ:=
  (physicalPartialReflectionLp X V μ).comp (physicalPartialLpIsometry X V μ)

theorem physical_partial_inverse_compact_ae (g:physicalCompactSchwartz X V):
    physicalPartialInverseIsometry X V μ (physicalCompactToLp X V μ g)=ᵐ[μ.prod (volume:Measure V)]
      (fun z=>physicalPartialFourier g.1 (z.1,-z.2)):=by
  let U:=physicalPartialLpIsometry X V μ
  let G:=physicalCompactToLp X V μ g
  let R:=physicalPartialReflection X V
  have h0:=physical_partial_Lp_isometry_compact_ae X V μ g
  have h1:∀ᵐ z ∂μ.prod (volume:Measure V),U G (R z)=physicalPartialFourier g.1 (R z):=
    (physical_partial_reflection_preserving X V μ).quasiMeasurePreserving.ae_eq_comp h0
  filter_upwards [h1,Lp.coeFn_compMeasurePreserving (U G) (physical_partial_reflection_preserving X V μ)] with z hz hR
  change physicalPartialReflectionLp X V μ (U G) z=physicalPartialFourier g.1 (R z)
  change physicalPartialReflectionLp X V μ (U G) z=U G (R z) at hR
  rw [hR,hz]

theorem physical_partial_pairing_slice (f g:physicalCompactSchwartz X V)(x:X):
    (∫y:V,physicalPartialFourier f.1 (x,y)*starRingEnd ℂ (g.1 (x,y)))=
      (∫y:V,f.1 (x,y)*starRingEnd ℂ (physicalPartialFourier g.1 (x,-y))) :=by
  obtain ⟨F,hF⟩:=physical_partial_slice_schwartz (f.1:X×V→ℂ) (f.1.smooth ⊤) f.2 x
  obtain ⟨G,hG⟩:=physical_partial_slice_schwartz (g.1:X×V→ℂ) (g.1.smooth ⊤) g.2 x
  have hf:(fun y:V=>f.1 (x,y))=(F:V→ℂ):=funext (fun y=>(hF y).symm)
  have hg:(fun y:V=>g.1 (x,y))=(G:V→ℂ):=funext (fun y=>(hG y).symm)
  have hC:Integrable (fun y:V=>starRingEnd ℂ (G y)) volume:=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp G.integrable
  have H:=physical_fourier_pairing (F:V→ℂ) (fun y=>starRingEnd ℂ (G y)) F.integrable hC
  simp_rw [physical_fourier_conjugate _ G.integrable,Real.fourierIntegralInv_eq_fourierIntegral_neg] at H
  unfold physicalPartialFourier
  simp_rw [hf,hg,←hF,←hG]
  exact H

theorem physical_partial_compact_adjoint (f g:physicalCompactSchwartz X V):
    inner ℂ (physicalCompactToLp X V μ g) (physicalPartialLpIsometry X V μ (physicalCompactToLp X V μ f))=
      inner ℂ (physicalPartialInverseIsometry X V μ (physicalCompactToLp X V μ g)) (physicalCompactToLp X V μ f):=by
  let F:=physicalCompactToLp X V μ f
  let G:=physicalCompactToLp X V μ g
  let U:=physicalPartialLpIsometry X V μ
  let W:=physicalPartialInverseIsometry X V μ
  let ν:=μ.prod (volume:Measure V)
  have hF:F=ᵐ[ν]f.1:=f.1.coeFn_toLp 2 ν
  have hG:G=ᵐ[ν]g.1:=g.1.coeFn_toLp 2 ν
  have hUF:U F=ᵐ[ν]physicalPartialFourier f.1:=physical_partial_Lp_isometry_compact_ae X V μ f
  have hWG:W G=ᵐ[ν](fun z=>physicalPartialFourier g.1 (z.1,-z.2)):=physical_partial_inverse_compact_ae X V μ g
  have h1:(fun z=>inner ℂ (G z) (U F z))=ᵐ[ν](fun z=>physicalPartialFourier f.1 z*starRingEnd ℂ (g.1 z)):=by
    filter_upwards [hG,hUF] with z hz hU
    simp only [RCLike.inner_apply,hz,hU]
  have h2:(fun z=>inner ℂ (W G z) (F z))=ᵐ[ν](fun z=>f.1 z*starRingEnd ℂ (physicalPartialFourier g.1 (z.1,-z.2))):=by
    filter_upwards [hWG,hF] with z hz hU
    simp only [RCLike.inner_apply,hz,hU]
  have hi1:Integrable (fun z=>physicalPartialFourier f.1 z*starRingEnd ℂ (g.1 z)) ν:=
    (L2.integrable_inner G (U F)).congr h1
  have hi2:Integrable (fun z=>f.1 z*starRingEnd ℂ (physicalPartialFourier g.1 (z.1,-z.2))) ν:=
    (L2.integrable_inner (W G) F).congr h2
  change inner ℂ G (U F)=inner ℂ (W G) F
  rw [L2.inner_def,L2.inner_def,integral_congr_ae h1,integral_congr_ae h2,integral_prod _ hi1,integral_prod _ hi2]
  exact congrArg (fun H:X→ℂ=>∫x,H x ∂μ) (funext (physical_partial_pairing_slice X V f g))

theorem physical_partial_full_adjoint (x y:JointComplexL2 X V μ):
    inner ℂ y (physicalPartialLpIsometry X V μ x)=inner ℂ (physicalPartialInverseIsometry X V μ y) x:=by
  refine (physical_compact_toLp_dense X V μ).induction_on₂ ?_ ?_ x y
  · exact isClosed_eq (continuous_snd.inner ((physicalPartialLpIsometry X V μ).continuous.comp continuous_fst))
      (((physicalPartialInverseIsometry X V μ).continuous.comp continuous_snd).inner continuous_fst)
  · exact physical_partial_compact_adjoint X V μ

theorem physical_partial_right_inverse (y:JointComplexL2 X V μ):
    physicalPartialLpIsometry X V μ (physicalPartialInverseIsometry X V μ y)=y:=by
  let U:=physicalPartialLpIsometry X V μ
  let W:=physicalPartialInverseIsometry X V μ
  have H:inner ℂ y (U (W y))=inner ℂ (W y) (W y):=physical_partial_full_adjoint X V μ (W y) y
  rw [inner_self_eq_norm_sq_to_K,W.norm_map] at H
  have h:‖y-U (W y)‖^2=0:=by
    rw [@norm_sub_sq ℂ, H, U.norm_map,W.norm_map]
    change ‖y‖^2 - 2 * ((↑‖y‖:ℂ)^2).re + ‖y‖^2 = 0
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))).symm

theorem physical_partial_Lp_surjective:Function.Surjective (physicalPartialLpIsometry X V μ):=
  fun y=>⟨physicalPartialInverseIsometry X V μ y,physical_partial_right_inverse X V μ y⟩

/-- The actual partial Fourier integral on the second factor extends to a
surjective complex-linear isometry on the complete joint L² space. -/
def physicalPartialLpUnitary:JointComplexL2 X V μ≃ₗᵢ[ℂ]JointComplexL2 X V μ:=
  LinearIsometryEquiv.ofSurjective (physicalPartialLpIsometry X V μ) (physical_partial_Lp_surjective X V μ)

theorem physical_partial_Lp_unitary_compact_ae (f:physicalCompactSchwartz X V):
    physicalPartialLpUnitary X V μ (physicalCompactToLp X V μ f)=ᵐ[μ.prod (volume:Measure V)]
      physicalPartialFourier f.1:=physical_partial_Lp_isometry_compact_ae X V μ f

end NeutralFrohlichFock
