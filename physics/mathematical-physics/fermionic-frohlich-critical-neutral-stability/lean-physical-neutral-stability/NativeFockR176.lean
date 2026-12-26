import NativeFockR173
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure][μ.Regular]
local instance :Measure.IsAddHaarMeasure (μ.prod (volume:Measure V)):=Measure.prod.instIsAddHaarMeasure _ _

def physicalJointTranslate (v:X)(z:X×V):X×V:=z+(v,0)

theorem physical_joint_translate_preserving (v:X):
    MeasurePreserving (physicalJointTranslate (V:=V) v) (μ.prod volume) (μ.prod volume):=
  (MeasurePreserving.id (μ.prod volume)).add_right (μ.prod volume) (v,0)

def physicalCompactTranslate (v:X)(f:physicalCompactSchwartz X V):physicalCompactSchwartz X V:=by
  let g:=fun z:X×V=>f.1 (physicalJointTranslate v z)
  have hS:HasCompactSupport g:=f.2.comp_homeomorph (Homeomorph.addRight (v,0))
  have hD:ContDiff ℝ (↑(⊤:ENat):WithTop ENat) g:=
    (f.1.smooth ⊤).comp (contDiff_id.add contDiff_const)
  exact ⟨hS.toSchwartzMap hD,hS⟩

theorem physical_compact_translate_apply (v:X)(f:physicalCompactSchwartz X V)(z:X×V):
    (physicalCompactTranslate v f).1 z=f.1 (physicalJointTranslate v z):=rfl

theorem physical_momentum_translate_integral (v:X)(f:physicalCompactSchwartz X V)(z:X×V):
    physicalMomentumIntegral X V (physicalCompactTranslate v f).1 z=
      physicalMomentumIntegral X V f.1 (physicalJointTranslate v z):=by
  unfold physicalMomentumIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  rw [physical_compact_translate_apply]
  simp only [physicalJointTranslate,Prod.fst_add,Prod.snd_add,add_zero]
  change _ • f.1 (z.1+v,y+0)=_
  rw [add_zero]

def physicalJointTranslateLp (v:X):JointComplexL2 X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ:=
  Lp.compMeasurePreservingₗᵢ ℂ (physicalJointTranslate v) (physical_joint_translate_preserving μ v)

theorem physical_joint_translate_compact (v:X)(f:physicalCompactSchwartz X V):
    physicalJointTranslateLp μ v (physicalCompactToLp X V μ f)=physicalCompactToLp X V μ (physicalCompactTranslate v f):=by
  let ν:=μ.prod (volume:Measure V)
  let e:=physicalJointTranslate (V:=V) v
  let F:=physicalCompactToLp X V μ f
  let G:=physicalCompactToLp X V μ (physicalCompactTranslate v f)
  have h0:F=ᵐ[ν]f.1:=f.1.coeFn_toLp 2 ν
  have h1:∀ᵐ z ∂ν,F (e z)=f.1 (e z):=
    (physical_joint_translate_preserving μ v).quasiMeasurePreserving.ae_eq_comp h0
  have h2:G=ᵐ[ν](physicalCompactTranslate v f).1:=(physicalCompactTranslate v f).1.coeFn_toLp 2 ν
  apply Lp.ext
  filter_upwards [h1,h2,Lp.coeFn_compMeasurePreserving F (physical_joint_translate_preserving μ v)] with z hz hg hp
  change physicalJointTranslateLp μ v F z=F (e z) at hp
  change physicalJointTranslateLp μ v F z=G z
  rw [hp,hz,hg,physical_compact_translate_apply]

theorem physical_momentum_translate_compact_comm (v:X)(f:physicalCompactSchwartz X V):
    physicalMomentumPartialUnitary X V μ (physicalJointTranslateLp μ v (physicalCompactToLp X V μ f))=
      physicalJointTranslateLp μ v (physicalMomentumPartialUnitary X V μ (physicalCompactToLp X V μ f)):=by
  rw [physical_joint_translate_compact]
  let ν:=μ.prod (volume:Measure V)
  let e:=physicalJointTranslate (V:=V) v
  let U:=physicalMomentumPartialUnitary X V μ
  let F:=physicalCompactToLp X V μ f
  have h0:=physical_momentum_partial_compact_ae X V μ f
  have h1:∀ᵐ z ∂ν,U F (e z)=physicalMomentumIntegral X V f.1 (e z):=
    (physical_joint_translate_preserving μ v).quasiMeasurePreserving.ae_eq_comp h0
  apply Lp.ext
  filter_upwards [h1,physical_momentum_partial_compact_ae X V μ (physicalCompactTranslate v f),
    Lp.coeFn_compMeasurePreserving (U F) (physical_joint_translate_preserving μ v)] with z hz h2 h3
  change physicalJointTranslateLp μ v (U F) z=U F (e z) at h3
  rw [h2,h3,hz,physical_momentum_translate_integral]

/-- Genuine normalized phonon Fourier commutes with all electronic spatial
translations on the completed joint L² space. -/
theorem physical_momentum_translate_comm (v:X)(f:JointComplexL2 X V μ):
    physicalMomentumPartialUnitary X V μ (physicalJointTranslateLp μ v f)=
      physicalJointTranslateLp μ v (physicalMomentumPartialUnitary X V μ f):=by
  refine (physical_compact_toLp_dense X V μ).induction_on f ?_ ?_
  · exact isClosed_eq ((physicalMomentumPartialUnitary X V μ).continuous.comp (physicalJointTranslateLp μ v).continuous)
      ((physicalJointTranslateLp μ v).continuous.comp (physicalMomentumPartialUnitary X V μ).continuous)
  · exact physical_momentum_translate_compact_comm μ v

end NeutralFrohlichFock
