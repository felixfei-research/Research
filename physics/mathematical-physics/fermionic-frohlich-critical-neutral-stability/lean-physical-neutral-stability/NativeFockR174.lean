import NativeFockR173
noncomputable section
set_option maxHeartbeats 2300000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]
variable (μ:Measure X)[μ.IsAddHaarMeasure][μ.Regular]
variable (A:X≃L[ℝ]X)(B:V≃ₗᵢ[ℝ]V)

def physicalJointLinearChart:(X×V)≃L[ℝ](X×V):=A.prodCongr B.toContinuousLinearEquiv

theorem physical_joint_linear_chart_preserving (hA:MeasurePreserving A μ μ):
    MeasurePreserving (physicalJointLinearChart A B) (μ.prod volume) (μ.prod volume):=
  hA.prod B.measurePreserving

def physicalCompactChart (f:physicalCompactSchwartz X V):physicalCompactSchwartz X V:=
  ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (physicalJointLinearChart A B) f.1,
    f.2.comp_homeomorph (physicalJointLinearChart A B).toHomeomorph⟩

theorem physical_compact_chart_apply (f:physicalCompactSchwartz X V)(z:X×V):
    (physicalCompactChart A B f).1 z=f.1 (A z.1,B z.2):=rfl

theorem physical_momentum_chart_integral (f:physicalCompactSchwartz X V)(z:X×V):
    physicalMomentumIntegral X V (physicalCompactChart A B f).1 z=
      physicalMomentumIntegral X V f.1 (physicalJointLinearChart A B z):=by
  unfold physicalMomentumIntegral
  congr 1
  let e:=B.toMeasurableEquiv
  have hB:MeasurePreserving e (volume:Measure V) volume:=B.measurePreserving
  conv_rhs => rw [←hB.integral_comp']
  apply integral_congr_ae
  filter_upwards with y
  rw [physical_compact_chart_apply]
  change Complex.exp (↑(-inner ℝ y z.2)*Complex.I)•f.1 (A z.1,B y)=
    Complex.exp (↑(-inner ℝ (B y) (B z.2))*Complex.I)•f.1 (A z.1,B y)
  rw [B.inner_map_map]

def physicalJointChartPullback (hA:MeasurePreserving A μ μ):JointComplexL2 X V μ→ₗᵢ[ℂ]JointComplexL2 X V μ:=
  Lp.compMeasurePreservingₗᵢ ℂ (physicalJointLinearChart A B) (physical_joint_linear_chart_preserving μ A B hA)

theorem physical_joint_chart_compact (hA:MeasurePreserving A μ μ)(f:physicalCompactSchwartz X V):
    physicalJointChartPullback μ A B hA (physicalCompactToLp X V μ f)=physicalCompactToLp X V μ (physicalCompactChart A B f):=by
  let ν:=μ.prod (volume:Measure V)
  let e:=physicalJointLinearChart A B
  let F:=physicalCompactToLp X V μ f
  let G:=physicalCompactToLp X V μ (physicalCompactChart A B f)
  have h0:F=ᵐ[ν]f.1:=f.1.coeFn_toLp 2 ν
  have h1:∀ᵐ z ∂ν,F (e z)=f.1 (e z):=
    (physical_joint_linear_chart_preserving μ A B hA).quasiMeasurePreserving.ae_eq_comp h0
  have h2:G=ᵐ[ν](physicalCompactChart A B f).1:=(physicalCompactChart A B f).1.coeFn_toLp 2 ν
  apply Lp.ext
  filter_upwards [h1,h2,Lp.coeFn_compMeasurePreserving F (physical_joint_linear_chart_preserving μ A B hA)] with z hz hg hp
  change physicalJointChartPullback μ A B hA F z=F (e z) at hp
  change physicalJointChartPullback μ A B hA F z=G z
  rw [hp,hz,hg]
  rfl

theorem physical_momentum_chart_compact_comm (hA:MeasurePreserving A μ μ)(f:physicalCompactSchwartz X V):
    physicalMomentumPartialUnitary X V μ (physicalJointChartPullback μ A B hA (physicalCompactToLp X V μ f))=
      physicalJointChartPullback μ A B hA (physicalMomentumPartialUnitary X V μ (physicalCompactToLp X V μ f)):=by
  rw [physical_joint_chart_compact]
  let ν:=μ.prod (volume:Measure V)
  let e:=physicalJointLinearChart A B
  let U:=physicalMomentumPartialUnitary X V μ
  let F:=physicalCompactToLp X V μ f
  have h0:=physical_momentum_partial_compact_ae X V μ f
  have h1:∀ᵐ z ∂ν,U F (e z)=physicalMomentumIntegral X V f.1 (e z):=
    (physical_joint_linear_chart_preserving μ A B hA).quasiMeasurePreserving.ae_eq_comp h0
  apply Lp.ext
  filter_upwards [h1,physical_momentum_partial_compact_ae X V μ (physicalCompactChart A B f),
    Lp.coeFn_compMeasurePreserving (U F) (physical_joint_linear_chart_preserving μ A B hA)] with z hz h2 h3
  change physicalJointChartPullback μ A B hA (U F) z=U F (e z) at h3
  rw [h2,h3,hz,physical_momentum_chart_integral]

/-- Actual normalized momentum Fourier unitary commutes with every
measure-preserving electronic linear coordinate change and every simultaneous
orthogonal phonon-coordinate change (all true coordinate permutations). -/
theorem physical_momentum_chart_comm (hA:MeasurePreserving A μ μ)(f:JointComplexL2 X V μ):
    physicalMomentumPartialUnitary X V μ (physicalJointChartPullback μ A B hA f)=
      physicalJointChartPullback μ A B hA (physicalMomentumPartialUnitary X V μ f):=by
  refine (physical_compact_toLp_dense X V μ).induction_on f ?_ ?_
  · exact isClosed_eq ((physicalMomentumPartialUnitary X V μ).continuous.comp (physicalJointChartPullback μ A B hA).continuous)
      ((physicalJointChartPullback μ A B hA).continuous.comp (physicalMomentumPartialUnitary X V μ).continuous)
  · exact physical_momentum_chart_compact_comm μ A B hA

end NeutralFrohlichFock
