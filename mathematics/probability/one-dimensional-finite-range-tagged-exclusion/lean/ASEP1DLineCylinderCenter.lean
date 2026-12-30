import ASEP1DLineCylinderTimeLLN
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
def lineConstCylinder (c:ℝ):LineCylinderSpace:=
  ⟨fun _=>c,measurable_const,⟨|c|,fun _=>le_rfl⟩,0,le_rfl,by intro η ξ h;rfl⟩
theorem lineCylinderCenter_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (G:LineCylinderSpace):
    (∫η,(G-lineConstCylinder (∫ξ,G.1 ξ∂palmMeasure ρ hρ hρ1)).1 η∂palmMeasure ρ hρ hρ1)=0:=by
  let μ:=palmMeasure ρ hρ hρ1
  let c:=∫ξ,G.1 ξ∂μ
  have hGI:Integrable G.1 μ:=boundedMeasurable_integrable ρ hρ hρ1 _ G.2.1 G.2.2.1.choose G.2.2.1.choose_spec
  change (∫η,G.1 η-c∂μ)=0
  rw [integral_sub hGI (integrable_const c),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
theorem lineCylinderCenter_integral (m:Bool) (S:Finset ℤ) (G:LineCylinderSpace) (c:ℝ) (T:NNReal)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineCylinderIntegral m S (G-lineConstCylinder c) T a=lineCylinderIntegral m S G T a-(T:ℝ)*c:=by
  have H:=lineCylinderIntegral_add_exact m S (G-lineConstCylinder c) (lineConstCylinder c) T a
  rw [sub_add_cancel] at H
  have he:lineCylinderIntegral m S (lineConstCylinder c) T a=(T:ℝ)*c:=by
    unfold lineCylinderIntegral
    change (∫v:ℝ in 0..(T:ℝ),c)=(T:ℝ)*c
    simp
  rw [he] at H
  linarith
#print axioms lineCylinderCenter_mean
#print axioms lineCylinderCenter_integral
end
end ASEP1D
