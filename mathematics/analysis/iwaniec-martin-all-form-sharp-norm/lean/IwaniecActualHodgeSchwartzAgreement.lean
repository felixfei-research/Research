import IwaniecActualHodgeLpUpper
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)

theorem actual_Lp_joint_limit_ae {q r:ℝ≥0∞} [Fact (1≤q)] [Fact (1≤r)]
    (f:ℕ→Lp W q (volume:Measure V)) (g:ℕ→Lp W r (volume:Measure V))
    (x:Lp W q (volume:Measure V)) (y:Lp W r (volume:Measure V))
    (hf:Tendsto f atTop (𝓝 x)) (hg:Tendsto g atTop (𝓝 y))
    (hfg:∀ j, f j=ᵐ[volume] g j) : x=ᵐ[volume] y := by
  have h1 := tendstoInMeasure_of_tendsto_Lp hf
  have h2 := tendstoInMeasure_of_tendsto_Lp hg
  exact tendstoInMeasure_ae_unique (h1.congr hfg Filter.EventuallyEq.rfl) h2

theorem actual_annular_physical_L2_limit (f:S) :
    Tendsto (fun j=>(actualAnnularPhysical j f).toLp 2 volume) atTop (𝓝 (f.toLp 2 volume)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := actual_annular_physical_L2_integral_error f
  have h1:(0:ℝ)<1/2 := by norm_num
  have hc := (Real.continuousAt_rpow_const 0 (1/2) (Or.inr h1.le)).tendsto.comp h
  rw [Real.zero_rpow h1.ne'] at hc
  apply hc.congr'
  filter_upwards [] with j
  let F:=SchwartzMap.toLpCLM ℂ W 2 (volume : Measure V)
  change _=‖F (actualAnnularPhysical j f)-F f‖
  rw [←map_sub]
  change _=‖(actualAnnularPhysical j f-f).toLp 2 volume‖
  change (∫ x:V,‖(actualAnnularPhysical j f-f) x‖^2)^(1/2:ℝ)=_

  have hs := actual_schwartz_L2_norm_square (actualAnnularPhysical j f-f)
  rw [←hs]
  rw [← Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  norm_num

variable (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]

theorem actual_Hodge_Lp_schwartz_agreement (hp:2<p) (f:S) :
    actualHodgeLpUpper p hp (f.toLp (ENNReal.ofReal p) volume)=ᵐ[volume]
    actualHodgeL2 (f.toLp 2 volume) := by
  let a (j:ℕ):actualAnnularSpectralCore (n:=n) :=
    ⟨actualAnnularSchwartz j (SchwartzMap.fourierTransformCLE ℂ f),
    actual_annular_cutoff_in_core j (SchwartzMap.fourierTransformCLE ℂ f)⟩
  have hq := (actualHodgeLpUpper (n:=n) p hp).continuous.continuousAt.tendsto.comp
    (actual_annular_physical_Lp_limit p f hp.le)
  have h2 := (actualHodgeL2 (n:=n)).continuous.continuousAt.tendsto.comp (actual_annular_physical_L2_limit f)
  change Tendsto (fun j=> actualHodgeLpUpper p hp (actualAnnularPhysicalInput p (a j))) atTop _ at hq
  change Tendsto (fun j=> actualHodgeL2 (((SchwartzMap.fourierTransformCLE ℂ).symm (a j).1).toLp 2 volume)) atTop _ at h2
  apply actual_Lp_joint_limit_ae _ _ _ _ hq h2
  intro j
  rw [actual_Hodge_Lp_core_action,actual_annular_core_L2]
  exact ((actualAnnularCoreOutput (a j)).coeFn_toLp (ENNReal.ofReal p) volume).trans
    ((actualAnnularCoreOutput (a j)).coeFn_toLp 2 volume).symm

#print axioms IwaniecMartin.actual_Lp_joint_limit_ae
#print axioms IwaniecMartin.actual_annular_physical_L2_limit
#print axioms IwaniecMartin.actual_Hodge_Lp_schwartz_agreement
end IwaniecMartin
