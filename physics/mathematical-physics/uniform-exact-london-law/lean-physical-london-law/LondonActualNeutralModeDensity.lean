import LondonActualNeutralWeakEigen
import LondonActualFiniteSiteTensorMass
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Literal atomic ground-transform bilinear density, with both true
shell factor and actual local ground-energy subtraction. -/
def londonNeutralShiftedModeDensity (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)(hB:∀x,0≤W x ∧ W x≤δ)
    (e:ℝ)(u v:LondonAtomicH1Graph μ)(x:E):ℝ:=
  (1/2:ℝ)*⟪londonAtomicCovCLM μ u x,londonAtomicCovCLM μ v x⟫_ℝ-
    (londonNeutralShellWeightCLM μ W hW hδ hB u.1 x)*(londonNeutralShellWeightCLM μ W hW hδ hB v.1 x)-
    e*(u.1 x*v.1 x)

lemma london_l2_integrable_real_inner {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u v:Lp F 2 μ):Integrable (fun x:E=>⟪u x,v x⟫_ℝ) μ:=by
  have hI:Integrable (fun x:E=>‖u x‖*‖v x‖) μ:=(Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  apply hI.mono' ((Lp.memLp u).1.inner (Lp.memLp v).1)
  filter_upwards [] with x
  exact abs_real_inner_le_norm _ _

/-- Actual shifted bilinear local form represented by an absolutely
integrable literal mode density. This is the closed graph form, not
a supplied eigenvalue readout. -/
theorem actual_london_neutral_shifted_mode_density (W:E→ℝ)(hW:Measurable W){δ:ℝ}(hδ:0≤δ)
    (hB:∀x,0≤W x ∧ W x≤δ)(e:ℝ)(u v:LondonAtomicH1Graph μ):
    Integrable (londonNeutralShiftedModeDensity μ W hW hδ hB e u v) μ ∧
    (∫x:E,londonNeutralShiftedModeDensity μ W hW hδ hB e u v x ∂μ)=
      londonNeutralBilinear μ W hW hδ hB u v-e*⟪u.1,v.1⟫_ℝ:=by
  let U:=londonAtomicCovCLM μ u
  let V:=londonAtomicCovCLM μ v
  let H:=londonNeutralShellWeightCLM μ W hW hδ hB
  have hI:Integrable (fun x:E=>(1/2:ℝ)*⟪U x,V x⟫_ℝ) μ:=(london_l2_integrable_real_inner μ U V).const_mul _
  have hS:Integrable (fun x:E=>H u.1 x*H v.1 x) μ:=(Lp.memLp (H u.1)).integrable_mul (Lp.memLp (H v.1))
  have hL:Integrable (fun x:E=>e*(u.1 x*v.1 x)) μ:=((Lp.memLp u.1).integrable_mul (Lp.memLp v.1)).const_mul _
  refine ⟨(hI.sub hS).sub hL,?_⟩
  have H1:=integral_sub (hI.sub hS) hL
  have H2:=integral_sub hI hS
  simp only [Pi.sub_apply] at H1 H2
  change (∫x:E,(1/2:ℝ)*⟪U x,V x⟫_ℝ-H u.1 x*H v.1 x-e*(u.1 x*v.1 x) ∂μ)=
    (1/2:ℝ)*⟪U,V⟫_ℝ-⟪H u.1,H v.1⟫_ℝ-e*⟪u.1,v.1⟫_ℝ
  rw [H1,H2,integral_const_mul,integral_const_mul]
  simp only [L2.inner_def, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

#print axioms actual_london_neutral_shifted_mode_density
end
end LondonLower
