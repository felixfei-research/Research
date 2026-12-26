import LondonActualOddPairTensorClosed
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

def londonAtomicBilinearDensity (f g:E→ℝ)(x:E):ℝ:=
  (1/2:ℝ)*(⟪londonAtomicGradient f x,londonAtomicGradient g x⟫_ℝ+(1-2*‖x‖⁻¹)*f x*g x)

lemma london_atomic_bilinear_density_self (b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(x:E):
    londonAtomicBilinearDensity f f x=londonAtomicFormDensity b f x:=by
  unfold londonAtomicBilinearDensity
  rw [london_atomic_density_gradient b f hf,real_inner_self_eq_norm_sq]
  ring

lemma london_atomic_gradient_add (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(x:E):
    londonAtomicGradient (f+g) x=londonAtomicGradient f x+londonAtomicGradient g x:=by
  have H:=((london_atomic_gradient_actual f hf).2 x).add ((london_atomic_gradient_actual g hg).2 x)
  have HH:HasFDerivAt (f+g) (innerSL ℝ (londonAtomicGradient f x+londonAtomicGradient g x)) x:=by convert H using 1;simp
  exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (f+g) (hf.add hg)).2 x).unique HH)

lemma london_atomic_bilinear_core_polarization (b:OrthonormalBasis I ℝ E)(f g:E→ℝ)
    (hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(x:E):
    londonAtomicBilinearDensity f g x=
      (londonAtomicFormDensity b (f+g) x-londonAtomicFormDensity b f x-londonAtomicFormDensity b g x)/2:=by
  rw [←london_atomic_bilinear_density_self b (f+g) (hf.add hg),←london_atomic_bilinear_density_self b f hf,
    ←london_atomic_bilinear_density_self b g hg]
  unfold londonAtomicBilinearDensity
  rw [london_atomic_gradient_add f g hf hg,inner_add_left,inner_add_right,inner_add_right,
    real_inner_comm (londonAtomicGradient g x) (londonAtomicGradient f x)]
  simp only [Pi.add_apply]
  ring

def londonAtomicUnperturbedBilinear (u v:LondonAtomicH1Graph μ):ℝ:=
  (1/2:ℝ)*⟪londonAtomicCovCLM μ u,londonAtomicCovCLM μ v⟫_ℝ

/-- Exact physical cross-pairing of two compact atomic C¹ orbitals,
including singular Coulomb potential. This is the polarized actual
ground-transform form. -/
theorem actual_london_atomic_bilinear_core (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(hF:HasCompactSupport f)(hG:HasCompactSupport g):
    Integrable (londonAtomicBilinearDensity f g) μ ∧
      (∫x:E,londonAtomicBilinearDensity f g x ∂μ)=
        londonAtomicUnperturbedBilinear μ (londonAtomicLiteralGraph μ f hf hF) (londonAtomicLiteralGraph μ g hg hG):=by
  have hInt(k:E→ℝ)(hk:ContDiff ℝ 1 k)(hK:HasCompactSupport k):Integrable (londonAtomicFormDensity b k) μ:=by
    obtain ⟨R,hR,hSupp⟩:=london_atomic_compact_radius k hK
    exact (london_atomic_smooth_compact_integrable μ hDim b k hk hR hSupp).2
  have hpol:(londonAtomicBilinearDensity f g)=(fun x=>(londonAtomicFormDensity b (f+g) x-londonAtomicFormDensity b f x-londonAtomicFormDensity b g x)/2):=
    funext (london_atomic_bilinear_core_polarization b f g hf hg)
  rw [hpol]
  let I1:=hInt (f+g) (hf.add hg) (hF.add hG)
  let I2:=hInt f hf hF
  let I3:=hInt g hg hG
  refine ⟨((I1.sub I2).sub I3).div_const 2,?_⟩
  rw [integral_div]
  change (∫x:E,((londonAtomicFormDensity b (f+g))-(londonAtomicFormDensity b f)-(londonAtomicFormDensity b g)) x ∂μ)/2=_
  simp only [Pi.sub_apply]
  have H1:=integral_sub (I1.sub I2) I3
  have H2:=integral_sub I1 I2
  simp only [Pi.sub_apply] at H1 H2
  rw [H1,H2]
  change (londonAtomicForm μ b (f+g)-londonAtomicForm μ b f-londonAtomicForm μ b g)/2=_
  rw [←london_atomic_literal_energy μ hDim b (f+g) (hf.add hg) (hF.add hG),
    ←london_atomic_literal_energy μ hDim b f hf hF,←london_atomic_literal_energy μ hDim b g hg hG,
    london_atomic_literal_graph_add μ f g hf hg hF hG]
  unfold londonAtomicGraphEnergy londonAtomicUnperturbedBilinear
  rw [map_add,norm_add_sq_real]
  ring
#print axioms actual_london_atomic_bilinear_core
end
end LondonLower
