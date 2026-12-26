import LondonActualSmoothedPotentialDifference

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Metric Set Filter
open scoped BigOperators InnerProductSpace Topology
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {K:Type*} [Fintype K] {S:Type*} [Fintype S] [DecidableEq S]

def londonPhysicalDefectPotential (ζ Φ:E→ℝ)(T:ℝ)(y x:E):ℝ:=
  londonSmoothedComponent μ ζ T Φ y-londonSmoothedComponent μ ζ T Φ (y+x)

/-- Actual norm² identity for the physical gradient, no supplied
coordinate-energy conversion. -/
theorem actual_london_gradient_energy_parseval (b:OrthonormalBasis K ℝ E)(grad:E→E):
    londonDefectFieldSquare (londonGradientCoords b grad)=fun x=>‖grad x‖^2:=by
  funext x
  unfold londonDefectFieldSquare londonGradientCoords
  exact b.sum_sq_inner_right (grad x)

/-- Literal variable-radius neutral potentials share a single Coulomb
energy budget. The actual C¹ defect potential and classical Coulomb
gradient energy identity are explicit physical inputs. -/
theorem actual_london_physical_defect_potential_budget
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis K ℝ E)
    (ζ Φ:E→ℝ)(grad:E→E)
    (hζ:Continuous ζ)(hζint:Integrable ζ μ)(hζsq:Integrable (fun x=>(ζ x)^2) μ)
    (hSupp:∀z,1≤‖z‖→ζ z=0)
    (hΦ:Continuous Φ)(hgrad:Continuous grad)(hGradL2:MemLp grad 2 μ)
    (hDeriv:∀x,HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    {B C:ℝ}(hB:0≤B)(hC:0≤C)(hBound:∀x,‖Φ x‖≤B)(hGBound:∀x,‖grad x‖≤C)
    (y:S→E)(s ell:S→ℝ)(hs:∀i,0<s i)(hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    {L M D:ℝ}(hL:0<L)(hM:0<M)(hEll:∀i,L≤ell i)
    (hsmall:∀i,M*ell i+ell i≤s i/100)
    (hCoulomb:(∫x,‖grad x‖^2 ∂μ)=8*Real.pi*D):
    ∃ t:S→ℝ,(∀i,0≤t i) ∧
    (∀i x,‖x‖<ell i→|londonPhysicalDefectPotential μ ζ Φ (M*ell i) (y i) x|≤ell i*t i) ∧
    (∑i,(ell i)^2*(t i)^2)≤(8*Real.pi*(∫x,(ζ x)^2 ∂μ)/(M^3*L))*D := by
  let F:=londonGradientCoords b grad
  let t:=fun i=>londonSmoothedRadius μ ζ (M*ell i) (ell i) F (y i)
  have hC':(∫x,londonDefectFieldSquare F x ∂μ)=8*Real.pi*D:=by
    rw [actual_london_gradient_energy_parseval]
    exact hCoulomb
  have H:=actual_london_physical_defect_smoothing_budget μ hDim ζ hζ hζsq hSupp y s ell hs hsep
    hL hM hEll hsmall F (fun k=>hGradL2.const_inner (𝕜:=ℝ) (b k)) hC'
  refine ⟨t,H.1,?_,H.2.2⟩
  intro i x hx
  exact actual_london_smoothed_potential_difference μ hDim b ζ Φ grad hζ hζint hζsq
    (mul_pos hM (hL.trans_le (hEll i))) (hL.trans_le (hEll i)) hSupp
    hΦ hgrad hGradL2 hDeriv hB hC hBound hGBound (y i) x hx

#print axioms actual_london_gradient_energy_parseval
#print axioms actual_london_physical_defect_potential_budget
end
end LondonLower
