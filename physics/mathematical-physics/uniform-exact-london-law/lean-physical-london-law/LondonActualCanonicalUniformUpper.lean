import LondonActualCanonicalC6
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]


/-- Uniform true physical fermionic upper half of the London law,
using the actual completed physical odd/odd energy form and
its proved compact core. The separation threshold is
chosen before the finite site type, geometry, spin wave, grouping
and pair trials. No cross-energy or cutoff-energy assumption remains. -/
theorem actual_london_uniform_fermionic_upper_canonical
    (hDim:Module.finrank ℝ LondonSpace=3)(b:OrthonormalBasis I ℝ LondonSpace)
    (e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=londonActualCanonicalC6 μ hDim b e he
    ∃R0:ℝ,0<R0 ∧ ∀(S:Type u) [Fintype S] [LinearOrder S],∀(y:S→LondonSpace)(R:ℝ),R0≤R→
    (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1→
    ∃P:(S→LondonSpace)→ℝ,
    (∑t:S→Fin 2,∫x:S→LondonSpace,‖londonFermionTrial y P ζ x t‖^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    (∀t:S→Fin 2,londonGroupWeakH1 μ b (fun x:S→LondonSpace=>(londonFermionTrial y P ζ x t).re) ∧
       londonGroupWeakH1 μ b (fun x:S→LondonSpace=>(londonFermionTrial y P ζ x t).im)) ∧
    londonFermionPhysicalForm μ b y P ζ+(Fintype.card S:ℝ)/2≤
      -(C6-τ)*londonWeight (fun i j=>dist (y i) (y j))  :=by
  obtain ⟨hDense,hForm,hEmbed⟩:=actual_london_energy_hilbert_realization (μ:=μ) (hDim:=hDim) (b:=b)
  exact actual_london_uniform_fermionic_upper_explicit_cutoff μ hDim b e he (londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b))
      (londonActualCompactEnergyEmbed (μ:=μ) (hDim:=hDim) (b:=b)) hDense hForm hEmbed hτ

#print axioms actual_london_uniform_fermionic_upper_canonical
end
end LondonLower
