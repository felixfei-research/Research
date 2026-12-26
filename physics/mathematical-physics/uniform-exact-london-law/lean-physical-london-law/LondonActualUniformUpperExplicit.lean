import LondonActualExplicitUpperCutoff
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform true physical fermionic upper half of the London law,
conditional on identifying the actual C6 closed energy form and
its complete compact odd/odd core. The separation threshold is
chosen before the finite site type, geometry, spin wave, grouping
and pair trials. No cross-energy or cutoff-energy assumption remains. -/
theorem actual_london_uniform_fermionic_upper_explicit_cutoff
    (hDim:Module.finrank ℝ LondonSpace=3)(b:OrthonormalBasis I ℝ LondonSpace)
    (e:LondonSpace)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ))(embed:LondonCompactOddPair LondonSpace→H)
    (hDense:DenseRange embed)(hForm:∀ψ,‖embed ψ‖^2=londonPairAtomicForm μ b ψ.wave)
    (hEmbed:∀ψ,J (embed ψ)=londonCorePairLp μ hDim b ψ)
    {τ:ℝ}(hτ:0<τ):
    let C6:=londonC6FormCoefficient μ hDim e he J
    ∃R0:ℝ,0<R0 ∧ ∀(S:Type u) [Fintype S] [LinearOrder S],∀(y:S→LondonSpace)(R:ℝ),R0≤R→
    (∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
    ∀ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1→
    ∃P:(S→LondonSpace)→ℝ,
    (∑t:S→Fin 2,∫x:S→LondonSpace,‖londonFermionTrial y P ζ x t‖^2 ∂Measure.pi (fun _:S=>μ))=1 ∧
    (∀t:S→Fin 2,londonGroupWeakH1 μ b (fun x:S→LondonSpace=>(londonFermionTrial y P ζ x t).re) ∧
       londonGroupWeakH1 μ b (fun x:S→LondonSpace=>(londonFermionTrial y P ζ x t).im)) ∧
    londonFermionPhysicalForm μ b y P ζ+(Fintype.card S:ℝ)/2≤
      -(C6-τ)*londonWeight (fun i j=>dist (y i) (y j)) :=by
  obtain ⟨hχ,hχ',hD,hχ0,hχ1,hχin,hχout,hχ'out,hχ'in,hB⟩:=actual_london_upper_cutoff_properties
  exact actual_london_uniform_fermionic_upper μ hDim b e he J embed hDense hForm hEmbed
    londonUpperCutoff londonUpperCutoffDeriv hχ hχ' hD hχ0 hχ1 hχin hχout hχ'out hχ'in (by norm_num) hB hτ

#print axioms actual_london_uniform_fermionic_upper_explicit_cutoff
end
end LondonLower
