import LondonActualGlobalTotalSpinLondonLaw
import LondonActualComplexC6Operator
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
universe u
variable (μ:Measure LondonSpace)[IsAddHaarMeasure μ]
variable {S:Type u}[Fintype S][DecidableEq S]

theorem actual_london_global_uniform_total_spin_complex_operator_C6_London_law
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=(⟪londonComplexPhysicalC6Source μ hDim e he,
      londonActualComplexOddInverse μ hDim b (londonComplexPhysicalC6Source μ hDim e he)⟫_ℂ).re
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      ∀s:ℝ,
      ((∃ζ:(S→Fin 2)→ℂ,(∑t:S→Fin 2,‖ζ t‖^2)=1 ∧
        (∀t,londonSpinMatrixAction londonTotalSpinSquare ζ t=((s*(s+1):ℝ):ℂ)*ζ t))↔
        (londonPhysicalTotalSpinSector (S:=S) μ b s).Nonempty) ∧
      ((londonPhysicalTotalSpinSector (S:=S) μ b s).Nonempty→
        let W6:=londonWeight (fun i j=>dist (y i) (y j))
        let E0:=londonPhysicalTotalSpinInfimum μ b y s
        BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalTotalSpinSector μ b s) ∧
        |E0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6):=by
  have hC:=congrArg Complex.re (actual_london_C6_complex_selfadjoint_resolvent μ hDim b e he).2.2.2
  change londonActualCanonicalC6 μ hDim b e he= _ at hC
  simpa only [←hC] using actual_london_global_uniform_total_spin_London_law μ hDim hVolume b e he hτ

#print axioms actual_london_global_uniform_total_spin_complex_operator_C6_London_law

theorem actual_london_global_uniform_unrestricted_complex_operator_C6_London_law
    (hDim:Module.finrank ℝ LondonSpace=3)(hVolume:μ.real (ball (0:LondonSpace) 1)=4*Real.pi/3)
    (b:OrthonormalBasis (Fin 3) ℝ LondonSpace)(e:LondonSpace)(he:‖e‖=1)
    {τ:ℝ}(hτ:0<τ):
    let C6:=(⟪londonComplexPhysicalC6Source μ hDim e he,
      londonActualComplexOddInverse μ hDim b (londonComplexPhysicalC6Source μ hDim e he)⟫_ℂ).re
    ∃R0:ℝ,1<R0 ∧ ∀(S:Type u)[Fintype S][LinearOrder S][Nonempty S],
      ∀(y:S→LondonSpace)(R:ℝ),R0≤R→(∀i:S,∃j:S,j≠i)→(∀i j:S,i≠j→R≤dist (y i) (y j))→
      let A:(S→Fin 2)→(S→Fin 2)→ℂ:=fun _ _=>0
      let W6:=londonWeight (fun i j=>dist (y i) (y j))
      let E0:=londonPhysicalWeakSpinInfimum μ b y A 0
      (londonPhysicalWeakSpinSector μ b A 0).Nonempty ∧
      BddBelow (londonWeakSpinfulEnergy μ b y '' londonPhysicalWeakSpinSector μ b A 0) ∧
      |E0+(Fintype.card S:ℝ)/2+C6*W6|≤τ*W6:=by
  have hC:=congrArg Complex.re (actual_london_C6_complex_selfadjoint_resolvent μ hDim b e he).2.2.2
  change londonActualCanonicalC6 μ hDim b e he= _ at hC
  simpa only [←hC] using actual_london_global_uniform_unrestricted_London_law μ hDim hVolume b e he hτ

#print axioms actual_london_global_uniform_unrestricted_complex_operator_C6_London_law

end
end LondonLower
