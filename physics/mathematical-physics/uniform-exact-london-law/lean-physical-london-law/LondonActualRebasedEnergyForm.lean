import LondonActualSpinfulIMSIntegrated
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A B I:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B][Fintype I][DecidableEq I]

/-- Exact physical total energy transfer under any affine electronic
relabeling. Reindex the pointwise derivative sum before integrating
and reindex the spin sum using the actual bijection. -/
theorem actual_london_rebased_energy_form (e:A≃B)(a:B→E)(b:I→E)(V:(B→E)→ℝ)
    (Ψ:(B→E)→(B→Fin 2)→ℂ):
    londonSpinfulMass μ (londonRebasedWave e a Ψ)=londonSpinfulMass μ Ψ∧
    londonSpinfulLiteralEnergy μ b (fun q=>V (londonAssignmentRebase e a q)) (londonRebasedWave e a Ψ)=
      londonSpinfulLiteralEnergy μ b V Ψ:=by
  constructor
  · simpa [londonSpinfulMass] using actual_london_rebased_weighted_integral μ e a Ψ (fun _=>1)
  · have hm:=actual_london_assignment_rebase_measure μ e a
    unfold londonSpinfulLiteralEnergy
    have hDen(σ:A→Fin 2)(q:A→E):
        londonLiteralComplexEnergyDensity b (fun q=>V (londonAssignmentRebase e a q)) (fun x=>londonRebasedWave e a Ψ x σ) q=
        londonLiteralComplexEnergyDensity b V (fun x=>Ψ x (londonRebasedSpin e σ)) (londonAssignmentRebase e a q):=by
      unfold londonLiteralComplexEnergyDensity
      simp_rw [actual_london_rebased_slope]
      have H:(∑i:A,∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x (londonRebasedSpin e σ)) (londonAssignmentRebase e a q) (e i) (b j)‖^2)=
        ∑i:B,∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x (londonRebasedSpin e σ)) (londonAssignmentRebase e a q) i (b j)‖^2:=
        e.sum_comp (fun i=>∑j:I,‖londonComplexSiteSlope (fun x=>Ψ x (londonRebasedSpin e σ)) (londonAssignmentRebase e a q) i (b j)‖^2)
      rw [H];rfl
    calc
      _=∑σ:A→Fin 2,∫q:B→E,londonLiteralComplexEnergyDensity b V (fun x=>Ψ x (londonRebasedSpin e σ)) q ∂londonManyMeasure μ B:=by
        apply Finset.sum_congr rfl;intro σ _
        simp_rw [hDen]
        exact hm.integral_comp' (londonLiteralComplexEnergyDensity b V (fun x=>Ψ x (londonRebasedSpin e σ)))
      _=_:=(londonRebasedSpin e).sum_comp (fun σ=>∫q:B→E,londonLiteralComplexEnergyDensity b V (fun x=>Ψ x σ) q ∂londonManyMeasure μ B)

#print axioms actual_london_rebased_energy_form
end
end LondonLower
