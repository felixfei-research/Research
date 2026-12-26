import LondonActualUniformChargeLedger
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {A I:Type*}[Fintype A][DecidableEq A][Fintype I][DecidableEq I]

/-- The exterior kinetic and reference energy on any actual selected
exterior subset, with the complete entangled spinful wave. -/
theorem actual_london_general_subgroup_exterior (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (p:A→Prop)[DecidablePred p](Ψ:(A→E)→(A→Fin 2)→ℂ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (W:E→ℝ)(hW:Continuous W){d:ℝ}(hd:0≤d)(hB:∀x,0≤W x ∧ W x≤d):
    ((1/2:ℝ)-d)*(Fintype.card (Subtype p):ℝ)*londonSpinfulMass μ Ψ≤
      londonSpinKineticSub μ b Ψ (Subtype.val:Subtype p→A)+((Fintype.card (Subtype p):ℝ)/2)*londonSpinfulMass μ Ψ-
      londonSpinWeighted μ Ψ (fun q=>∑i:Subtype p,W (q i.1)):=by
  let Ξ:=londonSubgroupWave p Ψ
  have hΞ:=actual_london_rebased_compact_core (Equiv.sumCompl p) 0 Ψ hΨ hΨS
  have H:=(actual_london_spinful_exterior_free_paid μ hDim b Ξ hΞ.1 hΞ.2 W hW.measurable hd hB).2
  have HM:=actual_london_subgroup_kinetic_mass μ p b Ψ
  have HS:londonSpinfulAssignedIonicShell μ W Ξ=londonSpinWeighted μ Ξ (fun q=>∑i:Subtype p,W (q (Sum.inl i))):=by
    rw [london_local_shell_readout μ Ξ (fun _=>W) (fun σ=>(hΞ.1 σ).continuous) hΞ.2 (fun _=>hW)];rfl
  have HE:londonSpinfulAssignedExteriorFree μ b Ξ=londonSpinKineticSub μ b Ξ (Sum.inl:Subtype p→Subtype p⊕Subtype (fun a=>¬p a))+
      ((Fintype.card (Subtype p):ℝ)/2)*londonSpinfulMass μ Ξ:=by
    unfold londonSpinfulAssignedExteriorFree londonSpinKineticSub
    congr 2
    apply Finset.sum_congr rfl;intro σ _
    apply Finset.sum_congr rfl;intro i _
    exact integral_finset_sum Finset.univ (fun j _=>actual_london_complex_kinetic_integrable μ (fun q=>Ξ q σ) (hΞ.1 σ) (hΞ.2 σ) (Sum.inl i) (b j))
  rw [HE,HS] at H
  simp only [Ξ,HM.1,HM.2] at H
  rw [actual_london_subgroup_weighted μ p Ψ (fun q=>∑i:Subtype p,W (q i))] at H
  exact H

#print axioms actual_london_general_subgroup_exterior
end
end LondonLower
