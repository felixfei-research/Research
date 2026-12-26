import LondonActualCompactCoordinateCoulomb
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I]

/-- All true point Coulomb entries are absolutely integrable on a
compact physical wave. Fixed ionic nuclei are distinct and the rest
are distinct translated spectator coordinates, so the entire finite
label collision set is null. -/
theorem actual_london_assigned_defect_point_forms (hDim:Module.finrank ℝ E=3)
    (F:((S⊕T)→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)
    (y:I→E)(hy:∀i j,i≠j→y i≠y j)(a:T→E):
    let ν:=londonManyMeasure μ (S⊕T)
    let loc:=fun q:((S⊕T)→E)=>londonDefectLocation y (fun j=>a j+q (Sum.inr j))
    (∀i j:I⊕T,Integrable (fun q=>londonCoulombKernel (loc q i) (loc q j)*(F q)^2) ν) ∧
    (∀ᵐq:(S⊕T)→E ∂ν,∀i j:I⊕T,i≠j→loc q i≠loc q j):=by
  intro ν loc
  have hFL:MemLp F 2 ν:=hF.memLp_of_hasCompactSupport hFS
  have hEntry(i j:I⊕T):
      Integrable (fun q=>londonCoulombKernel (loc q i) (loc q j)*(F q)^2) ν ∧
      (i≠j→∀ᵐq:(S⊕T)→E ∂ν,loc q i≠loc q j):=by
    cases i with
    | inl i=>
      cases j with
      | inl j=>
        refine ⟨?_,?_⟩
        · change Integrable (fun q:(S⊕T)→E=>londonCoulombKernel (y i) (y j)*(F q)^2) ν
          exact hFL.integrable_sq.const_mul _
        · intro hij
          exact Eventually.of_forall (fun q=>hy i j (fun h=>hij (congrArg Sum.inl h)))
      | inr j=>
        have H:=actual_london_compact_nuclear_coulomb μ hDim F hF hFS (Sum.inr j) (a j) (y i)
        have hE:(fun q:(S⊕T)→E=>londonCoulombKernel (loc q (Sum.inl i)) (loc q (Sum.inr j))*(F q)^2)=
            fun q=>londonCoulombKernel (a j+q (Sum.inr j)) (y i)*(F q)^2:=by
          funext q
          unfold loc londonDefectLocation londonCoulombKernel
          rw [norm_sub_rev]
          rfl
        refine ⟨hE.symm ▸ H.1,?_⟩
        intro _
        filter_upwards [H.2] with q hq
        exact Ne.symm hq
    | inr i=>
      cases j with
      | inl j=>
        have H:=actual_london_compact_nuclear_coulomb μ hDim F hF hFS (Sum.inr i) (a i) (y j)
        exact ⟨H.1,fun _=>H.2⟩
      | inr j=>
        by_cases h:i=j
        · subst j
          exact ⟨by simp [londonCoulombKernel],fun h=>False.elim (h rfl)⟩
        · have H:=actual_london_compact_pair_coulomb μ hDim F hF hFS (Sum.inr i) (Sum.inr j) (fun he=>h (Sum.inr.inj he)) (a i) (a j)
          exact ⟨H.1,fun _=>H.2⟩
  refine ⟨fun i j=>(hEntry i j).1,?_⟩
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases h:i=j
  · subst j
    exact Eventually.of_forall (fun q h=>False.elim (h rfl))
  · exact (hEntry i j).2 h |>.mono (fun q hq _=>hq)
#print axioms actual_london_assigned_defect_point_forms
end
end LondonLower
