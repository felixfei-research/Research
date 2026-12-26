import LondonActualCompactCoordinateCoulomb
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]

/-- Literal fixed nucleus or one translated spectator source yields
both integrable coupling terms and almost-everywhere noncollision
with a specified neutral electron. -/
theorem actual_london_point_source_coulomb_forms (hDim:Module.finrank ℝ E=3)
    (F:((S⊕T)→E)→ℝ)(hF:Continuous F)(hFS:HasCompactSupport F)
    (i:S)(y:E)(z:(T→E)→E)
    (hSource:(∃v:E,z=fun _=>v)∨(∃k:T,∃a:E,z=fun v=>a+v k)):
    let ν:=londonManyMeasure μ (S⊕T)
    let sp:=londonNeutralSpectatorSplit (E:=E) S T
    Integrable (fun q=>londonCoulombKernel y (z (sp q).2)*(F q)^2) ν ∧
    Integrable (fun q=>londonCoulombKernel (y+q (Sum.inl i)) (z (sp q).2)*(F q)^2) ν ∧
    (∀ᵐq:(S⊕T)→E ∂ν,y+q (Sum.inl i)≠z (sp q).2):=by
  intro ν sp
  have hFL:MemLp F 2 ν:=hF.memLp_of_hasCompactSupport hFS
  rcases hSource with ⟨v,hv⟩|⟨k,b,hk⟩
  · rw [hv]
    have H:=actual_london_compact_nuclear_coulomb μ hDim F hF hFS (Sum.inl i) y v
    exact ⟨hFL.integrable_sq.const_mul _,H⟩
  · have HN:=actual_london_compact_nuclear_coulomb μ hDim F hF hFS (Sum.inr k) b y
    have HP:=actual_london_compact_pair_coulomb μ hDim F hF hFS (Sum.inl i) (Sum.inr k) (by simp) y b
    rw [hk]
    have hEq:(fun q:(S⊕T)→E=>londonCoulombKernel y (b+(sp q).2 k)*(F q)^2)=
      fun q=>londonCoulombKernel (b+q (Sum.inr k)) y*(F q)^2:=by
      funext q
      change londonCoulombKernel y (b+q (Sum.inr k))*(F q)^2=_
      unfold londonCoulombKernel;rw [norm_sub_rev]
    rw [hEq]
    exact ⟨HN.1,HP⟩
#print axioms actual_london_point_source_coulomb_forms
end
end LondonLower
