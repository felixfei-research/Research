import LondonActualNeutralSpectatorCore
import LondonActualCoordinateGroundProjection
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]

/-- Coordinate projection commutes exactly with fixing all spectator
coordinates. Both contractions are literal integral definitions. -/
lemma london_neutral_spectator_projection_slice (g:E→ℝ)(F:((S⊕T)→E)→ℝ)(z:T→E)(x:S→E)(i:S):
    londonCoordinateGroundProj μ g (londonNeutralSpectatorSlice F z) i x=
      londonCoordinateGroundProj μ g F (Sum.inl i) ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)):=by
  unfold londonCoordinateGroundProj londonNeutralSpectatorSlice
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  congr 2
  funext k
  cases k with
  | inl j=>
    change Function.update x i t j=Function.update ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) (Sum.inl i) t (Sum.inl j)
    by_cases h:j=i
    · subst j;rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne h,Function.update_of_ne (fun hz=>h (Sum.inl.inj hz))]
      rfl
  | inr j=>
    change z j=Function.update ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) (Sum.inl i) t (Sum.inr j)
    rw [Function.update_of_ne (by simp)]
    rfl

/-- Conditional projected masses integrate to the actual full
coordinate projected mass. This identity is valid without a product
structure for the wave and without assumptions on its slices other
than global L². -/
theorem actual_london_neutral_spectator_projection_fubini (g:E→ℝ)(hgM:Measurable g)(hg:MemLp g 2 μ)
    (hNorm:(∫x:E,(g x)^2 ∂μ)=1)
    (F:((S⊕T)→E)→ℝ)(hFM:Measurable F)(hF:MemLp F 2 (londonManyMeasure μ (S⊕T)))(i:S):
    let P:=londonCoordinateGroundProj μ g F (Sum.inl i)
    let Pz:=fun z=>londonCoordinateGroundProj μ g (londonNeutralSpectatorSlice F z) i
    let ν:=londonManyMeasure μ S
    let ρ:=londonManyMeasure μ T
    Integrable (fun z:T→E=>∫x:S→E,(Pz z x)^2 ∂ν) ρ ∧
      (∫z:T→E,∫x:S→E,(Pz z x)^2 ∂ν ∂ρ)=∫q:(S⊕T)→E,(P q)^2 ∂londonManyMeasure μ (S⊕T):=by
  intro P Pz ν ρ
  have H:=actual_london_coordinate_ground_projection μ g hgM hg hNorm F hFM hF (Sum.inl i)
  have hI:Integrable (fun q:(S⊕T)→E=>(P q)^2) (londonManyMeasure μ (S⊕T)):=H.2.1.integrable_sq
  have Hf:=london_neutral_spectator_fubini μ (fun q=>(P q)^2) hI
  have hEq:(fun z:T→E=>∫x:S→E,(Pz z x)^2 ∂ν)=
      (fun z:T→E=>∫x:S→E,(P ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)))^2 ∂ν):=by
    funext z
    apply integral_congr_ae
    filter_upwards [] with x
    rw [show Pz z x=P ((londonNeutralSpectatorSplit (E:=E) S T).symm (x,z)) from london_neutral_spectator_projection_slice μ g F z x i]
  rw [hEq]
  exact Hf.2
#print axioms london_neutral_spectator_projection_slice
#print axioms actual_london_neutral_spectator_projection_fubini
end
end LondonLower
