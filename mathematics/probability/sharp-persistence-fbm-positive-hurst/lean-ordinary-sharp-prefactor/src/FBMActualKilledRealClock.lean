import FBMKernelRankOne
import FBMPositiveClockSpectral

/-!
The genuine fBM killed semigroup has a positive real rank-one
operator-norm asymptotic on the whole continuous logarithmic clock.
This is the composition of the actual killed kernel result, exact
continuous-time semigroup, and elapsed-time lifting; it does not
assert anything about the separate original early-history weight.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
variable (G : NormalSeed (I := I) μ) (b : HilbertBasis I ℝ WhiteChannels)
variable [IsCountablyGenerated (atTop : Filter (Finset I))]

theorem actualKilled_realTime_rank_one (H : PositiveHurst) (R : ContinuousOrdinaryFBM H ν) :
    let m := stationaryEndpointLaw μ G b H
    ∃ (O : LatentSampleSpace → ℝ) (θ : ℝ) (ψ v : Lp ℝ 2 m),
      let D := genuineNegState O
      Measurable O ∧
      (∀ t, lampertiModified μ G b H t =ᵐ[μ] O ∘ sampledLatentCoordinates μ G b H t) ∧
      0 ≤ θ ∧ 0 ≤ ψ ∧ 0 ≤ v ∧
      (∀ᵐ x ∂m.restrict D, 0 < ψ x) ∧ (∀ᵐ x ∂m.restrict D, 0 < v x) ∧
      (∀ᵐ x ∂m, x ∉ D → ψ x = 0) ∧ (∀ᵐ x ∂m, x ∉ D → v x = 0) ∧
      ⟪v,ψ⟫_ℝ = 1 ∧
      (∀ t ≥ 0, actualKilledL2 μ G b H t ψ = Real.exp (-θ*t) • ψ) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (θ*t) • actualKilledL2 μ G b H t) atTop
        (𝓝 (positiveModeProjection (innerSL ℝ v) ψ)) := by
  let m := stationaryEndpointLaw μ G b H
  let K := actualKilledL2 μ G b H
  obtain ⟨s,O,r,ψ,v,hs,hO,hObs,hr,_,hψ,hv,hψP,hvP,hψCut,hvCut,hRight,_,hPair,hDis⟩ :=
    actualKilled_discrete_rank_one μ ν G b H R
  let θ := -Real.log r/s
  have hReal := realTime_rankOne_from_true_semigroup K (innerSL ℝ v) ψ hs hr hPair hRight
    (fun t _ ↦ actualKilledL2_contracts μ G b H t)
    (fun _ _ ht hu ↦ actualKilledL2_semigroup μ ν G b H R ht hu) hDis
  exact ⟨O,θ,ψ,v,hO,hObs,hReal.1,hψ,hv,hψP,hvP,hψCut,hvCut,hPair,hReal.2.1,hReal.2.2⟩

#print axioms actualKilled_realTime_rank_one

end PositiveHurstFBM
