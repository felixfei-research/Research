import LondonActualNeutralSpectatorGap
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
variable {I:Type*}[Fintype I][DecidableEq I]

/-- Uniform true neutral excitation mass budget for all neutral sites of
a general spatial wave, even when entangled with arbitrary spectators.
The ground states and common gap are constructed from the actual local
Dirichlet shell minimization theorem, not assumed independently. -/
theorem actual_london_uniform_spectator_excitation (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E):∃γ:ℝ,0<γ ∧
    ∀C:ℝ,0≤C→∃L₀:ℝ,0<L₀ ∧
    ∀(ℓ:S→ℝ)(hL:∀i,L₀≤ℓ i)(W:S→E→ℝ)(hW:∀i,Measurable (W i)),
    (∀i x,0≤W i x ∧ W i x≤C/(ℓ i)^2)→
    (∀i x,‖x‖≤ℓ i/2→W i x=0)→
    (∀i (A:E≃ₗᵢ[ℝ] E) x,W i (A x)=W i x)→
    ∃u:S→LondonAtomicH1Graph μ,
      (∀i,u i∈londonAtomicDirichlet μ (ℓ i) ∧ ‖(u i).1‖=1 ∧
      londonNeutralShellEnergy μ (W i) (u i)=londonNeutralDirichletInf μ (W i) (ℓ i) ∧
      (∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A (u i)=u i)) ∧
      ∀(F:((S⊕T)→E)→ℝ),ContDiff ℝ 1 F→HasCompactSupport F→
      (∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀q i,r i≤‖q (Sum.inl i)‖→F q=0)→
      let ν:=londonManyMeasure μ (S⊕T)
      let e:=fun i=>londonNeutralDirichletInf μ (W i) (ℓ i)
      let P:=fun i=>londonCoordinateGroundProj μ ((u i).1:E→ℝ) F (Sum.inl i)
      γ*(∑i:S,((∫x:(S⊕T)→E,(F x)^2 ∂ν)-(∫x:(S⊕T)→E,(P i x)^2 ∂ν)))≤
        ∑i:S,((∫x:(S⊕T)→E,londonOneBodySiteDensity b F x (Sum.inl i) ∂ν)-
        (∫x:(S⊕T)→E,W i (x (Sum.inl i))*(F x)^2 ∂ν)-
        e i*(∫x:(S⊕T)→E,(F x)^2 ∂ν)):=by
  obtain ⟨g,hg,hFamily⟩:=actual_london_neutral_uniform_family μ hDim b
  refine ⟨g/4,by positivity,?_⟩
  intro C hC
  obtain ⟨L₀,hL₀,hLocal⟩:=hFamily C hC 1 one_pos
  refine ⟨L₀,hL₀,?_⟩
  intro ℓ hL W hW hB hSupp hRot
  have H(i:S):=hLocal (ℓ i) (hL i) (W i) (hW i) (hB i) (hSupp i) (hRot i)
  choose u hu hMu hE hPositive hEerr hDerr hMoment hR hSpectral using H
  refine ⟨u,fun i=>⟨hu i,hMu i,hE i,hR i⟩,?_⟩
  intro F hF hFS hSup ν e P
  obtain ⟨r,hr,hs⟩:=hSup
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact actual_london_neutral_spectator_site_gap μ hDim b (W i) (hW i)
    (div_nonneg hC (sq_nonneg _)) (hB i) (ℓ i) (u i) (hu i) (hMu i)
    (hE i) (g/4) (hSpectral i) F hF hFS (Sum.inl i) (hr i) (fun q h=>hs q i h)
#print axioms actual_london_uniform_spectator_excitation
end
end LondonLower
