import LondonActualUniformLocalC6Scalar
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]
variable (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)

/-- Actual physical pair response for two independent large localized
neutral cells with radial shell perturbations of O(L⁻²). Each
true local ground and source is constructed. Their local shifted
Friedrichs weak inverse response converges to the actual canonical
full C6 scalar, uniformly in both radii, allowable shell choices,
and all spatial orientations. -/
theorem actual_london_neutral_pair_local_C6 (C:ℝ)(hC:0≤C)(ε:ℝ)(hε:0<ε):
    ∃s:ℝ,0<s ∧ ∀L R:ℝ,s≤L→s≤R→
      ∀W₁ W₂:E→ℝ,Measurable W₁→Measurable W₂→
      (∀x:E,0≤W₁ x ∧ W₁ x≤C/L^2)→(∀x:E,0≤W₂ x ∧ W₂ x≤C/R^2)→
      (∀x:E,‖x‖≤L/2→W₁ x=0)→(∀x:E,‖x‖≤R/2→W₂ x=0)→
      (∀(A:E≃ₗᵢ[ℝ] E)(x:E),W₁ (A x)=W₁ x)→(∀(A:E≃ₗᵢ[ℝ] E)(x:E),W₂ (A x)=W₂ x)→
      ∀e:E,∀he:‖e‖=1,
      let e₁:=londonNeutralDirichletInf μ W₁ L
      let e₂:=londonNeutralDirichletInf μ W₂ R
      let W:=fun p:E×E=>W₁ p.1+W₂ p.2+e₁+e₂
      let V:=londonOddDirichletSubspace μ hDim b L R
      let J:=londonEnergyL2Embedding (μ:=μ) (hDim:=hDim) (b:=b)
      ∃u v:LondonAtomicH1Graph μ,u∈londonAtomicDirichlet μ L ∧ v∈londonAtomicDirichlet μ R ∧
        ‖u.1‖=1 ∧ ‖v.1‖=1 ∧ londonNeutralShellEnergy μ W₁ u=e₁ ∧ londonNeutralShellEnergy μ W₂ v=e₂ ∧
        (∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A u=u) ∧ (∀A:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ A v=v) ∧
        ∃hD:MemLp (londonLocalPairDipoleSource μ e u v) 2 (μ.prod μ),
          let y:=hD.toLp (londonLocalPairDipoleSource μ e u v)
          ∃x:LondonOddH μ hDim b,x∈V ∧
            (∀z:LondonOddH μ hDim b,z∈V→⟪x,z⟫_ℝ-(∫p:E×E,W p*(J x) p*(J z) p ∂μ.prod μ)=⟪y,J z⟫_ℝ) ∧
            |⟪y,J x⟫_ℝ-londonActualCanonicalC6 μ hDim b e he|<ε:=by
  obtain ⟨s0,η,hs0,hη,hResponse⟩:=actual_london_uniform_local_C6_response μ hDim b ε hε
  let α:=min (η/4) (min 1 (η^2/1024))
  have hα:0<α:=lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hα1:α≤η/4:=min_le_left _ _
  have hα2:α≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have hα3:α≤η^2/1024:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨γ,hγ,hFamily⟩:=actual_london_neutral_uniform_family μ hDim b
  obtain ⟨s1,hs1,hF⟩:=hFamily C hC α hα
  let s:=max s0 s1
  refine ⟨s,hs0.trans_le (le_max_left _ _),?_⟩
  intro L R hL hR W₁ W₂ hWM₁ hWM₂ hB₁ hB₂ hIn₁ hIn₂ hRad₁ hRad₂ e he e₁ e₂ W V J
  have hLs:s1≤L:=(le_max_right _ _).trans hL
  have hRs:s1≤R:=(le_max_right _ _).trans hR
  obtain ⟨u,hu,hMu,hQu,hua,hE₁,hδ₁,hD₁,hRot₁,hGap₁⟩:=hF L hLs W₁ hWM₁ hB₁ hIn₁ hRad₁
  obtain ⟨v,hv,hMv,hQv,hva,hE₂,hδ₂,hD₂,hRot₂,hGap₂⟩:=hF R hRs W₂ hWM₂ hB₂ hIn₂ hRad₂
  obtain ⟨hY,hYdiff⟩:=actual_london_local_pair_source_L2 μ hDim e he u v (hs1.le.trans hLs) (hs1.le.trans hRs) hu hv hα.le hD₁.le hD₂.le
  let y:=hY.toLp (londonLocalPairDipoleSource μ e u v)
  have hYClose:‖y-londonC6SourceLp μ hDim e he‖≤η:=by
    have H:32*α*(2*α+9)≤η^2:=by
      have H1:=mul_le_mul_of_nonneg_left (show 2*α+9≤11 by linarith) (show 0≤32*α by positivity)
      linarith only [H1,hα3,sq_nonneg η]
    have HH:=hYdiff.trans H
    nlinarith only [HH,norm_nonneg (y-londonC6SourceLp μ hDim e he),hη.le]
  have hWM:Measurable W:=((hWM₁.comp measurable_fst).add (hWM₂.comp measurable_snd)).add measurable_const |>.add measurable_const
  let δ:=4*α
  have hδ:0≤δ:=by unfold δ;positivity
  have hδη:δ≤η:=by unfold δ;linarith only [hα1]
  have hW:∀p:E×E,|W p|≤δ:=by
    intro p
    have H1:=hB₁ p.1
    have H2:=hB₂ p.2
    change C/L^2<α at hδ₁
    change C/R^2<α at hδ₂
    change |e₁|<α at hE₁
    change |e₂|<α at hE₂
    have hE:=abs_lt.mp hE₁
    have hE':=abs_lt.mp hE₂
    unfold W δ
    apply abs_le.mpr
    constructor <;> linarith only [H1.1,H1.2,H2.1,H2.2,hδ₁,hδ₂,hE.1,hE.2,hE'.1,hE'.2,hα]
  obtain ⟨x,hx,hEq,hScalar⟩:=hResponse L R ((le_max_left _ _).trans hL) ((le_max_left _ _).trans hR) e he W hWM δ hδ hδη hW y hYClose
  exact ⟨u,v,hu,hv,hMu,hMv,hQu,hQv,hRot₁,hRot₂,hY,x,hx,hEq,hScalar⟩

#print axioms actual_london_neutral_pair_local_C6
end
end LondonLower
