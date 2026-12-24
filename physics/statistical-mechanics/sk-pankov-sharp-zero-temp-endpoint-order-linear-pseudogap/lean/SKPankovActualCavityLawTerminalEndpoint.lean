import SKPankovActualInverseDensityLocalLimit

/-! Actual terminal cavity law from the preterminal wedge and the
preterminal inverse-density formula of the manuscript. The theorem
derives the a.s. terminal value and the local uniform density limit;
it assumes neither terminal convergence nor any terminal density. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology Interval

namespace SKPankov
noncomputable section

theorem actual_cavity_law_terminal_endpoint
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ℝ → ℝ) (W : Ω → ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (X : Ω → ℝ → ℝ) (Y : Ω → ℕ → ℝ → ℝ → ℝ)
    (s : ℝ) (hs0 : 0≤s) (hs : s<1)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n, t n∈Ico s 1)
    (hγ : IntegrableOn γ (Icc 0 1))
    (hγNN : ∀ r, 0≤γ r) (hm0 : ∀ r, m r 0=0)
    (hmBound : ∀ r y, |m r y|≤1) (hANN : ∀ r y, 0≤A r y)
    (hAEven : ∀ r y, A r (-y)=A r y)
    (hConc : ∀ r, ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y, HasDerivAt (m r) (A r y) y)
    (hDerivCont : ∀ R, R<1 → ContinuousOn (fun q : ℝ×ℝ => γ q.1*A q.1 q.2)
      (Icc s R ×ˢ univ))
    (hForward : ∀ᵐ ω ∂P,
      AEStronglyMeasurable (fun r => m r (X ω r)) ((volume : Measure ℝ).restrict (Icc 0 1)) ∧
      (∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 1)), |m r (X ω r)|≤1) ∧
      ContinuousOn (W ω) (Icc 0 1) ∧
      ∀ r ∈ Ico (0:ℝ) 1, X ω r = W ω r + ∫ v in (0:ℝ)..r, γ v * m v (X ω v))
    (hPath : ∀ᵐ ω ∂P, ContinuousOn (W ω) (Icc s 1) ∧
      (∀ n x, ContinuousOn (Y ω n x) (Icc s (t n))) ∧
      (∀ n x, ContinuousOn (fun r => γ r*m r (Y ω n x r)) (Icc s (t n))) ∧
      (∀ n x, Measurable (fun r => γ r*m r (Y ω n x r))) ∧
      (∀ n x r, r∈Icc s (t n) →
        Y ω n x r=x-(W ω (t n)-W ω r)-∫ v in r..t n,γ v*m v (Y ω n x v)))
    (p : ℝ → ℝ) (hp : Continuous p) (hpNN : ∀ x, 0≤p x)
    (c : ℝ) (hc : 0≤c) (hRatio : ∀ x,p x≤p 0*Real.exp (c*|x|))
    (U : Ω → ℝ) (hU : ∀ᵐ ω ∂P, ∀ n, |W ω (t n)-W ω s|≤U ω)
    (hUI : Integrable (fun ω=>Real.exp (c*U ω)) P)
    (p_t : ℕ → ℝ → ℝ)
    (hMeas : ∀ n x,AEStronglyMeasurable (fun ω=>
      p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r)))) P)
    (hDensity : ∀ n x,p_t n x =
      ∫ ω,p (Y ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Y ω n x r))) ∂P)
    (hXn : ∀ n,Measurable (fun ω=>X ω (t n)))
    (hX₁ : Measurable (fun ω=>W ω 1+∫ v in (0:ℝ)..1,γ v*m v (X ω v)))
    (hp_t : ∀ n, Continuous (p_t n)) (hp_tNN : ∀ n z,0≤p_t n z)
    (hp_tEven : ∀ n z,p_t n (-z)=p_t n z)
    (hLaw : ∀ n,P.map (fun ω=>X ω (t n))=(volume : Measure ℝ).withDensity
      (fun z=>ENNReal.ofReal (p_t n z)))
    (c₀ C₀ δ : ℝ) (hc₀ : 0<c₀) (hC₀ : 0<C₀) (hδ : 0<δ)
    (hWedge : ∀ᶠ n in atTop,∀ z, |z|<δ →
      c₀*(Real.sqrt (1-t n)+|z|)≤p_t n z ∧ p_t n z≤C₀*(Real.sqrt (1-t n)+|z|)) :
    let X₁ (ω : Ω) := W ω 1+∫ v in (0:ℝ)..1,γ v*m v (X ω v)
    ∃ p₁ : ℝ → ℝ,
      (∀ᵐ ω ∂P,Tendsto (fun n=>X ω (t n)) atTop (𝓝 (X₁ ω))) ∧
      TendstoLocallyUniformlyOn p_t p₁ atTop ({0}ᶜ : Set ℝ) ∧
      (P.map X₁=(volume : Measure ℝ).withDensity (fun z=>ENNReal.ofReal (p₁ z))) ∧
      Continuous p₁ ∧ (∀ z,0≤p₁ z) ∧ (∀ z,p₁ (-z)=p₁ z) ∧ p₁ 0=0 ∧
      (∀ z,|z|<δ → c₀*|z|≤p₁ z ∧ p₁ z≤C₀*|z|) ∧
      (P.map X₁) {0}=0 ∧
      (∀ a, 0<a → a<δ → ENNReal.ofReal (c₀*a^2/4)≤(P.map X₁) (Ioo (-a) a) ∧
        (P.map X₁) (Ioo (-a) a)≤ENNReal.ofReal (4*C₀*a^2)) := by
  dsimp only
  let X₁ (ω : Ω) := W ω 1+∫ v in (0:ℝ)..1,γ v*m v (X ω v)
  have hγs : IntegrableOn γ (Icc s 1) := hγ.mono_set (Icc_subset_Icc_left hs0)
  have hlim := actual_cavity_diffusion_ae_terminal P γ m X W hγ hForward t ht
    (fun n=>⟨hs0.trans (htI n).1,(htI n).2⟩)
  obtain ⟨p₁,h0,hL⟩ := actual_inverse_density_terminal_locally_uniform P γ W m A Y s hs
    t ht htI hγs hγNN hm0 hmBound hANN hAEven hConc hDeriv hDerivCont hPath p hp hpNN
    c hc hRatio U hU hUI p_t hMeas hDensity
  have hsqrt : Tendsto (fun n=>Real.sqrt (1-t n)) atTop (𝓝 0) := by
    have hτ : Tendsto (fun n=>1-t n) atTop (𝓝 (0:ℝ)) := by
      have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa only [sub_self] using h1.sub ht
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hτ
  exact ⟨p₁,hlim,hL,actual_terminal_cavity_pseudogap P (fun n ω=>X ω (t n)) X₁
    hXn hX₁ hlim p_t p₁ _ hp_t hp_tNN hp_tEven h0 hsqrt c₀ C₀ δ hc₀ hC₀ hδ hLaw hWedge hL⟩

#print axioms actual_cavity_law_terminal_endpoint

end
end SKPankov
