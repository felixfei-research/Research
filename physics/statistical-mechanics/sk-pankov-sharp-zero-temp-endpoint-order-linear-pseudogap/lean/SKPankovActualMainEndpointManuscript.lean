import SKPankovActualWedgeFromContactFamily

/-! The original endpoint proof assembled for the actual physical
fields. All main conclusions follow together from the explicit
Parisi/bridge/contact estimates and finite-time diffusion interfaces.
This theorem does not construct the Parisi minimizer, prove the cited
analytic inputs, or assert a limiting slope. -/

open Set Filter MeasureTheory
open scoped Topology Interval ENNReal

namespace SKPankov
noncomputable section

open SKPankovContact

structure ActualFixedInverseDensityInputs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ → ℝ) (p m A : ℝ → ℝ → ℝ) (W : Ω → ℝ → ℝ)
    (Z : Ω → ℕ → ℝ → ℝ → ℝ) (s : ℝ) (t : ℕ → ℝ) (V : Ω→ℝ) : Prop where
  startingDensityContinuous : Continuous (p s)
  derivativeContinuous : ∀ R,R<1→ContinuousOn (fun q : ℝ×ℝ=>γ q.1*A q.1 q.2)
    (Icc s R ×ˢ univ)
  paths : ∀ᵐ ω ∂P,ContinuousOn (W ω) (Icc s 1) ∧
    (∀ n x,ContinuousOn (Z ω n x) (Icc s (t n))) ∧
    (∀ n x,ContinuousOn (fun r=>γ r*m r (Z ω n x r)) (Icc s (t n))) ∧
    (∀ n x,Measurable (fun r=>γ r*m r (Z ω n x r))) ∧
    (∀ n x r,r∈Icc s (t n)→Z ω n x r=x-(W ω (t n)-W ω r)-∫ v in r..t n,γ v*m v (Z ω n x v))
  driverBound : ∀ᵐ ω ∂P,∀ n,|W ω (t n)-W ω s|≤V ω
  driverExponentialMoment : Integrable (fun ω=>Real.exp (γ s*V ω)) P
  weightsMeasurable : ∀ n x,AEStronglyMeasurable (fun ω=>
    p s (Z ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Z ω n x r)))) P
  inverseDensity : ∀ n x,p (t n) x=
    ∫ ω,p s (Z ω n x s)*Real.exp (-(∫ r in s..t n,γ r*A r (Z ω n x r))) ∂P

structure ActualForwardDensityLawInputs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ → ℝ) (p m : ℝ → ℝ → ℝ) (W X : Ω → ℝ → ℝ)
    (t : ℕ → ℝ) : Prop where
  gammaIntegrable : IntegrableOn γ (Icc 0 1)
  forwardPaths : ∀ᵐ ω ∂P,
    AEStronglyMeasurable (fun r=>m r (X ω r)) ((volume : Measure ℝ).restrict (Icc 0 1)) ∧
    (∀ᵐ r ∂((volume : Measure ℝ).restrict (Icc 0 1)),|m r (X ω r)|≤1) ∧
    ContinuousOn (W ω) (Icc 0 1) ∧
    (∀ r∈Ico (0:ℝ) 1,X ω r=W ω r+∫ v in (0:ℝ)..r,γ v*m v (X ω v))
  valuesMeasurable : ∀ n,Measurable (fun ω=>X ω (t n))
  terminalMeasurable : Measurable (fun ω=>W ω 1+∫ v in (0:ℝ)..1,γ v*m v (X ω v))
  preterminalDensityContinuous : ∀ n,Continuous (p (t n))
  actualPreterminalLaws : ∀ n,P.map (fun ω=>X ω (t n))=
    (volume : Measure ℝ).withDensity (fun z=>ENNReal.ofReal (p (t n) z))

/-- Full set of endpoint claims from the manuscript, along an arbitrary
preterminal sequence approaching one, with actual field continuity
and finite-time identities as hypotheses. In particular none of the
gamma orders, p-centre order, preterminal wedge, terminal distribution,
or terminal pseudogap is assumed in the statement. -/
theorem actual_SK_Pankov_endpoint_main_manuscript
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ γp : ℝ → ℝ) (p m A B D₃ : ℝ → ℝ → ℝ)
    (W X : Ω → ℝ → ℝ) (Y : ℝ → ℝ → Ω → ℝ → ℝ)
    (Z : Ω → ℕ → ℝ → ℝ → ℝ) (V : Ω → ℝ)
    (t₀ D β b K L βD LD δ k q H s : ℝ)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n,t n∈Ico s 1)
    (ht₀ : (1:ℝ)/2≤t₀) (hs₀ : t₀≤s) (hs : s<1)
    (hD : 0<D) (hβ : 0<β) (hb : 0<b) (hK : 2/b≤K)
    (hL : 0<L) (hβD : 0<βD) (hLD : 0<LD)
    (hδ : 0<δ) (hk : 0<k) (hq : 0<q) (hH : 0≤H)
    (hδScale : (k*δ)^2≤1-t₀) (hSmall : 2*gammaUpperScale*k≤1/8)
    (hAEven : ∀ r z,A r (-z)=A r z) (hpEven : ∀ r z,p r (-z)=p r z)
    (contact : ActualContactAnalyticInputs t₀ D β b K L βD LD γ γp p m A B D₃)
    (heatInverse : ActualHeatScaleInverseInputs P γ p m A W Y t₀ δ k gammaUpperScale q H)
    (fixedInverse : ActualFixedInverseDensityInputs P γ p m A W Z s t V)
    (forward : ActualForwardDensityLawInputs P γ p m W X t) :
    let X₁ (ω : Ω) := W ω 1+∫ v in (0:ℝ)..1,γ v*m v (X ω v)
    (0<gammaLowerScale D β b K L) ∧ (0<gammaPrimeLowerScale D β b K L) ∧
    (∀ r∈Ico t₀ 1,
      gammaLowerScale D β b K L≤γ r*Real.sqrt (1-r) ∧
      γ r*Real.sqrt (1-r)≤gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L*p r 0≤Real.sqrt (1-r) ∧
      Real.sqrt (1-r)≤gaussianTailCoefficient gammaUpperScale D β*p r 0) ∧
    (∀ r∈Ico t₀ 1,HasDerivAt γ (γp r) r ∧
      gammaPrimeLowerScale D β b K L≤γp r*(Real.sqrt (1-r))^3 ∧
      γp r*(Real.sqrt (1-r))^3≤gammaPrimeUpperScale D β b L βD LD) ∧
    ∃ c C : ℝ,0<c ∧ 0<C ∧
      (∀ r∈Ico t₀ 1,∀ z,|z|<δ→c*(Real.sqrt (1-r)+|z|)≤p r z ∧ p r z≤C*(Real.sqrt (1-r)+|z|)) ∧
      ∃ p₁ : ℝ → ℝ,
        (∀ᵐ ω ∂P,Tendsto (fun n=>X ω (t n)) atTop (𝓝 (X₁ ω))) ∧
        TendstoLocallyUniformlyOn (fun n=>p (t n)) p₁ atTop ({0}ᶜ : Set ℝ) ∧
        (P.map X₁=(volume : Measure ℝ).withDensity (fun z=>ENNReal.ofReal (p₁ z))) ∧
        Continuous p₁ ∧ (∀ z,0≤p₁ z) ∧ (∀ z,p₁ (-z)=p₁ z) ∧ p₁ 0=0 ∧
        (∀ z,|z|<δ→c*|z|≤p₁ z ∧ p₁ z≤C*|z|) ∧
        (P.map X₁) {0}=0 ∧
        (∀ h,0<h→h<δ→ENNReal.ofReal (c*h^2/4)≤(P.map X₁) (Ioo (-h) h) ∧
          (P.map X₁) (Ioo (-h) h)≤ENNReal.ofReal (4*C*h^2)) := by
  dsimp only
  have hKpos : 0<K := (div_pos zero_lt_two hb).trans_le hK
  have hGL : 0<gammaLowerScale D β b K L := gammaLowerScale_pos hD hβ hb hKpos hL
  have hPL : 0<gammaPrimeLowerScale D β b K L := gammaPrimeLowerScale_pos hD hβ hb hKpos hL
  obtain ⟨hContact,hPrime,c,C,hc,hC,hWedge⟩ := actual_contact_family_preterminal_wedge P
    γ γp p m A B D₃ W Y t₀ D β b K L βD LD δ k q H ht₀ hD hβ hb hK hL hβD hLD
    hδ hk hq hH hδScale hSmall hAEven hpEven contact heatInverse
  have hsN : 0≤s := by linarith only [ht₀,hs₀]
  have hsI : s∈Ico t₀ 1 := ⟨hs₀,hs⟩
  have htn (n : ℕ) : t n∈Ico t₀ 1 := ⟨hs₀.trans (htI n).1,(htI n).2⟩
  have hWedgeSeq : ∀ᶠ n in atTop,∀ z,|z|<δ→
      c*(Real.sqrt (1-t n)+|z|)≤p (t n) z ∧ p (t n) z≤C*(Real.sqrt (1-t n)+|z|) :=
    Filter.Eventually.of_forall (fun n=>hWedge (t n) (htn n))
  have hTerm := actual_cavity_law_terminal_endpoint P γ W m A X Z s hsN hs t ht htI
    forward.gammaIntegrable contact.gammaNonnegative contact.magnetizationZero contact.magnetizationBound
    contact.derivativeNonnegative hAEven contact.concavity contact.magnetizationDerivative
    fixedInverse.derivativeContinuous forward.forwardPaths fixedInverse.paths (p s)
    fixedInverse.startingDensityContinuous
    (contact.pNonnegative s) (γ s) (contact.gammaNonnegative s) (contact.ratioUpper s hsI)
    V fixedInverse.driverBound fixedInverse.driverExponentialMoment (fun n=>p (t n))
    fixedInverse.weightsMeasurable fixedInverse.inverseDensity forward.valuesMeasurable forward.terminalMeasurable
    forward.preterminalDensityContinuous (fun n=>contact.pNonnegative (t n)) (fun n=>hpEven (t n))
    forward.actualPreterminalLaws c C δ hc hC hδ hWedgeSeq
  exact ⟨hGL,hPL,hContact,(fun r hr=>⟨contact.gammaDerivative r hr,hPrime r hr⟩),c,C,hc,hC,hWedge,hTerm⟩

#print axioms actual_SK_Pankov_endpoint_main_manuscript

end
end SKPankov
