import SKPankovActualContactInputsFromPhysical

/-! The literal endpoint theorem with the original cited bridge and
moment laws in place of the final density-ratio and contact identities.
Remaining physical inputs are explicitly displayed. No construction
of the Parisi PDE, Itô stochastic calculus, or cited coercivity is
claimed. -/

open Set Filter MeasureTheory
open scoped Topology Interval ENNReal

namespace SKPankov
noncomputable section
open SKPankovContact

theorem actual_SK_Pankov_endpoint_from_cited_bridge_and_moment_laws
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Ωb : Type*} [MeasurableSpace Ωb] (PB : Measure Ωb)
    (γ γp c₀ : ℝ → ℝ) (p m A B D₃ u Q : ℝ → ℝ → ℝ)
    (ν : ℝ→Measure ℝ) (U : ℝ→Ωb→ℝ→ℝ)
    (W X : Ω → ℝ → ℝ) (Y : ℝ → ℝ → Ω → ℝ → ℝ)
    (Z : Ω → ℕ → ℝ → ℝ → ℝ) (V : Ω → ℝ)
    (a t₀ D β b K L βD LD δ k q H s : ℝ) (ha : a<t₀)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n,t n∈Ico s 1)
    (ht₀ : (1:ℝ)/2≤t₀) (hs₀ : t₀≤s) (hs : s<1)
    (hD : 0<D) (hβ : 0<β) (hb : 0<b) (hK : 2/b≤K)
    (hL : 0<L) (hβD : 0<βD) (hLD : 0<LD)
    (hδ : 0<δ) (hk : 0<k) (hq : 0<q) (hH : 0≤H)
    (hδScale : (k*δ)^2≤1-t₀) (hSmall : 2*gammaUpperScale*k≤1/8)
    (hAEven : ∀ r z,A r (-z)=A r z) (hpEven : ∀ r z,p r (-z)=p r z)
    (primitive : ActualContactPrimitiveRegularity t₀ D β b L βD LD γ γp p m A B D₃)
    (bridge : ActualCitedBridgeFamily PB t₀ γ c₀ p u Q ν U)
    (mom : ActualCitedContactMomentLaws a γ γp p m A B D₃)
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
  have ht₀pos : 0<t₀ := by linarith only [ht₀]
  have contact := actual_contact_analytic_inputs_derived_from_bridge_and_moments PB a t₀ D β b K L βD LD ha ht₀pos
    γ γp c₀ p m A B D₃ u Q ν U primitive bridge mom
  exact actual_SK_Pankov_endpoint_main_manuscript P γ γp p m A B D₃ W X Y Z V
    t₀ D β b K L βD LD δ k q H s t ht htI ht₀ hs₀ hs hD hβ hb hK hL hβD hLD
    hδ hk hq hH hδScale hSmall hAEven hpEven contact heatInverse fixedInverse forward

#print axioms actual_SK_Pankov_endpoint_from_cited_bridge_and_moment_laws

end
end SKPankov
