import SKPankovActualHeatUniformPrimitive

/-! The actual main endpoint with the Gaussian spatial derivative
input derived from the original heat-sign barrier and the stated
uniform fourth derivative. The prior bridge and moment identities
remain actual separate cited inputs as shown in the source. -/

open Set Filter MeasureTheory
open scoped Topology Interval ENNReal

namespace SKPankov
noncomputable section
open SKPankovContact

theorem actual_SK_Pankov_endpoint_from_heat_and_uniform_fourth
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Ωb : Type*} [MeasurableSpace Ωb] (PB : Measure Ωb)
    (γ γp c₀ : ℝ → ℝ) (p m A B D₃ D₄ u Q : ℝ → ℝ → ℝ)
    (ν : ℝ→Measure ℝ) (U : ℝ→Ωb→ℝ→ℝ)
    (W X : Ω → ℝ → ℝ) (Y : ℝ → ℝ → Ω → ℝ → ℝ)
    (Z : Ω → ℕ → ℝ → ℝ → ℝ) (V : Ω → ℝ)
    (a t₀ K L L₄ δ k q H s : ℝ) (ha : a<t₀)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 (1:ℝ))) (htI : ∀ n,t n∈Ico s 1)
    (ht₀ : (1:ℝ)/2≤t₀) (hs₀ : t₀≤s) (hs : s<1)
    (hK : 2/actualHeatSignErf (1/Real.sqrt 2)≤K)
    (hL : 0<L) (hL₄ : 0<L₄)
    (hδ : 0<δ) (hk : 0<k) (hq : 0<q) (hH : 0≤H)
    (hδScale : (k*δ)^2≤1-t₀) (hSmall : 2*gammaUpperScale*k≤1/8)
    (hAEven : ∀ r z,A r (-z)=A r z) (hpEven : ∀ r z,p r (-z)=p r z)
    (heatInput : ActualHeatUniformRegularity t₀ L L₄ γ γp p m A B D₃ D₄)
    (bridge : ActualCitedBridgeFamily PB t₀ γ c₀ p u Q ν U)
    (mom : ActualCitedContactMomentLaws a γ γp p m A B D₃)
    (heatInverse : ActualHeatScaleInverseInputs P γ p m A W Y t₀ δ k gammaUpperScale q H)
    (fixedInverse : ActualFixedInverseDensityInputs P γ p m A W Z s t V)
    (forward : ActualForwardDensityLawInputs P γ p m W X t) :
    let X₁ (ω : Ω) := W ω 1+∫ v in (0:ℝ)..1,γ v*m v (X ω v)
    (0<gammaLowerScale 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2)) K L) ∧ (0<gammaPrimeLowerScale 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2)) K L) ∧
    (∀ r∈Ico t₀ 1,
      gammaLowerScale 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2)) K L≤γ r*Real.sqrt (1-r) ∧
      γ r*Real.sqrt (1-r)≤gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L*p r 0≤Real.sqrt (1-r) ∧
      Real.sqrt (1-r)≤gaussianTailCoefficient gammaUpperScale 2 (1/2)*p r 0) ∧
    (∀ r∈Ico t₀ 1,HasDerivAt γ (γp r) r ∧
      gammaPrimeLowerScale 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2)) K L≤γp r*(Real.sqrt (1-r))^3 ∧
      γp r*(Real.sqrt (1-r))^3≤gammaPrimeUpperScale 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2)) L (1/8) (16+3*L₄)) ∧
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
  have hb := actualHeatSignErf_pos_at_unit_scale
  have hLD : 0<16+3*L₄ := by positivity
  have primitive := actual_primitive_inputs_from_heat_and_fourth_uniform t₀ L L₄ hL₄
    γ γp p m A B D₃ D₄ heatInput
  exact actual_SK_Pankov_endpoint_from_cited_bridge_and_moment_laws P PB γ γp c₀ p m A B D₃ u Q ν U W X Y Z V
    a t₀ 2 (1/2) (actualHeatSignErf (1/Real.sqrt 2)) K L (1/8) (16+3*L₄) δ k q H s ha
    t ht htI ht₀ hs₀ hs (by norm_num) (by norm_num) hb hK hL (by norm_num) hLD
    hδ hk hq hH hδScale hSmall hAEven hpEven primitive bridge mom heatInverse fixedInverse forward

#print axioms actual_SK_Pankov_endpoint_from_heat_and_uniform_fourth

end
end SKPankov
