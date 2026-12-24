import SKPankovActualContactAnalyticFamily

/-! The original heat-scale inverse flow joins to the actual contact
and differentiated-contact calculations. The preterminal wedge is
derived from the same physical fields and stated analytic hypotheses,
rather than separately assumed. -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace SKPankov
noncomputable section

open SKPankovContact

structure ActualHeatScaleInverseInputs
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ → ℝ) (p m A : ℝ → ℝ → ℝ) (W : Ω → ℝ → ℝ)
    (Y : ℝ → ℝ → Ω → ℝ → ℝ) (t₀ δ k a q H : ℝ) : Prop where
  paths : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
    ∀ᵐ ω ∂P,
      ContinuousOn (fun r=>γ r*m r (Y t x ω r)) (Icc (1-(k*x)^2) t) ∧
      IntervalIntegrable (fun r=>γ r*A r (Y t x ω r)) volume (1-(k*x)^2) t ∧
      (∀ r∈Icc (1-(k*x)^2) t,Y t x ω r=x-(W ω t-W ω r)-∫ v in r..t,γ v*m v (Y t x ω v))
  goodEvent : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
    ∃ G : Set Ω,MeasurableSet G ∧ q≤P.real G ∧
      ∀ᵐ ω ∂P,ω∈G→∀ r∈Icc (1-(k*x)^2) t,|W ω t-W ω r|≤x/8
  incrementMoment : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
    Integrable (fun ω=>Real.exp (a*|W ω t-W ω (1-(k*x)^2)|/(k*x))) P ∧
    (∫ ω,Real.exp (a*|W ω t-W ω (1-(k*x)^2)|/(k*x)) ∂P)≤H
  weightsMeasurable : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
    AEStronglyMeasurable (fun ω=>
      p (1-(k*x)^2) (Y t x ω (1-(k*x)^2))*Real.exp (-(∫ r in (1-(k*x)^2)..t,γ r*A r (Y t x ω r)))) P
  inverseDensity : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
    p t x=∫ ω,p (1-(k*x)^2) (Y t x ω (1-(k*x)^2))*Real.exp (-(∫ r in (1-(k*x)^2)..t,γ r*A r (Y t x ω r))) ∂P

theorem actual_contact_family_preterminal_wedge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ γp : ℝ → ℝ) (p m A B D₃ : ℝ → ℝ → ℝ)
    (W : Ω → ℝ → ℝ) (Y : ℝ → ℝ → Ω → ℝ → ℝ)
    (t₀ D β b K L βD LD δ k q H : ℝ)
    (ht₀ : (1:ℝ)/2≤t₀) (hD : 0<D) (hβ : 0<β) (hb : 0<b) (hK : 2/b≤K)
    (hL : 0<L) (hβD : 0<βD) (hLD : 0<LD)
    (hδ : 0<δ) (hk : 0<k) (hq : 0<q) (hH : 0≤H)
    (hδScale : (k*δ)^2≤1-t₀) (hSmall : 2*gammaUpperScale*k≤1/8)
    (hAEven : ∀ r z,A r (-z)=A r z) (hpEven : ∀ r z,p r (-z)=p r z)
    (contact : ActualContactAnalyticInputs t₀ D β b K L βD LD γ γp p m A B D₃)
    (inverse : ActualHeatScaleInverseInputs P γ p m A W Y t₀ δ k gammaUpperScale q H) :
    (∀ t∈Ico t₀ 1,
      gammaLowerScale D β b K L≤γ t*Real.sqrt (1-t) ∧
      γ t*Real.sqrt (1-t)≤gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L*p t 0≤Real.sqrt (1-t) ∧
      Real.sqrt (1-t)≤gaussianTailCoefficient gammaUpperScale D β*p t 0) ∧
    (∀ t∈Ico t₀ 1,
      gammaPrimeLowerScale D β b K L≤γp t*(Real.sqrt (1-t))^3 ∧
      γp t*(Real.sqrt (1-t))^3≤gammaPrimeUpperScale D β b L βD LD) ∧
    (∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ t∈Ico t₀ 1,∀ z,|z|<δ→
      c*(Real.sqrt (1-t)+|z|)≤p t z ∧ p t z≤C*(Real.sqrt (1-t)+|z|)) := by
  obtain ⟨hContact,hPrime⟩ := actual_contact_gamma_center_and_prime_family t₀ D β b K L βD LD
    γ γp p m A B D₃ ht₀ hD hβ hb hK hL hβD hLD contact
  obtain ⟨ha,hU,hℓ,hRate,hCore,hUpper⟩ := actual_contact_scale_supplies_wedge_inputs γ p t₀ D β b K L k
    ht₀ hD hβ hL hk contact.gammaNonnegative contact.pNonnegative hContact contact.ratioLower contact.ratioUpper
  have hγC : ContinuousOn γ (Ico t₀ 1) :=
    fun t ht=>(contact.gammaDerivative t ht).continuousAt.continuousWithinAt
  refine ⟨hContact,hPrime,?_⟩
  exact actual_preterminal_wedge_from_inverse_and_core P γ m A W Y p t₀ δ k gammaUpperScale
    (ratioCoreFloor gammaUpperScale (5/(4*k))/gaussianTailCoefficient gammaUpperScale D β)
    (centerUpperFactor gammaUpperScale L)⁻¹ gammaUpperScale q H
    hδ hk ha.le hℓ hU ha.le hq hH hδScale hSmall hγC hRate contact.gammaNonnegative
    contact.magnetizationBound contact.magnetizationZero hAEven contact.derivativeNonnegative
    contact.concavity contact.magnetizationDerivative contact.pNonnegative hpEven hCore hUpper
    inverse.paths inverse.goodEvent inverse.incrementMoment inverse.weightsMeasurable inverse.inverseDensity

#print axioms actual_contact_family_preterminal_wedge

end
end SKPankov
