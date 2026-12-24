import SKPankovActualContactToWedgeInputs
import SKPankovActualGammaPrimeEndpoint

/-! The actual contact proof of both sharp gamma orders and center
density bounds is applied uniformly to the same preterminal family.
All analytic inputs from the Parisi/bridge estimates and the two
external contact derivative identities are exposed separately here. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

open SKPankovContact

structure ActualContactAnalyticInputs
    (t₀ D β b K L βD LD : ℝ)
    (γ γp : ℝ → ℝ) (p m A B D₃ : ℝ → ℝ → ℝ) : Prop where
  gammaNonnegative : ∀ r,0≤γ r
  gammaDerivative : ∀ r∈Ico t₀ 1,HasDerivAt γ (γp r) r
  pNonnegative : ∀ r z,0≤p r z
  pCenterPositive : ∀ r∈Ico t₀ 1,0<p r 0
  magnetizationBound : ∀ r z,|m r z|≤1
  magnetizationOdd : ∀ r z,m r (-z)= -m r z
  magnetizationZero : ∀ r,m r 0=0
  derivativeNonnegative : ∀ r z,0≤A r z
  derivativeContinuous : ∀ r∈Ico t₀ 1,Continuous (A r)
  curvatureContinuous : ∀ r∈Ico t₀ 1,Continuous (B r)
  concavity : ∀ r,ConcaveOn ℝ (Ici 0) (m r)
  magnetizationDerivative : ∀ r z,HasDerivAt (m r) (A r z) z
  secondDerivative : ∀ r∈Ico t₀ 1,∀ z, HasDerivAt (A r) (B r z) z
  derivativeEnvelope : ∀ r∈Ico t₀ 1,∀ z,A r z≤L/Real.sqrt (1-r)
  tanhBarrier : ∀ r∈Ico t₀ 1,∀ z,0≤z→Real.tanh (γ r*z)≤m r z
  heatValue : ∀ r∈Ico t₀ 1,b≤m r (Real.sqrt (1-r))
  heatDecay : ∀ r∈Ico t₀ 1,∀ z,1-(m r z)^2≤D*Real.exp (-β*(z/Real.sqrt (1-r))^2)
  thirdDerivativeGaussian : ∀ r∈Ico t₀ 1,∀ z,
    |D₃ r z|≤LD/(Real.sqrt (1-r))^3*Real.exp (-βD*(z/Real.sqrt (1-r))^2)
  ratioLower : ∀ r∈Ico t₀ 1,∀ z,Real.exp (-z^2/(2*r)-γ r*|z|)*p r 0≤p r z
  ratioUpper : ∀ r∈Ico t₀ 1,∀ z,p r z≤p r 0*Real.exp (γ r*|z|)
  integrableContact : ∀ r∈Ico t₀ 1,Integrable (fun z=>(1-(m r z)^2)*p r z)
  integrableA2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^2)
  integrableA3 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^3)
  integrableA4 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^4)
  integrableB2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(B r z)^2)
  integrableD2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(D₃ r z)^2)
  contact : ∀ r∈Ico t₀ 1,(∫ z : ℝ,(1-(m r z)^2)*p r z)=1-r
  contactA2 : ∀ r∈Ico t₀ 1,(∫ z : ℝ,p r z*(A r z)^2)=1
  contactB2 : ∀ r∈Ico t₀ 1,(∫ z : ℝ,p r z*(B r z)^2) =
    2*γ r*(∫ z : ℝ,p r z*(A r z)^3)
  derivativeContact : ∀ r∈Ico t₀ 1,2*γp r*(∫ z : ℝ,p r z*(A r z)^3) =
    (∫ z : ℝ,p r z*(D₃ r z)^2)-12*γ r*(∫ z : ℝ,p r z*(A r z*(B r z)^2))+
      6*(γ r)^2*(∫ z : ℝ,p r z*(A r z)^4)
  derivativeCoercivity : ∀ r∈Ico t₀ 1,
    (γ r)^2*(∫ z : ℝ,p r z*(A r z)^4)/1000≤2*γp r*(∫ z : ℝ,p r z*(A r z)^3)

theorem actual_contact_gamma_center_and_prime_family
    (t₀ D β b K L βD LD : ℝ)
    (γ γp : ℝ → ℝ) (p m A B D₃ : ℝ → ℝ → ℝ)
    (ht₀ : (1:ℝ)/2≤t₀) (hD : 0<D) (hβ : 0<β) (hb : 0<b) (hK : 2/b≤K)
    (hL : 0<L) (hβD : 0<βD) (hLD : 0<LD)
    (input : ActualContactAnalyticInputs t₀ D β b K L βD LD γ γp p m A B D₃) :
    (∀ t∈Ico t₀ 1,
      gammaLowerScale D β b K L≤γ t*Real.sqrt (1-t) ∧
      γ t*Real.sqrt (1-t)≤gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L*p t 0≤Real.sqrt (1-t) ∧
      Real.sqrt (1-t)≤gaussianTailCoefficient gammaUpperScale D β*p t 0) ∧
    (∀ t∈Ico t₀ 1,
      gammaPrimeLowerScale D β b K L≤γp t*(Real.sqrt (1-t))^3 ∧
      γp t*(Real.sqrt (1-t))^3≤gammaPrimeUpperScale D β b L βD LD) := by
  have hKpos : 0<K := (div_pos zero_lt_two hb).trans_le hK
  have hh (t : ℝ) (ht : t∈Ico t₀ 1) : 0<Real.sqrt (1-t) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hh1 (t : ℝ) (ht : t∈Ico t₀ 1) : Real.sqrt (1-t)≤1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨zero_le_one,by nlinarith only [ht₀,ht.1]⟩
  have hCore (t : ℝ) (ht : t∈Ico t₀ 1) :
      gammaLowerScale D β b K L≤γ t*Real.sqrt (1-t) ∧
      γ t*Real.sqrt (1-t)≤gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L*p t 0≤Real.sqrt (1-t) ∧
      Real.sqrt (1-t)≤gaussianTailCoefficient gammaUpperScale D β*p t 0 :=
    gamma_and_center_orders_from_original_contact_inputs t (Real.sqrt (1-t)) (γ t)
      D β b K L (p t) (m t) (A t) (B t) (ht₀.trans ht.1) (hh t ht) (hh1 t ht)
      (Real.sq_sqrt (sub_nonneg.mpr ht.2.le)) (input.gammaNonnegative t) hD hβ hb hK hL
      (input.pNonnegative t) (input.pCenterPositive t ht) (input.magnetizationBound t)
      (input.magnetizationOdd t) (input.magnetizationZero t) (input.derivativeContinuous t ht)
      (input.curvatureContinuous t ht) (input.concavity t) (input.magnetizationDerivative t)
      (input.secondDerivative t ht) (input.derivativeEnvelope t ht) (input.tanhBarrier t ht)
      (input.heatValue t ht) (input.heatDecay t ht) (input.ratioLower t ht) (input.ratioUpper t ht)
      (input.integrableContact t ht) (input.integrableA2 t ht) (input.integrableA3 t ht)
      (input.integrableB2 t ht) (input.contact t ht) (input.contactA2 t ht) (input.contactB2 t ht)
  refine ⟨hCore,?_⟩
  intro t ht
  exact gamma_prime_sharp_endpoint_after_actual_gamma_and_center t (Real.sqrt (1-t)) (γ t) (γp t)
    D β b K L βD LD (p t) (m t) (A t) (B t) (D₃ t) (ht₀.trans ht.1) (hh t ht) (hh1 t ht)
    hD hβ hb hKpos hL hβD hLD (input.gammaNonnegative t) (hCore t ht)
    (input.pNonnegative t) (input.ratioLower t ht) (input.ratioUpper t ht)
    (input.magnetizationZero t) (input.heatValue t ht) (input.derivativeContinuous t ht)
    (input.derivativeNonnegative t) (input.derivativeEnvelope t ht) (input.magnetizationDerivative t)
    (input.thirdDerivativeGaussian t ht) (input.integrableA2 t ht) (input.integrableA3 t ht)
    (input.integrableA4 t ht) (input.integrableD2 t ht) (input.contactA2 t ht)
    (input.derivativeContact t ht) (input.derivativeCoercivity t ht)

#print axioms actual_contact_gamma_center_and_prime_family

end
end SKPankov
