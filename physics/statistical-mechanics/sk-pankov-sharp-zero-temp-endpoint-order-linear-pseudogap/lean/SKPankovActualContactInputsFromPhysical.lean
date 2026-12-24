import SKPankovActualContactFromMomentLaws

/-! Assemble the prior contact-family hypotheses without supplying the
density-ratio inequalities or the resulting contact equations. They
are derived from the original cited tilted bridge identity and
log-concavity, the probability-moment Itô laws, and the full-support
identity. The remaining analytic estimates are explicit. -/

open Set Filter MeasureTheory
open scoped Topology

namespace SKPankov
noncomputable section

structure ActualContactPrimitiveRegularity
    (t₀ D β b L βD LD : ℝ) (γ γp : ℝ → ℝ) (p m A B D₃ : ℝ → ℝ → ℝ) : Prop where
  gammaNonnegative : ∀ r,0≤γ r
  gammaDerivative : ∀ r∈Ico t₀ 1,HasDerivAt γ (γp r) r
  pNonnegative : ∀ r z,0≤p r z
  magnetizationBound : ∀ r z,|m r z|≤1
  magnetizationOdd : ∀ r z,m r (-z)= -m r z
  magnetizationZero : ∀ r,m r 0=0
  derivativeNonnegative : ∀ r z,0≤A r z
  derivativeContinuous : ∀ r∈Ico t₀ 1,Continuous (A r)
  curvatureContinuous : ∀ r∈Ico t₀ 1,Continuous (B r)
  concavity : ∀ r,ConcaveOn ℝ (Ici 0) (m r)
  magnetizationDerivative : ∀ r z,HasDerivAt (m r) (A r z) z
  secondDerivative : ∀ r∈Ico t₀ 1,∀ z,HasDerivAt (A r) (B r z) z
  thirdDerivative : ∀ r∈Ico t₀ 1,∀ z,HasDerivAt (B r) (D₃ r z) z
  derivativeEnvelope : ∀ r∈Ico t₀ 1,∀ z,A r z≤L/Real.sqrt (1-r)
  tanhBarrier : ∀ r∈Ico t₀ 1,∀ z,0≤z→Real.tanh (γ r*z)≤m r z
  heatValue : ∀ r∈Ico t₀ 1,b≤m r (Real.sqrt (1-r))
  heatDecay : ∀ r∈Ico t₀ 1,∀ z,1-(m r z)^2≤D*Real.exp (-β*(z/Real.sqrt (1-r))^2)
  thirdDerivativeGaussian : ∀ r∈Ico t₀ 1,∀ z,|D₃ r z|≤LD/(Real.sqrt (1-r))^3*Real.exp (-βD*(z/Real.sqrt (1-r))^2)
  integrableContact : ∀ r∈Ico t₀ 1,Integrable (fun z=>(1-(m r z)^2)*p r z)
  integrableA2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^2)
  integrableA3 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^3)
  integrableA4 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(A r z)^4)
  integrableB2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(B r z)^2)
  integrableD2 : ∀ r∈Ico t₀ 1,Integrable (fun z=>p r z*(D₃ r z)^2)
  derivativeCoercivity : ∀ r∈Ico t₀ 1,
    (γ r)^2*(∫ z : ℝ,p r z*(A r z)^4)/1000≤2*γp r*(∫ z : ℝ,p r z*(A r z)^3)

structure ActualCitedBridgeFamily
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (t₀ : ℝ) (γ c₀ : ℝ→ℝ) (p u Q : ℝ→ℝ→ℝ)
    (ν : ℝ→Measure ℝ) (U : ℝ→Ω→ℝ→ℝ) : Prop where
  finite : ∀ r,IsFiniteMeasure (ν r)
  positiveConstant : ∀ t∈Ico t₀ 1,0<c₀ t
  mass : ∀ t∈Ico t₀ 1,(ν t).real univ≤γ t
  support : ∀ t∈Ico t₀ 1,∀ᵐ r ∂ν t,r∈Ioc 0 t
  uLipschitz : ∀ r y z,|u r y-u r z|≤|y-z|
  uEven : ∀ t x,u t (-x)=u t x
  uConvex : ∀ t,ConvexOn ℝ univ (u t)
  qPositive : ∀ t∈Ico t₀ 1,∀ x,0<Q t x
  qEven : ∀ t∈Ico t₀ 1,∀ x,Q t (-x)=Q t x
  qLogConcave : ∀ t∈Ico t₀ 1,ConcaveOn ℝ univ (fun x=>Real.log (Q t x))
  pathIntegrable : ∀ t∈Ico t₀ 1,∀ x,∀ᵐ ω ∂P,Integrable (fun r=>u r (U t ω r+(r/t)*x)) (ν t)
  weightIntegrable : ∀ t∈Ico t₀ 1,∀ x,Integrable (fun ω=>
    Real.exp (-(∫ r,u r (U t ω r+(r/t)*x) ∂ν t))) P
  tiltedDensity : ∀ t∈Ico t₀ 1,∀ x,Q t x=p t x*Real.exp (-(γ t*u t x))
  bridgeIdentity : ∀ t∈Ico t₀ 1,∀ x,
    Q t x=(c₀ t/Real.sqrt (2*Real.pi*t))*Real.exp (-x^2/(2*t))*
      (∫ ω,Real.exp (-(∫ r,u r (U t ω r+(r/t)*x) ∂ν t)) ∂P)

structure ActualCitedContactMomentLaws (a : ℝ) (γ γp : ℝ→ℝ)
    (p m A B D₃ : ℝ→ℝ→ℝ) : Prop where
  gammaDerivative : ∀ r∈Ioo a 1,HasDerivAt γ (γp r) r
  densityNorm : ∀ r∈Ioo a 1,(∫ z,p r z)=1
  densityIntegrable : ∀ r∈Ioo a 1,Integrable (p r)
  m2Integrable : ∀ r∈Ioo a 1,Integrable (fun z=>p r z*(m r z)^2)
  fullSupport : ∀ r∈Ioo a 1,(∫ z,p r z*(m r z)^2)=r
  itoM2 : ∀ r∈Ioo a 1,HasDerivAt (fun t=>∫ z,p t z*(m t z)^2)
    (∫ z,p r z*(A r z)^2) r
  itoA2 : ∀ r∈Ioo a 1,HasDerivAt (fun t=>∫ z,p t z*(A t z)^2)
    ((∫ z,p r z*(B r z)^2)-2*γ r*(∫ z,p r z*(A r z)^3)) r
  itoB2 : ∀ r∈Ioo a 1,HasDerivAt (fun t=>∫ z,p t z*(B t z)^2)
    ((∫ z,p r z*(D₃ r z)^2)-6*γ r*(∫ z,p r z*(A r z*(B r z)^2))) r
  itoA3 : ∀ r∈Ioo a 1,HasDerivAt (fun t=>∫ z,p t z*(A t z)^3)
    (3*(∫ z,p r z*(A r z*(B r z)^2))-3*γ r*(∫ z,p r z*(A r z)^4)) r

theorem actual_contact_analytic_inputs_derived_from_bridge_and_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a t₀ D β b K L βD LD : ℝ) (ha : a<t₀) (ht₀ : 0<t₀)
    (γ γp c₀ : ℝ→ℝ) (p m A B D₃ u Q : ℝ→ℝ→ℝ)
    (ν : ℝ→Measure ℝ) (U : ℝ→Ω→ℝ→ℝ)
    (primitive : ActualContactPrimitiveRegularity t₀ D β b L βD LD γ γp p m A B D₃)
    (bridge : ActualCitedBridgeFamily P t₀ γ c₀ p u Q ν U)
    (mom : ActualCitedContactMomentLaws a γ γp p m A B D₃) :
    ActualContactAnalyticInputs t₀ D β b K L βD LD γ γp p m A B D₃ := by
  obtain ⟨hC,hA₂,hB₂,hDer⟩ := actual_contact_and_derivative_from_moment_laws a 1 γ γp p m A B D₃
    mom.gammaDerivative mom.densityNorm mom.densityIntegrable mom.m2Integrable mom.fullSupport
    mom.itoM2 mom.itoA2 mom.itoB2 mom.itoA3
  have hIn (t : ℝ) (ht : t∈Ico t₀ 1) : t∈Ioo a 1 := ⟨ha.trans_le ht.1,ht.2⟩
  have hRatio (t : ℝ) (ht : t∈Ico t₀ 1) (x : ℝ) :
      Real.exp (-x^2/(2*t)-γ t*|x|)*p t 0≤p t x ∧ p t x≤p t 0*Real.exp (γ t*|x|) := by
    letI := bridge.finite t
    exact actual_density_ratio_from_tilted_bridge P (ν t) t (γ t) (c₀ t)
      (ht₀.trans_le ht.1) (primitive.gammaNonnegative t) (bridge.positiveConstant t ht)
      (bridge.mass t ht) (bridge.support t ht) u (U t) (p t) (Q t) bridge.uLipschitz
      (bridge.uEven t) (bridge.uConvex t) (bridge.qPositive t ht) (bridge.qEven t ht)
      (bridge.qLogConcave t ht) (bridge.pathIntegrable t ht) (bridge.weightIntegrable t ht)
      (bridge.tiltedDensity t ht) (bridge.bridgeIdentity t ht) x
  have hp₀ (t : ℝ) (ht : t∈Ico t₀ 1) : 0<p t 0 := by
    have h := bridge.qPositive t ht 0
    rw [bridge.tiltedDensity t ht] at h
    exact pos_of_mul_pos_left h (Real.exp_pos _).le
  exact {
    gammaNonnegative := primitive.gammaNonnegative
    gammaDerivative := primitive.gammaDerivative
    pNonnegative := primitive.pNonnegative
    pCenterPositive := hp₀
    magnetizationBound := primitive.magnetizationBound
    magnetizationOdd := primitive.magnetizationOdd
    magnetizationZero := primitive.magnetizationZero
    derivativeNonnegative := primitive.derivativeNonnegative
    derivativeContinuous := primitive.derivativeContinuous
    curvatureContinuous := primitive.curvatureContinuous
    concavity := primitive.concavity
    magnetizationDerivative := primitive.magnetizationDerivative
    secondDerivative := primitive.secondDerivative
    derivativeEnvelope := primitive.derivativeEnvelope
    tanhBarrier := primitive.tanhBarrier
    heatValue := primitive.heatValue
    heatDecay := primitive.heatDecay
    thirdDerivativeGaussian := primitive.thirdDerivativeGaussian
    ratioLower := fun t ht x=>(hRatio t ht x).1
    ratioUpper := fun t ht x=>(hRatio t ht x).2
    integrableContact := primitive.integrableContact
    integrableA2 := primitive.integrableA2
    integrableA3 := primitive.integrableA3
    integrableA4 := primitive.integrableA4
    integrableB2 := primitive.integrableB2
    integrableD2 := primitive.integrableD2
    contact := fun t ht=>hC t (hIn t ht)
    contactA2 := fun t ht=>hA₂ t (hIn t ht)
    contactB2 := fun t ht=>hB₂ t (hIn t ht)
    derivativeContact := fun t ht=>hDer t (hIn t ht)
    derivativeCoercivity := primitive.derivativeCoercivity }

#print axioms actual_contact_analytic_inputs_derived_from_bridge_and_moments

end
end SKPankov
