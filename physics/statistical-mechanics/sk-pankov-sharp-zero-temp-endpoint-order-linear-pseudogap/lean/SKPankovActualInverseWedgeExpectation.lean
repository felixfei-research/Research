import SKPankovActualWedgeDensityWeights

/-! Apply the actual random-weight bounds to the original inverse density
formula. Brownian supplies the ordinary exponential-moment upper bound
and the probability of its small-oscillation event. The spatial linear
preterminal estimate follows, without positing that estimate. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_wedge_density_expectation_two_sided
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ℝ → ℝ) (W Y : Ω → ℝ → ℝ) (m A : ℝ → ℝ → ℝ)
    (t x k Cγ : ℝ) (hx : 0<x) (hk : 0<k) (hCγ : 0≤Cγ)
    (ht : t<1) (hst : 1-(k*x)^2≤t)
    (hSmall : 2*Cγ*k≤1/8)
    (hγ : IntervalIntegrable γ volume (1-(k*x)^2) t)
    (hRate : ∀ r∈Icc (1-(k*x)^2) t,γ r≤Cγ/Real.sqrt (1-r))
    (hNN : ∀ r,0≤γ r) (hM : ∀ r y,|m r y|≤1) (hm0 : ∀ r,m r 0=0)
    (hEven : ∀ r y,A r (-y)=A r y) (hANN : ∀ r y,0≤A r y)
    (hConc : ∀ r,ConcaveOn ℝ (Ici 0) (m r))
    (hDeriv : ∀ r y,HasDerivAt (m r) (A r y) y)
    (hPath : ∀ᵐ ω ∂P,
      ContinuousOn (fun r=>γ r*m r (Y ω r)) (Icc (1-(k*x)^2) t) ∧
      IntervalIntegrable (fun r=>γ r*A r (Y ω r)) volume (1-(k*x)^2) t ∧
      (∀ r∈Icc (1-(k*x)^2) t,Y ω r=x-(W ω t-W ω r)-∫ v in r..t,γ v*m v (Y ω v)))
    (p : ℝ → ℝ) (hp : ∀ y,0≤p y) (L U a : ℝ) (hL : 0<L) (hU : 0<U) (ha : 0≤a)
    (hUpper : ∀ y,p y≤U*(k*x)*Real.exp (a*|y|/(k*x)))
    (hLower : ∀ y,|y|≤(5/(4*k))*(k*x)→L*(k*x)≤p y)
    (G : Set Ω) (hG : MeasurableSet G) (q : ℝ) (hq : 0<q) (hqG : q≤P.real G)
    (hGood : ∀ᵐ ω ∂P,ω∈G→∀ r∈Icc (1-(k*x)^2) t,|W ω t-W ω r|≤x/8)
    (H : ℝ) (hMomentI : Integrable (fun ω=>Real.exp (a*|W ω t-W ω (1-(k*x)^2)|/(k*x))) P)
    (hMoment : (∫ ω,Real.exp (a*|W ω t-W ω (1-(k*x)^2)|/(k*x)) ∂P)≤H)
    (p_t : ℝ) (hMeas : AEStronglyMeasurable (fun ω=>
      p (Y ω (1-(k*x)^2))*Real.exp (-(∫ r in (1-(k*x)^2)..t,γ r*A r (Y ω r)))) P)
    (hDensity : p_t=∫ ω,p (Y ω (1-(k*x)^2))*Real.exp (-(∫ r in (1-(k*x)^2)..t,γ r*A r (Y ω r))) ∂P) :
    (q*L*k*Real.exp (-(1/4:ℝ)))*x≤p_t ∧ p_t≤(U*k*Real.exp (9*a/(8*k))*H)*x := by
  let s := 1-(k*x)^2
  let F (ω : Ω) := p (Y ω s)*Real.exp (-(∫ r in s..t,γ r*A r (Y ω r)))
  let E (ω : Ω) := Real.exp (a*|W ω t-W ω s|/(k*x))
  let B := U*(k*x)*Real.exp (9*a/(8*k))
  let l := L*(k*x)*Real.exp (-(1/4:ℝ))
  have hBudget : (∫ r in s..t,γ r)≤x/8 := by
    have h := actual_inverse_heat_scale_drift_budget γ (k*x) t Cγ (mul_pos hk hx).le hst ht hCγ hγ hRate
    change (∫ r in s..t,γ r)≤2*Cγ*(k*x) at h
    have he := mul_le_mul_of_nonneg_right hSmall hx.le
    linarith only [h,he]
  have hUp : ∀ᵐ ω ∂P, 0≤F ω ∧ F ω≤B*E ω := by
    filter_upwards [hPath] with ω hω
    exact actual_wedge_density_upper_weight γ (W ω) (Y ω) m A s t x k hst hx hk hγ hNN hM
      hANN hω.1 hω.2.2 hBudget p hp U a hU.le ha hUpper
  have hBI : Integrable (fun ω=>B*E ω) P := hMomentI.const_mul B
  have hFI : Integrable F P := hBI.mono' hMeas (hUp.mono fun ω h => by
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2)
  have hLow : ∀ᵐ ω ∂P,G.indicator (fun _=>l) ω≤F ω := by
    filter_upwards [hPath,hGood,hUp] with ω hω hgood hupper
    by_cases hmem : ω∈G
    · rw [indicator_of_mem hmem]
      exact actual_wedge_good_event_lower_weight γ (W ω) (Y ω) m A s t x k hst hx hk hγ hNN
        hM hm0 hEven hANN hConc hDeriv hω.1 hω.2.1 hω.2.2 hBudget (hgood hmem) p L hL.le hLower
    · rw [indicator_of_notMem hmem]
      exact hupper.1
  have hLI : Integrable (G.indicator fun _=>l) P := (integrable_const _).indicator hG
  have hLowerI := integral_mono_ae hLI hFI hLow
  rw [integral_indicator_const l hG,smul_eq_mul] at hLowerI
  have hUpperI := integral_mono_ae hFI hBI (hUp.mono fun _ h=>h.2)
  rw [integral_const_mul] at hUpperI
  change p_t=∫ ω,F ω ∂P at hDensity
  rw [←hDensity] at hLowerI hUpperI
  have hlNN : 0≤l := by dsimp [l]; positivity
  have hBNN : 0≤B := by dsimp [B]; positivity
  have hLQ := (mul_le_mul_of_nonneg_right hqG hlNN).trans hLowerI
  have hUH := hUpperI.trans (mul_le_mul_of_nonneg_left hMoment hBNN)
  dsimp [l] at hLQ
  dsimp [B] at hUH
  constructor
  · convert hLQ using 1 <;> ring
  · convert hUH using 1 <;> ring

#print axioms actual_wedge_density_expectation_two_sided

end
end SKPankov
