import ZwartResidualNormalization
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty
open ZwartStationary
variable {I Mark Ω Ξ D : Type*} [DecidableEq I] [Inhabited Mark] [MeasurableSpace Mark]
  [MeasurableSpace Ω] [MeasurableSpace Ξ] [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

noncomputable def physicalInitial (X : ℕ → Ω → Trace I) (r : ℕ) (ω : Ω) : ℝ :=
  joinedStatW X r ω 0 / (r:ℝ)

structure PhysicalReferenceCore (stat : ℕ→Measure Ω) (κ : Measure Mark)
    (X : ℕ → Ω → Trace I) (emptyW emptyQ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (e m moment2 β₀ : ℝ) (T T₀ : ℝ≥0) : Prop where
  initialEndpointCLT : Tendsto (fun r=>stat r ((physicalInitial X r)⁻¹' Iic (1:ℝ))) atTop
    (𝓝 (expMeasure (β₀/e) (Iic 1)))
  netEndpointCLT : Tendsto (fun r : ℕ=>stat r ((fun ω=>Y r ω (T₀*(r:ℝ)^2)-physicalInitial X r ω)⁻¹' Iio (-1:ℝ))) atTop
    (𝓝 (gaussianReal (-β₀*(T₀:ℝ)) (Real.toNNReal (moment2/m*(T₀:ℝ))) (Iio (-1))))
  independent : ∀ r : ℕ,IndepFun (physicalInitial X r) (fun ω=>Y r ω (T₀*(r:ℝ)^2)-physicalInitial X r ω) (stat r)
  nonnegativeStart : ∀ r ω,0≤Y r ω 0
  rightContinuous : ∀ (r : ℕ) (ω : Ω) (t : ℝ),t∈Icc 0 (T₀*(r:ℝ)^2) →
    ContinuousWithinAt (Y r ω) (Ici t) t
  noNegativeJump : ∀ (r : ℕ) (ω : Ω) (t : ℝ),t∈Ioc 0 (T₀*(r:ℝ)^2) →
    ∃ u≤Y r ω t,Tendsto (Y r ω) (𝓝[<] t) (𝓝 u)
  reflectedPhysical : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t ∈ Icc 0 (T₀*(r:ℝ)^2) →
    joinedStatW X r ω t = (r:ℝ) * reflectedWork (Y r ω) t
  physicalFirstZero : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t ∈ Icc 0 (T₀*(r:ℝ)^2) →
    joinedStatW X r ω t = 0 → τ r ω ∈ Icc 0 (T₀*(r:ℝ)^2)
  strongMarkov : ∀ η>0,∀ᶠ r : ℕ in atTop,
    stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2) ∧
      DiffusiveFailure e η T r (fun t=>joinedStatW X r ω (τ r ω+t)) (fun t=>joinedStatQ X r ω (τ r ω+t))} =
    stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2)}*
      physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ
        {ω | DiffusiveFailure e η T r (emptyW r ω) (emptyQ r ω)}
  measurableSSCFails : ∀ η>0,∀ r,MeasurableSet {ω | DiffusiveFailure e η T r (emptyW r ω) (emptyQ r ω)}theorem zwart_compact_horizon_original_join
    (rate : ℕ→ℝ≥0) {m moment2 β₀ β : ℝ} (hm : 0<m) (h2 : 0<moment2) (hβ₀ : 0<β₀)
    (hHeavy : Tendsto (fun r : ℕ=>(r:ℝ)*(1-(rate r:ℝ)*m)) atTop (𝓝 β))
    (stat : ℕ→Measure Ω) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (X : ℕ → Ω → Trace I) (emptyW emptyQ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (T T₀ : ℝ≥0) (hT : 0<T) (hT₀ : 0<T₀)
    (service : Mark → ℝ) (hservice : Measurable service)
    (hservice_nonnegative : ∀ᵐ s ∂Measure.map service κ, 0 ≤ s)
    (hservice_integrable : Integrable id (Measure.map service κ))
    (hservice_square : Integrable (fun s : ℝ => s^2) (Measure.map service κ))
    (hservice_mean : (∫ s, s ∂Measure.map service κ) = m)
    (hservice_second : (∫ s, s^2 ∂Measure.map service κ) = moment2)
    (U : ℕ → ℝ)
    (stationary : JoinedStationaryInputs stat X U
      (stationaryResidual (Measure.map service κ) m) (Measure.map service κ) m β₀ T T₀)
    (ref : PhysicalReferenceCore stat κ X emptyW emptyQ τ Y
      (moment2/(2*m)) m moment2 β₀ T T₀)
    (code : (ℝ→ℝ)→D) (driver : Ξ→ℝ→ℝ) (brown : Measure Ξ)
    (hB : ∀ ξ t,0≤t→BddBelow ((fun s=>(-β)*s+Real.sqrt (moment2/m)*driver ξ s) '' Icc 0 t))
    (hIdentityTimeChange : ∀ (f g : ℝ→ℝ) (δ : ℝ),
      (∀ t∈Icc 0 (T:ℝ),|f t-g t|≤δ)→dist (code f) (code g)≤δ)
    (hq : ∀ r,Measurable (fun p=>code (scaledQueue r (emptyQ r p))))
    (hw : ∀ r,Measurable (fun p=>code (scaledWork (moment2/(2*m)) r (emptyW r p))))
    (hWorkloadFCLT : ∀ (f : D→ℝ) (L : ℝ≥0) (M : ℝ),
      LipschitzWith L f→0≤M→(∀ p,|f p|≤M)→
      Tendsto (fun r : ℕ=>∫ p,f (code (scaledWork (moment2/(2*m)) r (emptyW r p)))
         ∂physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ) atTop
        (𝓝 (∫ ξ,f (code (fun t=>if 0≤t then
          reflectedWork (fun s=>(-β)*s+Real.sqrt (moment2/m)*driver ξ s) t/(moment2/(2*m)) else 0)) ∂brown))) :
    (∀ η>0,Tendsto (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ
      {p | DiffusiveFailure (moment2/(2*m)) η T r (emptyW r p) (emptyQ r p)}) atTop (𝓝 0)) ∧
    (∀ (f : D→ℝ) (L : ℝ≥0) (M : ℝ),LipschitzWith L f→0≤M→(∀ p,|f p|≤M)→
      Tendsto (fun r : ℕ=>∫ p,f (code (scaledQueue r (emptyQ r p)))
        ∂physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ) atTop
       (𝓝 (∫ ξ,f (code (fun t=>if 0≤t then
          reflectedWork (fun s=>(-β/(moment2/(2*m)))*s+Real.sqrt (2/(moment2/(2*m)))*driver ξ s) t else 0)) ∂brown))) := by
  let σ := Measure.map service κ
  haveI : IsProbabilityMeasure σ := Measure.isProbabilityMeasure_map hservice.aemeasurable
  let ν := stationaryResidual σ m
  haveI : IsProbabilityMeasure ν :=
    stationaryResidual_probability σ hservice_nonnegative hservice_integrable hm hservice_mean
  obtain ⟨hν,hμ⟩ := stationaryResidual_firstMoment σ hservice_nonnegative hservice_square hm
  rw [hservice_second] at hμ
  have hRef : JoinedReferenceCore stat κ (joinedStatW X) (joinedStatQ X) emptyW emptyQ τ
      (physicalInitial X) Y (moment2/(2*m)) m moment2 β₀ T T₀ := by
    refine ⟨ref.initialEndpointCLT, ref.netEndpointCLT, ref.independent, ref.nonnegativeStart,
      ref.rightContinuous, ref.noNegativeJump, ?_,ref.strongMarkov,ref.measurableSSCFails⟩
    intro r ω t ht hzero
    apply ref.physicalFirstZero r ω t ht
    rw [ref.reflectedPhysical r ω t ht, hzero, mul_zero]
  exact zwart_composed_empty_start_all_drifts rate hm h2 hβ₀ hHeavy stat κ X
    emptyW emptyQ τ (physicalInitial X) Y T T₀ hT hT₀ U ν σ hν hservice_square hμ
    stationary hRef code driver brown hB hIdentityTimeChange hq hw hWorkloadFCLT

#print axioms zwart_compact_horizon_original_join
#print axioms joined_stationary_SSC
#print axioms stationaryResidual_probability
#print axioms stationaryResidual_firstMoment
end ZwartEmpty
