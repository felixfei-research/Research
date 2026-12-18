import ZwartActualRBM
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty
variable {Mark Ω Ξ D : Type*} [Inhabited Mark] [MeasurableSpace Mark]
  [MeasurableSpace Ω] [MeasurableSpace Ξ] [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

theorem positive_exponential_launch_bound {r C : ℝ} (hr : 0<r) (hC : 0<C) :
    0<expMeasure r (Iic C) := by
  letI := isProbabilityMeasure_expMeasure hr
  have hF : 0<(expMeasure r).real (Iic C) := by
    rw [←cdf_eq_real,cdf_expMeasure_eq hr,if_pos hC.le]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hr hC)))
  exact ENNReal.toReal_pos_iff.mp hF |>.1

theorem positive_gaussian_launch_bound (m C : ℝ) {v : ℝ≥0} (hv : 0<v) :
    0<gaussianReal m v (Iio C) := by
  by_contra! hz
  have hz0 := bot_unique hz
  have hh := (gaussianReal_absolutelyContinuous' m hv.ne') hz0
  have hh' : (1:ℝ≥0∞)≤volume (Iio C) := by
    have hs : Ioo (C-1) C⊆Iio C := Ioo_subset_Iio_self
    have HM := measure_mono (μ:=volume) hs
    rw [Real.volume_Ioo,show C-(C-1)=(1:ℝ) by ring,ENNReal.ofReal_one] at HM
    exact HM
  rw [hh] at hh'
  norm_num at hh'

/-- The stationary stage and the named strong Markov/endpoint CLT data,
before doing any transfer to the empty queue. The unreflected trace Y is
scaled by the diffusion spatial factor, at physical sample times. -/
structure ReferenceInputs (stat : ℕ→Measure Ω) (κ : Measure Mark)
    (statW statQ : ℕ→Ω→ℝ→ℝ) (emptyW emptyQ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Winit : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (e m moment2 β₀ : ℝ) (T T₀ : ℝ≥0) : Prop where
  initialEndpointCLT : Tendsto (fun r=>stat r ((Winit r)⁻¹' Iic (1:ℝ))) atTop
    (𝓝 (expMeasure (β₀/e) (Iic 1)))
  netEndpointCLT : Tendsto (fun r : ℕ=>stat r ((fun ω=>Y r ω (T₀*(r:ℝ)^2)-Winit r ω)⁻¹' Iio (-1:ℝ))) atTop
    (𝓝 (gaussianReal (-β₀*(T₀:ℝ)) (Real.toNNReal (moment2/m*(T₀:ℝ))) (Iio (-1))))
  independent : ∀ r : ℕ,IndepFun (Winit r) (fun ω=>Y r ω (T₀*(r:ℝ)^2)-Winit r ω) (stat r)
  nonnegativeStart : ∀ r ω,0≤Y r ω 0
  rightContinuous : ∀ (r : ℕ) (ω : Ω) (t : ℝ),t∈Icc 0 (T₀*(r:ℝ)^2) →
    ContinuousWithinAt (Y r ω) (Ici t) t
  noNegativeJump : ∀ (r : ℕ) (ω : Ω) (t : ℝ),t∈Ioc 0 (T₀*(r:ℝ)^2) →
    ∃ u≤Y r ω t,Tendsto (Y r ω) (𝓝[<] t) (𝓝 u)
  firstZero : ∀ (r : ℕ) (ω : Ω) (t : ℝ),t∈Icc 0 (T₀*(r:ℝ)^2) →
    reflectedWork (Y r ω) t=0 → τ r ω∈Icc 0 (T₀*(r:ℝ)^2)
  strongMarkov : ∀ η>0,∀ᶠ r : ℕ in atTop,
    stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2) ∧
      DiffusiveFailure e η T r (fun t=>statW r ω (τ r ω+t)) (fun t=>statQ r ω (τ r ω+t))} =
    stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2)}*
      physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ
        {ω | DiffusiveFailure e η T r (emptyW r ω) (emptyQ r ω)}
  stationarySSC : ∀ η>0,Tendsto (fun r=>stat r {ω |
    DiffusiveFailure e η (T+T₀) r (statW r ω) (statQ r ω)}) atTop (𝓝 0)
  measurableSSCFails : ∀ η>0,∀ r,MeasurableSet {ω | DiffusiveFailure e η T r (emptyW r ω) (emptyQ r ω)}

theorem zwart_actual_empty_start_all_drifts
    (rate : ℕ→ℝ≥0) {m moment2 β₀ β : ℝ} (hm : 0<m) (h2 : 0<moment2) (hβ₀ : 0<β₀)
    (hHeavy : Tendsto (fun r : ℕ=>(r:ℝ)*(1-(rate r:ℝ)*m)) atTop (𝓝 β))
    (stat : ℕ→Measure Ω) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (statW statQ : ℕ→Ω→ℝ→ℝ) (emptyW emptyQ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Winit : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (T T₀ : ℝ≥0) (hT : 0<T) (hT₀ : 0<T₀)
    (ref : ReferenceInputs stat κ statW statQ emptyW emptyQ τ Winit Y (moment2/(2*m)) m moment2 β₀ T T₀)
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
  let e := moment2/(2*m)
  have he : 0<e := by unfold e; positivity
  let u := expMeasure (β₀/e) (Iic 1)
  let V := Real.toNNReal (moment2/m*(T₀:ℝ))
  let v := gaussianReal (-β₀*(T₀:ℝ)) V (Iio (-1))
  have hu : 0<u := positive_exponential_launch_bound (div_pos hβ₀ he) (by norm_num)
  have hV : 0<V := Real.toNNReal_pos.mpr (by positivity)
  have hv : 0<v := positive_gaussian_launch_bound _ _ hV
  have huT : u<⊤ := by
    letI := isProbabilityMeasure_expMeasure (div_pos hβ₀ he)
    exact measure_lt_top _ _
  have hvT : v<⊤ := measure_lt_top _ _
  have hSSC := actual_empty_start_all_drift_SSC rate hm hHeavy stat κ statW statQ emptyW emptyQ
    τ Winit Y e T T₀ hT hT₀ hu hv huT hvT ref.initialEndpointCLT ref.netEndpointCLT ref.independent
    ref.nonnegativeStart ref.rightContinuous ref.noNegativeJump ref.firstZero ref.strongMarkov ref.stationarySSC ref.measurableSSCFails
  exact ⟨hSSC,queue_Brownian_join_after_SSC rate T hT κ emptyW emptyQ code m moment2 β hm h2
    driver brown hB hIdentityTimeChange hq hw ref.measurableSSCFails hSSC hWorkloadFCLT⟩

end ZwartEmpty
