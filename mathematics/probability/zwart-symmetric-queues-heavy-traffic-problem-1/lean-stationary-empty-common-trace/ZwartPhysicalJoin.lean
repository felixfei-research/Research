import ZwartStationaryMain
import ZwartFullTransfer
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty
open ZwartStationary
variable {I Mark Ω Ξ D : Type*} [DecidableEq I] [Inhabited Mark] [MeasurableSpace Mark]
  [MeasurableSpace Ω] [MeasurableSpace Ξ] [PseudoMetricSpace D] [MeasurableSpace D] [BorelSpace D]

noncomputable def joinedStatW (X : ℕ → Ω → Trace I) (n : ℕ) (x : Ω) (t : ℝ) : ℝ :=
  (X n x).workload t

noncomputable def joinedStatQ (X : ℕ → Ω → Trace I) (n : ℕ) (x : Ω) (t : ℝ) : ℝ :=
  ((X n x).active t).card

def joinedHorizon (T T₀ : ℝ≥0) (n : ℕ) : ℝ := ((T + T₀ : ℝ≥0) : ℝ) * (n:ℝ)^2

noncomputable def joinedRate (m β₀ : ℝ) (n : ℕ) : ℝ := stableReference m β₀ n

structure JoinedStationaryInputs (stat : ℕ → Measure Ω) (X : ℕ → Ω → Trace I)
    (U : ℕ → ℝ) (ν σ : Measure ℝ) (m β₀ : ℝ) (T T₀ : ℝ≥0) where
  cap : ℝ
  firstCount : ℝ
  cap_nonnegative : 0 ≤ cap
  firstCount_nonnegative : 0 ≤ firstCount
  rate_budget : ∀ᶠ n in atTop, 0 ≤ joinedRate m β₀ n ∧ 0 ≤ U n ∧
    joinedRate m β₀ n * U n ≤ cap * (n:ℝ)^2
  law : ∀ n, KellyCampbell (stat n) (X n) ν σ (joinedRate m β₀ n) (U n)
  initial_Kelly_count : ∀ᶠ n in atTop, ∀ K > 0,
    stat n {x | ((X n x).post K 0).Nonempty} ≤ ENNReal.ofReal (firstCount*(n:ℝ)*ν.real (Ioi K))
  independent_mark_count : ∀ᶠ n in atTop, ∀ K > 0,
    stat n {x | ((X n x).eligible K (U n)).Nonempty} ≤
      ENNReal.ofReal (stationIntensity (joinedRate m β₀ n) (U n) σ K)
  coarse : CoarseQueueInputs stat X U (fun n => (n:ℝ)) (∫ x, x ∂ν)
  fine : ∀ δ > 0, FineQueueInputs stat X (joinedHorizon T T₀) U (fun n => (n:ℝ)) ν δ

theorem joined_stationary_SSC
    (stat : ℕ → Measure Ω) (X : ℕ → Ω → Trace I) (U : ℕ → ℝ)
    (ν σ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : Integrable id ν) (hσ : Integrable (fun y : ℝ => y^2) σ)
    {e m β₀ : ℝ} (he : 0 < e) (hMean : (∫ x, x ∂ν)=e)
    (T T₀ : ℝ≥0) (H : JoinedStationaryInputs stat X U ν σ m β₀ T T₀) :
    ∀ η > 0, Tendsto (fun r => stat r {ω |
      DiffusiveFailure e η (T+T₀) r (joinedStatW X r ω) (joinedStatQ X r ω)}) atTop (𝓝 0) := by
  have hs := stationary_uniform_ssc_from_original_inputs stat X (joinedHorizon T T₀) U
    (fun n => (n:ℝ)) (joinedRate m β₀) ν σ hν hσ (hMean.symm ▸ he)
    H.cap_nonnegative H.firstCount_nonnegative tendsto_natCast_atTop_atTop H.rate_budget
    H.law H.initial_Kelly_count H.independent_mark_count H.coarse H.fine
  intro η hη
  simpa only [hMean, joinedHorizon, joinedStatW, joinedStatQ, DiffusiveFailure, SSCFailure]
    using hs η hη

structure JoinedReferenceCore (stat : ℕ→Measure Ω) (κ : Measure Mark)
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
  measurableSSCFails : ∀ η>0,∀ r,MeasurableSet {ω | DiffusiveFailure e η T r (emptyW r ω) (emptyQ r ω)}
theorem zwart_composed_empty_start_all_drifts
    (rate : ℕ→ℝ≥0) {m moment2 β₀ β : ℝ} (hm : 0<m) (h2 : 0<moment2) (hβ₀ : 0<β₀)
    (hHeavy : Tendsto (fun r : ℕ=>(r:ℝ)*(1-(rate r:ℝ)*m)) atTop (𝓝 β))
    (stat : ℕ→Measure Ω) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (X : ℕ → Ω → Trace I) (emptyW emptyQ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Winit : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (T T₀ : ℝ≥0) (hT : 0<T) (hT₀ : 0<T₀)
    (U : ℕ → ℝ) (ν σ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (hν : Integrable id ν) (hσ : Integrable (fun y : ℝ => y^2) σ)
    (hResidualMean : (∫ x, x ∂ν) = moment2/(2*m))
    (stationary : JoinedStationaryInputs stat X U ν σ m β₀ T T₀)
    (ref : JoinedReferenceCore stat κ (joinedStatW X) (joinedStatQ X) emptyW emptyQ τ Winit Y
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
  have hssc := joined_stationary_SSC stat X U ν σ hν hσ
    (div_pos h2 (by positivity)) hResidualMean T T₀ stationary
  have hRef : ReferenceInputs stat κ (joinedStatW X) (joinedStatQ X) emptyW emptyQ τ Winit Y
      (moment2/(2*m)) m moment2 β₀ T T₀ :=
    ⟨ref.initialEndpointCLT, ref.netEndpointCLT, ref.independent, ref.nonnegativeStart,
      ref.rightContinuous, ref.noNegativeJump, ref.firstZero, ref.strongMarkov, hssc,
      ref.measurableSSCFails⟩
  exact zwart_actual_empty_start_all_drifts rate hm h2 hβ₀ hHeavy stat κ
    (joinedStatW X) (joinedStatQ X) emptyW emptyQ τ Winit Y T T₀ hT hT₀ hRef
    code driver brown hB hIdentityTimeChange hq hw hWorkloadFCLT

#print axioms joined_stationary_SSC
#print axioms zwart_composed_empty_start_all_drifts
end ZwartEmpty
