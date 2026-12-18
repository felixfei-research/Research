import ZwartHeavyChange
import ZwartLaunch
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty
variable {Mark Ω : Type*} [Inhabited Mark] [MeasurableSpace Mark] [MeasurableSpace Ω]

def DiffusiveFailure (e η : ℝ) (T : ℝ≥0) (r : ℕ) (W Q : ℝ→ℝ) : Prop :=
  SSCFailure e (η*r) (T*(r:ℝ)^2) W Q

theorem empty_start_reference_SSC
    (stat : ℕ→Measure Ω) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (W Q : ℕ→Ω→ℝ→ℝ) (W₀ Q₀ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Winit : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (e η m β₀ : ℝ) (T T₀ : ℝ≥0) (hT₀ : 0<T₀)
    {C : ℝ} {u v : ℝ≥0∞} (hu : 0<u) (hv : 0<v) (huT : u<⊤) (hvT : v<⊤)
    (hstart : Tendsto (fun r=>stat r ((Winit r)⁻¹' Iic C)) atTop (𝓝 u))
    (hend : Tendsto (fun r : ℕ=>stat r ((fun ω=>Y r ω (T₀*(r:ℝ)^2)-Winit r ω)⁻¹' Iio (-C))) atTop (𝓝 v))
    (hIndep : ∀ r : ℕ,IndepFun (Winit r) (fun ω=>Y r ω (T₀*(r:ℝ)^2)-Winit r ω) (stat r))
    (h0 : ∀ r ω,0≤Y r ω 0)
    (hRight : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Icc 0 (T₀*(r:ℝ)^2) →
      ContinuousWithinAt (Y r ω) (Ici t) t)
    (hNoNegativeJump : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Ioc 0 (T₀*(r:ℝ)^2) →
      ∃ u≤Y r ω t,Tendsto (Y r ω) (𝓝[<] t) (𝓝 u))
    (hFirstHit : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Icc 0 (T₀*(r:ℝ)^2) →
      reflectedWork (Y r ω) t=0 → τ r ω∈Icc 0 (T₀*(r:ℝ)^2))
    (hMarkov : ∀ᶠ r : ℕ in atTop,
      stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2) ∧
        DiffusiveFailure e η T r (fun t=>W r ω (τ r ω+t)) (fun t=>Q r ω (τ r ω+t))} =
      stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2)}*
        physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ
          {ω | DiffusiveFailure e η T r (W₀ r ω) (Q₀ r ω)})
    (hStat : Tendsto (fun r=>stat r {ω | DiffusiveFailure e η (T+T₀) r (W r ω) (Q r ω)}) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ
      {ω | DiffusiveFailure e η T r (W₀ r ω) (Q₀ r ω)}) atTop (𝓝 0) := by
  have hTime : ∀ᶠ r : ℕ in atTop,0<(T₀:ℝ)*(r:ℝ)^2 :=
    (eventually_gt_atTop (0:ℕ)).mono fun r hr=>by positivity
  have hLaunch := positive_stationary_launch stat Winit Y (fun r : ℕ=>(T₀:ℝ)*(r:ℝ)^2) τ
    hu hv huT hvT hstart hend hIndep hTime h0 hRight hNoNegativeJump hFirstHit
  have hStat' : Tendsto (fun r : ℕ=>stat r {ω |
      SSCFailure e (η*r) ((T:ℝ)*(r:ℝ)^2+(T₀:ℝ)*(r:ℝ)^2) (W r ω) (Q r ω)}) atTop (𝓝 0) := by
    simpa only [DiffusiveFailure,NNReal.coe_add,add_mul] using hStat
  exact quantified_regeneration_transfer stat (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ)
    W Q W₀ Q₀ τ (fun r : ℕ=>(T:ℝ)*(r:ℝ)^2) (fun r : ℕ=>(T₀:ℝ)*(r:ℝ)^2) e (fun r : ℕ=>η*r)
    hMarkov hLaunch hStat'

theorem actual_empty_start_all_drift_SSC
    (rate : ℕ→ℝ≥0) {m β₀ β : ℝ} (hm : 0<m)
    (hHeavy : Tendsto (fun r : ℕ=>(r:ℝ)*(1-(rate r:ℝ)*m)) atTop (𝓝 β))
    (stat : ℕ→Measure Ω) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (W Q : ℕ→Ω→ℝ→ℝ) (W₀ Q₀ : ℕ→MarkedPath Mark→ℝ→ℝ)
    (τ : ℕ→Ω→ℝ) (Winit : ℕ→Ω→ℝ) (Y : ℕ→Ω→ℝ→ℝ)
    (e : ℝ) (T T₀ : ℝ≥0) (hT : 0<T) (hT₀ : 0<T₀)
    {C : ℝ} {u v : ℝ≥0∞} (hu : 0<u) (hv : 0<v) (huT : u<⊤) (hvT : v<⊤)
    (hstart : Tendsto (fun r=>stat r ((Winit r)⁻¹' Iic C)) atTop (𝓝 u))
    (hend : Tendsto (fun r : ℕ=>stat r ((fun ω=>Y r ω (T₀*(r:ℝ)^2)-Winit r ω)⁻¹' Iio (-C))) atTop (𝓝 v))
    (hIndep : ∀ r : ℕ,IndepFun (Winit r) (fun ω=>Y r ω (T₀*(r:ℝ)^2)-Winit r ω) (stat r))
    (h0 : ∀ r ω,0≤Y r ω 0)
    (hRight : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Icc 0 (T₀*(r:ℝ)^2) →
      ContinuousWithinAt (Y r ω) (Ici t) t)
    (hNoNegativeJump : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Ioc 0 (T₀*(r:ℝ)^2) →
      ∃ u≤Y r ω t,Tendsto (Y r ω) (𝓝[<] t) (𝓝 u))
    (hFirstHit : ∀ (r : ℕ) (ω : Ω) (t : ℝ), t∈Icc 0 (T₀*(r:ℝ)^2) →
      reflectedWork (Y r ω) t=0 → τ r ω∈Icc 0 (T₀*(r:ℝ)^2))
    (hMarkov : ∀ η>0,∀ᶠ r : ℕ in atTop,
      stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2) ∧
        DiffusiveFailure e η T r (fun t=>W r ω (τ r ω+t)) (fun t=>Q r ω (τ r ω+t))} =
      stat r {ω | τ r ω∈Icc 0 (T₀*(r:ℝ)^2)}*
        physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ
          {ω | DiffusiveFailure e η T r (W₀ r ω) (Q₀ r ω)})
    (hStat : ∀ η>0,Tendsto (fun r=>stat r {ω | DiffusiveFailure e η (T+T₀) r (W r ω) (Q r ω)}) atTop (𝓝 0))
    (hMeas : ∀ η>0,∀ r,MeasurableSet {ω | DiffusiveFailure e η T r (W₀ r ω) (Q₀ r ω)}) :
    ∀ η>0,Tendsto (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ
      {ω | DiffusiveFailure e η T r (W₀ r ω) (Q₀ r ω)}) atTop (𝓝 0) := by
  intro η hη
  exact transfer_marked_SSC_events rate hm hHeavy T hT κ
    (fun r=>{ω | DiffusiveFailure e η T r (W₀ r ω) (Q₀ r ω)}) (hMeas η hη)
    (empty_start_reference_SSC stat κ W Q W₀ Q₀ τ Winit Y e η m β₀ T T₀ hT₀ hu hv huT hvT
      hstart hend hIndep h0 hRight hNoNegativeJump hFirstHit (hMarkov η hη) (hStat η hη))

end ZwartEmpty
