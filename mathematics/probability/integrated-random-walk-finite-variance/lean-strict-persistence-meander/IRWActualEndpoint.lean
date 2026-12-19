import IRWEndpointTransfer
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Topology ProbabilityTheory
namespace IRWHarmonic

theorem origin_ae_live (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ v ∂killed μ 0, v∈live := by
  apply ae_iff.mpr
  change killed μ 0 liveᶜ=0
  have hz : (0:State)∈admissible := Or.inr rfl
  rw [killed_apply_exact μ 0 hz live_measurable.compl]
  have he : {x : ℝ | flight 0 x∈liveᶜ ∧ 0<(flight 0 x).1}=∅ := by
    ext x
    exact ⟨fun h=>h.1 h.2,False.elim⟩
  rw [he,measure_empty]

theorem quarter_later_ratio :
    Tendsto (fun n : ℕ=>quarterScale ((n:ℝ)+1)/quarterScale (n:ℝ)) atTop (𝓝 1) := by
  have h := (quarterScale_continuous.tendsto 1).comp one_later_time_scale
  rw [quarterScale_one] at h
  convert h using 1
  funext n
  exact (quarterScale_div (show 0≤(n:ℝ)+1 by positivity) (Nat.cast_nonneg n)).symm

set_option maxHeartbeats 650000 in
theorem actual_origin_endpoint_transfer {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Ω→ℝ→ℝ} (hW : IsNamedBrownian ν W)
    {H h : State→ℝ} {d : ℕ→ℝ} (P : KilledEstimates μ H h d)
    (hom : ExactKolmogorovHomogeneity h) (hPos : ∀ x∈live,0<h x)
    (hSurv : NamedAllStartSurvival μ) (hEsc : NamedCompactEscape μ)
    {κ : ℝ} (m : Measure State) {F : State→ℝ} (hF : Measurable F)
    {M : ℝ} (hM : ∀ z,|F z|≤M) (hBrown : NamedBrownianBoundary ν W h κ m F)
    (hDon : NamedFixedSplitDonsker μ ν W F) :
    Tendsto (fun n : ℕ=>quarterScale (n:ℝ)*scaledExpectation μ F n n 0) atTop
      (𝓝 (κ*KilledEstimates.V μ H 0*(∫ y,F y ∂m))) := by
  let c := κ*(∫ y,F y ∂m)
  let E := fun n : ℕ=>fun v=>quarterScale (n:ℝ)*scaledExpectation μ F n ((n:ℝ)+1) v
  obtain ⟨K,hK,hUpper⟩ := hSurv
  obtain ⟨_,_,hMoment⟩ := P.rootRadiusMoment (0:State)
  have hk1 : killedStep μ 1 0=killed μ 0 := by simp [killedStep]
  have hBound : Integrable (fun v=>M*K*(1+rootRadius v)) (killed μ 0) := by
    rw [←hk1]
    exact ((integrable_const (1:ℝ)).add (hMoment 1).1).const_mul (M*K)
  have hM0 := (abs_nonneg _).trans (hM 0)
  have hD : Tendsto (fun n=>∫ v,E n v ∂killed μ 0) atTop
      (𝓝 (∫ v,c*KilledEstimates.V μ H v ∂killed μ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hBound ?_
    · exact Filter.Eventually.of_forall fun n=>
        ((expect_measurable μ (hF.comp (scaledState_measurable _)) n).const_mul _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact ae_of_all _ (fun v=>by
        change |quarterScale (n:ℝ)*scaledExpectation μ F n ((n:ℝ)+1) v|≤_
        rw [abs_mul,abs_of_nonneg (quarterScale_nonneg _)]
        have hb := mul_le_mul_of_nonneg_left (abs_scaled_expectation_le μ hF hM n ((n:ℝ)+1) v) (quarterScale_nonneg (n:ℝ))
        exact hb.trans (by
          calc
            _ = M*(quarterScale (n:ℝ)*survMass μ n v) := by ring
            _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hUpper v n hn) hM0))
    · filter_upwards [origin_ae_live μ] with v hv
      have ht := actual_live_endpoint_transfer hW P hom hPos ⟨K,hK,hUpper⟩ hEsc m hF hM
        hBrown hDon _ one_later_time_scale hv
      convert ht using 1
      dsimp [c]; ring
  rw [integral_const_mul,P.actual_V_harmonic 0] at hD
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := quarter_later_ratio.mul hD
  rw [one_mul] at h
  convert h.congr' ?_ using 1
  · dsimp [c]; ring
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [E,integral_const_mul,Nat.cast_add,Nat.cast_one]
    have hsplit := scaled_markov_split μ hF hM 1 n ((n:ℝ)+1) 0
    rw [hk1,Nat.one_add] at hsplit
    rw [hsplit]
    have hq := (quarterScale_pos (show 0<(n:ℝ) by exact_mod_cast hn)).ne'
    field_simp

/-- Exact ratio of killed endpoint mass to surviving mass. -/
noncomputable def conditionalEndpoint (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F : State→ℝ) (n : ℕ) (z : State) : ℝ :=
  scaledExpectation μ F n n z / survMass μ n z

lemma scaled_one {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) (z : State) :
    scaledExpectation μ (fun _=>1) n t z=survMass μ n z := by
  simp [scaledExpectation,expect,survMass]

set_option maxHeartbeats 650000 in
theorem actual_strict_survival_and_meander {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Ω→ℝ→ℝ} (hW : IsNamedBrownian ν W)
    {H h : State→ℝ} {d : ℕ→ℝ} (P : KilledEstimates μ H h d)
    (hom : ExactKolmogorovHomogeneity h) (hPos : ∀ x∈live,0<h x)
    (hSurv : NamedAllStartSurvival μ) (hEsc : NamedCompactEscape μ)
    {κ : ℝ} (hκ : 0<κ) (m : Measure State) [IsProbabilityMeasure m]
    (hBrown : ∀ F : State→ℝ, Continuous F → (∃ M,∀ z,|F z|≤M) →
      NamedBrownianBoundary ν W h κ m F)
    (hDon : ∀ F : State→ℝ, Continuous F → (∃ M,∀ z,|F z|≤M) →
      NamedFixedSplitDonsker μ ν W F)
    (hCenter : (∫ x,x ∂μ)=0) (hVar : (∫ x,x^2 ∂μ)=1)
    (hSector : ∀ σ>0,σ≤1→∃ η c : ℝ,0<η ∧ 0<c ∧
      ∀ v∈positiveSector,σ*radius v≤v.2→v.1≤η*radius v^3→c*rootRadius v≤H v)
    {z : State} (hzA : z∈admissible) (hzR : reachable μ z ∨ z=(0,0)) :
    Tendsto (fun n : ℕ=>(n:ℝ)^((1:ℝ)/4)*survMass μ n z) atTop
      (𝓝 (κ*KilledEstimates.V μ H z)) ∧
    (∀ᶠ n in atTop, 0<survMass μ n z) ∧
    (∀ F : State→ℝ, Continuous F → (∃ M,∀ v,|F v|≤M) →
      Tendsto (fun n : ℕ=>conditionalEndpoint μ F n z) atTop (𝓝 (∫ y,F y ∂m))) := by
  let C := κ*KilledEstimates.V μ H z
  have hC : 0<C := mul_pos hκ (P.actual_strict_positive_normalization hCenter hVar hSector z hzR).1
  have hE (F : State→ℝ) (hF : Continuous F) (hb : ∃ M,∀ v,|F v|≤M) :
      Tendsto (fun n : ℕ=>quarterScale (n:ℝ)*scaledExpectation μ F n n z)
        atTop (𝓝 (C*(∫ y,F y ∂m))) := by
    obtain ⟨M,hM⟩ := hb
    rcases hzA with hz|hz
    · exact actual_live_endpoint_transfer hW P hom hPos hSurv hEsc m hF.measurable hM
        (hBrown F hF ⟨M,hM⟩) (hDon F hF ⟨M,hM⟩) _ usual_time_scale hz
    · change z=(0,0) at hz
      subst z
      exact actual_origin_endpoint_transfer hW P hom hPos hSurv hEsc m hF.measurable hM
        (hBrown F hF ⟨M,hM⟩) (hDon F hF ⟨M,hM⟩)
  have hS : Tendsto (fun n : ℕ=>quarterScale (n:ℝ)*survMass μ n z) atTop (𝓝 C) := by
    simpa [scaled_one] using
      hE (fun _=>1) continuous_const ⟨1,fun _=>by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [quarterScale_real_rpow (Nat.cast_nonneg _)] using hS
  · filter_upwards [hS.eventually (lt_mem_nhds hC)] with n hn
    exact pos_of_mul_pos_right hn (quarterScale_nonneg _)
  · intro F hF hb
    have he := (hE F hF hb).div hS hC.ne'
    rw [mul_comm C, mul_div_cancel_right₀ _ hC.ne'] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold conditionalEndpoint
    exact mul_div_mul_left _ _ (quarterScale_pos (show 0<(n:ℝ) by exact_mod_cast hn)).ne'

end IRWHarmonic
