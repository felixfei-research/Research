import IRWCompactSplit
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace IRWHarmonic

def outerCompact (k : ℕ) (δ L : ℝ) : Set State :=
  (scaledState (k:ℝ) ⁻¹' compactCut δ L)ᶜ

noncomputable def weightedOutside (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (z : State) (δ L : ℝ) :=
  ∫ v, (outerCompact k δ L).indicator (fun y=>1+rootRadius y) v ∂killedStep μ k z

/-- The weighted outer tail and wall-slab estimates of (8) after using
the specified area–velocity scaling. This is only a bound for
one-time surviving mass; no endpoint limiting distribution enters. -/
def NamedCompactEscape (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop :=
  ∀ z∈live, ∃ K≥0, ∀ L≥1, ∀ δ>0, ∀ η>0, ∀ᶠ k : ℕ in atTop,
    weightedOutside μ k z δ L≤K*(1/(L*Real.sqrt L)+δ*(L*Real.sqrt L))+η

/-- Manuscript (9), the unconditioned all-start uniform upper bound. -/
def NamedAllStartSurvival (μ : Measure ℝ) [IsProbabilityMeasure μ] : Prop :=
  ∃ K≥0, ∀ z (n : ℕ), 0<n → quarterScale (n:ℝ)*survMass μ n z≤K*(1+rootRadius z)

lemma outerCompact_measurable (k : ℕ) (δ L : ℝ) : MeasurableSet (outerCompact k δ L) :=
  ((compactCut_compact δ L).isClosed.measurableSet.preimage (scaledState_measurable _)).compl

lemma escape_choose_compact {μ : Measure ℝ} [IsProbabilityMeasure μ] (P : NamedCompactEscape μ)
    {z : State} (hz : z∈live) {η : ℝ} (hη : 0<η) :
    ∃ L≥1, ∃ δ>0, ∀ᶠ k in atTop, weightedOutside μ k z δ L≤η := by
  obtain ⟨K,hK,h⟩ := P z hz
  let L := max 1 (4*(K+1)/η)
  have hL : 1≤L := le_max_left _ _
  let s := L*Real.sqrt L
  have hs₁ : 1≤s := by
    have h := (Real.le_sqrt (show 0≤(1:ℝ) by norm_num) (show 0≤L by linarith)).mpr (by simpa using hL)
    exact hL.trans (le_mul_of_one_le_right (by linarith) h)
  have hs : 0<s := zero_lt_one.trans_le hs₁
  have hR : L≤s := le_mul_of_one_le_right (by linarith) ((Real.le_sqrt (show 0≤(1:ℝ) by norm_num) (by linarith)).mpr (by simpa using hL))
  have hsK : 4*(K+1)/η≤s := (le_max_right _ _).trans hR
  have h₁ : K/s≤η/4 := (div_le_iff₀ hs).mpr (by
    have hh := (div_le_iff₀ hη).mp hsK; nlinarith only [hh])
  let δ := η/(4*(K+1)*s)
  have hδ : 0<δ := div_pos hη (by positivity)
  have h₂ : K*(δ*s)≤η/4 := by
    have he : δ*s = η/(4*(K+1)) := by dsimp [δ]; field_simp [hs.ne']
    rw [he,mul_comm]
    exact quarter_budget hK hη.le
  refine ⟨L,hL,δ,hδ,?_⟩
  filter_upwards [h L hL δ hδ (η/4) (by positivity)] with k hk
  exact hk.trans (by
    change K*(1/s+δ*s)+η/4≤η
    rw [mul_add,mul_one_div]
    linarith)

lemma mass_real_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (z : State) :
    survMass μ n z ≤ 1 := by
  unfold survMass Measure.real
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (killedStep_mass_le_one μ n z)

lemma scaled_as_function_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ v,|F v|≤M)
    (k n : ℕ) (t : ℝ) (z : State) :
    Integrable (scaledExpectation μ F n t) (killedStep μ k z) := by
  apply Integrable.of_bound
    (expect_measurable μ (hF.comp (scaledState_measurable t)) n).aestronglyMeasurable M
  exact ae_of_all _ (fun y=>by
    rw [Real.norm_eq_abs]
    exact (abs_scaled_expectation_le μ hF hM n t y).trans
      (mul_le_of_le_one_right ((abs_nonneg _).trans (hM 0)) (mass_real_le_one μ n y)))

lemma rootRadius_nonneg (z : State) : 0≤rootRadius z := by
  unfold rootRadius radius
  positivity

lemma rootRadius_measurable : Measurable rootRadius := by
  unfold rootRadius
  fun_prop

set_option maxHeartbeats 1100000 in
theorem actual_live_endpoint_transfer {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Ω→ℝ→ℝ} (hW : IsNamedBrownian ν W)
    {H h : State→ℝ} {d : ℕ→ℝ} (P : KilledEstimates μ H h d)
    (hom : ExactKolmogorovHomogeneity h) (hPos : ∀ x∈live,0<h x)
    (hSurv : NamedAllStartSurvival μ) (hEsc : NamedCompactEscape μ)
    {κ : ℝ} (m : Measure State)
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z,|F z|≤M)
    (hBrown : NamedBrownianBoundary ν W h κ m F)
    (hDon : NamedFixedSplitDonsker μ ν W F)
    (t : ℕ→ℝ) (ht : ReferenceTimeScale t) {z : State} (hz : z∈live) :
    Tendsto (fun n : ℕ => quarterScale (n:ℝ)*scaledExpectation μ F n (t n) z)
      atTop (𝓝 (κ*KilledEstimates.V μ H z*(∫ y,F y ∂m))) := by
  let c := κ*(∫ y,F y ∂m)
  obtain ⟨K,hK,hK0⟩ := hSurv
  obtain ⟨B,hB,hH⟩ := P.growthH
  have hM0 : 0≤M := (abs_nonneg _).trans (hM 0)
  let D := (2*M)*K+ |c| * B
  have hD : 0≤D := by dsimp [D]; positivity
  let Kz := K*(1+rootRadius z)
  have hKz : 0≤Kz := mul_nonneg hK (by have := rootRadius_nonneg z; linarith)
  apply Metric.tendsto_nhds.mpr
  intro e he
  let η := e/(4*(D+1))
  let ξ := e/(4*(Kz+1))
  have hη : 0<η := by dsimp [η]; positivity
  have hξ : 0<ξ := by dsimp [ξ]; positivity
  obtain ⟨L,hL,δ,hδ,hOut⟩ := escape_choose_compact hEsc hz hη
  obtain ⟨ε,hε,hLocal⟩ :=
    actual_local_compact_split hW P hom hPos m hF hM hBrown hDon t ht hδ hL hξ
  have hCutEv := (splitTime_tendsto ε hε.1).eventually hOut
  have hCutPos := (splitTime_tendsto ε hε.1).eventually_gt_atTop (0:ℕ)
  have hHC := ((P.expected_profile_limit z).comp (splitTime_tendsto ε hε.1)).const_mul c
  have hHE := tendsto_abs_diff_le_eventually hHC (show 0<e/4 by positivity)
  filter_upwards [hLocal,hCutEv,hCutPos,hHE,eventually_gt_atTop (0:ℕ)] with n hLocal hCutEv hCutPos hHE hn
  let k := splitTime ε n
  let j := n-k
  let Wght := fun v=>1+rootRadius v
  let Q := quarterScale (n:ℝ)
  let S := quarterScale (k:ℝ)
  let Cnt := scaledExpectation μ F j (t n)
  have hk : k≤n := splitTime_le hε.1.le hε.2.le n
  have hj : 0<j := by
    have hh := splitTime_le_half hε.1.le hε.2.le n
    have hp : 0<(n:ℝ) := by exact_mod_cast hn
    have hz : (k:ℝ)<(n:ℝ) := by change (splitTime ε n:ℝ)<(n:ℝ); linarith
    exact Nat.sub_pos_of_lt (by exact_mod_cast hz)
  have hjk : k+j=n := Nat.add_sub_of_le hk
  have hQj : Q≤2*quarterScale (j:ℝ) := remaining_quarter_bound hε.1.le hε.2.le hn
  have hPoint (v : State) : |Q*Cnt v-c*H v| ≤ ξ*S+D*(outerCompact k δ L).indicator Wght v := by
    by_cases hv : scaledState (k:ℝ) v∈compactCut δ L
    · have hc : v∉outerCompact k δ L := fun h=>h hv
      rw [indicator_of_notMem hc,mul_zero,add_zero]
      exact hLocal v hv
    · have hc : v∈outerCompact k δ L := hv
      rw [indicator_of_mem hc]
      have hA := abs_scaled_expectation_le μ hF hM j (t n) v
      have hsm : 0≤survMass μ j v := ENNReal.toReal_nonneg
      have ha : |Q*Cnt v|≤(2*M)*K*Wght v := by
        rw [abs_mul,abs_of_nonneg (quarterScale_nonneg _)]
        calc
          _ ≤ (2*quarterScale (j:ℝ))*(M*survMass μ j v) :=
            mul_le_mul hQj hA (abs_nonneg _) (mul_nonneg (show 0≤(2:ℝ) by norm_num) (quarterScale_nonneg (j:ℝ)))
          _ = (2*M)*(quarterScale (j:ℝ)*survMass μ j v) := by ring
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left (hK0 v j hj) (mul_nonneg (show 0≤(2:ℝ) by norm_num) hM0)
            simpa only [Wght,mul_assoc] using h
      have hC : |c*H v|≤ |c| *B*Wght v := by
        rw [abs_mul,abs_of_nonneg (P.nonnegH _)]
        have hr := rootRadius_nonneg v
        have hh : H v≤B*Wght v := (hH v).trans (mul_le_mul_of_nonneg_left (by dsimp [Wght]; linarith) hB)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (abs_nonneg c)
      exact (abs_sub (Q*Cnt v) (c*H v)).trans ((add_le_add ha hC).trans
        (by dsimp [D]; linarith [mul_nonneg hξ.le (quarterScale_nonneg (k:ℝ))]))
  have hWr : Integrable Wght (killedStep μ k z) := by
    obtain ⟨_,_,hm⟩ := P.rootRadiusMoment z
    exact (integrable_const (1:ℝ)).add (hm k).1
  have hWrt := hWr.indicator (outerCompact_measurable k δ L)
  have hE := ((scaled_as_function_integrable hF hM k j (t n) z).const_mul Q).sub
    ((P.profile_integrable z k).const_mul c)
  have hRight := (integrable_const (ξ*S)).add (hWrt.const_mul D)
  have hI := integral_mono hE.norm hRight (fun v=>by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hPoint v)
  have hMark := scaled_markov_split μ hF hM k j (t n) z
  rw [hjk] at hMark
  have hInt : |Q*scaledExpectation μ F n (t n) z-c*expect μ H k z| ≤
      ξ*S*survMass μ k z+D*weightedOutside μ k z δ L := by
    rw [hMark]
    unfold expect
    rw [←integral_const_mul,←integral_const_mul,←integral_sub' ((scaled_as_function_integrable hF hM k j (t n) z).const_mul Q)
      ((P.profile_integrable z k).const_mul c)]
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (hI.trans_eq ?_)
    rw [integral_add' (integrable_const _) (hWrt.const_mul D),integral_const,integral_const_mul]
    unfold survMass weightedOutside
    simp [smul_eq_mul,mul_comm]
    exact Or.inl (by rfl)
  have hBudget : ξ*S*survMass μ k z+D*weightedOutside μ k z δ L≤e/2 := by
    have hL₁ := mul_le_mul_of_nonneg_left (hK0 z k hCutPos) hξ.le
    have hL₂ := mul_le_mul_of_nonneg_left hCutEv hD
    have h₁ : ξ*Kz≤e/4 := quarter_budget hKz he.le
    have h₂ : D*η≤e/4 := by simpa [η,mul_comm] using quarter_budget hD he.le
    have he₁ : ξ*S*survMass μ k z≤ξ*Kz := by
      rw [mul_assoc]; exact hL₁
    linarith only [he₁,hL₂,h₁,h₂]
  rw [Real.dist_eq]
  have hc : c*KilledEstimates.V μ H z=κ*KilledEstimates.V μ H z*(∫ y,F y ∂m) := by dsimp [c]; ring
  rw [←hc]
  have hError := (abs_sub_le (Q*scaledExpectation μ F n (t n) z) (c*expect μ H k z) (c*KilledEstimates.V μ H z))
  change |Q*scaledExpectation μ F n (t n) z-c*KilledEstimates.V μ H z|<e
  change |c*expect μ H k z-c*KilledEstimates.V μ H z|≤e/4 at hHE
  exact hError.trans_lt ((add_le_add (hInt.trans hBudget) hHE).trans_lt (by linarith))

end IRWHarmonic
