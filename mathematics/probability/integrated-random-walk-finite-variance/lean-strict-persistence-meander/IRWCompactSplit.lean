import IRWBrownianEntrance
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace IRWHarmonic

def ExactKolmogorovHomogeneity (h : State→ℝ) : Prop :=
  ∀ k : ℕ, 0<k → ∀ z, h (scaledState (k:ℝ) z)=h z/quarterScale k

lemma scaledState_one (z : State) : scaledState 1 z=z := by
  rcases z with ⟨a,v⟩
  simp [scaledState,scaleBy]

theorem compact_profile_approximation
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {H h : State→ℝ} {d : ℕ→ℝ}
    (P : KilledEstimates μ H h d) (hHom : ExactKolmogorovHomogeneity h)
    {δ L ζ : ℝ} (hδ : 0<δ) (hL : 1≤L) (hζ : 0<ζ) :
    ∀ᶠ k : ℕ in atTop, ∀ z, scaledState (k:ℝ) z∈compactCut δ L →
      |H z/quarterScale k-h (scaledState (k:ℝ) z)|≤ζ := by
  let A := Real.sqrt (L+2)
  have hA : 0<A := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨R,hR,hTail⟩ := P.normDiff (ζ/A) (div_pos hζ hA)
  filter_upwards [eventually_gt_atTop (0:ℕ),compact_cut_exits_any_fixed_ball hδ hR] with k hk hwide
  intro z hz
  have hk0 : 0<quarterScale (k:ℝ) := quarterScale_pos (by exact_mod_cast hk)
  have hr := compact_cut_radius_ratio hδ.le hL hk hz
  rw [hHom k hk,←sub_div,abs_div,abs_of_pos hk0]
  apply (div_le_iff₀ hk0).mpr
  refine (hTail z (hwide z hz)).trans ?_
  have hh := mul_le_mul_of_nonneg_left hr (show 0≤ζ/A by positivity)
  calc
    _ ≤ ζ/A * (A*quarterScale k) := hh
    _ = _ := by rw [←mul_assoc,div_mul_cancel₀ _ hA.ne']

theorem compact_h_profile_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {H h : State→ℝ} {d : ℕ→ℝ} (P : KilledEstimates μ H h d) {δ L : ℝ}
    (hδ : 0≤δ) (hL : 1≤L) : ∃ A≥0,∀ z∈compactCut δ L, |h z|≤A := by
  obtain ⟨C,hC,hGrowth⟩ := P.growthh
  refine ⟨C*Real.sqrt (L+2),by positivity,?_⟩
  intro z hz
  have he : scaledState (↑(1:ℕ)) z∈compactCut δ L := by simpa [scaledState_one] using hz
  have hl := compact_cut_radius_ratio hδ hL (k:=1) Nat.one_pos he
  have hr : rootRadius z≤Real.sqrt (L+2) := by simpa [quarterScale_one] using hl
  exact (hGrowth z).trans (mul_le_mul_of_nonneg_left hr hC)

lemma tendsto_abs_diff_le_eventually {f : ℕ→ℝ} {a δ : ℝ}
    (h : Tendsto f atTop (𝓝 a)) (hδ : 0<δ) :
    ∀ᶠ n in atTop, |f n-a|≤δ := by
  have ht := (h.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))).abs
  rw [sub_self,abs_zero] at ht
  exact (ht.eventually_lt_const hδ).mono (fun _ hn=>hn.le)

lemma quarter_budget {x ζ : ℝ} (hx : 0≤x) (hζ : 0≤ζ) :
    ζ/(4*(x+1))*x≤ζ/4 := by
  have hn : 0<4*(x+1) := by positivity
  calc
    _ ≤ ζ/(4*(x+1))*(x+1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hζ hn.le)
    _ = _ := by field_simp [(show x+1≠0 by positivity)]

set_option maxHeartbeats 750000 in
theorem actual_local_compact_split {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Ω→ℝ→ℝ} (hW : IsNamedBrownian ν W)
    {H h : State→ℝ} {d : ℕ→ℝ} (P : KilledEstimates μ H h d)
    (hHom : ExactKolmogorovHomogeneity h)
    (hPos : ∀ z∈live,0<h z) {κ : ℝ} (m : Measure State)
    {F : State→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ z,|F z|≤M)
    (hBrown : NamedBrownianBoundary ν W h κ m F) (hDonsker : NamedFixedSplitDonsker μ ν W F)
    (t : ℕ→ℝ) (ht : ReferenceTimeScale t) {δ L ζ : ℝ} (hδ : 0<δ) (hL : 1≤L) (hζ : 0<ζ) :
    ∃ ε∈Ioo (0:ℝ) (1/2), ∀ᶠ n : ℕ in atTop, ∀ z,
      scaledState (splitTime ε n:ℝ) z∈compactCut δ L →
      |quarterScale (n:ℝ)*scaledExpectation μ F (n-splitTime ε n) (t n) z -
         (κ*(∫ y,F y ∂m))*H z|≤ζ*quarterScale (splitTime ε n:ℝ) := by
  let C := κ*(∫ y,F y ∂m)
  have hM0 : 0≤M := (abs_nonneg _).trans (hM 0)
  obtain ⟨A,hA,hAb⟩ := compact_h_profile_bound P hδ.le hL
  have hζA : 0<ζ/(4*(A+1)) := div_pos hζ (by positivity)
  have hBrownEv := hBrown δ hδ L hL _ hζA
  have hNear₁ : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε∈Ioi (0:ℝ) := self_mem_nhdsWithin
  have hNear₂ : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε∈Iio (1/2:ℝ) :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))
  have hNear : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε∈Ioo (0:ℝ) (1/2) := hNear₁.and hNear₂
  obtain ⟨ε,hε,hBe⟩ := (hNear.and hBrownEv).exists
  let b := (quarterScale ε)⁻¹
  have hb : 0<b := inv_pos.mpr (quarterScale_pos hε.1)
  let τ := ζ/(4*(b+1))
  let aTol := min 1 (ζ/(4*(M+1)))
  let pTol := ζ/(4*(|C|+1))
  have hτ : 0<τ := by dsimp [τ]; positivity
  have haTol : 0<aTol := lt_min zero_lt_one (div_pos hζ (by positivity))
  have hpTol : 0<pTol := by dsimp [pTol]; positivity
  have hDe := hDonsker t ht ε hε δ hδ L hL τ hτ
  have hRatio := tendsto_abs_diff_le_eventually (splitTime_relative_quarterScale ε hε.1) haTol
  have hPA := (splitTime_tendsto ε hε.1).eventually (compact_profile_approximation P hHom hδ hL hpTol)
  have hK := (splitTime_tendsto ε hε.1).eventually_gt_atTop (0:ℕ)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hDe,hRatio,hPA,hK] with n hDe hRatio hPA hk
  intro z hz
  let x := scaledState (splitTime ε n:ℝ) z
  let Q := quarterScale (splitTime ε n:ℝ)
  let N := quarterScale (n:ℝ)
  let G := scaledExpectation μ F (n-splitTime ε n) (t n) z
  let B := brownEntrance ν W F ε x
  have hQ : 0<Q := quarterScale_pos (by exact_mod_cast hk)
  have hA0 : 0≤N/Q := div_nonneg (quarterScale_nonneg _) hQ.le
  have hNu : N/Q≤b+1 := by
    have hh := (abs_le.mp hRatio).2.trans (min_le_left _ _)
    change N/Q-b≤1 at hh
    linarith
  have hB_abs : |B|≤M := abs_brown_entrance_le ν hW hF hM ε x
  have hxPos : 0<h x := hPos x (hδ.trans_le hz.1.1)
  have hbRaw := hBe x hz
  have hBrownTerm : |b*B-C*h x| ≤ ζ/4 := by
    have he : b*B-C*h x=(B/(quarterScale ε*h x)-C)*h x := by
      unfold b
      field_simp [(quarterScale_pos hε.1).ne',hxPos.ne']
    rw [he,abs_mul,abs_of_pos hxPos]
    have hA' : h x≤A := (le_abs_self _).trans (hAb x hz)
    have hI := mul_le_mul hbRaw hA' hxPos.le hζA.le
    exact hI.trans (quarter_budget hA hζ.le)
  have hDTerm : |(N/Q)*(G-B)|≤ζ/4 := by
    rw [abs_mul,abs_of_nonneg hA0]
    refine (mul_le_mul hNu (hDe z hz) (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp [τ]
    field_simp [(show b+1≠0 by positivity)]
  have hRTerm : |(N/Q-b)*B|≤ζ/4 := by
    rw [abs_mul]
    have hh := mul_le_mul ((show |N/Q-b|≤aTol from hRatio).trans (min_le_right _ _)) hB_abs (abs_nonneg _)
      (show 0≤ζ/(4*(M+1)) by positivity)
    exact hh.trans (quarter_budget hM0 hζ.le)
  have hHTerm : |C*(h x-H z/Q)|≤ζ/4 := by
    rw [abs_mul,abs_sub_comm]
    have hh := mul_le_mul_of_nonneg_left (hPA z hz) (abs_nonneg C)
    exact hh.trans (by simpa [pTol,mul_comm] using quarter_budget (abs_nonneg C) hζ.le)
  have hRe : N/Q*G-C*(H z/Q)=N/Q*(G-B)+(N/Q-b)*B+(b*B-C*h x)+C*(h x-H z/Q) := by ring
  have hFinal : |N/Q*G-C*(H z/Q)|≤ζ := by
    rw [hRe]
    calc
      _ ≤ |N/Q*(G-B)+(N/Q-b)*B+(b*B-C*h x)|+|C*(h x-H z/Q)| := abs_add_le _ _
      _ ≤ (|N/Q*(G-B)+(N/Q-b)*B|+|b*B-C*h x|)+|C*(h x-H z/Q)| :=
        add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := by linarith [abs_add_le (N/Q*(G-B)) ((N/Q-b)*B),hDTerm,hRTerm,hBrownTerm,hHTerm]
  have hQEq : N/Q*G-C*(H z/Q)=(N*G-C*H z)/Q := by ring
  rw [hQEq,abs_div,abs_of_pos hQ] at hFinal
  exact (div_le_iff₀ hQ).mp hFinal

end IRWHarmonic
