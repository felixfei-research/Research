import KleinGordonTransverseSeed

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- At any fixed nonreal direction and any finite ray parameter, the full
nonlinear history is a holomorphic map of directions on a common
neighborhood. Finite overlapping steps retain the actual germ seed and
all mode equations. The positive step is controlled at the base direction
by the original germ's short-lag kernel. -/
theorem actual_transverse_history_to_any_time (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : p0.im≠0) (T : ℝ) :
    ∃ a b : ℝ, ∃ ha : 0<a, ∃ hab : a≤b, T≤b ∧
      ∃ U : ℂ→HistorySpace b, AnalyticAt ℂ U p0 ∧
        ∀ᶠ p in nhds p0,RayState (shiftedOddCoefficient c) p b (segmentCutoff b (ha.le.trans hab) (U p)) ∧
          ∀ t∈Icc 0 a, segmentCutoff b (ha.le.trans hab) (U p) t=p • (actualWienerSeries c).sum ((t:ℂ)*p) := by
  obtain ⟨a,ha,hSeedA,hSeed⟩ := actual_transverse_seed c C q hc3 hC hq hc p0
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  have hdOdd : ∀ n, ¬Odd (n+3)→d n=0 := fun n hn=>if_neg hn
  let g0 := segmentCutoff a ha.le (analyticSeedHistory c a p0)
  have hg0 : RayState d p0 a g0 := (mem_of_mem_nhds hSeed).1
  let Q := max L ‖analyticSeedHistory c a p0‖
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hBQ : ‖analyticSeedHistory c a p0‖≤Q := le_max_right _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let K0 := ∑' n,rayEnvelope Q n
  have hK0 : 0≤K0 := tsum_nonneg (rayEnvelope_nonnegative Q hQ)
  have hR0 : 0≤rayBound p0 a := by unfold rayBound;positivity
  let J := K0*rayBound p0 a
  have hJ : 0≤J := mul_nonneg hK0 hR0
  let δ := min a (min 1 (1/(1+J)))
  have hδ : 0<δ := by dsimp [δ];positivity
  have hδa : δ≤a := min_le_left _ _
  have hδ1 : δ≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδJ : δ≤1/(1+J) := (min_le_right _ _).trans (min_le_right _ _)
  have hAll : ∀ (n:ℕ),∃ b : ℝ, ∃ hb : a≤b, b=a+(n:ℝ)*δ ∧
      ∃ U : ℂ→HistorySpace b,AnalyticAt ℂ U p0 ∧
      (∀ᶠ p in nhds p0,RayState d p b (segmentCutoff b (ha.le.trans hb) (U p))) ∧
      ∀ᶠ p in nhds p0,AgreeThrough (segmentCutoff b (ha.le.trans hb) (U p))
        (segmentCutoff a ha.le (analyticSeedHistory c a p)) a := by
    intro n
    induction n with
    | zero =>
      exact ⟨a,le_rfl,by simp,analyticSeedHistory c a,hSeedA,hSeed.mono (fun _ h=>h.1),Eventually.of_forall (fun _ _ _=>rfl)⟩
    | succ n ih =>
      obtain ⟨b0,hb0a,hb0n,u,hu,hState,hAgree⟩ := ih
      let b1 := b0+δ
      have hb0 : 0<b0 := ha.trans_le hb0a
      have h01 : b0≤b1 := by dsimp [b1];linarith
      have h12 : b1≤2*b0 := by dsimp [b1];linarith [hδa,hb0a]
      let g := segmentCutoff b0 hb0.le (u p0)
      have hg : RayState d p0 b0 g := Filter.Eventually.self_of_nhds (x:=p0) (p:=fun p:ℂ=>RayState d p b0 (segmentCutoff b0 hb0.le (u p))) hState
      have hgs : AgreeThrough g g0 a := Filter.Eventually.self_of_nhds (x:=p0) (p:=fun p:ℂ=>AgreeThrough (segmentCutoff b0 hb0.le (u p)) (segmentCutoff a ha.le (analyticSeedHistory c a p)) a) hAgree
      have hk : ∀ w∈Icc 0 (b1-b0),‖rayDerivativeKernel d g w‖≤K0*w := by
        intro w hw
        have hwa : w≤a := by dsimp [b1] at hw;linarith [hw.2,hδa]
        have hwQ : w≤Q := by dsimp [b1] at hw;linarith [hw.2,hδ1]
        rw [rayKernel_agreeThrough d g g0 a hg.causal hg0.causal hgs w hwa]
        exact (actual_ray_kernel_linear_bound g0 hg0.bounded hg0.causal d Q hQ
          (fun t _=>(segmentCutoff_bound a ha.le _ t).trans hBQ) hdQ w ⟨hw.1,hwQ⟩).trans_eq (mul_comm _ _)
      have hsmall : K0*(b1-b0)^2*rayBound p0 b0<1 := by
        rw [show b1-b0=δ by dsimp [b1];ring]
        calc
          _ ≤ K0*δ^2*rayBound p0 a := mul_le_mul_of_nonneg_left (rayBound_antitone p0 a b0 ha hb0a) (by positivity)
          _ = J*δ^2 := by dsimp [J];ring
          _ ≤ J*δ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]) hJ
          _ ≤ J*(1/(1+J)) := mul_le_mul_of_nonneg_left hδJ hJ
          _ < 1 := by rw [←mul_div_assoc,mul_one];exact (div_lt_one (by linarith : 0<1+J)).2 (by linarith)
      obtain ⟨U,hU,hS,hA⟩ := actual_transverse_ray_state_extension b0 b1 hb0 h01 h12 d L hL hcoef hdOdd u p0 hp0 hu hState K0 hK0 hk hsmall
      refine ⟨b1,hb0a.trans h01,?_,U,hU,hS,?_⟩
      · dsimp [b1]
        rw [hb0n]
        push_cast
        ring
      filter_upwards [hA,hAgree] with p hp1 hp2
      intro t ht
      exact (hp1 t (ht.trans hb0a)).trans (hp2 t ht)
  obtain ⟨n,hn⟩ := exists_nat_gt ((T-a)/δ)
  obtain ⟨b,hb,hbn,U,hU,hS,hA⟩ := hAll n
  have ht : T≤b := by
    have h := (div_lt_iff₀ hδ).1 hn
    rw [hbn]
    linarith
  refine ⟨a,b,ha,hb,ht,U,hU,?_⟩
  filter_upwards [hS,hA,hSeed] with p hpS hpA hpSeed
  refine ⟨hpS,?_⟩
  intro t ht
  exact (hpA t ht.2).trans ((segmentCutoff_val a ha.le (analyticSeedHistory c a p) ⟨t,ht⟩).trans (hpSeed.2 ⟨t,ht⟩))

end KGActual
#print axioms KGActual.actual_transverse_history_to_any_time
