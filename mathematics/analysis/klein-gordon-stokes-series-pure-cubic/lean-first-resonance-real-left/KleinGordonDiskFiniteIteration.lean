import KleinGordonDiskRayState
import KleinGordonTransverseFiniteIteration

open scoped ENNReal NNReal
open Set Filter MeasureTheory
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 2000000

theorem diskRayBound_monotone_interval (p : ℂ) (a b A B : ℝ) (ha : 0<a)
    (haA : a≤A) (hAB : A≤B) (hBb : B≤b) (hp : diskRayGood b p) :
    diskRayBound p A B≤diskRayBound p a b := by
  have hp0 : 0<‖p‖ := norm_pos_iff.mpr hp.1
  have hAsq : a^2≤A^2 := (sq_le_sq₀ ha.le (ha.le.trans haA)).2 haA
  have hBsq : B^2≤b^2 := (sq_le_sq₀ (ha.le.trans (haA.trans hAB)) (ha.le.trans (haA.trans (hAB.trans hBb)))).2 hBb
  unfold diskRayBound
  apply max_le
  · exact (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hAsq (by positivity))).trans (le_max_left _ _)
  · exact (one_div_le_one_div_of_le (sub_pos.mpr hp.2) (sub_le_sub_left (mul_le_mul_of_nonneg_left hBsq (by positivity)) 8)).trans (le_max_right _ _)

/-- The actual normalized germ extends holomorphically as a complete
continuous history in a neighborhood of every direction inside the disk
before the first nonzero odd resonance, including the real directions. -/
theorem actual_disk_history_to_one (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : diskRayGood 1 p0) :
    ∃ a b : ℝ, ∃ ha : 0<a, ∃ hab : a≤b, 1≤b ∧
      ∃ U : ℂ→HistorySpace b, AnalyticAt ℂ U p0 ∧
        ∀ᶠ p in nhds p0,RayState (shiftedOddCoefficient c) p b (segmentCutoff b (ha.le.trans hab) (U p)) ∧
          ∀ t∈Icc 0 a, segmentCutoff b (ha.le.trans hab) (U p) t=p • (actualWienerSeries c).sum ((t:ℂ)*p) := by
  obtain ⟨a,ha,hSeedA,hSeed⟩ := actual_transverse_seed c C q hc3 hC hq hc p0
  by_cases ha1 : 1≤a
  · refine ⟨a,a,ha,le_rfl,ha1,analyticSeedHistory c a,hSeedA,?_⟩
    filter_upwards [hSeed] with p h
    exact ⟨h.1,fun t ht => (segmentCutoff_val a ha.le (analyticSeedHistory c a p) ⟨t,ht⟩).trans (h.2 ⟨t,ht⟩)⟩
  have ha1' : a<1 := lt_of_not_ge ha1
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
  have hR0 : 0≤diskRayBound p0 a 1 := diskRayBound_nonneg p0 a 1
  let J := K0*diskRayBound p0 a 1
  have hJ : 0≤J := mul_nonneg hK0 hR0
  let δ0 := min a (min 1 (1/(1+J)))
  have hδ0 : 0<δ0 := by dsimp [δ0];positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((1-a)/δ0)
  let δ := (1-a)/((N:ℝ)+1)
  have hNpos : (0:ℝ)<(N:ℝ)+1 := by positivity
  have hδ : 0<δ := div_pos (sub_pos.mpr ha1') hNpos
  have hδδ0 : δ≤δ0 := by
    apply (div_le_iff₀ hNpos).mpr
    have h := (div_lt_iff₀ hδ0).1 hN
    nlinarith
  have hδa : δ≤a := hδδ0.trans (min_le_left _ _)
  have hδ1 : δ≤1 := hδδ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδJ : δ≤1/(1+J) := hδδ0.trans ((min_le_right _ _).trans (min_le_right _ _))
  let r : ℕ→ℝ := fun n=>a+(n:ℝ)*δ
  have hr : ∀ n,a≤r n := by intro n;dsimp [r];exact le_add_of_nonneg_right (by positivity)
  have hrs : ∀ n,r (n+1)=r n+δ := by intro n;dsimp [r];push_cast;ring
  have hend : r (N+1)=1 := by dsimp [r,δ]; push_cast;field_simp;ring
  have hrt : ∀ n≤N+1,r n≤1 := by
    intro n hn
    rw [←hend]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hδ.le) a
  have hAll : ∀ (n:ℕ),n≤N+1→∃ b : ℝ,∃ hb : a≤b,b=r n ∧
      ∃ U : ℂ→HistorySpace b,AnalyticAt ℂ U p0 ∧
      (∀ᶠ p in nhds p0,RayState d p b (segmentCutoff b (ha.le.trans hb) (U p))) ∧
      ∀ᶠ p in nhds p0,AgreeThrough (segmentCutoff b (ha.le.trans hb) (U p))
        (segmentCutoff a ha.le (analyticSeedHistory c a p)) a := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨a,le_rfl,by simp [r],analyticSeedHistory c a,hSeedA,hSeed.mono (fun _ h=>h.1),Eventually.of_forall (fun _ _ _=>rfl)⟩
    | succ n ih =>
      intro hn
      obtain ⟨b0,hb0a,hb0eq,u,hu,hState,hAgree⟩ := ih (by omega)
      let b1 := r (n+1)
      have hstep : b1=b0+δ := (hrs n).trans (by rw [hb0eq])
      have hb0 : 0<b0 := ha.trans_le hb0a
      have h01 : b0≤b1 := by rw [hstep];linarith
      have h12 : b1≤2*b0 := by rw [hstep];linarith [hδa,hb0a]
      have hb1 : b1≤1 := hrt (n+1) hn
      have hpB : diskRayGood b1 p0 := by
        refine ⟨hp0.1,?_⟩
        have hh : b1^2≤1^2 := (sq_le_sq₀ (hb0.le.trans h01) zero_le_one).2 hb1
        exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt hp0.2
      let g := segmentCutoff b0 hb0.le (u p0)
      have hg : RayState d p0 b0 g := Filter.Eventually.self_of_nhds (x:=p0) (p:=fun p:ℂ=>RayState d p b0 (segmentCutoff b0 hb0.le (u p))) hState
      have hgs : AgreeThrough g g0 a := Filter.Eventually.self_of_nhds (x:=p0) (p:=fun p:ℂ=>AgreeThrough (segmentCutoff b0 hb0.le (u p)) (segmentCutoff a ha.le (analyticSeedHistory c a p)) a) hAgree
      have hk : ∀ w∈Icc 0 (b1-b0),‖rayDerivativeKernel d g w‖≤K0*w := by
        intro w hw
        have hwa : w≤a := by rw [hstep] at hw;linarith [hw.2,hδa]
        have hwQ : w≤Q := by rw [hstep] at hw;linarith [hw.2,hδ1]
        rw [rayKernel_agreeThrough d g g0 a hg.causal hg0.causal hgs w hwa]
        exact (actual_ray_kernel_linear_bound g0 hg0.bounded hg0.causal d Q hQ
          (fun t _=>(segmentCutoff_bound a ha.le _ t).trans hBQ) hdQ w ⟨hw.1,hwQ⟩).trans_eq (mul_comm _ _)
      have hsmall : K0*(b1-b0)^2*diskRayBound p0 b0 b1<1 := by
        rw [show b1-b0=δ by rw [hstep];ring]
        calc
          _ ≤ K0*δ^2*diskRayBound p0 a 1 := mul_le_mul_of_nonneg_left (diskRayBound_monotone_interval p0 a 1 b0 b1 ha hb0a h01 hb1 hp0) (by positivity)
          _ = J*δ^2 := by dsimp [J];ring
          _ ≤ J*δ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ1)]) hJ
          _ ≤ J*(1/(1+J)) := mul_le_mul_of_nonneg_left hδJ hJ
          _ < 1 := by rw [←mul_div_assoc,mul_one];exact (div_lt_one (by linarith : 0<1+J)).2 (by linarith)
      obtain ⟨U,hU,hS,hA⟩ := actual_disk_ray_state_extension b0 b1 hb0 h01 h12 d L hL hcoef hdOdd u p0 hpB hu hState K0 hK0 hk hsmall
      refine ⟨b1,hb0a.trans h01,rfl,U,hU,hS,?_⟩
      filter_upwards [hA,hAgree] with p hp1 hp2
      intro t ht
      exact (hp1 t (ht.trans hb0a)).trans (hp2 t ht)
  obtain ⟨b,hb,hbeq,U,hU,hS,hA⟩ := hAll (N+1) le_rfl
  refine ⟨a,b,ha,hb,by rw [hbeq,hend],U,hU,?_⟩
  filter_upwards [hS,hA,hSeed] with p hpS hpA hpSeed
  refine ⟨hpS,?_⟩
  intro t ht
  exact (hpA t ht.2).trans ((segmentCutoff_val a ha.le (analyticSeedHistory c a p) ⟨t,ht⟩).trans (hpSeed.2 ⟨t,ht⟩))

end KGActual
#print axioms KGActual.actual_disk_history_to_one
