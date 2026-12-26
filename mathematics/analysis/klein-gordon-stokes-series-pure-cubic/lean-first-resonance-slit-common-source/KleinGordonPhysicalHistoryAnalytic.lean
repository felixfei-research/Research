import KleinGordonRealAndComplexEndpoint

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

def FirstOpenDomain : Set ℂ := {z | z.im≠0 ∨ ‖z‖<firstOddResonance}

theorem isOpen_firstOpenDomain : IsOpen FirstOpenDomain := by
  change IsOpen ({z : ℂ | z.im≠0} ∪ {z : ℂ | ‖z‖<firstOddResonance})
  exact (Complex.continuous_im.isOpen_preimage _ isOpen_ne).union (continuous_norm.isOpen_preimage _ isOpen_Iio)

theorem diskExtendedBorel_analyticAt_domain (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p∈FirstOpenDomain) :
    AnalyticAt ℂ (diskExtendedBorel c C q hc3 hC hq hc) p := by
  rcases hp with hn|hd
  · have h := complexBorelContinuation_analyticAt c C q hc3 hC hq hc p hn
    apply h.congr
    have ev : ∀ᶠ z in nhds p,z.im≠0 := Complex.continuous_im.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn)
    exact ev.mono (fun z hz=>(diskExtendedBorel_nonreal c C q hc3 hC hq hc z hz).symm)
  · exact actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc p hd

theorem firstOpenDomain_scale (p : ℂ) (hp : p∈FirstOpenDomain) (t : ℝ) (ht : t∈Icc 0 1) :
    (t:ℂ)*p∈FirstOpenDomain := by
  rcases hp with hn|hd
  · by_cases hz : t=0
    · right;subst t;simp only [Complex.ofReal_zero,zero_mul,norm_zero];linarith [firstOddResonance_range.1]
    · left
      change (((t:ℂ)*p):ℂ).im≠0
      rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      exact mul_ne_zero hz hn
  · right
    change ‖(t:ℂ)*p‖<firstOddResonance
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg p)).trans_lt (by simpa using hd)

theorem actual_local_history_family (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : p0∈FirstOpenDomain) (hp00 : p0≠0) :
    ∃ a b : ℝ, ∃ ha : 0<a, ∃ hab : a≤b, 1≤b ∧
      ∃ W : ℂ→HistorySpace b, AnalyticAt ℂ W p0 ∧
      ∀ᶠ p in nhds p0,RayState (shiftedOddCoefficient c) p b (segmentCutoff b (ha.le.trans hab) (W p)) ∧
        ∀ t∈Icc 0 a, segmentCutoff b (ha.le.trans hab) (W p) t=p • (actualWienerSeries c).sum ((t:ℂ)*p) := by
  rcases hp0 with hn|hd
  · exact actual_transverse_history_to_any_time c C q hc3 hC hq hc p0 hn 1
  · have hpD : diskRayGood 1 p0 := by
      refine ⟨hp00,?_⟩
      simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg p0) ((norm_nonneg p0).trans hd.le)).2 hd
    exact actual_disk_history_to_one c C q hc3 hC hq hc p0 hpD

/-- Any local analytic history obtained from the genuine normalized seed
agrees with the actual physical Borel field for all nearby directions
and all parameters in [0,1], not merely on nonreal directions. -/
theorem actual_history_family_aligned (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : p0∈FirstOpenDomain) (a b : ℝ) (ha : 0<a) (hab : a≤b) (hb : 1≤b)
    (W : ℂ→HistorySpace b) (hW : AnalyticAt ℂ W p0)
    (hState : ∀ᶠ p in nhds p0,RayState (shiftedOddCoefficient c) p b (segmentCutoff b (ha.le.trans hab) (W p)) ∧
        ∀ t∈Icc 0 a, segmentCutoff b (ha.le.trans hab) (W p) t=p • (actualWienerSeries c).sum ((t:ℂ)*p)) :
    ∀ᶠ p in nhds p0,∀ t∈Icc 0 1,segmentCutoff b (ha.le.trans hab) (W p) t=
      p • diskExtendedBorel c C q hc3 hC hq hc ((t:ℂ)*p) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let d := shiftedOddCoefficient c
  have hdOdd : ∀ n,¬Odd (n+3)→d n=0 := fun n hn=>if_neg hn
  have hnralign : ∀ᶠ p in nhds p0,p.im≠0→∀ t∈Icc 0 1,
       segmentCutoff b (ha.le.trans hab) (W p) t=p • U ((t:ℂ)*p) := by
    filter_upwards [hState] with p hsp hp t ht
    obtain ⟨hs,hseed⟩ := hsp
    let g := segmentCutoff b (ha.le.trans hab) (W p)
    let Q := max L ‖W p‖
    have hQ : 1≤Q := hL.trans (le_max_left _ _)
    have hLQ : L≤Q := le_max_left _ _
    have hWQ : ‖W p‖≤Q := le_max_right _ _
    have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
    obtain ⟨f,hfc,hfo,hfg,hcont,hfs,hfe⟩ := actual_global_real_ray_of_seed d p hp b (ha.trans_le hab) g hs Q hQ
      (fun s _=>(segmentCutoff_bound b (ha.le.trans hab) (W p) s).trans hWQ) hdQ hdOdd
    have hf : ActualGermRay c p f := ⟨hfc,hfo,hcont,⟨a,ha,fun s hs=>(hfg s (hs.2.trans hab)).trans (hseed s hs)⟩,hfs,hfe⟩
    have hEq := actual_germ_ray_unique c C q hq hc p hp f (canonicalGermRay c C q hc3 hC hq hc p) hf (canonicalGermRay_spec c C q hc3 hC hq hc p hp)
    change g t=p • U ((t:ℂ)*p)
    rw [←hfg t (ht.2.trans hb),hEq,complexBorelContinuation_matches_ray c C q hc3 hC hq hc p hp t ht.1]
    congr 1
    by_cases hz : t=0
    · subst t;simp [U,diskExtendedBorel,complexBorelContinuation,diskRayGood]
    · have hn : (((t:ℂ)*p):ℂ).im≠0 := by
        rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        exact mul_ne_zero hz hp
      exact (diskExtendedBorel_nonreal c C q hc3 hC hq hc _ hn).symm
  have hdomain : ∀ᶠ p in nhds p0,p∈FirstOpenDomain := isOpen_firstOpenDomain.mem_nhds hp0
  filter_upwards [hW.eventually_analyticAt,hnralign.eventually_nhds,hdomain] with p hpW hpN hpD t ht
  let tt : Icc 0 b := ⟨t,ht.1,ht.2.trans hb⟩
  rw [show segmentCutoff b (ha.le.trans hab) (W p) t=W p tt from segmentCutoff_val b (ha.le.trans hab) (W p) tt]
  have hA : AnalyticAt ℂ (fun z=>W z tt) p :=
    AnalyticAt.comp (g:=fun v:HistorySpace b=>v tt) (f:=W) (x:=p)
      (ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=HistorySpace b) (F:=Wiener) (ContinuousMap.evalCLM ℂ tt) (W p)) hpW
  have hU := diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc ((t:ℂ)*p) (firstOpenDomain_scale p hpD t ht)
  have hUm : ContinuousAt (fun z:ℂ=>U ((t:ℂ)*z)) p := hU.continuousAt.comp (continuousAt_const.mul continuousAt_id)
  have hV : ContinuousAt (fun z:ℂ=>z • U ((t:ℂ)*z)) p := continuousAt_id.smul hUm
  apply nonreal_local_extension_unique (fun z=>W z tt) (fun z=>z • U ((t:ℂ)*z)) p hA.continuousAt hV
  filter_upwards [hpN] with z hz hn
  exact (segmentCutoff_val b (ha.le.trans hab) (W z) tt).symm.trans (hz hn t ht)

end KGActual
#print axioms KGActual.actual_history_family_aligned
