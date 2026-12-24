import LiebActualHarrimanPositiveMassStrong

/-! Absolute-continuous integral representatives remove the classical
everywhere-derivative restriction from R8. The one-dimensional
Sobolev representative is expressed by its literal interval FTC,
which does not require a derivative at every point. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace LiebFiniteSpinSewing
noncomputable section

def HasACIntervalRepresentation (a da : ℝ→ℝ) : Prop :=
  ∀ s t : ℝ,s≤t→a t-a s=∫ z in Icc s t,da z

theorem actual_L2_abs_integral_Icc
    (a : ℝ→ℝ) (ha : MemLp a 2) (s t : ℝ) (hst : s≤t) :
    (∫ z in Icc s t,|a z|)≤Real.sqrt (∫ z,(a z)^2)*Real.sqrt (t-s) := by
  let μ : Measure ℝ := volume.restrict (Icc s t)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hA : MemLp (fun z=>|a z|) (ENNReal.ofReal 2) μ := by
    simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using (ha.restrict (Icc s t)).norm
  have hB : MemLp (fun _ : ℝ=>(1:ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun z=>abs_nonneg (a z))
    (Filter.Eventually.of_forall fun _=>zero_le_one) hA hB
  simp only [mul_one,Real.rpow_two,one_pow,←Real.sqrt_eq_rpow,sq_abs] at hCS
  have hVol : (∫ _ : ℝ,(1:ℝ) ∂μ)=t-s := by
    rw [integral_const]
    change (volume.restrict (Icc s t)).real univ • (1:ℝ)=t-s
    rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst),smul_eq_mul,mul_one]
  rw [hVol] at hCS
  have hI : Integrable (fun z=>(a z)^2) := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  apply hCS.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact Real.sqrt_le_sqrt (setIntegral_le_integral hI (Filter.Eventually.of_forall fun _=>sq_nonneg _))

theorem actual_AC_abs_increment
    (a da : ℝ→ℝ) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da)
    (s t : ℝ) (hst : s≤t) :
    |a t-a s|≤Real.sqrt (∫ z,(da z)^2)*Real.sqrt (t-s) := by
  rw [hRep s t hst]
  have h := norm_integral_le_integral_norm (μ:=volume.restrict (Icc s t)) da
  simp only [Real.norm_eq_abs] at h
  exact h.trans (actual_L2_abs_integral_Icc da hd s t hst)

theorem actual_AC_L2_marginal_sup
    (a da : ℝ→ℝ) (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da)
    (t : ℝ) :
    |a t|≤Real.sqrt (∫ z,(a z)^2)+Real.sqrt (∫ z,(da z)^2) := by
  let I := Icc t (t+1)
  let μ : Measure ℝ := volume.restrict I
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let D := Real.sqrt (∫ z,(da z)^2)
  have hD : 0≤D := Real.sqrt_nonneg _
  have hVol (b : ℝ) : (∫ _ : ℝ,b ∂μ)=b := by
    rw [integral_const]
    change (volume.restrict (Icc t (t+1))).real univ • b=b
    rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Icc]
    simp [show t+1-t=1 by ring]
  have hI : Integrable (fun z=>|a z|) μ :=
    ((ha.restrict I).norm.integrable (by norm_num : (1:ℝ≥0∞)≤2))
  have hEach (z : ℝ) (hz : z∈I) : |a t|≤|a z|+D := by
    have h := actual_AC_abs_increment a da hd hRep t z hz.1
    have hs : Real.sqrt (z-t)≤1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show z-t≤1 by linarith only [hz.2])
    have hstep : |a z-a t|≤D := h.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hD)
    have ht := abs_add_le (a t-a z) (a z)
    rw [sub_add_cancel,abs_sub_comm] at ht
    linarith only [ht,hstep]
  have hMono := integral_mono_ae (f:=fun _ : ℝ=>|a t|) (g:=fun z=>|a z|+D)
    (integrable_const _) (hI.add (integrable_const _)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Icc] with z hz
      exact hEach z hz)
  rw [hVol,integral_add hI (integrable_const _),hVol] at hMono
  have hA := actual_L2_abs_integral_Icc a ha t (t+1) (by linarith)
  rw [show t+1-t=1 by ring,Real.sqrt_one,mul_one] at hA
  exact hMono.trans (add_le_add_right hA D)

theorem actual_AC_interval_representation_sub
    (a da b db : ℝ→ℝ) (ha : MemLp da 2) (hb : MemLp db 2)
    (hA : HasACIntervalRepresentation a da) (hB : HasACIntervalRepresentation b db) :
    HasACIntervalRepresentation (fun t=>a t-b t) (fun t=>da t-db t) := by
  intro s t hst
  letI : IsFiniteMeasure (volume.restrict (Icc s t)) := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hai := (ha.restrict (Icc s t)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hbi := (hb.restrict (Icc s t)).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  rw [integral_sub hai hbi,←hA s t hst,←hB s t hst]
  ring

theorem actual_Harriman_AC_uniform_difference
    (a da : ℕ→ℝ→ℝ) (a0 da0 : ℝ→ℝ)
    (ha : ∀ n,MemLp (a n) 2) (ha0 : MemLp a0 2)
    (hd : ∀ n,MemLp (da n) 2) (hd0 : MemLp da0 2)
    (hRep : ∀ n,HasACIntervalRepresentation (a n) (da n))
    (hRep0 : HasACIntervalRepresentation a0 da0)
    (hS : Tendsto (fun n=>∫ t,(a n t-a0 t)^2) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ t,(da n t-da0 t)^2) atTop (𝓝 0)) :
    ∀ ε>0,∀ᶠ n in atTop,∀ t,|a n t-a0 t|<ε := by
  have h1 : Tendsto (fun n=>Real.sqrt (∫ t,(a n t-a0 t)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hS
  have h2 : Tendsto (fun n=>Real.sqrt (∫ t,(da n t-da0 t)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hSd
  have hsum : Tendsto (fun n=>Real.sqrt (∫ t,(a n t-a0 t)^2)+Real.sqrt (∫ t,(da n t-da0 t)^2)) atTop (𝓝 0) := by
    simpa only [zero_add] using h1.add h2
  intro ε hε
  filter_upwards [hsum.eventually (Iio_mem_nhds hε)] with n hn t
  exact (actual_AC_L2_marginal_sup (fun t=>a n t-a0 t) (fun t=>da n t-da0 t)
    ((ha n).sub ha0) ((hd n).sub hd0)
    (actual_AC_interval_representation_sub (a n) (da n) a0 da0 (hd n) hd0 (hRep n) hRep0) t).trans_lt hn

#print axioms actual_L2_abs_integral_Icc
#print axioms actual_AC_abs_increment
#print axioms actual_AC_L2_marginal_sup
#print axioms actual_AC_interval_representation_sub
#print axioms actual_Harriman_AC_uniform_difference
end
end LiebFiniteSpinSewing
