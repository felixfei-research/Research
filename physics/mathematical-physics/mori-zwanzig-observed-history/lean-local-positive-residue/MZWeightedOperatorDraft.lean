import MZWeightedYoungDraft

open Set Filter MeasureTheory
open scoped Topology BigOperators Interval ENNReal Matrix.Norms.Elementwise
namespace MZResidue.Weighted
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => E →L[ℂ] E
local notation "asOp" => TimeJet.timeJetToOp

noncomputable def weight (α : ℝ) (A : ℝ → Mat) (t : ℝ) : Op :=
  ((Real.exp (α*t):ℝ):ℂ) • asOp (A t)

noncomputable def weightedL1 (α : ℝ) (A : ℝ → Mat) : ℝ :=
  causalL1 (weight α A)

noncomputable def weightedLInf (α : ℝ) (A : ℝ → Mat) : ℝ≥0∞ :=
  eLpNormEssSup (weight α A) (volume.restrict (Ioi 0))

theorem weight_norm (α : ℝ) (A : ℝ → Mat) (t : ℝ) :
    ‖weight α A t‖=Real.exp (α*t)*‖asOp (A t)‖ := by
  rw [weight,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem weight_continuousOn (α : ℝ) (A : ℝ → Mat) (s : Set ℝ)
    (hA : ContinuousOn A s) : ContinuousOn (weight α A) s := by
  have hE : Continuous (fun t : ℝ => ((Real.exp (α*t):ℝ):ℂ)) := by fun_prop
  exact hE.continuousOn.smul ((asOp : Mat →L[ℂ] Op).continuous.comp_continuousOn hA)

theorem weight_sub (α : ℝ) (A B : ℝ → Mat) (t : ℝ) :
    weight α (fun t => A t-B t) t = weight α A t-weight α B t := by
  simp [weight,map_sub,smul_sub]

theorem weight_add (α : ℝ) (A B : ℝ → Mat) (t : ℝ) :
    weight α (fun t => A t+B t) t = weight α A t+weight α B t := by
  simp [weight,map_add,smul_add]

private theorem op_mul (A B : Mat) : asOp (A*B)=asOp A*asOp B := by
  simp only [TimeJet.timeJetToOp_apply,map_mul]

theorem weight_product (α : ℝ) (A B : ℝ → Mat) (s t : ℝ) :
    weight α A s*weight α B (t-s) =
      ((Real.exp (α*t):ℝ):ℂ) • asOp (A s*B (t-s)) := by
  unfold weight
  rw [op_mul]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul,
    ←Complex.ofReal_mul,←Real.exp_add]
  rw [show α*(t-s)+α*s=α*t by ring]

theorem weight_ordered (α : ℝ) (A B : ℝ → Mat) (t : ℝ)
    (h : IntervalIntegrable (fun s => A s*B (t-s)) volume 0 t) :
    weight α (forwardMatrix A B) t = ordered (weight α A) (weight α B) t := by
  unfold ordered
  simp_rw [weight_product]
  rw [intervalIntegral.integral_smul,
    (asOp : Mat →L[ℂ] Op).intervalIntegral_comp_comm h]
  rfl

theorem discarded_indicator_exact (G : ℝ → Mat) (τ : ℝ) :
    discardedKernel G τ=(Ioi τ).indicator G := by
  funext t
  unfold discardedKernel sharpCutoffKernel
  by_cases ht : t≤τ
  · rw [indicator_of_mem (show t∈Iic τ from ht),
      indicator_of_notMem (show t∉Ioi τ from not_lt_of_ge ht),sub_self]
  · rw [indicator_of_notMem (show t∉Iic τ from ht),
      indicator_of_mem (show t∈Ioi τ from lt_of_not_ge ht),sub_zero]

private theorem tail_comp_indicator (α : ℝ) (G : ℝ → Mat) (τ t : ℝ) :
    (fun s => weight α (discardedKernel G τ) (t-s)) =
      (Iio (t-τ)).indicator (fun s => weight α G (t-s)) := by
  funext s
  by_cases hs : s<t-τ
  · rw [indicator_of_mem (show s∈Iio (t-τ) from hs)]
    unfold weight
    rw [discarded_indicator_exact,indicator_of_mem (show t-s∈Ioi τ by change τ<t-s; linarith)]
  · rw [indicator_of_notMem (show s∉Iio (t-τ) from hs)]
    unfold weight
    rw [discarded_indicator_exact,indicator_of_notMem (show t-s∉Ioi τ by
      change ¬τ<t-s; linarith [le_of_not_gt hs]),map_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,smul_zero]

theorem local_weighted_tail_product (α : ℝ) (C G : ℝ → Mat) (τ t : ℝ) (ht : 0≤t)
    (hc : ContinuousOn C (Ici 0)) (hg : Continuous G) :
    IntervalIntegrable (fun s => weight α C s*weight α (discardedKernel G τ) (t-s)) volume 0 t ∧
    IntervalIntegrable (fun s => ‖weight α C s‖*‖weight α (discardedKernel G τ) (t-s)‖) volume 0 t := by
  have hA := (weight_continuousOn α C (Ici 0) hc).mono (show Icc (0:ℝ) t ⊆ Ici 0 from fun s hs => hs.1)
  have hB : ContinuousOn (fun s => weight α G (t-s)) (Icc (0:ℝ) t) :=
    (weight_continuousOn α G univ hg.continuousOn).comp (continuous_const.sub continuous_id).continuousOn
      (fun _ _ => mem_univ _)
  have hp : (fun s => weight α C s * weight α (discardedKernel G τ) (t-s)) =
      (Iio (t-τ)).indicator (fun s => weight α C s*weight α G (t-s)) := by
    funext s
    rw [show weight α (discardedKernel G τ) (t-s) =
      (Iio (t-τ)).indicator (fun u => weight α G (t-u)) s from congrFun (tail_comp_indicator α G τ t) s]
    by_cases hs : s∈Iio (t-τ)
    · rw [indicator_of_mem hs,indicator_of_mem hs]
    · rw [indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]
  have hn : (fun s => ‖weight α C s‖*‖weight α (discardedKernel G τ) (t-s)‖) =
      (Iio (t-τ)).indicator (fun s => ‖weight α C s‖*‖weight α G (t-s)‖) := by
    funext s
    rw [show weight α (discardedKernel G τ) (t-s) =
      (Iio (t-τ)).indicator (fun u => weight α G (t-u)) s from congrFun (tail_comp_indicator α G τ t) s]
    by_cases hs : s∈Iio (t-τ)
    · rw [indicator_of_mem hs,indicator_of_mem hs]
    · rw [indicator_of_notMem hs,indicator_of_notMem hs,norm_zero,mul_zero]
  constructor
  · rw [hp,intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((hA.mul hB).intervalIntegrable_of_Icc ht).1.indicator measurableSet_Iio
  · rw [hn,intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact ((hA.norm.mul hB.norm).intervalIntegrable_of_Icc ht).1.indicator measurableSet_Iio

theorem local_matrix_tail_product (C G : ℝ → Mat) (τ t : ℝ) (ht : 0≤t)
    (hc : ContinuousOn C (Ici 0)) (hg : Continuous G) :
    IntervalIntegrable (fun s => C s*discardedKernel G τ (t-s)) volume 0 t := by
  have hh : (fun s => C s*discardedKernel G τ (t-s)) =
      (Iio (t-τ)).indicator (fun s => C s*G (t-s)) := by
    funext s
    rw [discarded_indicator_exact]
    by_cases hs : s<t-τ
    · rw [indicator_of_mem (show s∈Iio (t-τ) from hs),
        indicator_of_mem (show t-s∈Ioi τ by change τ<t-s; linarith)]
    · rw [indicator_of_notMem (show s∉Iio (t-τ) from hs),
        indicator_of_notMem (show t-s∉Ioi τ by change ¬τ<t-s; linarith [le_of_not_gt hs]),mul_zero]
  rw [hh,intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (((hc.mono (show Icc (0:ℝ) t ⊆ Ici 0 from fun s hs => hs.1)).mul
    (hg.comp (continuous_const.sub continuous_id)).continuousOn).intervalIntegrable_of_Icc ht).1.indicator
      measurableSet_Iio


theorem continuous_pointwise_of_ae_le {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (M : ℝ)
    (hae : ∀ᵐ t ∂volume.restrict (Ioi 0), f t≤M) :
    ∀ t≥0,f t≤M := by
  have hpos (t : ℝ) (ht : 0<t) : f t≤M := by
    by_contra! hlt
    have hc : ContinuousAt f t := hf.continuousAt (Ici_mem_nhds ht)
    have hn : {s | M<f s} ∩ Ioi 0 ∈ 𝓝 t :=
      inter_mem (hc.preimage_mem_nhds (Ioi_mem_nhds hlt)) (Ioi_mem_nhds ht)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
    have hz : (volume.restrict (Ioi (0:ℝ))) {s | ¬ f s≤M}=0 := ae_iff.mp hae
    have hb : (volume.restrict (Ioi (0:ℝ))) (Metric.ball t r)=volume (Metric.ball t r) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left (fun s hs => (hball hs).2)]
    have hh := measure_mono (μ := volume.restrict (Ioi (0:ℝ)))
      (show Metric.ball t r ⊆ {s | ¬f s≤M} from fun s hs => not_le.mpr (hball hs).1)
    rw [hb,hz] at hh
    exact (not_le_of_gt (Metric.measure_ball_pos volume t hr)) hh
  let g := fun t => max (f t-M) 0
  have hg : ContinuousOn g (Ici 0) := ContinuousOn.sup' (hf.sub continuousOn_const) continuousOn_const
  have heq : EqOn g (fun _ => (0:ℝ)) (Ioi 0) :=
    fun t ht => max_eq_right (sub_nonpos.mpr (hpos t ht))
  have heq' : EqOn g (fun _ => (0:ℝ)) (Ici 0) :=
    heq.of_subset_closure hg continuousOn_const Ioi_subset_Ici_self (by rw [closure_Ioi])
  intro t ht
  have hl := le_max_left (f t-M) 0
  change f t-M≤g t at hl
  rw [heq' ht] at hl
  exact sub_nonpos.mp hl

theorem weightedLInf_norm_bound (α : ℝ) (C : ℝ → Mat) (hc : ContinuousOn C (Ici 0))
    (hfinite : weightedLInf α C≠⊤) :
    ∀ t≥0,‖weight α C t‖≤(weightedLInf α C).toReal := by
  apply continuous_pointwise_of_ae_le (weight_continuousOn α C _ hc).norm
  have h := ENNReal.ae_le_essSup (μ := volume.restrict (Ioi (0:ℝ))) (fun t => ‖weight α C t‖ₑ)
  filter_upwards [h] with t ht
  change ‖weight α C t‖ₑ≤weightedLInf α C at ht
  rw [←ofReal_norm,←ENNReal.ofReal_toReal hfinite] at ht
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ht

theorem weightedLInf_le_of_pointwise (α : ℝ) (C : ℝ → Mat) (M : ℝ)
    (hM : ∀ t≥0,‖weight α C t‖≤M) :
    weightedLInf α C≤ENNReal.ofReal M :=
  eLpNormEssSup_le_of_ae_bound
    ((ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hM t ht.le))

/-- Exact weighted tail integral (M.10), in the ordinary Euclidean operator norm. -/
theorem exact_weighted_discarded_tail (α a τ F₀ : ℝ) (G : ℝ → Mat) (hτ : 0≤τ) (ha : α<a)
    (hg : Continuous G) (hF₀ : 0≤F₀) (hb : ∀ t≥0,‖asOp (G t)‖≤F₀*Real.exp (-a*t)) :
    IntegrableOn (fun t => ‖weight α (discardedKernel G τ) t‖) (Ioi 0) ∧
      weightedL1 α (discardedKernel G τ)≤F₀*Real.exp (-(a-α)*τ)/(a-α) := by
  have hNorm : (fun t => ‖weight α (discardedKernel G τ) t‖) =
      (Ioi τ).indicator (fun t => ‖weight α G t‖) := by
    funext t
    by_cases ht : τ<t
    · rw [indicator_of_mem (show t∈Ioi τ from ht)]
      unfold weight
      rw [discarded_indicator_exact,indicator_of_mem (show t∈Ioi τ from ht)]
    · rw [indicator_of_notMem (show t∉Ioi τ from ht)]
      unfold weight
      rw [discarded_indicator_exact,indicator_of_notMem (show t∉Ioi τ from ht),map_zero,norm_smul,norm_zero,mul_zero]
  have hG : Continuous (fun t => ‖weight α G t‖) := continuousOn_univ.mp
    (weight_continuousOn α G univ hg.continuousOn).norm
  have hMaj : IntegrableOn (fun t : ℝ => F₀*Real.exp (-(a-α)*t)) (Ioi τ) :=
    (integrableOn_exp_mul_Ioi (a := -(a-α)) (by linarith) τ).const_mul F₀
  have hDom (t : ℝ) (ht : τ<t) : ‖weight α G t‖≤F₀*Real.exp (-(a-α)*t) := by
    rw [weight_norm]
    calc
      _ ≤ Real.exp (α*t)*(F₀*Real.exp (-a*t)) :=
        mul_le_mul_of_nonneg_left (hb t (hτ.trans ht.le)) (Real.exp_nonneg _)
      _ = _ := by
        rw [show Real.exp (α*t)*(F₀*Real.exp (-a*t)) =
          F₀*(Real.exp (α*t)*Real.exp (-a*t)) by ring,←Real.exp_add,
          show α*t+ -a*t=-(a-α)*t by ring]
  have hi : IntegrableOn (fun t => ‖weight α G t‖) (Ioi τ) := by
    refine hMaj.mono' hG.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hDom t ht
  constructor
  · rw [hNorm]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hi).integrableOn
  · unfold weightedL1 causalL1
    rw [hNorm,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr
      (Ioi_subset_Ioi hτ)]
    calc
      _ ≤ ∫ x : ℝ in Ioi τ,F₀*Real.exp (-(a-α)*x) := setIntegral_mono_on hi hMaj measurableSet_Ioi hDom
      _ = _ := by
        rw [integral_const_mul,integral_exp_mul_Ioi (a := -(a-α)) (by linarith),
          neg_div_neg_eq,mul_div_assoc]

/-- Literal M.9 for the weighted corrected response. -/
theorem weighted_cutoff_exact_bounds (α τ : ℝ) (C G X : ℝ → Mat) (hτ : 0≤τ)
    (hc : ContinuousOn C (Ici 0)) (hg : Continuous G) (hX : ContinuousOn X (Ici 0))
    (hA : ContinuousOn (forwardMatrix C (discardedKernel G τ)) (Ici 0))
    (hCi : IntegrableOn (fun t => ‖weight α C t‖) (Ioi 0))
    (hEi : IntegrableOn (fun t => ‖weight α (discardedKernel G τ) t‖) (Ioi 0))
    (hCfinite : weightedLInf α C≠⊤)
    (hvar : ∀ t≥0,X t=C t+forwardMatrix (forwardMatrix C (discardedKernel G τ)) X t)
    (hq : weightedL1 α C*weightedL1 α (discardedKernel G τ)<1) :
    let q := weightedL1 α C*weightedL1 α (discardedKernel G τ)
    let M := (weightedLInf α C).toReal
    (∀ t≥0,‖weight α X t‖≤M/(1-q) ∧
      ‖weight α (fun t => X t-C t) t‖≤q*M/(1-q)) ∧
    weightedLInf α X≤ENNReal.ofReal (M/(1-q)) ∧
    weightedLInf α (fun t => X t-C t)≤ENNReal.ofReal (q*M/(1-q)) := by
  let A := forwardMatrix C (discardedKernel G τ)
  have hB (t : ℝ) (ht : 0≤t) : weight α A t =
      ordered (weight α C) (weight α (discardedKernel G τ)) t :=
    weight_ordered α C _ t (local_matrix_tail_product C G τ t ht hc hg)
  have htarg (t : ℝ) (ht : 0≤t) :
      IntervalIntegrable (fun s => A s*X (t-s)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    exact (hA.mono (fun s hs => hs.1)).mul
      (hX.comp (continuous_const.sub continuous_id).continuousOn (fun s hs => sub_nonneg.mpr hs.2))
  have hAX (t : ℝ) (ht : 0≤t) : IntervalIntegrable
      (fun s => ordered (weight α C) (weight α (discardedKernel G τ)) s*weight α X (t-s)) volume 0 t := by
    have hpre : IntervalIntegrable (fun s => weight α A s*weight α X (t-s)) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht
      exact ((weight_continuousOn α A (Ici 0) hA).mono (fun s hs => hs.1)).mul
        ((weight_continuousOn α X (Ici 0) hX).comp (continuous_const.sub continuous_id).continuousOn
          (fun s hs => sub_nonneg.mpr hs.2))
    apply hpre.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht] at hs
    rw [hB s hs.1.le]
  have hv (t : ℝ) (ht : 0≤t) : weight α X t=weight α C t+
      ordered (ordered (weight α C) (weight α (discardedKernel G τ))) (weight α X) t := by
    have hm : weight α X t=weight α (fun x => C x+forwardMatrix A X x) t := by
      unfold weight
      dsimp only
      rw [hvar t ht]
    rw [hm,weight_add,weight_ordered α A X t (htarg t ht)]
    congr 1
    change (∫ s in 0..t, weight α A s * weight α X (t-s)) =
      (∫ s in 0..t, ordered (weight α C) (weight α (discardedKernel G τ)) s * weight α X (t-s))
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp only
    rw [hB s hs.1]
  have hp := pointwise_exact_contraction (weight α C) (weight α (discardedKernel G τ)) (weight α X)
    (weightedLInf α C).toReal ENNReal.toReal_nonneg (weight_continuousOn α X _ hX)
    (weightedLInf_norm_bound α C hc hCfinite) hCi hEi
    (fun s hs => (local_weighted_tail_product α C G τ s hs hc hg).1)
    (fun s hs => (local_weighted_tail_product α C G τ s hs hc hg).2) hAX hv hq
  refine ⟨fun t ht => ⟨(hp t ht).1,?_⟩,weightedLInf_le_of_pointwise α X _ (fun t ht => (hp t ht).1),
    weightedLInf_le_of_pointwise α _ _ (fun t ht => ?_)⟩
  · rw [weight_sub]
    exact (hp t ht).2
  · rw [weight_sub]
    exact (hp t ht).2

end MZResidue.Weighted
