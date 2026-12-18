import NashDisorderMixing
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal Topology BigOperators ProbabilityTheory
noncomputable section
namespace NishimoriCoexistence

private lemma prob_memLp_two {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X→ℝ} (h : Measurable f) {C : ℝ} (H : ∀ x, |f x|≤C) : MemLp f 2 μ :=
  memLp_top_of_bound h.aestronglyMeasurable C (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using H x)
    |>.mono_exponent (by norm_num)

set_option maxHeartbeats 900000 in
theorem sparse_disorder_average_centered_L1 (α β : ℝ) (S : Finset LineEdge)
    (f : (S→ℝ)→ℝ) (hf : Measurable f) {C : ℝ} (hC : 0≤C) (hB : ∀ x, |f x|≤C) :
    let μ := disorderLaw α β
    let m := ∫ J,f (S.restrict J) ∂μ
    let X (k : ℕ) (J : Disorder) := f (S.restrict (disorderMove ((edgeMargin S:ℤ)*k) J))-m
    Tendsto (fun n : ℕ=>∫ J, |(n:ℝ)⁻¹*(∑ k ∈ Finset.range n,X k J)| ∂μ) atTop (𝓝 0) := by
  dsimp only
  let μ := disorderLaw α β
  let z (J : Disorder) := f (S.restrict J)
  let m := ∫ J,z J ∂μ
  let X (k : ℕ) (J : Disorder) := z (disorderMove ((edgeMargin S:ℤ)*k) J)-m
  let U (n : ℕ) (J : Disorder) := (n:ℝ)⁻¹*(∑ k ∈ Finset.range n,X k J)
  have mz : Measurable z := hf.comp (measurable_pi_lambda _ fun i=>measurable_pi_apply i.val)
  have hM : |m|≤C := by
    have H := norm_integral_le_of_norm_le_const (μ:=μ) (f:=z)
      (Eventually.of_forall fun p=>by simpa only [Real.norm_eq_abs] using hB (S.restrict p))
    simpa only [m,Real.norm_eq_abs,Measure.real_def,measure_univ,ENNReal.toReal_one,mul_one] using H
  have mX k : Measurable (X k) := (mz.comp (disorderMove_preserving α β _).measurable).sub measurable_const
  have hX k p : |X k p|≤2*C := (abs_sub _ _).trans ((add_le_add (hB _) hM).trans_eq (by ring))
  have IX k : MemLp (X k) 2 μ := prob_memLp_two (mX k) (hX k)
  have iX k : Integrable (X k) μ := (IX k).integrable (by norm_num)
  have mX0 k : (∫ p,X k p ∂μ)=0 := by
    have HD := disorderMove_preserving α β ((edgeMargin S:ℤ)*k)
    have hi : Integrable z μ := (prob_memLp_two mz fun x=>hB _).integrable (by norm_num)
    have H : (∫ p,z (disorderMove ((edgeMargin S:ℤ)*k) p) ∂μ)=∫ p,z p ∂μ := by
      rw [← integral_map HD.measurable.aemeasurable mz.aestronglyMeasurable]
      rw [HD.map_eq]
    change (∫ p,z (disorderMove ((edgeMargin S:ℤ)*k) p)-m ∂μ)=0
    have Hi : Integrable (fun p=>z (disorderMove ((edgeMargin S:ℤ)*k) p)) μ := by
      change Integrable z (disorderLaw α β) at hi; rw [← HD.map_eq] at hi
      exact hi.comp_measurable HD.measurable
    rw [integral_sub Hi (integrable_const _)]
    simpa only [Function.comp_apply,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,
      one_smul,sub_eq_zero,m] using H
  have HX (j k : ℕ) (hj : j≠k) : IndepFun (X j) (X k) μ :=
    (sparseCylinder_indep α β S hf hj).comp (measurable_id.sub_const m) (measurable_id.sub_const m)
  have unbound (n : ℕ) : (∫ p,(U n p)^2 ∂μ)≤(2*C)^2*(n:ℝ)⁻¹ := by
    have hS : MemLp (∑ k ∈ Finset.range n,X k) 2 μ := memLp_finset_sum' _ fun k _=>IX k
    have hI : (∫ p,(∑ k ∈ Finset.range n,X k) p ∂μ)=0 := by
      simp only [Finset.sum_apply]
      rw [integral_finset_sum _ (fun k _=>iX k)]
      simp only [mX0,Finset.sum_const_zero]
    have hv k : variance (X k) μ≤(2*C)^2 := by
      rw [variance_eq_sub (IX k),mX0,zero_pow (by norm_num),sub_zero]
      have H := integral_mono (IX k).integrable_sq (integrable_const ((2*C)^2))
        (fun p=>by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX k p) _)
      simpa using H
    have H := IndepFun.variance_sum (s:=Finset.range n) (fun k _=>IX k)
      (fun j _ k _ hj=>HX j k hj)
    rw [variance_eq_sub hS,hI,zero_pow (by norm_num),sub_zero] at H
    have L := Finset.sum_le_sum (s:=Finset.range n) fun k _=>hv k
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at L
    simp only [U,mul_pow,integral_const_mul]
    simp only [Pi.pow_apply,Finset.sum_apply] at H
    rw [H]
    apply (mul_le_mul_of_nonneg_left L (sq_nonneg _)).trans_eq
    by_cases hn : n=0
    · simp [hn]
    · have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn
      field_simp
  let M (n : ℕ) := ∫ p, |U n p| ∂μ
  change Tendsto M atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have LT : Tendsto (fun n : ℕ => (2*C)^2*(n:ℝ)⁻¹/(4*δ)) atTop (𝓝 0) := by
    simpa using ((tendsto_inverse_atTop_nhds_zero_nat.const_mul ((2*C)^2)).div_const (4*δ))
  filter_upwards [(LT.eventually (gt_mem_nhds hδ))] with n hn
  have hU : MemLp (U n) 2 μ :=
    by
    simpa only [U,Finset.sum_apply] using
      (memLp_finset_sum' (Finset.range n) (fun k _=>IX k)).const_mul ((n:ℝ)⁻¹)
  have hy (x : ℝ) : |x| ≤ δ+x^2/(4*δ) := by
    have H := sq_nonneg (|x|-2*δ)
    rw [sub_sq,sq_abs] at H
    have hh : |x|-δ ≤ x^2/(4*δ) :=
      (le_div_iff₀ (show 0<4*δ by positivity)).2 (by nlinarith)
    linarith
  have hb := integral_mono (hU.integrable (by norm_num)).abs
    ((integrable_const δ).add (hU.integrable_sq.div_const (4*δ))) (fun x=>hy (U n x))
  change M n≤∫ p,δ+(U n p)^2/(4*δ) ∂μ at hb
  rw [integral_add (integrable_const δ) (hU.integrable_sq.div_const (4*δ)),integral_div (4*δ) (fun p=> (U n p)^2)] at hb
  simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
  have H := div_le_div_of_nonneg_right (unbound n) (show 0≤4*δ by positivity)
  change M n < ε
  have E : δ+δ=ε := by dsimp [δ]; ring
  linarith

end NishimoriCoexistence
