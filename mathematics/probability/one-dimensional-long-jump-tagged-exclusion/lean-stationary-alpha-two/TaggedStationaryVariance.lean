import TaggedJumpMain
import Mathlib.Probability.Moments.Variance

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace TaggedAlphaTwo

noncomputable def varianceEnvelope (θ : ℝ) : ℝ := θ^2*Real.exp |θ|+2+|θ|

theorem power_jump_l2_envelope (θ A : ℝ) (hA : 0<A) (n : ℕ) :
    ‖oneSidedJumpTerm θ A n‖≤varianceEnvelope θ / A^2 / ((n:ℝ)+1) := by
  let m := (n:ℝ)+1
  have hm : 0<m := by dsimp [m]; positivity
  change ‖oneSidedJumpTerm θ A n‖≤varianceEnvelope θ / A^2 / m
  by_cases h : A≤m
  · refine (term_tail_bound θ A n hA h).trans ?_
    rw [div_div,div_div]
    have hd : A^2*m≤A*m^2 := by nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hA.le hm.le)]
    calc (2+|θ|)/(A*m^2) ≤ (2+|θ|)/(A^2*m) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hd
      _ ≤ _ := div_le_div_of_nonneg_right (by
        unfold varianceEnvelope
        have : 0≤θ^2*Real.exp |θ| := by positivity
        linarith) (by positivity)
  · have hSmall : m≤A := le_of_not_ge h
    have hr : ‖phase θ A n‖≤|θ| := by
      rw [phase_norm θ A n hA]
      exact (div_le_iff₀ hA).mpr (mul_le_mul_of_nonneg_left hSmall (abs_nonneg _))
    have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (phase θ A n) 2
    simp [Finset.sum_range_succ,Nat.factorial,sub_sub] at ht
    have hv := ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr) (sq_nonneg _))
    rw [phase_norm θ A n hA,←sub_sub] at hv
    unfold oneSidedJumpTerm
    simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<(n:ℝ)+1 by positivity)]
    apply (div_le_iff₀ (show 0<((n:ℝ)+1)^3 by positivity)).mpr
    apply hv.trans
    dsimp only [m] at hm ⊢
    unfold varianceEnvelope
    simp only [div_pow,mul_pow,sq_abs]
    field_simp [hA.ne',hm.ne']
    have hh : 0≤(2+|θ|)*((n:ℝ)+1)^3 := by positivity
    linarith [abs_nonneg θ]

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_real_centered_sum_square {ι : Type*} (s : Finset ι) (a : ι→ℝ) (X : ι→Ω→ℝ)
    (hX : ∀ i,MemLp (X i) 2 μ) (hM : ∀ i,Measurable (X i))
    (hInd : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hMean : ∀ i,(∫ ω,X i ω ∂μ)=0) :
    (∫ ω,(∑ i∈s, a i*X i ω)^2 ∂μ)= ∑ i∈s, (a i)^2*(∫ ω,(X i ω)^2 ∂μ) := by
  let Y i ω := a i*X i ω
  have hY i : MemLp (Y i) 2 μ := (hX i).const_mul _
  have hYm i : Measurable (Y i) := (hM i).const_mul _
  have hYY : Set.Pairwise (↑s) (fun i j => IndepFun (Y i) (Y j) μ) := by
    intro i hi j hj hij
    exact (hInd hij).comp (measurable_id.const_mul _) (measurable_id.const_mul _)
  have hYμ i : (∫ ω,Y i ω ∂μ)=0 := by simp [Y,integral_const_mul,hMean]
  have hsumM : Measurable (∑ i∈s,Y i) := by
    rw [show (∑ i∈s,Y i) = (fun ω => ∑ i∈s,Y i ω) from funext (fun ω => Finset.sum_apply ω s Y)]
    exact Finset.measurable_sum s (fun i _ => hYm i)
  have hsumμ : (∫ ω,(∑ i∈s,Y i) ω ∂μ)=0 := by
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp [hYμ]
  have hh := IndepFun.variance_sum (fun i _ => hY i) hYY
  rw [variance_of_integral_eq_zero hsumM.aemeasurable hsumμ] at hh
  simp only [Finset.sum_apply] at hh
  change (∫ ω,(∑ i∈s,Y i ω)^2 ∂μ)=_
  rw [hh]
  exact Finset.sum_congr rfl (fun i _ => by rw [variance_mul,variance_of_integral_eq_zero (hM i).aemeasurable (hMean i)])

theorem stationary_occupation_bernoulli {ρ : ℝ} (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    {η : Ω→ℝ} (hM : Measurable η) (hB : ∀ᵐ ω ∂μ,η ω=0 ∨ η ω=1)
    (hMean : (∫ ω,η ω ∂μ)=ρ) :
    let X ω := ρ-η ω
    MemLp X 2 μ ∧ (∫ ω,X ω ∂μ)=0 ∧ (∫ ω,(X ω)^2 ∂μ)=ρ*(1-ρ) := by
  let X ω := ρ-η ω
  have hη : MemLp η 2 μ := MemLp.of_bound hM.aestronglyMeasurable 1 (by
    filter_upwards [hB] with ω h
    rcases h with h|h <;> simp [h])
  have hX : MemLp X 2 μ := (memLp_const _).sub hη
  have hInt := hη.integrable (by norm_num : (1:ENNReal)≤2)
  have hμ : (∫ ω,X ω ∂μ)=0 := by
    dsimp [X]
    rw [integral_sub (integrable_const _) hInt,integral_const,hMean]
    simp
  have he : (fun ω => (X ω)^2) =ᵐ[μ] (fun ω => ρ^2+(1-2*ρ)*η ω) := by
    filter_upwards [hB] with ω h
    rcases h with h|h <;> dsimp [X] <;> rw [h] <;> ring
  refine ⟨hX,hμ,?_⟩
  rw [integral_congr_ae he,integral_add (integrable_const _) (hInt.const_mul _),
    integral_const_mul,hMean,integral_const]
  simp
  ring

theorem finite_complex_occupation_variance {ι : Type*} (s : Finset ι) (a : ι→ℂ)
    (η : ι→Ω→ℝ) (ρ : ℝ) (hρ0 : 0≤ρ) (hρ1 : ρ≤1)
    (hM : ∀ i,Measurable (η i)) (hB : ∀ i,∀ᵐ ω ∂μ,η i ω=0 ∨ η i ω=1)
    (hInd : Pairwise (fun i j => IndepFun (η i) (η j) μ))
    (hMean : ∀ i,(∫ ω,η i ω ∂μ)=ρ) :
    (∫ ω,‖∑ i∈s,a i * ((ρ-η i ω : ℝ):ℂ)‖^2 ∂μ) =
      ρ*(1-ρ)*∑ i∈s,‖a i‖^2 := by
  let X i ω := ρ-η i ω
  have hX i := stationary_occupation_bernoulli hρ0 hρ1 (hM i) (hB i) (hMean i)
  have hXM i : Measurable (X i) := measurable_const.sub (hM i)
  have hXI : Pairwise (fun i j => IndepFun (X i) (X j) μ) := by
    intro i j hij
    exact (hInd hij).comp (measurable_const.sub measurable_id) (measurable_const.sub measurable_id)
  have hi (b : ι→ℝ) : Integrable (fun ω => (∑ i∈s,b i*X i ω)^2) μ := by
    have hh : MemLp (∑ i∈s,(fun ω => b i*X i ω)) 2 μ :=
      memLp_finset_sum' _ (fun i _ => (hX i).1.const_mul _)
    simpa only [Finset.sum_apply] using hh.integrable_sq
  have hf (b : ι→ℝ) := finite_real_centered_sum_square s b X
    (fun i => (hX i).1) hXM hXI (fun i => (hX i).2.1)
  have hv (i : ι) : (∫ ω,(X i ω)^2 ∂μ)=ρ*(1-ρ) := (hX i).2.2
  have hre (ω : Ω) :
      (∑ i∈s,a i*((X i ω):ℂ)).re = ∑ i∈s,(a i).re * X i ω := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hnot ih => simp [Finset.sum_insert hnot, Complex.add_re, Complex.mul_re, ih]
  have him (ω : Ω) :
      (∑ i∈s,a i*((X i ω):ℂ)).im = ∑ i∈s,(a i).im * X i ω := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hnot ih => simp [Finset.sum_insert hnot, Complex.add_im, Complex.mul_im, ih, mul_comm]
  change (∫ ω,‖∑ i∈s,a i*((X i ω):ℂ)‖^2 ∂μ)=_
  simp only [Complex.sq_norm,Complex.normSq_apply,hre,him,←pow_two]
  rw [integral_add (hi _) (hi _),hf _,hf _,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [hv]; ring)

end
end TaggedAlphaTwo
