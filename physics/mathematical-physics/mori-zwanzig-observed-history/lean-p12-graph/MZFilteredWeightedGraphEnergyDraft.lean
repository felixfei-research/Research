import MZFilteredSmoothGraphBridgeDraft

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem unweighted_input_integral_bound (a : ℝ) (ha : 0≤a) (g : ℝ → E)
    (hg : Continuous g) (hp : MemLp g 2 volume) (t : ℝ) (ht : 0≤t) :
    (∫ s in (0:ℝ)..t, ‖unweight a g s‖^2) ≤
      (Real.exp (a*t))^2 * ‖hp.toLp g‖^2 := by
  have hi : Integrable (fun x => ‖g x‖^2) := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  rw [intervalIntegral.integral_of_le ht,norm_sq_toLp]
  calc
    _ ≤ ∫ s in Ioc (0:ℝ) t, (Real.exp (a*t))^2*‖g s‖^2 := by
      apply integral_mono_ae (((continuous_const.mul continuous_id).rexp.smul hg).norm.pow 2).integrableOn_Ioc
        ((hi.const_mul _).integrableOn)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      change ‖Real.exp (a*s) • g s‖^2 ≤ _
      rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha)) _) (sq_nonneg _)
    _ = (Real.exp (a*t))^2*(∫ s in Ioc (0:ℝ) t, ‖g s‖^2) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)

theorem weighted_smooth_graph_q_bound (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a ρ : ℝ) (ha : 0≤a) (hρ : 0<ρ)
    (q : ℝ → H) (r g : ℝ → E)
    (hq : Differentiable ℝ q) (hr : Continuous r) (hg : Continuous g) (hp : MemLp g 2 volume)
    (hq0 : ∀ s≤0,q s=0)
    (horth : ∀ t,J.toContinuousLinearMap.adjoint (q t)=0)
    (hgraph : ∀ t, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive (unweight a g) t))) (t : ℝ) :
    ‖unweight (-a) q t‖≤ (Real.sqrt ρ⁻¹)*‖hp.toLp g‖ := by
  by_cases ht : 0≤t
  · have hfc : Continuous (unweight a g) := ((continuous_const.mul continuous_id).rexp.smul hg)
    have henergy := actual_smooth_graph_history_energy U J hU hc hu h0 ρ hρ q r (unweight a g)
      hq hr hfc (hq0 0 le_rfl) horth hgraph t ht
    have hr0 : 0≤ρ*(∫ s in (0:ℝ)..t, ‖r s‖^2) :=
      mul_nonneg hρ.le (intervalIntegral.integral_nonneg ht (fun _ _=>sq_nonneg _))
    have hq' : ‖q t‖^2≤ρ⁻¹*((Real.exp (a*t))^2*‖hp.toLp g‖^2) :=
      ((le_add_of_nonneg_right hr0).trans henergy).trans
        (mul_le_mul_of_nonneg_left (unweighted_input_integral_bound a ha g hg hp t ht) (by positivity))
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (by positivity)
    rw [unweight,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    have hs := mul_le_mul_of_nonneg_left hq' (sq_nonneg (Real.exp (-a*t)))
    refine hs.trans_eq ?_
    have he : Real.exp (-a*t)*Real.exp (a*t)=1 := by rw [← Real.exp_add,show -a*t+a*t=0 by ring,Real.exp_zero]
    calc
      _ = ρ⁻¹*((Real.exp (-a*t)*Real.exp (a*t))^2*‖hp.toLp g‖^2) := by ring
      _ = _ := by rw [he,one_pow,one_mul]
  · rw [unweight,hq0 _ (le_of_not_ge ht),smul_zero,norm_zero]
    positivity

#print axioms weighted_smooth_graph_q_bound
end MZResidue
