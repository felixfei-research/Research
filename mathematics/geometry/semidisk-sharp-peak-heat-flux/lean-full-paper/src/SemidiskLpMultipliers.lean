import SemidiskNonnegativeGround
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lp_norm_sq (g:Lp E 2 (volume:Measure Point)) :
    ‖g‖^2=∫ z,‖g z‖^2 := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with z
  exact real_inner_self_eq_norm_sq _

def boundedMul (c:Point→ℝ) (hc:AEStronglyMeasurable c volume) (C:ℝ) (hC:0≤C)
    (h:∀ᵐ z ∂(volume:Measure Point),|c z|≤C)
    (g:Lp E 2 (volume:Measure Point)) : Lp E 2 (volume:Measure Point) :=
  let M:MemLp (fun z=>c z • g z) 2 (volume:Measure Point) :=
    ((Lp.memLp g).const_smul C).of_le (hc.smul (Lp.aestronglyMeasurable g)) (by
      filter_upwards [h] with z hz
      rw [Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  M.toLp _

theorem boundedMul_ae (c:Point→ℝ) (hc:AEStronglyMeasurable c volume) (C:ℝ) (hC:0≤C)
    (h:∀ᵐ z ∂(volume:Measure Point),|c z|≤C) (g:Lp E 2 (volume:Measure Point)) :
    (boundedMul c hc C hC h g : Point→E)=ᵐ[(volume:Measure Point)] fun z=>c z • g z := by
  unfold boundedMul
  exact MemLp.coeFn_toLp _

theorem boundedMul_norm_le (c:Point→ℝ) (hc:AEStronglyMeasurable c volume) (C:ℝ) (hC:0≤C)
    (h:∀ᵐ z ∂(volume:Measure Point),|c z|≤C) (g:Lp E 2 (volume:Measure Point)) :
    ‖boundedMul c hc C hC h g‖≤C*‖g‖ := by
  have H:‖boundedMul c hc C hC h g‖≤‖C • g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [boundedMul_ae c hc C hC h g,Lp.coeFn_smul C g,h] with z hz hg hh
    rw [hz,hg,Pi.smul_apply,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC] using H

theorem boundedMul_sub (c:Point→ℝ) (hc:AEStronglyMeasurable c volume) (C:ℝ) (hC:0≤C)
    (h:∀ᵐ z ∂(volume:Measure Point),|c z|≤C) (g k:Lp E 2 (volume:Measure Point)) :
    boundedMul c hc C hC h g-boundedMul c hc C hC h k=boundedMul c hc C hC h (g-k) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (boundedMul c hc C hC h g) (boundedMul c hc C hC h k),
    boundedMul_ae c hc C hC h g,boundedMul_ae c hc C hC h k,boundedMul_ae c hc C hC h (g-k),Lp.coeFn_sub g k] with z hz hg hk hD hG
  rw [hz]
  change boundedMul c hc C hC h g z-boundedMul c hc C hC h k z=_
  rw [hg,hk,hD,hG]
  exact (smul_sub (c z) (g z) (k z)).symm

theorem boundedMul_fixed_limit (c:ℕ→Point→ℝ) (d:Point→ℝ)
    (hc:∀ n,AEStronglyMeasurable (c n) volume) (hd:AEStronglyMeasurable d volume)
    (C:ℝ) (hC:0≤C) (h:∀ n,∀ᵐ z ∂(volume:Measure Point),|c n z|≤C)
    (hD:∀ᵐ z ∂(volume:Measure Point),|d z|≤C)
    (hl:∀ᵐ z ∂(volume:Measure Point),Tendsto (fun n=>c n z) atTop (𝓝 (d z)))
    (g:Lp E 2 (volume:Measure Point)) :
    Tendsto (fun n=>boundedMul (c n) (hc n) C hC (h n) g) atTop (𝓝 (boundedMul d hd C hC hD g)) := by
  let a(n:ℕ):=boundedMul (c n) (hc n) C hC (h n) g
  let b:=boundedMul d hd C hC hD g
  have H : Tendsto (fun n=>∫ z,‖(c n z-d z) • g z‖^2) atTop (𝓝 (∫ z:Point,(0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun z=>((2*C)*‖g z‖)^2)
    · intro n
      exact (((hc n).sub hd).smul (Lp.aestronglyMeasurable g)).norm.pow 2
    · exact (((Lp.memLp g).norm.const_smul (2*C)).integrable_sq)
    · intro n
      filter_upwards [h n,hD] with z hz hDz
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_smul,Real.norm_eq_abs]
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (abs_sub _ _).trans (by linarith)
    · filter_upwards [hl] with z hz
      have h0 := hz.sub (tendsto_const_nhds (x:=d z))
      simp only [sub_self] at h0
      have hs:Tendsto (fun n=>(c n z-d z) • g z) atTop (𝓝 (0:E)) := by simpa using h0.smul (tendsto_const_nhds (x:=g z))
      simpa using (continuous_norm.continuousAt.tendsto.comp hs).pow 2
  have he(n:ℕ):‖a n-b‖^2=∫ z,‖(c n z-d z) • g z‖^2 := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (a n) b,boundedMul_ae (c n) (hc n) C hC (h n) g,boundedMul_ae d hd C hC hD g] with z hz ha hb
    rw [hz]
    change ‖a n z-b z‖^2=_
    change a n z=_ at ha
    change b z=_ at hb
    rw [ha,hb,sub_smul]
  simp_rw [←he,integral_zero] at H
  have hn:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  have hh:Tendsto (fun n=>‖a n-b‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hh

#print axioms lp_norm_sq
#print axioms boundedMul_ae
#print axioms boundedMul_norm_le
#print axioms boundedMul_sub
#print axioms boundedMul_fixed_limit
end SemidiskPhysical
