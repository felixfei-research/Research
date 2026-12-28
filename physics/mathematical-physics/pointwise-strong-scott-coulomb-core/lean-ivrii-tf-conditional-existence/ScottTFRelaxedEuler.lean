import ScottTFTotalEulerRepresentative

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1400000

/-- Any nonnegative finite-mass variation is locally feasible at a
relaxed TF minimizer strictly below its mass cap. No equal-mass
condition is needed at an interior point. -/
theorem tf_relaxed_min_euler_test {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k N:ℝ)
    {f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g)
    (hslack:(∫ x,f x)<N)
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)≤N→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    (∫ x,tfEulerField R α Z k f x*f x)≤∫ x,tfEulerField R α Z k f x*g x:=by
  let a:=∫ x,f x
  let b:=∫ x,g x
  let δ:=min 1 ((N-a)/(1+|b-a|))
  have hden:0<1+|b-a|:=by positivity
  have hδ:0<δ:=lt_min (by norm_num) (div_pos (sub_pos.mpr hslack) hden)
  have hD:=tf_actual_energy_mix_derivative R α Z k hf hg
  have hT:=hD.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have H:0≤k*(∫ x,(5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x))+tfCross f g-tfCross f f-
      (tfNuclearEnergy R α Z g-tfNuclearEnergy R α Z f):=by
    apply ge_of_tendsto hT
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht
    have ht1:t≤1:=ht.2.trans (min_le_left _ _)
    have htδ:t*(1+|b-a|)≤N-a:=(le_div_iff₀ hden).mp (ht.2.trans (min_le_right _ _))
    have htM:t*(b-a)≤t*(1+|b-a|):=mul_le_mul_of_nonneg_left (by linarith [le_abs_self (b-a)]) ht.1.le
    have hM:(∫ x,tfMix f g t x)≤N:=by
      rw [tf_mix_mass hf hg]; change (1-t)*a+t*b≤N; nlinarith only [htδ,htM]
    have hV:=hMin _ (tf_mix_admissible hf hg ht.1.le ht1) hM
    have h0:tfMix f g 0=f:=by funext x;simp [tfMix]
    rw [zero_add,h0, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hV)
  have h1:Integrable (fun x=>(5/3:ℝ)*f x^((2:ℝ)/3)*g x):=by
    convert (tf_power_cross_integrable hf hg).const_mul (5/3:ℝ) using 1
    funext x;ring
  have h2:Integrable (fun x=>(5/3:ℝ)*f x^((2:ℝ)/3)*f x):=by
    convert (tf_power_cross_integrable hf hf).const_mul (5/3:ℝ) using 1
    funext x;ring
  have HE:(fun x=>(5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x))=fun x=>(5/3:ℝ)*f x^((2:ℝ)/3)*g x-(5/3:ℝ)*f x^((2:ℝ)/3)*f x:=by funext x;ring
  rw [HE,integral_sub h1 h2] at H
  rw [tf_euler_test_integral R α Z k hf hf,tf_euler_test_integral R α Z k hf hg]
  linarith

end
end ScottKinetic
#print axioms ScottKinetic.tf_relaxed_min_euler_test
