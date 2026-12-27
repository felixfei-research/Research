import ScottTFActualVariation

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

theorem tf_mix_mass {f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g)(t:ℝ):
    (∫ x,tfMix f g t x)=(1-t)*(∫ x,f x)+t*(∫ x,g x):=by
  rw [tf_mix_eq, integral_add (hf.int.const_mul (1-t)) (hg.int.const_mul t), integral_const_mul, integral_const_mul]

/-- Exact first variation of the fixed-mass minimizing property; the
nonnegative direction condition is derived from the actual energy,
not postulated as an additional comparison estimate. -/
theorem tf_min_direction_nonneg {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ)
    {f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g)(hmass:(∫ x,g x)=(∫ x,f x))
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)=(∫ x,f x)→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    0≤k*(∫ x,(5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x))+tfCross f g-tfCross f f-
      (tfNuclearEnergy R α Z g-tfNuclearEnergy R α Z f):=by
  have hD:=tf_actual_energy_mix_derivative R α Z k hf hg
  have hT:=hD.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  apply ge_of_tendsto hT
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  have hM: (∫ x,tfMix f g t x)=(∫ x,f x):=by rw [tf_mix_mass hf hg,hmass];ring
  have H:=hMin _ (tf_mix_admissible hf hg ht.1.le ht.2) hM
  have h0:tfMix f g 0=f:=by funext x;simp [tfMix]
  rw [zero_add,h0, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr H)

end
end ScottKinetic
#print axioms ScottKinetic.tf_mix_mass
#print axioms ScottKinetic.tf_min_direction_nonneg
