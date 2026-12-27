import ScottTFMinimizerStationary

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

def tfEulerField {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ)(f:X→ℝ)(x:X):ℝ :=
  k*(5/3:ℝ)*f x^((2:ℝ)/3)+tfScreen f x-tfBarePotential R α Z x

theorem tf_bare_measurable {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ):Measurable (tfBarePotential R α Z) := by
  unfold tfBarePotential
  exact Finset.measurable_sum _ (fun j _=>measurable_const.div (measurable_id.dist measurable_const))

theorem tf_euler_measurable {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f:X→ℝ}(hf:TFDensity f):Measurable (tfEulerField R α Z k f) :=
  ((measurable_const.mul (hf.meas.pow_const _)).add (tf_screen_measurable f hf.meas)).sub (tf_bare_measurable R α Z)

theorem tf_power_cross_integrable {f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g):Integrable (fun x=>f x^((2:ℝ)/3)*g x):=by
  have H := (hf.lp.add hg.lp).integrable_norm_rpow (by simp) (by simp)
  have H' : Integrable (fun x:X=>(f x+g x)^((5:ℝ)/3)) := by
    simpa [Real.norm_of_nonneg (add_nonneg (hf.nonneg _) (hg.nonneg _)), ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤5/3)] using H
  apply H'.mono' ((hf.meas.pow_const _).mul hg.meas).aestronglyMeasurable
  filter_upwards with x
  have hS:0≤f x+g x:=add_nonneg (hf.nonneg _) (hg.nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf.nonneg _) _) (hg.nonneg _))]
  calc
    _≤(f x+g x)^((2:ℝ)/3)*(f x+g x):=mul_le_mul (Real.rpow_le_rpow (hf.nonneg _) (by linarith [hg.nonneg x]) (by norm_num)) (by linarith [hf.nonneg x]) (hg.nonneg _) (Real.rpow_nonneg hS _)
    _=(f x+g x)^((2:ℝ)/3)*(f x+g x)^(1:ℝ):=by rw [Real.rpow_one]
    _=_:=by rw [←Real.rpow_add_of_nonneg hS (show (0:ℝ)≤2/3 by norm_num) (show (0:ℝ)≤1 by norm_num)];norm_num

theorem tf_nuclear_integrable {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ){g:X→ℝ}(hg:TFDensity g):
    Integrable (fun x=>tfBarePotential R α Z x*g x):=by
  have hI:∀ j:Fin M,Integrable (fun x=>α j*Z*(g x/dist (R j) x)):=fun j=>
    ((tf_screen_near_far g hg.nonneg hg.meas hg.int hg.lp (show (0:ℝ)<1 by norm_num) (R j)).1).const_mul _
  have HE:(fun x=>tfBarePotential R α Z x*g x)=fun x=>∑ j,α j*Z*(g x/dist (R j) x):=by
    funext x
    unfold tfBarePotential
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [dist_comm x (R j)]
    ring
  rw [HE]
  exact integrable_finset_sum _ (fun j _=>hI j)

theorem tf_nuclear_integral {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ){g:X→ℝ}(hg:TFDensity g):
    (∫ x,tfBarePotential R α Z x*g x)=tfNuclearEnergy R α Z g:=by
  have hI:∀ j:Fin M,Integrable (fun x=>α j*Z*(g x/dist (R j) x)):=fun j=>
    ((tf_screen_near_far g hg.nonneg hg.meas hg.int hg.lp (show (0:ℝ)<1 by norm_num) (R j)).1).const_mul _
  have HE:(fun x=>tfBarePotential R α Z x*g x)=fun x=>∑ j,α j*Z*(g x/dist (R j) x):=by
    funext x
    unfold tfBarePotential
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [dist_comm x (R j)]
    ring
  rw [HE,integral_finset_sum _ (fun j _=>hI j)]
  unfold tfNuclearEnergy tfScreen
  simp only [integral_const_mul]

theorem tf_euler_test_integrable {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g):
    Integrable (fun x=>tfEulerField R α Z k f x*g x):=by
  have h1:Integrable (fun x=>k*(5/3:ℝ)*(f x^((2:ℝ)/3)*g x)):=(tf_power_cross_integrable hf hg).const_mul _
  have h2:Integrable (fun x=>tfScreen f x*g x):=by simpa [mul_comm] using tf_cross_integrable hg hf
  have h3:=tf_nuclear_integrable R α Z hg
  convert (h1.add h2).sub h3 using 1
  funext x
  unfold tfEulerField
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

theorem tf_euler_test_integral {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g):
    (∫ x,tfEulerField R α Z k f x*g x)=k*(∫ x,(5/3:ℝ)*f x^((2:ℝ)/3)*g x)+tfCross f g-tfNuclearEnergy R α Z g:=by
  have h1:Integrable (fun x=>(5/3:ℝ)*f x^((2:ℝ)/3)*g x):=by
    convert (tf_power_cross_integrable hf hg).const_mul (5/3:ℝ) using 1
    funext x; ring
  have h2:Integrable (fun x=>g x*tfScreen f x):=tf_cross_integrable hg hf
  have h3:=tf_nuclear_integrable R α Z hg
  have HE:(fun x=>tfEulerField R α Z k f x*g x) = fun x=>k*((5/3:ℝ)*f x^((2:ℝ)/3)*g x)+g x*tfScreen f x-tfBarePotential R α Z x*g x:=by
    funext x; unfold tfEulerField;ring
  have h12:Integrable (fun x=>k*((5/3:ℝ)*f x^((2:ℝ)/3)*g x)+g x*tfScreen f x):=(h1.const_mul k).add h2
  rw [HE,integral_sub h12 h3,integral_add (h1.const_mul k) h2,integral_const_mul,tf_nuclear_integral R α Z hg]
  rw [show (∫ x,g x*tfScreen f x)=tfCross f g from tf_cross_symmetric hg hf]

/-- Actual fixed-mass minimizers minimize the linearized Euler field against
all genuine admissible nonnegative densities of that mass. -/
theorem tf_min_euler_test {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z k:ℝ){f g:X→ℝ}(hf:TFDensity f)(hg:TFDensity g)
    (hmass:(∫ x,g x)=(∫ x,f x))
    (hMin:∀ h:X→ℝ,TFDensity h→(∫ x,h x)=(∫ x,f x)→tfPhysicalEnergy R α Z k f≤tfPhysicalEnergy R α Z k h):
    (∫ x,tfEulerField R α Z k f x*f x)≤∫ x,tfEulerField R α Z k f x*g x:=by
  have H:=tf_min_direction_nonneg R α Z k hf hg hmass hMin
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
#print axioms ScottKinetic.tf_bare_measurable
#print axioms ScottKinetic.tf_euler_measurable
#print axioms ScottKinetic.tf_power_cross_integrable
#print axioms ScottKinetic.tf_nuclear_integrable
#print axioms ScottKinetic.tf_nuclear_integral
#print axioms ScottKinetic.tf_euler_test_integrable
#print axioms ScottKinetic.tf_euler_test_integral
#print axioms ScottKinetic.tf_min_euler_test
