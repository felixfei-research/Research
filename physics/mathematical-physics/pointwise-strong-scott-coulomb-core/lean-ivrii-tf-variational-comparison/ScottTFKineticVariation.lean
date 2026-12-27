import ScottTFHartreeVariation

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1000000

def tfMix (f g : X → ℝ) (t : ℝ) (x : X) : ℝ := f x+t*(g x-f x)

theorem tf_mix_eq (f g : X → ℝ) (t : ℝ) : tfMix f g t = fun x => (1-t)*f x+t*g x := by
  funext x
  unfold tfMix
  ring

theorem tf_mix_admissible {f g : X → ℝ} (hf : TFDensity f) (hg : TFDensity g) {t:ℝ} (ht:0≤t) (ht1:t≤1) : TFDensity (tfMix f g t) := by
  rw [tf_mix_eq]
  refine ⟨?_, ((measurable_const.mul hf.meas).add (measurable_const.mul hg.meas)),
    (hf.int.const_mul (1-t)).add (hg.int.const_mul t), (hf.lp.const_mul (1-t)).add (hg.lp.const_mul t)⟩
  intro x
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hf.nonneg x)) (mul_nonneg ht (hg.nonneg x))

theorem tf_kinetic_mix_derivative {f g : X → ℝ} (hf : TFDensity f) (hg : TFDensity g) :
    Integrable (fun x => (5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x)) ∧
    HasDerivAt (fun t : ℝ=>∫ x, (tfMix f g t x)^((5:ℝ)/3))
      (∫ x,(5/3:ℝ)*f x^((2:ℝ)/3)*(g x-f x)) 0 := by
  let F:=fun t:ℝ=>fun x:X=>(tfMix f g t x)^((5:ℝ)/3)
  let F':=fun t:ℝ=>fun x:X=>(5/3:ℝ)*(tfMix f g t x)^((2:ℝ)/3)*(g x-f x)
  let b:=fun x:X=>(5/3:ℝ)*2^((2:ℝ)/3)*(f x+g x)^((5:ℝ)/3)
  have hFmeas:∀ t:ℝ, Measurable (F t) := by
    intro t
    exact (hf.meas.add (measurable_const.mul (hg.meas.sub hf.meas))).pow_const _
  have hF'meas:Measurable (F' 0) := by
    exact (measurable_const.mul ((hf.meas.add (measurable_const.mul (hg.meas.sub hf.meas))).pow_const _)).mul (hg.meas.sub hf.meas)
  have hFI:Integrable (F 0):=by
    have H := hf.lp.integrable_norm_rpow (by simp) (by simp)
    simpa [F,tfMix,Real.norm_of_nonneg (hf.nonneg _), ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤5/3)] using H
  have hBI:Integrable b := by
    have H := (hf.lp.add hg.lp).integrable_norm_rpow (by simp) (by simp)
    have H' : Integrable (fun x:X=>(f x+g x)^((5:ℝ)/3)) := by
      simpa [Real.norm_of_nonneg (add_nonneg (hf.nonneg _) (hg.nonneg _)), ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤5/3)] using H
    exact H'.const_mul _
  have hDiff:∀ x:X,∀ t:ℝ, HasDerivAt (fun u=>F u x) (F' t x) t := by
    intro x t
    have h1 : HasDerivAt (fun u:ℝ=>tfMix f g u x) (g x-f x) t := by
      have H := (hasDerivAt_const t (f x)).add ((hasDerivAt_id t).mul_const (g x-f x))
      convert H using 1 <;> simp [tfMix,Pi.add_apply,id]
    have h2 := Real.hasDerivAt_rpow_const (x:=tfMix f g t x) (p:=5/3) (Or.inr (by norm_num))
    have h3 := h2.comp t h1
    simpa [F,F',Function.comp_def,show (5/3:ℝ)-1=2/3 by ring] using h3
  have hBound:∀ x:X,∀ t∈Metric.ball (0:ℝ) 1, ‖F' t x‖≤b x := by
    intro x t ht
    have hT:|t|≤1:=by simpa [Metric.mem_ball,Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp ht))
    have hS:0≤f x+g x:=add_nonneg (hf.nonneg _) (hg.nonneg _)
    have hA:|g x-f x|≤f x+g x:=by
      rw [abs_le]
      constructor <;> linarith [hf.nonneg x,hg.nonneg x]
    have hM:|tfMix f g t x|≤2*(f x+g x):=by
      unfold tfMix
      calc
        _≤|f x|+|t*(g x-f x)|:=abs_add_le _ _
        _=f x+|t| * |g x-f x|:=by rw [abs_of_nonneg (hf.nonneg x),abs_mul]
        _≤f x+1*(f x+g x):=add_le_add_left (mul_le_mul hT hA (abs_nonneg _) (by norm_num)) _
        _≤_:=by linarith [hg.nonneg x]
    unfold F' b
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤5/3)]
    have hP : |(tfMix f g t x)^((2:ℝ)/3)|≤(2*(f x+g x))^((2:ℝ)/3) :=
      (Real.abs_rpow_le_abs_rpow _ _).trans (Real.rpow_le_rpow (abs_nonneg _) hM (by norm_num))
    calc
      _≤(5/3:ℝ)*(2*(f x+g x))^((2:ℝ)/3)*(f x+g x):=
        mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hA (abs_nonneg _) (by positivity)
      _=_:=by
        rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) hS]
        rw [show (5/3:ℝ)*(2^((2:ℝ)/3)*(f x+g x)^((2:ℝ)/3))*(f x+g x)=((5/3:ℝ)*2^((2:ℝ)/3))*((f x+g x)^((2:ℝ)/3)*(f x+g x)) by ring]
        congr 1
        calc
          _=(f x+g x)^((2:ℝ)/3)*(f x+g x)^(1:ℝ):=by rw [Real.rpow_one]
          _=_:=by rw [←Real.rpow_add_of_nonneg hS (show (0:ℝ)≤2/3 by norm_num) (show (0:ℝ)≤1 by norm_num)];norm_num
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=(volume:Measure X)) (F:=F) (F':=F') (x₀:=0) (ε:=1) (bound:=b)
    (by norm_num) (Eventually.of_forall (fun t=>(hFmeas t).aestronglyMeasurable)) hFI hF'meas.aestronglyMeasurable
    (ae_of_all _ hBound) hBI (ae_of_all _ (fun x t _=>hDiff x t))
  simpa [F,F',tfMix] using H

end
end ScottKinetic
#print axioms ScottKinetic.tf_mix_eq
#print axioms ScottKinetic.tf_mix_admissible
#print axioms ScottKinetic.tf_kinetic_mix_derivative
