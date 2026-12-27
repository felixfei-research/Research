import ScottTFDiffuseEnergy

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1200000

/-- Both densities are actual nonnegative L¹ ∩ L^(5/3) functions. -/
structure TFDensity (f : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  meas : Measurable f
  int : Integrable f
  lp : MemLp f (ENNReal.ofReal (5/3 : ℝ)) volume

def tfCross (f g : X → ℝ) : ℝ := ∫ x, f x * tfScreen g x

theorem tf_cross_integrable {f g : X → ℝ} (hf : TFDensity f) (hg : TFDensity g) :
    Integrable (fun x => f x * tfScreen g x) := by
  let C := tfKineticNorm g * tfNearConst + ∫ y,g y
  have H : ∀ x:X, 0 ≤ tfScreen g x ∧ tfScreen g x ≤ C := by
    intro x
    simpa [C] using (tf_screen_near_far g hg.nonneg hg.meas hg.int hg.lp (show (0:ℝ)<1 by norm_num) x).2
  apply (hf.int.const_mul C).mono' (hf.meas.mul (tf_screen_measurable g hg.meas)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg x) (H x).1)]
  rw [mul_comm (f x)]
  exact mul_le_mul_of_nonneg_right (H x).2 (hf.nonneg x)

theorem tf_cross_symmetric {f g : X → ℝ} (hf : TFDensity f) (hg : TFDensity g) :
    tfCross f g = tfCross g f := by
  let K := fun (p : X×X) => f p.1 * (g p.2 / dist p.1 p.2)
  have hm : Measurable K := (hf.meas.comp measurable_fst).mul ((hg.meas.comp measurable_snd).div (measurable_fst.dist measurable_snd))
  have hi : Integrable K ((volume:Measure X).prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ (fun x => ((tf_screen_near_far g hg.nonneg hg.meas hg.int hg.lp (show (0:ℝ)<1 by norm_num) x).1).const_mul (f x))
    · have hEq : (fun x:X => ∫ y:X, ‖K (x,y)‖) = fun x=>f x*tfScreen g x := by
        funext x
        simp only [K, Real.norm_of_nonneg (mul_nonneg (hf.nonneg x) (div_nonneg (hg.nonneg _) dist_nonneg)), tfScreen, integral_const_mul]
      rw [hEq]
      exact tf_cross_integrable hf hg
  have hS := integral_integral_swap (f:=fun x y => K (x,y)) hi
  unfold tfCross tfScreen
  calc
    _ = ∫ x:X, ∫ y:X, K (x,y) := by simp [K, integral_const_mul]
    _ = ∫ y:X, ∫ x:X, K (x,y) := hS
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp [K]
      rw [dist_comm x y]
      ring

/-- The literal screening integral is linear along an actual affine variation;
no differentiability or differentiability of the Coulomb kernel is assumed. -/
theorem tf_screen_affine {f g : X → ℝ} (hf : TFDensity f) (hg : TFDensity g)
    (a b : ℝ) (x : X) :
    tfScreen (fun y=>a*f y+b*g y) x = a*tfScreen f x+b*tfScreen g x := by
  have hfI := (tf_screen_near_far f hf.nonneg hf.meas hf.int hf.lp (show (0:ℝ)<1 by norm_num) x).1
  have hgI := (tf_screen_near_far g hg.nonneg hg.meas hg.int hg.lp (show (0:ℝ)<1 by norm_num) x).1
  unfold tfScreen
  have hEq : (fun y=> (a*f y+b*g y)/dist x y) = fun y=>a*(f y/dist x y)+b*(g y/dist x y) := by funext y; ring
  rw [hEq,integral_add (hfI.const_mul a) (hgI.const_mul b),integral_const_mul,integral_const_mul]

/-- Exact quadratic expansion of the true Hartree energy for all real
coefficients of two admissible densities. This includes the one-sided
convex interpolation used in the TF Euler variational argument. -/
theorem tf_hartree_affine {f g : X → ℝ} (hf : TFDensity f) (hg : TFDensity g)
    (a b : ℝ) :
    tfHartreeEnergy (fun y=>a*f y+b*g y) =
      a^2*tfHartreeEnergy f + a*b*tfCross f g + b^2*tfHartreeEnergy g := by
  unfold tfHartreeEnergy tfCross
  have hFF:=tf_cross_integrable hf hf
  have hFG:=tf_cross_integrable hf hg
  have hGF:=tf_cross_integrable hg hf
  have hGG:=tf_cross_integrable hg hg
  have hEq : (fun x => (a*f x+b*g x)*tfScreen (fun y=>a*f y+b*g y) x) =
      fun x => ((a^2)*(f x*tfScreen f x)+(a*b)*(f x*tfScreen g x))+
        ((a*b)*(g x*tfScreen f x)+(b^2)*(g x*tfScreen g x)) := by
    funext x
    rw [tf_screen_affine hf hg]
    ring
  have hI1 : Integrable (fun x => (a^2)*(f x*tfScreen f x)+(a*b)*(f x*tfScreen g x)) :=
    (hFF.const_mul (a^2)).add (hFG.const_mul (a*b))
  have hI2 : Integrable (fun x => (a*b)*(g x*tfScreen f x)+(b^2)*(g x*tfScreen g x)) :=
    (hGF.const_mul (a*b)).add (hGG.const_mul (b^2))
  rw [hEq,integral_add hI1 hI2, integral_add (hFF.const_mul (a^2)) (hFG.const_mul (a*b)),
    integral_add (hGF.const_mul (a*b)) (hGG.const_mul (b^2))]
  simp only [integral_const_mul]
  have hS := tf_cross_symmetric hf hg
  unfold tfCross at hS
  rw [←hS]
  ring

end
end ScottKinetic
#print axioms ScottKinetic.tf_cross_integrable
#print axioms ScottKinetic.tf_cross_symmetric
#print axioms ScottKinetic.tf_screen_affine
#print axioms ScottKinetic.tf_hartree_affine
