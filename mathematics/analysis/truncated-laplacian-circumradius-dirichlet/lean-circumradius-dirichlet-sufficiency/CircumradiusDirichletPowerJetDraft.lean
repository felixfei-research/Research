import CircumradiusDirichletCapDraft
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section

theorem contDiffAt_two_deriv_differentiable {f : ℝ→ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x :=
  (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).differentiableAt.comp x
    ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))

theorem eventually_first_diff {f : ℝ→ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by norm_num)).mono (fun _ hy=>hy.differentiableAt (by norm_num))

set_option maxHeartbeats 1000000 in
theorem rpow_positive_second_jet {f : ℝ→ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 f x) (hf : 0<f x) (a : ℝ) :
    deriv (fun y=>f y^a) x = a*(f x)^(a-1)*deriv f x ∧
    deriv (deriv (fun y=>f y^a)) x =
      a*(f x)^(a-1)*deriv (deriv f) x + a*(a-1)*(f x)^(a-2)*(deriv f x)^2 := by
  have h1 := h.differentiableAt (by norm_num)
  have h2 := contDiffAt_two_deriv_differentiable h
  have hEq : deriv (fun y=>f y^a) =ᶠ[𝓝 x] (fun y=>a*(f y)^(a-1)*deriv f y) := by
    filter_upwards [eventually_first_diff h,h.continuousAt.eventually (Ioi_mem_nhds hf)] with y hy hp
    simpa [mul_assoc,mul_comm,mul_left_comm] using (hy.hasDerivAt.rpow_const (p:=a)
      (Or.inl (show 0<f y from hp).ne')).deriv
  refine ⟨hEq.eq_of_nhds,?_⟩
  rw [hEq.deriv_eq]
  have hJ := (((h1.hasDerivAt.rpow_const (p:=a-1) (Or.inl hf.ne')).const_mul a).mul h2.hasDerivAt).deriv
  erw [hJ]
  have hh : a-1-1=a-2 := by ring
  rw [hh]
  ring

set_option maxHeartbeats 1000000 in
theorem positive_product_second_jet {f g : ℝ→ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y=>f y*g y)) x =
      deriv (deriv f) x*g x+2*deriv f x*deriv g x+f x*deriv (deriv g) x := by
  have f1 := hf.differentiableAt (by norm_num)
  have g1 := hg.differentiableAt (by norm_num)
  have f2 := contDiffAt_two_deriv_differentiable hf
  have g2 := contDiffAt_two_deriv_differentiable hg
  have hEq : deriv (fun y=>f y*g y) =ᶠ[𝓝 x] (fun y=>deriv f y*g y+f y*deriv g y) := by
    filter_upwards [eventually_first_diff hf,eventually_first_diff hg] with y hy1 hy2
    exact (hy1.hasDerivAt.mul hy2.hasDerivAt).deriv
  rw [hEq.deriv_eq]
  have h := ((f2.hasDerivAt.mul g1.hasDerivAt).add (f1.hasDerivAt.mul g2.hasDerivAt)).deriv
  erw [h]
  ring

set_option maxHeartbeats 1600000 in
theorem geometric_mean_second_ratio {f g : ℝ→ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hf0 : 0<f x) (hg0 : 0<g x) (a : ℝ) :
    let b := fun y=>f y^a*g y^(1-a)
    (-(deriv (deriv b) x)/b x)=
      -(a*(deriv (deriv f) x/f x))-(1-a)*(deriv (deriv g) x/g x)+
      a*(1-a)*(deriv f x/f x-deriv g x/g x)^2 := by
  dsimp only
  rw [positive_product_second_jet (hf.rpow_const_of_ne hf0.ne') (hg.rpow_const_of_ne hg0.ne')]
  obtain ⟨f1,f2⟩ := rpow_positive_second_jet hf hf0 a
  obtain ⟨g1,g2⟩ := rpow_positive_second_jet hg hg0 (1-a)
  rw [f1,f2,g1,g2]
  have hF1 : f x^(a-1)=(f x^a)/(f x) := by rw [Real.rpow_sub hf0,Real.rpow_one]
  have hF2 : f x^(a-2)=(f x^a)/(f x)^2 := by rw [Real.rpow_sub hf0,Real.rpow_two]
  have hG1 : g x^(1-a-1)=(g x^(1-a))/(g x) := by rw [Real.rpow_sub hg0,Real.rpow_one]
  have hG2 : g x^(1-a-2)=(g x^(1-a))/(g x)^2 := by rw [Real.rpow_sub hg0,Real.rpow_two]
  rw [hF1,hF2,hG1,hG2]
  field_simp [hf0.ne',hg0.ne',(Real.rpow_pos_of_pos hf0 a).ne',(Real.rpow_pos_of_pos hg0 (1-a)).ne']
  ring

#print axioms geometric_mean_second_ratio
end
end Circumradius
