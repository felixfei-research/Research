import GWNoACPoisson
import GWNoACContraction

open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GWNoAC

def zeroFinite (m : ℝ) : ℝ := Real.exp (-m)
def singletonFinite (m : ℝ) : ℝ := m*Real.exp (-2*m)
def uniformLabelWeight : ℝ := Real.exp (-4)/2

theorem uniform_label_positivity : 0<uniformLabelWeight := by
  unfold uniformLabelWeight
  positivity

theorem uniform_label_at_most_one : uniformLabelWeight≤1 := by
  unfold uniformLabelWeight
  have h : Real.exp (-4)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  linarith

theorem label_uniform_near_critical (c s : ℝ) (hc : 1<c) (hc2 : c≤1+1/32)
    (hs : 0<s) (hs1 : s≤1) (fixed : s=1-Real.exp (-(c*s))) :
    uniformLabelWeight≤zeroFinite (c*(1-s)) ∧
      uniformLabelWeight≤singletonFinite (c*(1-s)) ∧
      zeroFinite (c*(1-s))+singletonFinite (c*(1-s))≤1 := by
  have hc' : c≤2 := by linarith
  have hm0 := near_critical_poisson_parameter c s hc hc' hs hs1 fixed
  have hS : s≤1/2 := by
    have hs0 : s≤c*s := le_mul_of_one_le_left hs.le hc.le
    linarith
  let m := c*(1-s)
  have hM1 : 1/2≤m := by
    dsimp [m]
    nlinarith [mul_nonneg (show 0≤c-1 by linarith) (show 0≤1-s by linarith)]
  have hM2 : m≤2 := by
    dsimp [m]
    nlinarith [mul_nonneg (show 0≤c by linarith) hs.le]
  have hM0 : 0≤m := by linarith
  change _≤zeroFinite m ∧ _≤singletonFinite m ∧ _
  unfold uniformLabelWeight zeroFinite singletonFinite
  have hE1 : Real.exp (-4)≤Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
  have hE2 : Real.exp (-4)≤Real.exp (-2*m) := Real.exp_le_exp.mpr (by linarith)
  refine ⟨by linarith [Real.exp_pos (-4)],?_ ,?_⟩
  · exact (show Real.exp (-4)/2=(1/2:ℝ)*Real.exp (-4) by ring).le.trans
      (mul_le_mul hM1 hE2 (Real.exp_pos _).le hM0)
  · have hEm : Real.exp (-m)≤1 := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hLE := Real.add_one_le_exp m
    have hInv := mul_le_mul_of_nonneg_right hLE (Real.exp_pos (-m)).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hInv
    have hE : Real.exp (-2*m) ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_left hE hM0
    linarith

theorem uniform_single_step_quadratic {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c s κ : ℝ) (hc : 1<c) (hc2 : c≤1+1/32)
    (hs : 0<s) (hs1 : s≤1) (fixed : s=1-Real.exp (-(c*s))) (hκ : 0<κ)
    (U H : F≃ₗᵢ[ℝ] F) (R : F→ₗ[ℝ] F) (hR : ∀ x,‖R x‖≤‖x‖)
    (n : ℕ) (hn : n=1∨n=3)
    (gap : ∀ x,κ*‖x‖^2≤‖x-H x‖^2+‖U^[n] x-H (U^[n] x)‖^2) (x : F) :
    ‖(singleStep (zeroFinite (c*(1-s))) (singletonFinite (c*(1-s))) U H R)^[4] x‖^2
      ≤ (1-uniformLabelWeight^8*κ/2)*‖x‖^2 := by
  obtain ⟨ha,hb,hab⟩ := label_uniform_near_critical c s hc hc2 hs hs1 fixed
  exact exact_two_or_four_step_gap _ _ _ _ uniform_label_positivity uniform_label_at_most_one hκ
    ha hb hab U H R hR n hn gap x

#print axioms uniform_single_step_quadratic
end GWNoAC
