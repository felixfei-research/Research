import RobinIntervalMain
import RobinCapsuleIntervalForm
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1600000
def capEvenMode (β:ℝ):ℝ→ℝ:=fun x=>cos (evenRoot β*x)
def capOddMode (β:ℝ):ℝ→ℝ:=fun x=>sin (oddRoot β*x)
theorem cap_even_mode_smooth (β:ℝ):ContDiff ℝ 2 (capEvenMode β):=contDiff_cos.comp (contDiff_const.mul contDiff_id)
theorem cap_odd_mode_smooth (β:ℝ):ContDiff ℝ 2 (capOddMode β):=contDiff_sin.comp (contDiff_const.mul contDiff_id)
theorem cap_even_mode_deriv (β x:ℝ):deriv (capEvenMode β) x= -evenRoot β*sin (evenRoot β*x):=by
  unfold capEvenMode
  exact (((hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul _)).deriv).trans (by simp;ring)
theorem cap_odd_mode_deriv (β x:ℝ):deriv (capOddMode β) x=oddRoot β*cos (oddRoot β*x):=by
  unfold capOddMode
  exact (((hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul _)).deriv).trans (by simp;ring)
theorem cap_even_mode_ode (β x:ℝ):deriv (deriv (capEvenMode β)) x=-(evenRoot β)^2*capEvenMode β x:=by
  rw [funext (cap_even_mode_deriv β)]
  have H:= (((hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul (evenRoot β))).const_mul (-evenRoot β)).deriv
  simp only [Function.comp_apply,id_eq,mul_one] at H
  rw [H]
  unfold capEvenMode
  ring
theorem cap_odd_mode_ode (β x:ℝ):deriv (deriv (capOddMode β)) x=-(oddRoot β)^2*capOddMode β x:=by
  rw [funext (cap_odd_mode_deriv β)]
  have H:= (((hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul (oddRoot β))).const_mul (oddRoot β)).deriv
  simp only [Function.comp_apply,id_eq,mul_one] at H
  rw [H]
  unfold capOddMode
  ring
theorem cap_even_mode_positive {β:ℝ} (hβ:0<β) {x:ℝ} (hx:x∈Icc (-1:ℝ) 1):0<capEvenMode β x := by
  have hr:evenRoot β∈Ioo 0 (π/2):=(evenRoot_pos_spec hβ).1
  unfold capEvenMode
  apply cos_pos_of_mem_Ioo
  refine ⟨?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_left hx.1 hr.1.le
    linarith [hr.2]
  · have H:=mul_le_mul_of_nonneg_left hx.2 hr.1.le
    linarith [hr.2]
theorem cap_odd_mode_positive {β:ℝ} (hβ:0<β) {x:ℝ} (hx:x∈Ioc (0:ℝ) 1):0<capOddMode β x := by
  have hr:=oddRoot_bounds hβ.le
  unfold capOddMode
  exact sin_pos_of_pos_of_lt_pi (mul_pos hr.1 hx.1) ((mul_le_of_le_one_right hr.1.le hx.2).trans_lt hr.2)
theorem cap_even_mode_boundary {β:ℝ} (hβ:0<β):
    deriv (capEvenMode β) (-1)=β*capEvenMode β (-1) ∧ deriv (capEvenMode β) 1=-β*capEvenMode β 1 := by
  have hr:=evenRoot_pos_spec hβ
  have hc:=cos_pos_of_mem_Ioo (show evenRoot β∈Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos,hr.1.1],hr.1.2⟩)
  have he:=hr.2
  unfold evenCurve at he
  rw [tan_eq_sin_div_cos,←mul_div_assoc] at he
  have H:evenRoot β*sin (evenRoot β)=β*cos (evenRoot β):=(div_eq_iff hc.ne').mp he
  simp only [cap_even_mode_deriv,capEvenMode,mul_neg_one,sin_neg,cos_neg,mul_one]
  constructor <;> linarith
theorem cap_odd_mode_boundary {β:ℝ} (hβ:0<β):
    deriv (capOddMode β) (-1)=β*capOddMode β (-1) ∧ deriv (capOddMode β) 1=-β*capOddMode β 1 := by
  have hr:=oddRoot_pos_spec hβ
  have hr0:=oddRoot_bounds hβ.le
  have he:=hr.2
  unfold oddCurve at he
  have H: -oddRoot β*cos (oddRoot β)=β*sin (oddRoot β):=(div_eq_iff (sin_pos_of_pos_of_lt_pi hr0.1 hr0.2).ne').mp he
  simp only [cap_odd_mode_deriv,capOddMode,mul_neg_one,sin_neg,cos_neg,mul_one]
  constructor <;> linarith
#print axioms cap_even_mode_deriv
#print axioms cap_odd_mode_deriv
#print axioms cap_even_mode_ode
#print axioms cap_odd_mode_ode
#print axioms cap_even_mode_positive
#print axioms cap_odd_mode_positive
#print axioms cap_even_mode_boundary
#print axioms cap_odd_mode_boundary
end RobinFull
