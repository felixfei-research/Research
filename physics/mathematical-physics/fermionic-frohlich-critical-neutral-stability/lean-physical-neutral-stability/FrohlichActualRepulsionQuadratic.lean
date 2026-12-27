import FrohlichActualClosedRepulsion
/-! The actual closed Coulomb expectation remains bounded on the free
graph and obeys the complex quadratic identities. Positivity was proved
from the literal finite-core expectation, not from a formal subtraction. -/
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]{q:ℕ}

theorem actual_free_mass_Q_zero:actualFreeMassQ (0:ActualFreeFockGraph ι q)=0:=by
  simp [actualFreeMassQ]

theorem actual_norm_sq_complex_real_interpolate {E:Type*}
    [NormedAddCommGroup E][InnerProductSpace ℂ E](a b:E)(t:ℝ):
    ‖a+(t:ℂ)•b‖^2=quadInterpolate (‖a‖^2) (‖b‖^2) (‖a+b‖^2) (‖a-b‖^2) t:=by
  rw [@norm_add_sq ℂ, @norm_add_sq ℂ, @norm_sub_sq ℂ, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow,sq_abs,inner_smul_right]
  rw [show RCLike.re ((t:ℂ)*⟪a,b⟫_ℂ)=t*RCLike.re ⟪a,b⟫_ℂ by
    change ((t:ℂ)*⟪a,b⟫_ℂ).re=t*(⟪a,b⟫_ℂ).re
    simp [Complex.mul_re]]
  unfold quadInterpolate
  ring

theorem linear_mass_Q_parallelogram {V E:Type*}[NormedAddCommGroup V][NormedSpace ℂ V]
    [NormedAddCommGroup E][InnerProductSpace ℂ E](J:V→L[ℂ]E)(x y:V):
    ‖J (x+y)‖^2+‖J (x-y)‖^2=2*(‖J x‖^2+‖J y‖^2):=by
  rw [map_add J x y,map_sub J x y]
  rw [@norm_add_sq ℂ, @norm_sub_sq ℂ]
  ring

theorem linear_mass_Q_interpolate {V E:Type*}[NormedAddCommGroup V][NormedSpace ℂ V]
    [NormedAddCommGroup E][InnerProductSpace ℂ E](J:V→L[ℂ]E)(x y:V)(t:ℝ):
    ‖J (x+(t:ℂ)•y)‖^2=quadInterpolate (‖J x‖^2) (‖J y‖^2) (‖J (x+y)‖^2) (‖J (x-y)‖^2) t:=by
  rw [map_add J x ((t:ℂ)•y),map_add J x y,map_sub J x y,map_smul J (t:ℂ) y]
  exact actual_norm_sq_complex_real_interpolate (J x) (J y) t

theorem linear_mass_Q_phase {V E:Type*}[NormedAddCommGroup V][NormedSpace ℂ V]
    [NormedAddCommGroup E][InnerProductSpace ℂ E](J:V→L[ℂ]E)(x:V):
    ‖J (Complex.I•x)‖^2=‖J x‖^2:=by
  rw [map_smul J Complex.I x,norm_smul,Complex.norm_I,one_mul]

theorem actual_free_mass_Q_parallelogram (x y:ActualFreeFockGraph ι q):
    actualFreeMassQ (x+y)+actualFreeMassQ (x-y)=2*(actualFreeMassQ x+actualFreeMassQ y):=
  linear_mass_Q_parallelogram (actualFreeFockEmbedding (ι:=ι) (q:=q)) x y

theorem actual_free_mass_Q_interpolate (x y:ActualFreeFockGraph ι q)(t:ℝ):
    actualFreeMassQ (x+(t:ℂ)•y)=quadInterpolate (actualFreeMassQ x) (actualFreeMassQ y)
      (actualFreeMassQ (x+y)) (actualFreeMassQ (x-y)) t:=
  linear_mass_Q_interpolate (actualFreeFockEmbedding (ι:=ι) (q:=q)) x y t

theorem actual_free_mass_Q_phase (x:ActualFreeFockGraph ι q):
    actualFreeMassQ (Complex.I•x)=actualFreeMassQ x:=
  linear_mass_Q_phase (actualFreeFockEmbedding (ι:=ι) (q:=q)) x

def actualRepulsionBoundConstant (ι:Type*)[Fintype ι]:ℝ:=
  (physicalFormBoundConstant ι 4+physicalFormBoundConstant ι 0+
    |actualFrohlichShift ι 4-2*actualFrohlichShift ι 1+actualFrohlichShift ι 0|)/2

theorem actual_repulsion_bound_constant_nonneg:0≤actualRepulsionBoundConstant ι:=by
  unfold actualRepulsionBoundConstant
  have h4:=physical_form_bound_constant_pos ι 4 (by norm_num)
  have h0:=physical_form_bound_constant_pos ι 0 (by norm_num)
  positivity

theorem actual_closed_repulsion_bound (x:ActualFreeFockGraph ι q):
    actualClosedRepulsionQ x≤actualRepulsionBoundConstant ι*‖x‖^2:=by
  let c:=actualFrohlichShift ι 4-2*actualFrohlichShift ι 1+actualFrohlichShift ι 0
  have h0:actualShiftedFockQ 0 (by norm_num) x≤physicalFormBoundConstant ι 0*‖x‖^2:=
    (actual_shifted_fock_Q_bounds 0 (by norm_num) x).2
  have h4:actualShiftedFockQ 4 (by norm_num) x≤physicalFormBoundConstant ι 4*‖x‖^2:=
    (actual_shifted_fock_Q_bounds 4 (by norm_num) x).2
  have h1:0≤actualShiftedFockQ 1 (by norm_num) x:=
    (by positivity:0≤(1/2:ℝ)*‖x‖^2).trans (actual_shifted_fock_Q_bounds 1 (by norm_num) x).1
  have hM:=actual_free_mass_Q_bound x
  have hC:-c*actualFreeMassQ x≤|c| * ‖x‖^2:=
    (mul_le_mul_of_nonneg_right (neg_le_abs c) hM.1).trans
      (mul_le_mul_of_nonneg_left hM.2 (abs_nonneg c))
  unfold actualClosedRepulsionQ actualOriginalFockQ actualRepulsionBoundConstant
  dsimp [c] at hC
  linarith only [h0,h4,h1,hC]

theorem actual_closed_repulsion_Q_zero:actualClosedRepulsionQ (0:ActualFreeFockGraph ι q)=0:=by
  unfold actualClosedRepulsionQ actualOriginalFockQ
  rw [actual_free_mass_Q_zero]
  simp [actual_shifted_fock_Q_zero]

theorem actual_closed_repulsion_Q_parallelogram (x y:ActualFreeFockGraph ι q):
    actualClosedRepulsionQ (x+y)+actualClosedRepulsionQ (x-y)=2*(actualClosedRepulsionQ x+actualClosedRepulsionQ y):=by
  have H4:=actual_shifted_Q_parallelogram 4 (by norm_num) x y
  have H1:=actual_shifted_Q_parallelogram 1 (by norm_num) x y
  have H0:=actual_shifted_Q_parallelogram 0 (by norm_num) x y
  have HM:=actual_free_mass_Q_parallelogram x y
  unfold actualClosedRepulsionQ actualOriginalFockQ
  have HM4:=congrArg (fun r=>actualFrohlichShift ι 4*r) HM
  have HM1:=congrArg (fun r=>actualFrohlichShift ι 1*r) HM
  have HM0:=congrArg (fun r=>actualFrohlichShift ι 0*r) HM
  linarith only [H4,H1,H0,HM4,HM1,HM0] 

theorem actual_closed_repulsion_Q_interpolate (x y:ActualFreeFockGraph ι q)(t:ℝ):
    actualClosedRepulsionQ (x+(t:ℂ)•y)=quadInterpolate (actualClosedRepulsionQ x)
      (actualClosedRepulsionQ y) (actualClosedRepulsionQ (x+y)) (actualClosedRepulsionQ (x-y)) t:=by
  have H4:=actual_shifted_fock_int 4 (by norm_num) x y t
  have H1:=actual_shifted_fock_int 1 (by norm_num) x y t
  have H0:=actual_shifted_fock_int 0 (by norm_num) x y t
  have HM:=actual_free_mass_Q_interpolate x y t
  unfold actualClosedRepulsionQ actualOriginalFockQ
  simp only [H4,H1,H0,HM]
  unfold quadInterpolate
  ring

theorem actual_closed_repulsion_Q_phase (x:ActualFreeFockGraph ι q):
    actualClosedRepulsionQ (Complex.I•x)=actualClosedRepulsionQ x:=by
  unfold actualClosedRepulsionQ actualOriginalFockQ
  simp only [actual_shifted_Q_phase 4 (by norm_num) x,actual_shifted_Q_phase 1 (by norm_num) x,
    actual_shifted_Q_phase 0 (by norm_num) x,actual_free_mass_Q_phase x]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_closed_repulsion_bound
#print axioms NeutralFrohlichFock.actual_closed_repulsion_Q_interpolate
#print axioms NeutralFrohlichFock.actual_closed_repulsion_Q_phase
