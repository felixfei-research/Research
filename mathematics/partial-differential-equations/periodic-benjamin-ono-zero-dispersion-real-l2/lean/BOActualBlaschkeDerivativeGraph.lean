import BOActualHardyShiftGraph

/-! Actual denominator inversion preserves the derivative domain:
the coefficient recurrence itself solves the differentiated equation
by the same bounded inverse. This avoids assuming a Sobolev product
rule for the rational multiplier. -/
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local notation "S" => actualHardyShift T
local notation "c" => actualHardyCoefficient T

def actualHardyInverseDenom (b:ℂ):H→L[ℂ]H:=Ring.inverse (actualBlaschkeDenom S b)

theorem actual_hardy_inverse_denom_equation (b:ℂ) (hb:‖b‖<1) (f:H):
    actualHardyInverseDenom T b f-b • S (actualHardyInverseDenom T b f)=f := by
  have h:=congrArg (fun A:H→L[ℂ]H=>A f)
    (Ring.mul_inverse_cancel _ (actual_blaschke_denom_unit S b (actual_hardy_shift_isometry T) hb))
  exact h

theorem actual_hardy_inverse_denom_graph (b:ℂ) (hb:‖b‖<1) (f:D):
    let g:=actualHardyInverseDenom T b f
    ∃ hg:g∈D,actualHardyDerivative T ⟨g,hg⟩=
      actualHardyInverseDenom T b (actualHardyDerivative T f+b • S g) := by
  intro g
  let h:=actualHardyInverseDenom T b (actualHardyDerivative T f+b • S g)
  have hg:g-b • S g=f:=actual_hardy_inverse_denom_equation T b hb f
  have hh:h-b • S h=actualHardyDerivative T f+b • S g:=
    actual_hardy_inverse_denom_equation T b hb _
  have Hg (n:ℕ):c g n-b*c (S g) n=c f n:=by
    have e:=congrArg (fun x:H=>c x n) hg
    simpa only [actualHardyCoefficient,inner_sub_right,inner_smul_right] using e
  have Hh (n:ℕ):c h n-b*c (S h) n=(n:ℂ)*c f n+b*c (S g) n:=by
    have e:=congrArg (fun x:H=>c x n) hh
    change c (h-b • S h) n=c (actualHardyDerivative T f+b • S g) n at e
    have e1:c (h-b • S h) n=c h n-b*c (S h) n:=by simp [actualHardyCoefficient,inner_sub_right,inner_smul_right]
    have e2:c (actualHardyDerivative T f+b • S g) n=(n:ℂ)*c f n+b*c (S g) n:=by
      change inner ℂ (actualHardyBasis T n) (actualHardyDerivative T f+b • S g)=_
      rw [inner_add_right,inner_smul_right]
      change c (actualHardyDerivative T f) n+b*c (S g) n=_
      rw [actual_hardy_derivative_coefficient T]
    rw [e1,e2] at e
    exact e
  apply actual_hardy_derivative_from_coeff T
  intro n
  change c h n=(n:ℂ)*c g n
  induction n with
  | zero=>
    have he:=Hh 0
    simp only [actual_hardy_shift_coeff_zero T,Nat.cast_zero,mul_zero,zero_mul,sub_zero,add_zero] at he ⊢
    exact he
  | succ n ih=>
    have h1:=Hg (n+1)
    have h2:=Hh (n+1)
    rw [actual_hardy_shift_coeff_succ T] at h1
    rw [actual_hardy_shift_coeff_succ T,actual_hardy_shift_coeff_succ T,ih,Nat.cast_succ] at h2
    rw [Nat.cast_succ]
    linear_combination h2 - ((n:ℂ)+1)*h1

theorem actual_hardy_circle_blaschke_graph (a:ℂ) (ha:‖a‖<1) (f:D):
    let b:=conj a
    let g:=actualHardyInverseDenom T b f
    ∃ hB:actualHardyCircleBlaschke T a f∈D,
      actualHardyDerivative T ⟨actualHardyCircleBlaschke T a f,hB⟩=
        actualHardyCircleBlaschke T a (actualHardyDerivative T f)+
          actualHardyCircleBlaschke T a (b • S g)+S g := by
  intro b g
  have hb:‖b‖<1:=by simpa [b] using ha
  obtain ⟨hg,hDg⟩:=actual_hardy_inverse_denom_graph T b hb f
  change g∈D at hg
  let G:D:=⟨g,hg⟩
  obtain ⟨hS,hDS⟩:=actual_hardy_shift_graph T G
  have hEq (v:H):actualHardyCircleBlaschke T a v=S (actualHardyInverseDenom T b v)-a • actualHardyInverseDenom T b v:=by
    change actualBlaschkeNumer S (conj a) (actualHardyInverseDenom T b v)=_
    simp [actualBlaschkeNumer]
  have hB:actualHardyCircleBlaschke T a f∈D:=by
    rw [hEq]
    exact (actualHardyDerivativeDomain T).sub_mem hS ((actualHardyDerivativeDomain T).smul_mem a hg)
  refine ⟨hB,?_⟩
  have hSub:(⟨actualHardyCircleBlaschke T a f,hB⟩:D)=⟨S G,hS⟩-a • G:=by
    apply Subtype.ext
    exact hEq f
  rw [hSub,map_sub,map_smul,hDS]
  change S (actualHardyDerivative T G)+S g-a • actualHardyDerivative T G=_
  change actualHardyDerivative T G=_ at hDg
  rw [hDg,map_add,map_add,smul_add,hEq,hEq]
  abel

#print axioms BOActual.actual_hardy_inverse_denom_equation
#print axioms BOActual.actual_hardy_inverse_denom_graph
#print axioms BOActual.actual_hardy_circle_blaschke_graph
end BOActual
