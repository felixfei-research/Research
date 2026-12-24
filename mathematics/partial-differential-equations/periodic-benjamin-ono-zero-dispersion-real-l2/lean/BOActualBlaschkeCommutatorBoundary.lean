import BOActualBlaschkeDerivativeGraph

/-! The actual graph commutator is bounded and has precisely the
literal pointwise boundary derivative of the physical Blaschke
multiplier; its adjoint preserves the same actual Hardy domain. -/
set_option maxHeartbeats 4500000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "D" => actualHardyDerivativeDomain T
local notation "S" => actualHardyShift T
local notation "c" => actualHardyCoefficient T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

def actualHardyCircleBlaschkeComm (a:ℂ):H→L[ℂ]H:=
  (actualHardyCircleBlaschke T a).comp (conj a • ((actualHardyShift T).comp (actualHardyInverseDenom T (conj a))))+
  (actualHardyShift T).comp (actualHardyInverseDenom T (conj a))

theorem actual_hardy_circle_blaschke_comm_graph (a:ℂ) (ha:‖a‖<1) (f:D):
    ∃ hB:actualHardyCircleBlaschke T a f∈D,
      actualHardyDerivative T ⟨actualHardyCircleBlaschke T a f,hB⟩=
        actualHardyCircleBlaschke T a (actualHardyDerivative T f)+actualHardyCircleBlaschkeComm T a f := by
  obtain ⟨hB,hEq⟩:=actual_hardy_circle_blaschke_graph T a ha f
  refine ⟨hB,?_⟩
  rw [hEq]
  simp only [actualHardyCircleBlaschkeComm,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,add_assoc]

theorem actual_hardy_inverse_denom_ae (b:ℂ) (hb:‖b‖<1) (f:H):
    (actualHardyInverseDenom T b f:L)=ᵐ[μ](fun x=>(f:L) x/(1-b*fourier 1 x)) := by
  let g:=actualHardyInverseDenom T b f
  have hEq:(g:L)-b • (S g:L)=(f:L):=congrArg Subtype.val (actual_hardy_inverse_denom_equation T b hb f)
  have hs:(S g:L)=ᵐ[μ](fun x=>(g:L) x*fourier 1 x):=actual_circle_shift_ambient_ae T (g:L)
  filter_upwards [hs,Lp.coeFn_sub (g:L) (b • (S g:L)),Lp.coeFn_smul b (S g:L)]
    with x h1 h2 h3
  have hf: (f:L) x=(g:L) x-b*((g:L) x*fourier 1 x):=by
    rw [←hEq,h2]
    simp only [Pi.sub_apply]
    rw [h3]
    simp only [Pi.smul_apply,smul_eq_mul,h1]
  change (g:L) x=_
  rw [hf]
  have hn:1-b*fourier 1 x≠0:=by
    simpa only [Complex.conj_conj] using actual_blaschke_boundary_denominator_ne (conj b) (fourier 1 x)
      (by simpa using hb) (actual_fourier_character_norm T 1 x)
  field_simp [hn]
  <;> ring

theorem actual_hardy_circle_blaschke_comm_ae (a:ℂ) (ha:‖a‖<1) (f:H):
    (actualHardyCircleBlaschkeComm T a f:L)=ᵐ[μ]
      (fun x=>fourier 1 x*actualBlaschkeDerivative a (fourier 1 x)*(f:L) x) := by
  let b:=conj a
  let g:=actualHardyInverseDenom T b f
  let h:=b • S g
  let B:=actualHardyCircleBlaschke T a
  have hb:‖b‖<1:=by simpa [b] using ha
  have hEq:(actualHardyCircleBlaschkeComm T a f:L)=(B h:L)+(S g:L):=by
    change ((actualHardyCircleBlaschkeComm T a f:H):L)=_
    simp only [actualHardyCircleBlaschkeComm,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
    rfl
  have hB:=actual_circle_blaschke_multiplier_ae T a ha h
  have hs:(S g:L)=ᵐ[μ](fun x=>(g:L) x*fourier 1 x):=actual_circle_shift_ambient_ae T (g:L)
  have hG:=actual_hardy_inverse_denom_ae T b hb f
  filter_upwards [hB,hs,hG,Lp.coeFn_add (B h:L) (S g:L),Lp.coeFn_smul b (S g:L)] with x h1 h2 h3 h4 h5
  rw [hEq,h4]
  simp only [Pi.add_apply]
  change (B h:L) x+(S g:L) x=_
  rw [h1]
  change actualBlaschkeValue a (fourier 1 x)*(b • (S g:L)) x+(S g:L) x=_
  rw [h5]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [h2,h3]
  have hDen:=actual_blaschke_boundary_denominator_ne a (fourier 1 x) ha (actual_fourier_character_norm T 1 x)
  dsimp only [b]
  unfold actualBlaschkeValue actualBlaschkeDerivative
  have hDen':1-(fourier 1 x:ℂ)*conj a≠0:=by simpa only [mul_comm] using hDen
  field_simp [hDen,hDen']
  <;> ring

theorem actual_hardy_blaschke_adjoint_graph (a:ℂ) (ha:‖a‖<1) (f:D):
    let B:=actualHardyCircleBlaschke T a
    let E:=actualHardyCircleBlaschkeComm T a
    ∃ hB:B.adjoint f∈D,
      actualHardyDerivative T ⟨B.adjoint f,hB⟩=
        B.adjoint (actualHardyDerivative T f)-E.adjoint f := by
  intro B E
  apply actual_hardy_derivative_from_coeff T
  intro n
  let h:D:=⟨actualHardyBasis T n,actual_hardy_basis_in_derivative_domain T n⟩
  obtain ⟨hBh,hD⟩:=actual_hardy_circle_blaschke_comm_graph T a ha h
  change B (h:H)∈D at hBh
  let Bh:D:=⟨B h,hBh⟩
  change actualHardyDerivative T Bh=B (actualHardyDerivative T h)+E h at hD
  have hBasis:actualHardyDerivative T h=(n:ℂ) • (h:H):=actual_hardy_derivative_basis T n
  have hSym:=actual_hardy_derivative_symmetry T Bh f
  rw [hD,hBasis,map_smul,inner_add_left,inner_smul_left] at hSym
  change conj (n:ℂ)*inner ℂ (B h) (f:H)+inner ℂ (E h) (f:H)=
    inner ℂ (B h) (actualHardyDerivative T f) at hSym
  rw [Complex.conj_natCast] at hSym
  unfold actualHardyCoefficient
  rw [inner_sub_right,B.adjoint_inner_right,E.adjoint_inner_right,B.adjoint_inner_right]
  change inner ℂ (B h) (actualHardyDerivative T f)-inner ℂ (E h) (f:H)=_
  linear_combination -hSym

#print axioms BOActual.actual_hardy_circle_blaschke_comm_graph
#print axioms BOActual.actual_hardy_inverse_denom_ae
#print axioms BOActual.actual_hardy_circle_blaschke_comm_ae
#print axioms BOActual.actual_hardy_blaschke_adjoint_graph
end BOActual
