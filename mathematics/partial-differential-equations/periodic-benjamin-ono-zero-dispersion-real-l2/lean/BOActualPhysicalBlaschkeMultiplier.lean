import BOActualBoundedToeplitzResolvent

/-! The rational isometry from the actual shift is the literal
boundary Blaschke multiplier, on the full actual Hardy L² space. -/
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => Lp ℂ 2 μ
local notation "H" => actualHardySpace T
local notation "S" => actualHardyShift T

def actualHardyCircleBlaschke (a:ℂ):H→L[ℂ]H:=actualBlaschkeShift S (conj a)

theorem actual_circle_blaschke_isometry (a:ℂ) (ha:‖a‖<1) (f:H):
    ‖actualHardyCircleBlaschke T a f‖=‖f‖ :=
  actual_blaschke_shift_isometry S (conj a) (actual_hardy_shift_isometry T) (by simpa using ha) f

theorem actual_circle_blaschke_inverse_denom (a:ℂ) (ha:‖a‖<1) (f:H):
    ∃ g:H, f=g-conj a • S g ∧ actualHardyCircleBlaschke T a f=S g-a • g := by
  have hU:=actual_blaschke_denom_unit S (conj a) (actual_hardy_shift_isometry T) (by simpa using ha)
  let g:=Ring.inverse (actualBlaschkeDenom S (conj a)) f
  have h1:=congrArg (fun M:H→L[ℂ]H=>M f) (Ring.mul_inverse_cancel _ hU)
  have he:f=g-conj a • S g := h1.symm
  refine ⟨g,he,?_⟩
  change actualBlaschkeNumer S (conj a) g=_
  simp only [actualBlaschkeNumer,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,Complex.conj_conj]

theorem actual_circle_blaschke_multiplier_ae (a:ℂ) (ha:‖a‖<1) (f:H):
    (actualHardyCircleBlaschke T a f:L)=ᵐ[μ] (fun x=>actualBlaschkeValue a (fourier 1 x)*(f:L) x) := by
  obtain ⟨g,hf,hBg⟩:=actual_circle_blaschke_inverse_denom T a ha f
  have hfL:(f:L)=(g:L)-conj a • (S g:L):=congrArg Subtype.val hf
  have hBL:(actualHardyCircleBlaschke T a f:L)=(S g:L)-a • (g:L):=congrArg Subtype.val hBg
  have hS:(S g:L)=ᵐ[μ](fun x=>(g:L) x*fourier 1 x):=actual_circle_shift_ambient_ae T (g:L)
  filter_upwards [hS,Lp.coeFn_sub (g:L) (conj a • (S g:L)),
    Lp.coeFn_sub (S g:L) (a • (g:L)),Lp.coeFn_smul (conj a) (S g:L),Lp.coeFn_smul a (g:L)]
    with x hs hsub1 hsub2 hsm1 hsm2
  rw [hfL,hBL]
  simp only [Pi.sub_apply] at hsub1 hsub2
  simp only [Pi.smul_apply,smul_eq_mul] at hsm1 hsm2
  rw [hsub1,hsub2,hsm1,hsm2,hs]
  have hden:=actual_blaschke_boundary_denominator_ne a (fourier 1 x) ha (actual_fourier_character_norm T 1 x)
  unfold actualBlaschkeValue
  have hden':1-(fourier 1 x:ℂ)*conj a≠0:=by simpa only [mul_comm] using hden
  field_simp [hden,hden']

#print axioms BOActual.actual_circle_blaschke_isometry
#print axioms BOActual.actual_circle_blaschke_inverse_denom
#print axioms BOActual.actual_circle_blaschke_multiplier_ae
end BOActual
