import ChasmanActualBallRadialMeasure

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 3000000
namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

def ballLaplace (r:ℝ):ℝ:= -s*M.J r+(s+τ)*M.γ*M.I r
def ballLaplaceD (r:ℝ):ℝ:= -s*M.Jd r+(s+τ)*M.γ*M.Id r
def ballLaplaceDD (r:ℝ):ℝ:= -s*M.Jdd r+(s+τ)*M.γ*M.Idd r

lemma actual_ball_laplace (r:ℝ):M.ballLaplace r= -M.h r:=by unfold ballLaplace h;ring

lemma actual_ball_laplace_derivatives {r:ℝ} (hr:r∈Icc (0:ℝ) 1):
    HasDerivAt M.ballLaplace (M.ballLaplaceD r) r ∧
    HasDerivAt M.ballLaplaceD (M.ballLaplaceDD r) r:=by
  unfold ballLaplace ballLaplaceD ballLaplaceDD
  exact ⟨((M.Jder r hr).const_mul (-s)).add
      ((M.Ider r hr).const_mul ((s+τ)*M.γ)),
    ((M.Jdder r hr).const_mul (-s)).add
      ((M.Idder r hr).const_mul ((s+τ)*M.γ))⟩

lemma actual_ball_fourth_order_ODE {r:ℝ} (hr:r∈Ioc (0:ℝ) 1)
    {ω:ℝ} (hω:ω=s*(s+τ)):
    M.ballLaplaceDD r =
      ((d:ℝ)-1)*radialQ M.ballLaplace M.ballLaplaceD r+τ*M.ballLaplace r+ω*M.ρ r:=by
  unfold ballLaplaceDD ballLaplace ballLaplaceD ρ radialQ radialB
  rw [M.JODE r hr,M.IODE r hr,hω]
  unfold radialQ radialB
  ring

/-- Continuous radial replacement of the literal energy-minus-mass
density on the closed interval, agreeing on 0<r≤1 by the ODE and q
identity. -/
def ballContinuousDensity (ω:ℝ) (r:ℝ):ℝ :=
  density ((d:ℝ)-1) c τ ω (M.ρ r) (M.A r)
    (M.A r+r*M.q r) (M.q r) (((d:ℝ)-1)*M.q r+M.ballLaplace r)

lemma actual_ball_B_identity {r:ℝ} (hr:0<r):M.B r=M.A r+r*M.q r:=by
  unfold B q radialQ radialB
  field_simp [hr.ne'] <;> ring

lemma actual_ball_rho_identity {r:ℝ} (hr:0<r):
    M.ρ r=r*(M.A r+r*M.q r):=by
  rw [← M.actual_ball_B_identity hr]
  unfold B radialB
  field_simp [hr.ne']

theorem actual_ball_continuous_density_eq {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) (ω:ℝ):
    M.extDensity ω r=M.ballContinuousDensity ω r:=by
  unfold extDensity
  rw [(M.actual_extended_inside hr.2).1,(M.actual_extended_inside hr.2).2.1,
      (M.actual_extended_inside hr.2).2.2.1,
      (M.actual_extended_inside hr.2).2.2.2.1,
      (M.actual_extended_inside hr.2).2.2.2.2]
  unfold ballContinuousDensity
  rw [M.actual_ball_B_identity hr.1,M.actual_profile_ODE hr,M.actual_ball_laplace]
  ring_nf

/-- Boundary primitive of the combined physical radial density, including
the precise Hessian-versus-Laplacian boundary correction. -/
def ballFlux (r:ℝ):ℝ:=
  r^(d-1)*(M.A r*M.ballLaplace r-M.ρ r*M.ballLaplaceD r+τ*M.ρ r*M.A r)-
  (((d:ℝ)-1)-c)*r^d*(M.q r)^2

private lemma weighted_pow_derivative {n:ℕ} (hn:0<n) {r:ℝ} (hr:0<r):
    HasDerivAt (fun t:ℝ=>t^n) ((n:ℝ)*r^n/r) r:=by
  convert (hasDerivAt_pow n r) using 1
  have H:n-1+1=n:=by omega
  have hp:r^n=r^(n-1)*r:=by rw [← pow_succ,H]
  rw [hp]
  field_simp [hr.ne']
  <;> ring

/-- Exact radial PDE Green identity with all derivative weights
explicit, not an assumed ball eigenfunction quotient. -/
theorem actual_ball_flux_derivative (hd:2≤d) {r:ℝ} (hr:r∈Ioc (0:ℝ) 1)
    {ω:ℝ} (hω:ω=s*(s+τ)):
    HasDerivAt M.ballFlux (r^(d-1)*M.ballContinuousDensity ω r) r:=by
  obtain ⟨Dρ,DA⟩:=M.actual_profile_derivatives ⟨hr.1.le,hr.2⟩
  obtain ⟨DL,DLD⟩:=M.actual_ball_laplace_derivatives ⟨hr.1.le,hr.2⟩
  have Dq:HasDerivAt M.q (-(M.P r+2*M.q r)/r) r:=
    actual_radial_Q_derivative hr.1 Dρ DA
  have dm:0<d-1:=by omega
  have dd:0<d:=by omega
  have H:=((weighted_pow_derivative dm hr.1).mul
    (((DA.mul DL).sub (Dρ.mul DLD)).add (((Dρ.mul DA).const_mul τ)))).sub
    (((weighted_pow_derivative dd hr.1).const_mul (((d:ℝ)-1)-c)).mul (Dq.pow 2))
  convert H using 1
  · funext t
    unfold ballFlux
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    ring
  · have hdm:((d-1:ℕ):ℝ)=(d:ℝ)-1:=by simpa using Nat.cast_sub (R:=ℝ) (by omega : 1≤d)
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply]
    norm_num
    rw [hdm]
    have Hpow:r^d=r^(d-1)*r:=by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤d)]
    rw [Hpow]
    have hP:M.P r=((d:ℝ)-1)*M.q r+M.ballLaplace r:=by
      rw [M.actual_profile_ODE hr,M.actual_ball_laplace];ring
    rw [M.actual_ball_fourth_order_ODE hr hω,hP]
    unfold radialQ radialB ballContinuousDensity density reduced
    rw [M.actual_ball_rho_identity hr.1]
    field_simp [hr.1.ne']
    <;> ring

lemma actual_ball_quadratic_density_continuous (ω:ℝ):ContinuousOn (M.ballContinuousDensity ω) (Icc 0 1):=by
  have hρ:ContinuousOn M.ρ (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).1.continuousAt.continuousWithinAt
  have hA:ContinuousOn M.A (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).2.continuousAt.continuousWithinAt
  have hL:ContinuousOn M.ballLaplace (Icc 0 1):=fun r hr=>(M.actual_ball_laplace_derivatives hr).1.continuousAt.continuousWithinAt
  have hq:ContinuousOn M.q (Icc 0 1):=by
    have H:=M.Jqcont.add (continuousOn_const.mul M.Iqcont : ContinuousOn (fun r => M.γ*radialQ M.I M.Id r) (Icc 0 1))
    exact H.congr (fun r _ => M.actual_q_split r)
  unfold ballContinuousDensity density reduced
  fun_prop

lemma actual_ball_flux_continuous:ContinuousOn M.ballFlux (Icc 0 1):=by
  have hρ:ContinuousOn M.ρ (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).1.continuousAt.continuousWithinAt
  have hA:ContinuousOn M.A (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).2.continuousAt.continuousWithinAt
  have hL:ContinuousOn M.ballLaplace (Icc 0 1):=fun r hr=>(M.actual_ball_laplace_derivatives hr).1.continuousAt.continuousWithinAt
  have hLD:ContinuousOn M.ballLaplaceD (Icc 0 1):=fun r hr=>(M.actual_ball_laplace_derivatives hr).2.continuousAt.continuousWithinAt
  have hq:ContinuousOn M.q (Icc 0 1):=by
    have H:=M.Jqcont.add (continuousOn_const.mul M.Iqcont : ContinuousOn (fun r => M.γ*radialQ M.I M.Id r) (Icc 0 1))
    exact H.congr (fun r _ => M.actual_q_split r)
  unfold ballFlux
  fun_prop

/-- The regularity, first free moment and shear suffice to give the
actual zero value of the integrated radial energy-minus-mass. -/
theorem actual_ball_radial_eigen_identity
    (hd:2≤d) (hs:0<s) (hτ:0<τ) (hsD:s<(d:ℝ)+2)
    (hc:-1<c) (hc':c<(d:ℝ)-1) (hCJ:0<CJ) (hCI:0<CI)
    {ω:ℝ} (hω:ω=s*(s+τ))
    (hShear:τ*M.A 1+(s*M.Jd 1-(s+τ)*M.γ*M.Id 1)=(((d:ℝ)-1)-c)*M.q 1):
    (∫ r in (0:ℝ)..1,r^(d-1)*M.ballContinuousDensity ω r)=0:=by
  have D:∀ r∈Ioo (0:ℝ) 1,HasDerivAt M.ballFlux (r^(d-1)*M.ballContinuousDensity ω r) r:=
    fun r hr=>M.actual_ball_flux_derivative hd ⟨hr.1,hr.2.le⟩ hω
  have hC:=M.actual_ball_flux_continuous
  have hI:IntervalIntegrable (fun r:ℝ=>r^(d-1)*M.ballContinuousDensity ω r) volume 0 1:=
    (continuousOn_id.pow _ |>.mul (M.actual_ball_quadratic_density_continuous ω)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hC D hI]
  have hzero:M.ballFlux 0=0:=by
    unfold ballFlux
    simp [zero_pow (show d-1≠0 by omega),zero_pow (show d≠0 by omega)]
  have hbd:=M.actual_boundary_data hd hs hτ hsD hc hc' hCJ hCI
  have hL:M.ballLaplace 1=(c-((d:ℝ)-1))*M.q 1:=by
    have H:=M.actual_profile_ODE (r:=1) (by norm_num)
    rw [hbd.2.2.2.2] at H
    rw [M.actual_ball_laplace]
    linarith only [H]
  have hS:τ*M.A 1-M.ballLaplaceD 1=(((d:ℝ)-1)-c)*M.q 1:=by
    unfold ballLaplaceD
    linarith only [hShear]
  have hrho:M.ρ 1=M.A 1+M.q 1:=hbd.2.2.2.1.trans hbd.2.2.1
  have hone:M.ballFlux 1=0:=by
    unfold ballFlux
    simp only [one_pow,one_mul,mul_one]
    rw [hL,hrho]
    have E:M.ballLaplaceD 1=τ*M.A 1-(((d:ℝ)-1)-c)*M.q 1:=by linarith only [hS]
    rw [E]
    ring
  rw [hone,hzero,sub_zero]

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_ball_flux_derivative
#print axioms ActualRegularBesselMode.actual_ball_radial_eigen_identity
end
end ChasmanFreePlate
