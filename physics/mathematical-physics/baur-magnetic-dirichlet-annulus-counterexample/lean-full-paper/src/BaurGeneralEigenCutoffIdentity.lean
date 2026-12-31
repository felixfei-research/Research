import BaurAnnularSpectralMinmax

/-! The general-n argument uses genuine regular radial eigenfunctions
of the enlarged disk. From their divergence-form ODE we derive the
exact cutoff cost identity on both branches, including cancellation
at the seam and vanishing at the positive Dirichlet boundaries.
This is not a postulated Rayleigh quotient perturbation. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def ActualRadialEigenODE (m:ℕ) (nu:ℝ) (v dv ddv:ℝ→ℝ) (x:ℝ):Prop:=
  pprime m x*dv x+p m x*ddv x= -nu*w m x*v x

def actualEigenCutoffBoundary (m:ℕ) (v dv eta:ℝ→ℝ) (x:ℝ):ℝ:=
  p m x*v x*dv x*(eta x)^2

def actualEigenCutoffQ (m:ℕ) (v dv eta deta:ℝ→ℝ) (x:ℝ):ℝ:=
  p m x*(dv x*eta x+v x*deta x)^2

def actualEigenCutoffN (m:ℕ) (v eta:ℝ→ℝ) (x:ℝ):ℝ:=w m x*(v x*eta x)^2

def actualEigenCutoffCost (m:ℕ) (v deta:ℝ→ℝ) (x:ℝ):ℝ:=
  p m x*(v x)^2*(deta x)^2

theorem actual_eigen_cutoff_boundary_derivative (m:ℕ) (nu:ℝ) (v dv ddv eta deta:ℝ→ℝ)
    (x:ℝ) (hv:HasDerivAt v (dv x) x) (hdv:HasDerivAt dv (ddv x) x)
    (heta:HasDerivAt eta (deta x) x) (hODE:ActualRadialEigenODE m nu v dv ddv x):
    HasDerivAt (actualEigenCutoffBoundary m v dv eta)
      (actualEigenCutoffQ m v dv eta deta x-nu*actualEigenCutoffN m v eta x-
        actualEigenCutoffCost m v deta x) x:=by
  have hp:=physical_p_derivative m x
  have hd:=(((hp.mul hv).mul hdv).mul (heta.pow 2))
  unfold actualEigenCutoffBoundary
  convert hd using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,mul_one]
  unfold ActualRadialEigenODE at hODE
  unfold actualEigenCutoffQ actualEigenCutoffN actualEigenCutoffCost
  calc
    _=(pprime m x*dv x+p m x*ddv x)*v x*(eta x)^2+
      p m x*((dv x)^2*(eta x)^2+2*v x*dv x*eta x*deta x):=by
        rw [hODE]; ring
    _=_:=by ring

theorem actual_eigen_cutoff_interval_identity (m:ℕ) (nu:ℝ) (v dv ddv eta deta:ℝ→ℝ)
    (l u:ℝ)
    (hv:∀ x∈uIcc l u,HasDerivAt v (dv x) x)
    (hdv:∀ x∈uIcc l u,HasDerivAt dv (ddv x) x)
    (heta:∀ x∈uIcc l u,HasDerivAt eta (deta x) x)
    (hODE:∀ x∈uIcc l u,ActualRadialEigenODE m nu v dv ddv x)
    (hvc:ContinuousOn v (uIcc l u)) (hdvc:ContinuousOn dv (uIcc l u))
    (hec:ContinuousOn eta (uIcc l u)) (hdec:ContinuousOn deta (uIcc l u)):
    (∫ x in l..u,actualEigenCutoffQ m v dv eta deta x)-
      nu*(∫ x in l..u,actualEigenCutoffN m v eta x)=
      (∫ x in l..u,actualEigenCutoffCost m v deta x)+
      actualEigenCutoffBoundary m v dv eta u-actualEigenCutoffBoundary m v dv eta l:=by
  have hQ:IntervalIntegrable (actualEigenCutoffQ m v dv eta deta) volume l u:=
    ContinuousOn.intervalIntegrable ((p_continuous m).continuousOn.mul
      (((hdvc.mul hec).add (hvc.mul hdec)).pow 2))
  have hN:IntervalIntegrable (actualEigenCutoffN m v eta) volume l u:=
    ContinuousOn.intervalIntegrable ((w_continuous m).continuousOn.mul ((hvc.mul hec).pow 2))
  have hC:IntervalIntegrable (actualEigenCutoffCost m v deta) volume l u:=
    ContinuousOn.intervalIntegrable (((p_continuous m).continuousOn.mul (hvc.pow 2)).mul (hdec.pow 2))
  have hN':IntervalIntegrable (fun x=>nu*actualEigenCutoffN m v eta x) volume l u:=hN.const_mul _
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx=>actual_eigen_cutoff_boundary_derivative m nu v dv ddv eta deta x
      (hv x hx) (hdv x hx) (heta x hx) (hODE x hx))
    ((hQ.sub hN').sub hC)
  rw [intervalIntegral.integral_sub (hQ.sub hN') hC,intervalIntegral.integral_sub hQ hN',
    intervalIntegral.integral_const_mul] at hFTC
  linarith

def actualEigenTwoBranchQ (m:ℕ) (v dv eta deta:ℝ→ℝ) (l s u:ℝ):ℝ:=
  (∫ x in l..s,actualEigenCutoffQ m v dv eta deta x)+
  (∫ x in s..u,actualEigenCutoffQ m v dv (fun _=>1) (fun _=>0) x)

def actualEigenTwoBranchN (m:ℕ) (v eta:ℝ→ℝ) (l s u:ℝ):ℝ:=
  (∫ x in l..s,actualEigenCutoffN m v eta x)+
  (∫ x in s..u,actualEigenCutoffN m v (fun _=>1) x)

/-- A left cutoff has zero at l and value one at s; the right branch
uses no cutoff. The only outer condition is the eigenfunction's zero
at u. The kink at s introduces no residual boundary term. -/
theorem actual_eigen_two_branch_identity (m:ℕ) (nu:ℝ) (v dv ddv eta deta:ℝ→ℝ)
    (l s u:ℝ) (hls:l≤s) (hsu:s≤u)
    (hv:∀ x∈Icc l u,HasDerivAt v (dv x) x)
    (hdv:∀ x∈Icc l u,HasDerivAt dv (ddv x) x)
    (hODE:∀ x∈Icc l u,ActualRadialEigenODE m nu v dv ddv x)
    (hvc:ContinuousOn v (Icc l u)) (hdvc:ContinuousOn dv (Icc l u))
    (heta:∀ x∈Icc l s,HasDerivAt eta (deta x) x)
    (hec:ContinuousOn eta (Icc l s)) (hdec:ContinuousOn deta (Icc l s))
    (hel:eta l=0) (hes:eta s=1) (hvu:v u=0):
    actualEigenTwoBranchQ m v dv eta deta l s u - nu*actualEigenTwoBranchN m v eta l s u=
      ∫ x in l..s,actualEigenCutoffCost m v deta x:=by
  have hsubL:Icc l s⊆Icc l u:=fun x hx=>⟨hx.1,hx.2.trans hsu⟩
  have hsubR:Icc s u⊆Icc l u:=fun x hx=>⟨hls.trans hx.1,hx.2⟩
  have hL:=actual_eigen_cutoff_interval_identity m nu v dv ddv eta deta l s
    (fun x hx=>hv x (hsubL (by simpa only [uIcc_of_le hls] using hx)))
    (fun x hx=>hdv x (hsubL (by simpa only [uIcc_of_le hls] using hx)))
    (fun x hx=>heta x (by simpa only [uIcc_of_le hls] using hx))
    (fun x hx=>hODE x (hsubL (by simpa only [uIcc_of_le hls] using hx)))
    (by rw [uIcc_of_le hls];exact hvc.mono hsubL)
    (by rw [uIcc_of_le hls];exact hdvc.mono hsubL)
    (by rwa [uIcc_of_le hls])
    (by rwa [uIcc_of_le hls])
  have hR:=actual_eigen_cutoff_interval_identity m nu v dv ddv (fun _=>1) (fun _=>0) s u
    (fun x hx=>hv x (hsubR (by simpa only [uIcc_of_le hsu] using hx)))
    (fun x hx=>hdv x (hsubR (by simpa only [uIcc_of_le hsu] using hx)))
    (fun x _=>hasDerivAt_const x (1:ℝ))
    (fun x hx=>hODE x (hsubR (by simpa only [uIcc_of_le hsu] using hx)))
    (by rw [uIcc_of_le hsu];exact hvc.mono hsubR)
    (by rw [uIcc_of_le hsu];exact hdvc.mono hsubR)
    continuousOn_const continuousOn_const
  simp only [actualEigenCutoffBoundary,hel,hes,hvu,zero_pow,one_pow,mul_zero,mul_one,sub_zero,
    show actualEigenCutoffCost m v (fun _=>0)=(fun _=>0) by funext x; simp [actualEigenCutoffCost],
    intervalIntegral.integral_zero,zero_add] at hL hR
  unfold actualEigenTwoBranchN actualEigenTwoBranchQ
  linarith

#print axioms BaurAnnulus.actual_eigen_cutoff_boundary_derivative
#print axioms BaurAnnulus.actual_eigen_cutoff_interval_identity
#print axioms BaurAnnulus.actual_eigen_two_branch_identity
end BaurAnnulus
