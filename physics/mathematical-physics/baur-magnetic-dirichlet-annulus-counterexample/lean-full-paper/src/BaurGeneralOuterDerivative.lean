import BaurGeneralTrialQuotient

/-! Lagrange identity for the regular radial eigenfunction and its
spectral-parameter derivative; exact negative outer-radius derivative
and genuine one-sided first-order gain from its differentiated
Dirichlet equation. Analytic regular spectral solution realization
and differentiability of the first branch remain explicit inputs. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped Topology
namespace BaurAnnulus

def ActualRadialParameterODE (m:ℕ) (nu:ℝ) (v V dV ddV:ℝ→ℝ) (x:ℝ):Prop:=
  pprime m x*dV x+p m x*ddV x= -nu*w m x*V x-w m x*v x

def actualRadialLagrangeBoundary (m:ℕ) (v dv V dV:ℝ→ℝ) (x:ℝ):ℝ:=
  p m x*(V x*dv x-v x*dV x)

theorem actual_radial_parameter_lagrange_deriv (m:ℕ) (nu:ℝ) (v dv ddv V dV ddV:ℝ→ℝ)
    (x:ℝ) (hv:HasDerivAt v (dv x) x) (hdv:HasDerivAt dv (ddv x) x)
    (hV:HasDerivAt V (dV x) x) (hdV:HasDerivAt dV (ddV x) x)
    (hODE:ActualRadialEigenODE m nu v dv ddv x)
    (hParam:ActualRadialParameterODE m nu v V dV ddV x):
    HasDerivAt (actualRadialLagrangeBoundary m v dv V dV) (w m x*(v x)^2) x:=by
  have hp:=physical_p_derivative m x
  have hd:=hp.mul ((hV.mul hdv).sub (hv.mul hdV))
  unfold actualRadialLagrangeBoundary
  convert hd using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  unfold ActualRadialEigenODE at hODE
  unfold ActualRadialParameterODE at hParam
  calc
    _=V x*(pprime m x*dv x+p m x*ddv x)-v x*(pprime m x*dV x+p m x*ddV x):=by rw [hODE,hParam];ring
    _=_:=by ring

def actualRadialEigenNorm (m:ℕ) (u nu:ℝ) (E:ActualRegularRadialEigen m u nu):ℝ:=
  ∫ x in (0:ℝ)..u,w m x*(E.v x)^2

structure ActualRegularRadialParameter (m:ℕ) (u nu:ℝ) (E:ActualRegularRadialEigen m u nu) where
  V:ℝ→ℝ
  dV:ℝ→ℝ
  ddV:ℝ→ℝ
  deriv_V:∀ x∈Icc 0 u,HasDerivAt V (dV x) x
  deriv_dV:∀ x∈Icc 0 u,HasDerivAt dV (ddV x) x
  ode:∀ x∈Icc 0 u,ActualRadialParameterODE m nu E.v V dV ddV x

theorem actual_radial_parameter_lagrange (m:ℕ) (u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (P:ActualRegularRadialParameter m u nu E) (hu:0<u):
    actualRadialEigenNorm m u nu E=p m u*P.V u*E.dv u:=by
  have hI:IntervalIntegrable (fun x=>w m x*(E.v x)^2) volume 0 u:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.le]
    exact (w_continuous m).continuousOn.mul (E.cont_v.pow 2)
  have hF:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx=>actual_radial_parameter_lagrange_deriv m nu E.v E.dv E.ddv P.V P.dV P.ddV x
      (E.deriv_v x (by simpa only [uIcc_of_le hu.le] using hx))
      (E.deriv_dv x (by simpa only [uIcc_of_le hu.le] using hx))
      (P.deriv_V x (by simpa only [uIcc_of_le hu.le] using hx))
      (P.deriv_dV x (by simpa only [uIcc_of_le hu.le] using hx))
      (E.ode x (by simpa only [uIcc_of_le hu.le] using hx))
      (P.ode x (by simpa only [uIcc_of_le hu.le] using hx))) hI
  unfold actualRadialEigenNorm actualRadialLagrangeBoundary at *
  simpa [E.outer,p,pow_succ,mul_assoc] using hF

theorem actual_radial_parameter_nonzero (m:ℕ) (u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (P:ActualRegularRadialParameter m u nu E) (hu:0<u)
    (hN:0<actualRadialEigenNorm m u nu E):
    P.V u≠0 ∧ E.dv u≠0:=by
  have h:=actual_radial_parameter_lagrange m u nu E P hu
  constructor
  · intro h0
    rw [h0,mul_zero,zero_mul] at h
    exact hN.ne' h
  · intro h0
    rw [h0,mul_zero] at h
    exact hN.ne' h

/-- The differentiated boundary equation is slope V(u)+v'(u)=0.
Its sign and exact coefficient are consequences of the Lagrange
identity, not assumptions about the outer gain. -/
theorem actual_radial_outer_slope_formula (m:ℕ) (u nu slope:ℝ) (E:ActualRegularRadialEigen m u nu)
    (P:ActualRegularRadialParameter m u nu E) (hu:0<u)
    (hN:0<actualRadialEigenNorm m u nu E) (hDir:slope*P.V u+E.dv u=0):
    slope= -(p m u*(E.dv u)^2)/actualRadialEigenNorm m u nu E ∧ slope<0:=by
  have h:=actual_radial_parameter_lagrange m u nu E P hu
  have hn:=actual_radial_parameter_nonzero m u nu E P hu hN
  have hp:0<p m u:=by unfold p; positivity
  have he:slope= -(p m u*(E.dv u)^2)/actualRadialEigenNorm m u nu E:=by
    apply (eq_div_iff hN.ne').mpr
    rw [h]
    calc
      _=p m u*E.dv u*(slope*P.V u):=by ring
      _= _:=by rw [show slope*P.V u= -E.dv u by linarith];ring
  exact ⟨he,by rw [he]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hp (sq_pos_of_ne_zero hn.2))) hN⟩

theorem actual_negative_derivative_gain (nu:ℝ→ℝ) (u slope:ℝ)
    (hnu:HasDerivAt nu slope u) (hs:slope<0):
    ∀ᶠ α in 𝓝[>] (0:ℝ),nu (u+α)≤nu u-(-slope/2)*α:=by
  have hd:HasLineDerivAt ℝ nu slope u 1:=by
    simpa using hnu.hasFDerivAt.hasLineDerivAt (1:ℝ)
  have hlim:Tendsto (fun α:ℝ=>α⁻¹*(nu (u+α)-nu u)) (𝓝[>] (0:ℝ)) (𝓝 slope):=by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
  have hh:∀ᶠ α in 𝓝[>] (0:ℝ),α⁻¹*(nu (u+α)-nu u)<slope/2:=
    hlim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hh,self_mem_nhdsWithin] with α ha (hα:0<α)
  have hmul:=mul_lt_mul_of_pos_left ha hα
  rw [←mul_assoc,mul_inv_cancel₀ hα.ne',one_mul] at hmul
  linarith

theorem actual_radial_outer_gain (m:ℕ) (u slope:ℝ) (nu:ℝ→ℝ)
    (E:ActualRegularRadialEigen m u (nu u)) (P:ActualRegularRadialParameter m u (nu u) E)
    (hu:0<u) (hN:0<actualRadialEigenNorm m u (nu u) E)
    (hDir:slope*P.V u+E.dv u=0) (hnu:HasDerivAt nu slope u):
    ∃ D:ℝ,0<D ∧ ∀ᶠ α in 𝓝[>] (0:ℝ),nu (u+α)≤nu u-D*α:=by
  have hs:=(actual_radial_outer_slope_formula m u (nu u) slope E P hu hN hDir).2
  exact ⟨-slope/2,by linarith,actual_negative_derivative_gain nu u slope hnu hs⟩

#print axioms BaurAnnulus.actual_radial_parameter_lagrange_deriv
#print axioms BaurAnnulus.actual_radial_parameter_lagrange
#print axioms BaurAnnulus.actual_radial_parameter_nonzero
#print axioms BaurAnnulus.actual_radial_outer_slope_formula
#print axioms BaurAnnulus.actual_negative_derivative_gain
#print axioms BaurAnnulus.actual_radial_outer_gain
end BaurAnnulus
