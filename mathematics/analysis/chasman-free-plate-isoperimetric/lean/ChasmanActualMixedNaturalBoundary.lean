import ChasmanActualMixedModeVariational

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 3000000

/-- A nonnegative quadratic polynomial with zero constant term has
zero linear coefficient. -/
lemma plate_quadratic_linear_zero {A B:ℝ}(hA:0≤A)
    (h:∀t:ℝ,0≤A*t^2+2*B*t):B=0 := by
  by_contra hn
  have hP:0<A+1:=by linarith
  have H:=h (-B/(A+1))
  have H':0≤(A+1)^2*(A*(-B/(A+1))^2+2*B*(-B/(A+1))):=
    mul_nonneg (sq_nonneg _) H
  have E:(A+1)^2*(A*(-B/(A+1))^2+2*B*(-B/(A+1)))=-(A+2)*B^2:=by
    field_simp [hP.ne'] <;> ring
  rw [E] at H'
  have hneg:0>-(A+2)*B^2:=mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hn)
  exact (not_lt_of_ge H') hneg

namespace ActualRegularBesselMode
variable {d:ℕ}{s τ c CJ CI:ℝ}(M:ActualRegularBesselMode d s τ c CJ CI)

def mixMoment (u v:ℝ):ℝ:=M.mixP u v 1-c*M.mixQ u v 1
def mixShear (u v:ℝ):ℝ:=τ*M.mixA u v 1-M.mixLD u v 1-(((d:ℝ)-1)-c)*M.mixQ u v 1
def mixBoundaryPair (u v U V:ℝ):ℝ:=
  M.mixA U V 1*M.mixMoment u v+M.mixRho U V 1*M.mixShear u v

lemma mix_endpoint_rho (u v:ℝ):M.mixRho u v 1=M.mixA u v 1+M.mixQ u v 1 := by
  simpa using M.mix_rho_identity u v zero_lt_one

lemma mixedFlux_as_pair (u v:ℝ):M.mixedFlux u v 1=M.mixBoundaryPair u v u v := by
  unfold mixedFlux mixBoundaryPair mixMoment mixShear
  simp only [one_pow,one_mul,mul_one]
  rw [M.mix_P_ODE u v (by norm_num),M.mix_endpoint_rho u v]
  ring

lemma mixed_pair_explicit (u v U V:ℝ):
    M.mixBoundaryPair u v U V=
      M.mixA U V 1*M.mixL u v 1-M.mixRho U V 1*M.mixLD u v 1+
      τ*M.mixRho U V 1*M.mixA u v 1-(((d:ℝ)-1)-c)*M.mixQ u v 1*M.mixQ U V 1 := by
  unfold mixBoundaryPair mixMoment mixShear
  rw [M.mix_P_ODE u v (by norm_num),M.mix_endpoint_rho U V]
  ring

/-- The actual boundary pairing on the two regular solutions is
symmetric. This follows algebraically from their distinct factors
−s and s+τ, with no boundary conditions assumed. -/
lemma mixed_pair_symm (u v U V:ℝ):M.mixBoundaryPair u v U V=M.mixBoundaryPair U V u v := by
  rw [M.mixed_pair_explicit u v U V,M.mixed_pair_explicit U V u v]
  unfold mixA mixL mixRho mixLD
  ring

lemma mixed_pair_expand (u v U V t:ℝ):
    M.mixBoundaryPair (u+t*U) (v+t*V) (u+t*U) (v+t*V)=
      M.mixBoundaryPair u v u v+t*M.mixBoundaryPair u v U V+
        t*M.mixBoundaryPair U V u v+t^2*M.mixBoundaryPair U V U V := by
  unfold mixBoundaryPair mixMoment mixShear
  simp_rw [M.mix_q_linear]
  unfold mixA mixP mixRho mixLD
  ring

lemma mixedFlux_quadratic_add (u v U V t:ℝ):
    M.mixedFlux (u+t*U) (v+t*V) 1=
      M.mixedFlux u v 1+2*t*M.mixBoundaryPair u v U V+t^2*M.mixedFlux U V 1 := by
  rw [M.mixedFlux_as_pair,M.mixedFlux_as_pair u v,M.mixedFlux_as_pair U V,M.mixed_pair_expand,
    M.mixed_pair_symm U V u v]
  ring

/-- Both natural boundary conditions follow at an actual minimizing
regular mixture because its boundary quadratic form is nonnegative
on all coefficients and vanishes there. The two independent Bessel
directions test the linear boundary pairing; their Wronskian is
strictly positive from the proved ordinary/modified sign inequalities.
NEITHER boundary condition is presumed here. -/
theorem mixed_natural_boundary_from_minimal_flux
    (hd:2≤d)(hs:0<s)(hτ:0<τ)(hsD:s<(d:ℝ)+2)(hCJ:0<CJ)(hCI:0<CI)
    (u v:ℝ)
    (hNonneg:∀U V:ℝ,0≤M.mixedFlux U V 1)
    (hZero:M.mixedFlux u v 1=0):
    M.mixMoment u v=0 ∧ M.mixShear u v=0 := by
  have hPair(U V:ℝ):M.mixBoundaryPair u v U V=0:=by
    apply plate_quadratic_linear_zero (hNonneg U V)
    intro t
    have H:=hNonneg (u+t*U) (v+t*V)
    rw [M.mixedFlux_quadratic_add,hZero,zero_add] at H
    linarith only [H]
  have HJ:=hPair 1 0
  have HI:=hPair 0 1
  unfold mixBoundaryPair mixA mixRho at HJ HI
  simp only [one_mul,zero_mul,add_zero,zero_add] at HJ HI
  have hsign:=M.actual_JI_signs hd hs hτ hsD hCJ hCI (r:=1) (by norm_num)
  have hJq:0<M.J 1-M.Jd 1:=by
    simpa [radialQ,radialB] using hsign.2.2.2.2.1
  have hIq:0<M.Id 1-M.I 1:=by
    have H: M.I 1-M.Id 1<0:=by simpa [radialQ,radialB] using hsign.2.2.2.2.2
    linarith
  have hWr:0<M.J 1*M.Id 1-M.I 1*M.Jd 1:=by
    have E:M.J 1*M.Id 1-M.I 1*M.Jd 1=
        M.J 1*(M.Id 1-M.I 1)+M.I 1*(M.J 1-M.Jd 1):=by ring
    rw [E];exact add_pos (mul_pos hsign.1 hIq) (mul_pos hsign.2.2.1 hJq)
  have h1:=congrArg (fun x:ℝ=>M.I 1*x) HJ
  have h2:=congrArg (fun x:ℝ=>M.J 1*x) HI
  change M.I 1*(M.Jd 1*M.mixMoment u v+M.J 1*M.mixShear u v)=M.I 1*0 at h1
  change M.J 1*(M.Id 1*M.mixMoment u v+M.I 1*M.mixShear u v)=M.J 1*0 at h2
  have H:(M.J 1*M.Id 1-M.I 1*M.Jd 1)*M.mixMoment u v=0:=by
    linear_combination h2-h1
  have hm:M.mixMoment u v=0:=(mul_eq_zero.mp H).resolve_left hWr.ne'
  rw [hm,mul_zero,zero_add] at HJ
  exact ⟨hm,(mul_eq_zero.mp HJ).resolve_left hsign.1.ne'⟩

lemma mixed_moment_linear (u v:ℝ):M.mixMoment u v=u*M.MJ+v*M.MI:=by
  unfold mixMoment mixP MJ MI
  rw [M.mix_q_linear]
  ring

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.mixed_natural_boundary_from_minimal_flux
end
end ChasmanFreePlate
