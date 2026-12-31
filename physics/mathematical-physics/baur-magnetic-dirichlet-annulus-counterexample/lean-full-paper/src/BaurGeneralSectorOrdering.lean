import BaurGeneralOuterDerivative

/-! Strict ordering of genuine positive regular disk radial
eigenbranches across angular labels. The sign follows from the
differential flux identity and actual cross-sector Lagrange
integration, not a supplied spectral monotonicity conclusion. -/
set_option maxHeartbeats 7000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

structure ActualPositiveRadialEigen (m:ℕ) (u nu:ℝ) extends ActualRegularRadialEigen m u nu where
  nu_pos:0<nu
  origin:v 0=1
  positive:∀ x∈Ioo 0 u,0<v x

theorem actual_positive_radial_nonneg (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (x:ℝ) (hx:x∈Icc 0 u):0≤E.v x:=by
  by_cases hz:x=0
  · rw [hz,E.origin];norm_num
  by_cases hu:x=u
  · rw [hu,E.outer]
  exact (E.positive x ⟨lt_of_le_of_ne hx.1 (Ne.symm hz),lt_of_le_of_ne hx.2 hu⟩).le

theorem actual_radial_weight_pos (m:ℕ) (x:ℝ) (hx:0<x):0<w m x:=by unfold w; positivity

theorem actual_radial_weight_nonneg (m:ℕ) (x:ℝ) (hx:0≤x):0≤w m x:=by unfold w; positivity

theorem actual_positive_radial_flux (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (x:ℝ) (hx:0<x) (hxu:x≤u):
    p m x*E.dv x= -nu*(∫ z in (0:ℝ)..x,w m z*E.v z):=by
  have hsub:Icc 0 x⊆Icc 0 u:=fun z hz=>⟨hz.1,hz.2.trans hxu⟩
  have hD(z:ℝ)(hz:z∈uIcc 0 x):HasDerivAt (fun z=>p m z*E.dv z) (-nu*w m z*E.v z) z:=by
    have hz':z∈Icc 0 u:=hsub (by simpa only [uIcc_of_le hx.le] using hz)
    have h:= (physical_p_derivative m z).mul (E.deriv_dv z hz')
    have he:=E.ode z hz'
    unfold ActualRadialEigenODE at he
    convert h using 1
    simpa [Pi.mul_apply] using he.symm
  have hI:IntervalIntegrable (fun z=>-nu*w m z*E.v z) volume 0 x:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.le]
    exact (continuousOn_const.mul (w_continuous m).continuousOn).mul (E.cont_v.mono hsub)
  have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI
  have hz:p m 0=0:=by simp [p,pow_succ]
  rw [hz,zero_mul,sub_zero] at hi
  rw [show (fun z=>-nu*w m z*E.v z)=(fun z=>(-nu)*(w m z*E.v z)) by funext z;ring,
    intervalIntegral.integral_const_mul] at hi
  exact hi.symm

theorem actual_positive_radial_deriv_neg (m:ℕ) (u nu:ℝ) (E:ActualPositiveRadialEigen m u nu)
    (x:ℝ) (hx:0<x) (hxu:x≤u):E.dv x<0:=by
  have hsub:Icc 0 x⊆Icc 0 u:=fun z hz=>⟨hz.1,hz.2.trans hxu⟩
  have hI:0<∫ z in (0:ℝ)..x,w m z*E.v z:=by
    apply intervalIntegral.integral_pos hx ((w_continuous m).continuousOn.mul (E.cont_v.mono hsub))
    · intro z hz
      exact mul_nonneg (actual_radial_weight_nonneg m z hz.1.le)
        (actual_positive_radial_nonneg m u nu E z ⟨hz.1.le,hz.2.trans hxu⟩)
    · refine ⟨x/2,⟨by linarith,by linarith⟩,?_⟩
      exact mul_pos (actual_radial_weight_pos m _ (by linarith)) (E.positive _ ⟨by linarith,by linarith⟩)
  have hp:0<p m x:=by unfold p; positivity
  have h:=actual_positive_radial_flux m u nu E x hx hxu
  rw [neg_mul] at h
  have hn:0<nu*(∫ z in (0:ℝ)..x,w m z*E.v z):=mul_pos E.nu_pos hI
  by_contra! hh
  exact (not_lt_of_ge (mul_nonneg hp.le hh)) (h.trans_lt (neg_neg_of_pos hn))

theorem actual_weight_succ (m:ℕ) (x:ℝ):w (m+1) x=x*w m x:=by
  unfold w
  rw [pow_succ]
  ring

theorem actual_p_eq_xw (m:ℕ) (x:ℝ):p m x=x*w m x:=by
  unfold p w
  rw [pow_succ]
  ring

theorem actual_p_succ (m:ℕ) (x:ℝ):p (m+1) x=x*p m x:=by
  rw [actual_p_eq_xw,actual_weight_succ,←actual_p_eq_xw]

theorem actual_pprime_succ (m:ℕ) (x:ℝ):pprime (m+1) x=p m x+x*pprime m x:=by
  unfold pprime
  rw [actual_weight_succ,actual_p_succ,actual_p_eq_xw m x]
  push_cast
  ring

theorem actual_eigen_next_weight_ode (m:ℕ) (u nu:ℝ) (E:ActualRegularRadialEigen m u nu)
    (x:ℝ) (hx:x∈Icc 0 u):
    pprime (m+1) x*E.dv x+p (m+1) x*E.ddv x=
      -nu*w (m+1) x*E.v x+w (m+1) x*E.dv x:=by
  have h:=E.ode x hx
  unfold ActualRadialEigenODE at h
  rw [actual_pprime_succ,actual_p_succ,actual_weight_succ]
  calc
    _=p m x*E.dv x+x*(pprime m x*E.dv x+p m x*E.ddv x):=by ring
    _=_:=by rw [h,actual_p_eq_xw];ring

def actualSectorLagrangeBoundary (m:ℕ) (v dv f df:ℝ→ℝ) (x:ℝ):ℝ:=
  p (m+1) x*(f x*dv x-v x*df x)

theorem actual_sector_lagrange_deriv (m:ℕ) (u nu mu:ℝ)
    (E:ActualRegularRadialEigen m u nu) (F:ActualRegularRadialEigen (m+1) u mu)
    (x:ℝ) (hx:x∈Icc 0 u):
    HasDerivAt (actualSectorLagrangeBoundary m E.v E.dv F.v F.dv)
      ((mu-nu)*w (m+1) x*E.v x*F.v x+w (m+1) x*E.dv x*F.v x) x:=by
  have hd:=(physical_p_derivative (m+1) x).mul
    (((F.deriv_v x hx).mul (E.deriv_dv x hx)).sub ((E.deriv_v x hx).mul (F.deriv_dv x hx)))
  unfold actualSectorLagrangeBoundary
  convert hd using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  have hE:=actual_eigen_next_weight_ode m u nu E x hx
  have hF:=F.ode x hx
  unfold ActualRadialEigenODE at hF
  calc
    _=F.v x*(pprime (m+1) x*E.dv x+p (m+1) x*E.ddv x)-
      E.v x*(pprime (m+1) x*F.dv x+p (m+1) x*F.ddv x):=by rw [hE,hF];ring
    _=_:=by ring

theorem actual_positive_sector_order (m:ℕ) (u nu mu:ℝ) (hu:0<u)
    (E:ActualPositiveRadialEigen m u nu) (F:ActualPositiveRadialEigen (m+1) u mu):
    nu<mu:=by
  let P:ℝ→ℝ:=fun x=>w (m+1) x*E.v x*F.v x
  let Q:ℝ→ℝ:=fun x=>w (m+1) x*E.dv x*F.v x
  have hpC:ContinuousOn P (Icc 0 u):=((w_continuous _).continuousOn.mul E.cont_v).mul F.cont_v
  have hqC:ContinuousOn Q (Icc 0 u):=((w_continuous _).continuousOn.mul E.cont_dv).mul F.cont_v
  have hpI:IntervalIntegrable P volume 0 u:=by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hu.le]
  have hqI:IntervalIntegrable Q volume 0 u:=by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hu.le]
  have hp:0<∫ x in (0:ℝ)..u,P x:=by
    apply intervalIntegral.integral_pos hu hpC
    · intro x hx
      unfold P
      exact mul_nonneg (mul_nonneg (actual_radial_weight_nonneg _ _ hx.1.le)
        (actual_positive_radial_nonneg m u nu E x ⟨hx.1.le,hx.2⟩))
        (actual_positive_radial_nonneg (m+1) u mu F x ⟨hx.1.le,hx.2⟩)
    · refine ⟨u/2,⟨by linarith,by linarith⟩,?_⟩
      unfold P
      exact mul_pos (mul_pos (actual_radial_weight_pos _ _ (by linarith))
        (E.positive _ ⟨by linarith,by linarith⟩)) (F.positive _ ⟨by linarith,by linarith⟩)
  have hq:0<∫ x in (0:ℝ)..u,-Q x:=by
    apply intervalIntegral.integral_pos hu hqC.neg
    · intro x hx
      unfold Q
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (actual_radial_weight_nonneg _ _ hx.1.le)
          (actual_positive_radial_deriv_neg m u nu E x hx.1 hx.2).le)
        (actual_positive_radial_nonneg (m+1) u mu F x ⟨hx.1.le,hx.2⟩))
    · refine ⟨u/2,⟨by linarith,by linarith⟩,?_⟩
      unfold Q
      exact neg_pos.mpr (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (actual_radial_weight_pos _ _ (by linarith))
          (actual_positive_radial_deriv_neg m u nu E _ (by linarith) (by linarith)))
        (F.positive _ ⟨by linarith,by linarith⟩))
  rw [intervalIntegral.integral_neg] at hq
  have hder(x:ℝ)(hx:x∈uIcc 0 u):HasDerivAt (actualSectorLagrangeBoundary m E.v E.dv F.v F.dv)
      ((mu-nu)*P x+Q x) x:=by
    convert actual_sector_lagrange_deriv m u nu mu E.toActualRegularRadialEigen F.toActualRegularRadialEigen x
      (by simpa only [uIcc_of_le hu.le] using hx) using 1
    unfold P Q
    ring
  have hI:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hpI.const_mul (mu-nu)).add hqI)
  have he:actualSectorLagrangeBoundary m E.v E.dv F.v F.dv u-
      actualSectorLagrangeBoundary m E.v E.dv F.v F.dv 0=0:=by
    simp [actualSectorLagrangeBoundary,E.outer,F.outer,p,pow_succ]
  change (∫ x in (0:ℝ)..u,(mu-nu)*P x+Q x)=_ at hI
  rw [intervalIntegral.integral_add (hpI.const_mul _) hqI,intervalIntegral.integral_const_mul,he] at hI
  by_contra! h
  have hnot: (mu-nu)*(∫ x in (0:ℝ)..u,P x)≤0:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
  linarith

theorem actual_positive_sectors_strict_mono (u:ℝ) (hu:0<u) (nu:ℕ→ℝ)
    (E:∀ m,ActualPositiveRadialEigen m u (nu m)):StrictMono nu:=
  strictMono_nat_of_lt_succ (fun m=>actual_positive_sector_order m u (nu m) (nu (m+1)) hu (E m) (E (m+1)))

#print axioms BaurAnnulus.actual_positive_radial_nonneg
#print axioms BaurAnnulus.actual_radial_weight_pos
#print axioms BaurAnnulus.actual_radial_weight_nonneg
#print axioms BaurAnnulus.actual_positive_radial_flux
#print axioms BaurAnnulus.actual_positive_radial_deriv_neg
#print axioms BaurAnnulus.actual_weight_succ
#print axioms BaurAnnulus.actual_p_eq_xw
#print axioms BaurAnnulus.actual_p_succ
#print axioms BaurAnnulus.actual_pprime_succ
#print axioms BaurAnnulus.actual_eigen_next_weight_ode
#print axioms BaurAnnulus.actual_sector_lagrange_deriv
#print axioms BaurAnnulus.actual_positive_sector_order
#print axioms BaurAnnulus.actual_positive_sectors_strict_mono
end BaurAnnulus
