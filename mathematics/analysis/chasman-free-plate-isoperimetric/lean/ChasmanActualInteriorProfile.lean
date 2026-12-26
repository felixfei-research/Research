import ChasmanActualBoundaryBessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 1000000

/-- The exact consecutive-order Bessel recurrence bounds for the
normalized j1,j2,j3 and i1,i2,i3 imply the required boundary sign. -/
theorem actual_boundary_h_positive {D s b2 J I qJ qI C MI MJ γ J3 I3:ℝ}
    (hD:0<D) (hs:0<s) (hb:0<b2) (hJ:0<J) (hI:0<I)
    (hC:0<C) (hMI:0<MI) (hJ3:0<J3) (hI3:0<I3)
    (hJrec:qJ/(s*J)=(1+J3/J)/D)
    (hIrec:(-qI)/(b2*I)=(1-I3/I)/D)
    (hMJ:MJ=C*qJ-s*J) (hMIeq:MI=C*qI+b2*I)
    (hγ:γ= -MJ/MI) :
    0<s*J-b2*γ*I := by
  have hj : 1/D<qJ/(s*J):=by
    rw [hJrec]
    exact div_lt_div_of_pos_right (by linarith [div_pos hJ3 hJ]) hD
  have hi : (-qI)/(b2*I)<1/D:=by
    rw [hIrec]
    exact div_lt_div_of_pos_right (by linarith [div_pos hI3 hI]) hD
  have hL : 0<s*J*qI+b2*I*qJ := by
    have H:=hi.trans hj
    have H':(-qI)*(s*J)<qJ*(b2*I):=(div_lt_div_iff₀ (mul_pos hb hI) (mul_pos hs hJ)).mp H
    nlinarith only [H']
  have E:s*J-b2*γ*I=C*(s*J*qI+b2*I*qJ)/MI:=by
    rw [hγ]
    field_simp [ne_of_gt hMI]
    rw [hMJ,hMIeq]
    ring
  rw [E]
  exact div_pos (mul_pos hC hL) hMI

/-- h/r positive at the boundary and antitone on the interior implies
strict positivity throughout (0,1]. -/
lemma actual_h_positive_from_ratio {h:ℝ→ℝ} (h1:0<h 1)
    (hm:AntitoneOn (fun r=>h r/r) (Ioc (0:ℝ) 1)) :
    ∀ r∈Ioc (0:ℝ) 1,0<h r := by
  intro r hr
  have H:=hm hr (show (1:ℝ)∈Ioc (0:ℝ) 1 by norm_num) hr.2
  simp only [div_one] at H
  have H' := (lt_div_iff₀ hr.1).mp (h1.trans_le H)
  simpa using H'

/-- The exact ODE q'+(d+1)q/r=h/r implies the actual weighted integral
formula. Continuity of the regular radial solution at zero kills the
integration constant; no prescribed value of q at zero is needed. -/
theorem actual_q_weighted_integral {d:ℕ} (hd:2≤d) {q qd h:ℝ→ℝ}
    (hqc:ContinuousOn q (Icc (0:ℝ) 1)) (hhc:ContinuousOn h (Icc (0:ℝ) 1))
    (hqder:∀ x∈Ioo (0:ℝ) 1,HasDerivAt q (qd x) x)
    (hODE:∀ x∈Ioc (0:ℝ) 1,x*qd x=h x-((d:ℝ)+1)*q x)
    {r:ℝ} (hr:0<r) (hr1:r≤1) :
    r^(d+1)*q r=∫ t in (0:ℝ)..r,t^d*h t := by
  let F:ℝ→ℝ:=fun x=>x^(d+1)*q x
  let f:ℝ→ℝ:=fun x=>x^d*h x
  have hc:ContinuousOn F (Icc (0:ℝ) r):=
    (continuous_id.pow (d+1)).continuousOn.mul (hqc.mono (Icc_subset_Icc_right hr1))
  have hfc:ContinuousOn f (Icc (0:ℝ) r):=
    (continuous_id.pow d).continuousOn.mul (hhc.mono (Icc_subset_Icc_right hr1))
  have hf:IntervalIntegrable f volume 0 r:=hfc.intervalIntegrable_of_Icc hr.le
  have hd' : ∀ x∈Ioo (0:ℝ) r,HasDerivAt F (f x) x := by
    intro x hx
    have hxr : x≤1:=hx.2.le.trans hr1
    have hQ:=hqder x ⟨hx.1,hx.2.trans_le hr1⟩
    have hdiff:=((hasDerivAt_id x).pow (d+1)).mul hQ
    have hode:=hODE x ⟨hx.1,hxr⟩
    have E:(((d+1:ℕ):ℝ)*x^((d+1)-1)*q x+x^(d+1)*qd x)=f x := by
      unfold f
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      rw [pow_succ]
      calc
        _=x^d*(((d:ℝ)+1)*q x+x*qd x):=by ring
        _=_:=by rw [hode];ring
    change HasDerivAt (fun t=>t^(d+1)*q t) ((((d+1:ℕ):ℝ)*x^((d+1)-1)*1*q x)+x^(d+1)*qd x) x at hdiff
    simpa only [F,mul_one,E] using hdiff
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc hd' hf
  unfold F f at H
  simp [zero_pow (show d+1≠0 by omega)] at H
  exact H.symm

/-- Positivity and quantitative derivative bound from the actual weighted
integral. h(t)/t antitone implies the integral ≥ h(r)r^(d+1)/(d+2),
which is equivalent to q'≤q/r under the ODE. -/
theorem actual_q_sign_and_derivative_bound {d:ℕ} (hd:2≤d) {q qd h:ℝ→ℝ}
    (hqc:ContinuousOn q (Icc (0:ℝ) 1)) (hhc:ContinuousOn h (Icc (0:ℝ) 1))
    (hqder:∀ x∈Ioo (0:ℝ) 1,HasDerivAt q (qd x) x)
    (hODE:∀ x∈Ioc (0:ℝ) 1,x*qd x=h x-((d:ℝ)+1)*q x)
    (h1:0<h 1) (hmono:AntitoneOn (fun r=>h r/r) (Ioc (0:ℝ) 1))
    {r:ℝ} (hr:0<r) (hr1:r≤1) :
    0<q r ∧ qd r≤q r/r := by
  have hp:=actual_h_positive_from_ratio h1 hmono
  have Heq:=actual_q_weighted_integral hd hqc hhc hqder hODE hr hr1
  have hfc:ContinuousOn (fun x=>x^d*h x) (Icc (0:ℝ) r):=
    (continuous_id.pow d).continuousOn.mul (hhc.mono (Icc_subset_Icc_right hr1))
  have hI:0<∫ t in (0:ℝ)..r,t^d*h t:=by
    apply intervalIntegral.integral_pos hr hfc
    · intro x hx;exact mul_nonneg (pow_nonneg hx.1.le _) (hp x ⟨hx.1,hx.2.trans hr1⟩).le
    · exact ⟨r,⟨hr.le,le_rfl⟩,mul_pos (pow_pos hr _) (hp r ⟨hr,hr1⟩)⟩
  have hq:0<q r:=by rw [←Heq] at hI;exact (mul_pos_iff_of_pos_left (pow_pos hr _)).mp hI
  refine ⟨hq,?_⟩
  have hlow: (∫ t in (0:ℝ)..r,(h r/r)*t^(d+1)) ≤ ∫ t in (0:ℝ)..r,t^d*h t:=by
    apply intervalIntegral.integral_mono_on hr.le
      ((continuous_const.mul (continuous_id.pow (d+1))).continuousOn.intervalIntegrable_of_Icc hr.le)
      (hfc.intervalIntegrable_of_Icc hr.le)
    intro x hx
    by_cases hx0:x=0
    · subst x
      simp [zero_pow (show d≠0 by omega),zero_pow (show d+1≠0 by omega)]
    · have hxp:0<x:=lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have H:=hmono (show x∈Ioc (0:ℝ) 1 from ⟨hxp,hx.2.trans hr1⟩) ⟨hr,hr1⟩ hx.2
      have H':h r/r*x≤h x:=(le_div_iff₀ hxp).mp H
      change (h r/r)*x^(d+1)≤x^d*h x
      rw [pow_succ]
      calc
        _=x^d*(h r/r*x):=by ring
        _≤_:=mul_le_mul_of_nonneg_left H' (pow_nonneg hxp.le _)
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (show d+1+1≠0 by omega),sub_zero] at hlow
  rw [←Heq] at hlow
  have hD:0<(d:ℝ)+2:=by positivity
  have hE:(h r/r)*(r^(d+1+1)/(((d+1:ℕ):ℝ)+1))=
      (h r/((d:ℝ)+2))*r^(d+1):=by push_cast;rw [pow_succ];field_simp [hr.ne',hD.ne'];ring
  rw [hE] at hlow
  have hqLow:h r/((d:ℝ)+2)≤q r:=by
    rw [mul_comm (h r/((d:ℝ)+2))] at hlow
    exact (mul_le_mul_left (pow_pos hr _)).mp hlow
  have H := (div_le_iff₀ hD).mp hqLow
  apply (le_div_iff₀ hr).2
  have HODE:=hODE r ⟨hr,hr1⟩
  nlinarith only [H,HODE]

/-- The quantitative Eq. (11) follows from actual normalized Bessel
bounds for j1 and j2 with the respective leading amplitudes. -/
theorem actual_x_ratio_bound {d:ℕ} (hd:2≤d) {s r C J J2 B q:ℝ}
    (hs:0<s) (hD:s<(d:ℝ)+2) (hr:0<r) (hr1:r≤1) (hC:0<C)
    (hJ:J=C*r*actualAlternating (actualBesselTerm ((d:ℝ)/2) (s*r^2)))
    (hJ2:J2=(C*s/((d:ℝ)+2))*r^2*
      actualAlternating (actualBesselTerm ((d:ℝ)/2+1) (s*r^2)))
    (hB:J/r≤B) (hq:q≤J2/r)
    (hq0:0≤q) :
    r*q/B≤(s*r^2/((d:ℝ)+2))/(1-(s*r^2/((d:ℝ)+2))/2) := by
  let D:ℝ:=(d:ℝ)+2
  let z:ℝ:=s*r^2/D
  have hDp:0<D:=by unfold D;positivity
  have hsr:0<s*r^2:=by positivity
  have hrSq:r^2≤1:=by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hsrD:s*r^2<D:=(mul_le_of_le_one_right hs.le hrSq).trans_lt hD
  have hz:0<z:=div_pos hsr hDp
  have hz1:z<1:=(div_lt_one hDp).2 hsrD
  have H1:=actual_normalized_bessel_bounds (β:=(d:ℝ)/2) (by positivity) hsr
    (show s*r^2≤4*((d:ℝ)/2+1) by unfold D at hsrD;linarith)
  have H2:=actual_normalized_bessel_bounds (β:=(d:ℝ)/2+1) (by positivity) hsr
    (show s*r^2≤4*((d:ℝ)/2+1+1) by unfold D at hsrD;linarith)
  have hL:1-z/2≤actualAlternating (actualBesselTerm ((d:ℝ)/2) (s*r^2)):=by
    convert H1.1 using 1
    unfold z D
    field_simp
    <;> ring
  have hB0:C*(1-z/2)≤B:=by
    have H:=mul_le_mul_of_nonneg_left hL (mul_nonneg hC.le hr.le)
    rw [←hJ] at H
    apply le_trans ?_ hB
    apply (le_div_iff₀ hr).2
    nlinarith only [H]
  have hJup:J2≤C*z:=by
    rw [hJ2]
    have H:=mul_le_mul_of_nonneg_left H2.2 (show 0≤C*s/D*r^2 by positivity)
    unfold z
    convert H using 1 <;> ring
  have hqUp:r*q≤C*z:=by
    have H: q*r≤J2:=(le_div_iff₀ hr).mp hq
    linarith
  have hBpos:0<B:=(mul_pos hC (by linarith :0<1-z/2)).trans_le hB0
  have hden:0<1-z/2:=by linarith
  change r*q/B≤z/(1-z/2)
  apply (div_le_div_iff₀ hBpos hden).2
  exact (mul_le_mul_of_nonneg_right hqUp hden.le).trans (by
    have H:=mul_le_mul_of_nonneg_left hB0 hz.le
    nlinarith only [H])

#print axioms actual_boundary_h_positive
#print axioms actual_h_positive_from_ratio
#print axioms actual_q_weighted_integral
#print axioms actual_q_sign_and_derivative_bound
#print axioms actual_x_ratio_bound
end
end ChasmanFreePlate
