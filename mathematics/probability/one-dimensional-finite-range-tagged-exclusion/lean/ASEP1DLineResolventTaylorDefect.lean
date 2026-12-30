import ASEP1DLineHilbertTaylorBounds
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem expMul_integral (lam t a:ℝ) (hlam:0<lam):
    (∫v in 0..t,Real.exp (lam*v)*(lam*a))=(Real.exp (lam*t)-1)*a:=by
  have H:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=t) Real.exp hlam.ne'
  rw [mul_zero,integral_exp,Real.exp_zero,smul_eq_mul] at H
  simp_rw [show ∀v:ℝ,Real.exp (lam*v)*(lam*a)=(lam*a)*Real.exp (lam*v) by intro v;ring]
  rw [intervalIntegral.integral_const_mul,H]
  field_simp
theorem lineHilbertTaylorDefect (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (lam:ℝ) (hlam:0<lam)
    (h:LineL2 ρ hρ hρ1)
    (hRec:∀F:LineCylinderSpace,inner ℝ h (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L (by omega) hZ F))=lam*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F))
    (T:NNReal):
    ∀n k:ℕ,∀F:LineCylinderSpace,orderPhysicalSupport (ambientRadius L k) F.1→∀C:ℝ,(∀η,|F.1 η|≤C)→
      ∀t:NNReal,t≤T→
      |inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))-Real.exp (lam*(t:ℝ))*inner ℝ h (lineCylinderToLp ρ hρ hρ1 F)|≤
      (‖h‖*(1+Real.exp (lam*(T:ℝ))))*C*(ambientTaylorRate S p L)^n*ambientTaylorCoeff k n*(t:ℝ)^n:=by
  let P:=linePairOperator m S hS ρ hρ hρ1 p hp hpos
  let J:=lineCylinderToLp ρ hρ hρ1
  let A:=lineGeneratorLinear m S hS p hp L (by omega) hZ
  let q:=fun F t=>inner ℝ h (P t (J F))-Real.exp (lam*(t:ℝ))*inner ℝ h (J F)
  let B:=ambientTaylorRate S p L
  let K:=‖h‖*(1+Real.exp (lam*(T:ℝ)))
  have hK:0≤K:=by unfold K;positivity
  have hQ0(F:LineCylinderSpace)(C:ℝ)(hC:∀η,|F.1 η|≤C)(t:NNReal)(ht:t≤T):|q F t|≤K*C:=by
    have H1:=lineHilbertMoment_bound m S hS ρ hρ hρ1 p hp hpos h F C hC t
    have H2:= (abs_real_inner_le_norm h (J F)).trans (mul_le_mul_of_nonneg_left (lineCylinderToLp_bound ρ hρ hρ1 F C hC) (norm_nonneg h))
    have hE:Real.exp (lam*(t:ℝ))≤Real.exp (lam*(T:ℝ)):=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hlam.le)
    unfold q
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    have hC0:0≤C:=(abs_nonneg _).trans (hC (fun _=>false))
    have H3:=mul_le_mul hE H2 (abs_nonneg _) (Real.exp_pos _).le
    unfold K
    nlinarith
  have hQm(F:LineCylinderSpace):Measurable (q F):=by
    unfold q
    exact (lineHilbertMoment_measurable m S hS ρ hρ hρ1 p hp hpos h F).sub (((measurable_const.mul (show Measurable (fun t:NNReal=>(t:ℝ)) by fun_prop)).exp).mul measurable_const)
  have hD(F:LineCylinderSpace)(t:NNReal):q F t=∫v in 0..(t:ℝ),q (A F) v.toNNReal:=by
    let f:=fun v:ℝ=>inner ℝ h (P v.toNNReal (J (A F)))
    let e:=fun v:ℝ=>Real.exp (lam*(v.toNNReal:ℝ))*inner ℝ h (J (A F))
    have H:=linePairOperator_Dynkin m S hS ρ hρ hρ1 p hp hpos L (by omega) hZ h F t
    obtain ⟨_,⟨C,hC⟩,_⟩:=(A F).2
    have hfI:IntervalIntegrable f volume 0 (t:ℝ):=boundedTime_intervalIntegrable _ (lineHilbertMoment_measurable m S hS ρ hρ hρ1 p hp hpos h (A F)) _ (lineHilbertMoment_bound m S hS ρ hρ hρ1 p hp hpos h (A F) C hC) 0 t
    have heI:IntervalIntegrable e volume 0 (t:ℝ):=by unfold e;apply Continuous.intervalIntegrable;fun_prop
    have heInt:(∫v in 0..(t:ℝ),e v)=(Real.exp (lam*(t:ℝ))-1)*inner ℝ h (J F):=by
      rw [←expMul_integral lam (t:ℝ) (inner ℝ h (J F)) hlam]
      apply intervalIntegral.integral_congr
      intro v hv
      have hv':v∈Set.Icc (0:ℝ) (t:ℝ):=by simpa only [uIcc_of_le (show 0≤(t:ℝ) from t.2)] using hv
      unfold e
      rw [Real.coe_toNNReal _ hv'.1,hRec F]
    change q F t=∫v in 0..(t:ℝ),f v-e v
    rw [intervalIntegral.integral_sub hfI heI,heInt,←H]
    unfold q P J at *
    ring
  intro n
  induction n with
  | zero=>
    intro k F hF C hC t ht
    change |q F t|≤K*C*B^0*ambientTaylorCoeff k 0*(t:ℝ)^0
    simp only [pow_zero,ambientTaylorCoeff_zero,mul_one]
    exact hQ0 F C hC t ht
  | succ n ih=>
    intro k F hF C hC t ht
    let C':=B*((k+1:ℕ):ℝ)*C
    have hC':∀η,|(A F).1 η|≤C':=lineTaylorGenerator_bound m S hS p hp L hL hZ k F hF C hC
    have hG:=lineTaylorGenerator_support m S hS p hp L (by omega) hZ k F hF
    change |q F t|≤K*C*B^(n+1)*ambientTaylorCoeff k (n+1)*(t:ℝ)^(n+1)
    rw [hD]
    have hI:IntervalIntegrable (fun v:ℝ=>q (A F) v.toNNReal) volume 0 (t:ℝ):=by
      apply IntervalIntegrable.mono_fun (f:=fun _ :ℝ=>K*C') (by exact intervalIntegrable_const)
      · exact ((hQm (A F)).comp (by fun_prop : Measurable Real.toNNReal)).aestronglyMeasurable
      · apply (ae_restrict_iff' measurableSet_uIoc).mpr
        apply Eventually.of_forall
        intro v hv
        have hv':v∈Set.Ioc (0:ℝ) (t:ℝ):=by simpa only [uIoc_of_le (show 0≤(t:ℝ) from t.2)] using hv
        have htT:v.toNNReal≤T:=by rw [←Real.toNNReal_coe (r:=T)];exact Real.toNNReal_mono (hv'.2.trans (by exact_mod_cast ht))
        change |q (A F) v.toNNReal|≤|K*C'|
        exact (hQ0 (A F) C' hC' v.toNNReal htT).trans (le_abs_self _)
    have Hpoly:∀v∈Set.Icc (0:ℝ) (t:ℝ),|q (A F) v.toNNReal|≤(K*C'*B^n*ambientTaylorCoeff (k+1) n)*(v-0)^n:=by
      intro v hv
      have htT:v.toNNReal≤T:=by rw [←Real.toNNReal_coe (r:=T)];exact Real.toNNReal_mono (hv.2.trans (by exact_mod_cast ht))
      have H:=ih (k+1) (A F) hG C' hC' v.toNNReal htT
      change |q (A F) v.toNNReal|≤K*C'*B^n*ambientTaylorCoeff (k+1) n*(v.toNNReal:ℝ)^n at H
      rw [Real.coe_toNNReal _ hv.1] at H
      simpa only [sub_zero] using H
    apply (integral_abs_power_bound 0 (t:ℝ) t.2 _ hI (K*C'*B^n*ambientTaylorCoeff (k+1) n) n Hpoly).trans_eq
    rw [sub_zero,←ambientTaylorCoeff_succ k n]
    unfold C'
    push_cast
    rw [pow_succ]
    ring
#print axioms expMul_integral
#print axioms lineHilbertTaylorDefect
end
end ASEP1D
