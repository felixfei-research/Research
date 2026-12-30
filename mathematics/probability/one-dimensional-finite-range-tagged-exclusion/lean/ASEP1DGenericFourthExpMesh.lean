import ASEP1DRankStepPastShiftedPower
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
def fourthLinearConstant (B:ℝ):ℝ:=4+6*B+4*B^2+B^3
theorem fourthShifted_step (x y B:ℝ) (hx:0≤x) (hxB:x≤B) (hy:1≤y):
    (y+x)^4≤y^4*(1+fourthLinearConstant B*x):=by
  have hB:0≤B:=hx.trans hxB
  have H1:y+x≤y*(1+x):=by nlinarith [mul_nonneg (sub_nonneg.mpr hy) hx]
  have H2:(1+x)^4≤1+fourthLinearConstant B*x:=by
    have h2:x^2≤B*x:=by nlinarith [mul_nonneg (sub_nonneg.mpr hxB) hx]
    have h3:x^3≤B^2*x:=by nlinarith [mul_le_mul_of_nonneg_left h2 hx,mul_le_mul_of_nonneg_left h2 hB]
    have h4:x^4≤B^3*x:=by nlinarith [mul_le_mul_of_nonneg_left h3 hx,mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]
    unfold fourthLinearConstant
    nlinarith only [h2,h3,h4]
  calc
    _≤(y*(1+x))^4:=pow_le_pow_left₀ (by linarith) H1 4
    _=y^4*(1+x)^4:=mul_pow _ _ _
    _≤_:=mul_le_mul_of_nonneg_left H2 (by positivity)
theorem genericMesh_fourthExpBound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (X Z:ℕ→α→ℝ) (hX:∀i,Measurable (X i)) (hZ:∀i,Measurable (Z i)) (B C:ℝ) (hB:0≤B) (hC:0≤C)
    (hXB:∀i a,0≤X i a∧X i a≤B) (hZB:∀i a,0≤Z i a∧Z i a≤(i:ℝ)*B)
    (h0:∀a,Z 0 a=0) (hSucc:∀n a,Z (n+1) a=Z n a+X n a)
    (hWeight:∀n,(∫a,(1+Z n a)^4*X n a∂μ)≤C*(∫a,(1+Z n a)^4∂μ))
    (n:ℕ):
    (∫a,(1+Z n a)^4∂μ)≤Real.exp ((n:ℝ)*fourthLinearConstant B*C):=by
  let K:=fourthLinearConstant B
  have hK:0≤K:=by unfold K fourthLinearConstant;positivity
  let Y:=fun n a=>(1+Z n a)^4
  have hY(n:ℕ):Integrable (Y n) μ:=Integrable.of_bound ((measurable_const.add (hZ n)).pow_const 4).aestronglyMeasurable ((1+(n:ℝ)*B)^4) (Eventually.of_forall fun a=>by
    change ‖Y n a‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold Y;positivity)]
    exact pow_le_pow_left₀ (by linarith [(hZB n a).1]) (add_le_add_left (hZB n a).2 _) 4)
  have hYX(n:ℕ):Integrable (fun a=>Y n a*X n a) μ:=by
    have H:Integrable (fun a=>X n a*Y n a) μ:=(hY n).bdd_mul (hX n).aestronglyMeasurable ⟨B,fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hXB n a).1];exact (hXB n a).2⟩
    simpa only [mul_comm] using H
  change (∫a,Y n a∂μ)≤Real.exp ((n:ℝ)*K*C)
  induction n with
  | zero => simp [Y,h0,Measure.real]
  | succ n ih =>
    have hPt:∀a,Y (n+1) a≤Y n a+K*(Y n a*X n a):=by
      intro a
      have E:=fourthShifted_step (X n a) (1+Z n a) B (hXB n a).1 (hXB n a).2 (by linarith [(hZB n a).1])
      unfold Y
      rw [hSucc,←add_assoc]
      exact E.trans (by unfold K;ring_nf;exact le_rfl)
    have H:=integral_mono (hY (n+1)) ((hY n).add ((hYX n).const_mul K)) hPt
    simp only [Pi.add_apply] at H
    rw [integral_add (hY n) ((hYX n).const_mul K),integral_const_mul] at H
    have Hw:=hWeight n
    change (∫a,Y n a*X n a∂μ)≤C*(∫a,Y n a∂μ) at Hw
    calc
      _≤(∫a,Y n a∂μ)+K*(C*(∫a,Y n a∂μ)):=H.trans (add_le_add_left (mul_le_mul_of_nonneg_left Hw hK) _)
      _=(1+K*C)*(∫a,Y n a∂μ):=by ring
      _≤(1+K*C)*Real.exp ((n:ℝ)*K*C):=mul_le_mul_of_nonneg_left ih (by positivity)
      _≤Real.exp (K*C)*Real.exp ((n:ℝ)*K*C):=mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (K*C)) (Real.exp_nonneg _)
      _=_:=by rw [←Real.exp_add,Nat.cast_succ];congr 1;ring
#print axioms fourthShifted_step
#print axioms genericMesh_fourthExpBound
end
end ASEP1D
