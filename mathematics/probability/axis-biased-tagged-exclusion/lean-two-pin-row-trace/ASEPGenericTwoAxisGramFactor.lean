import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalJointCharacteristicReal
import ASEPGenericFiniteLinearGaussian
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000
theorem asepGenericTwoAxisGramFactor {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U V:E) (hPD:∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2):
    ∃A B C:ℝ,0<A∧0<C∧∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•V‖^2:=by
  let A:=‖U‖
  let B:ℝ:=(inner ℂ U V).re/A
  have hA:0<A:=by
    have H:=hPD 1 0 (Or.inl one_ne_zero)
    simp at H
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h=>by change 0<A^2 at H;rw [h] at H;norm_num at H)
  have hB:A*B=(inner ℂ U V).re:=by unfold B;field_simp [hA.ne']
  have hC:0<‖V‖^2-B^2:=by
    have H:=hPD (-B/A) 1 (Or.inr one_ne_zero)
    simp only [mul_one,one_pow,one_mul] at H
    have he:(-B/A)^2*A^2=B^2:=by field_simp [hA.ne']
    change 0<(-B/A)^2*A^2+2*(-B/A)*(inner ℂ U V).re+‖V‖^2 at H
    rw [he,←hB] at H
    have he':2*(-B/A)*(A*B)=-2*B^2:=by field_simp [hA.ne']
    rw [he'] at H
    linarith
  let C:=Real.sqrt (‖V‖^2-B^2)
  refine ⟨A,B,C,hA,Real.sqrt_pos.2 hC,?_⟩
  intro a b
  have hCC:C^2=‖V‖^2-B^2:=Real.sq_sqrt hC.le
  simp only [norm_add_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,inner_smul_right]
  change (A*a+B*b)^2+C^2*b^2=a^2*A^2+2*((b:ℂ)*(star (a:ℂ)*inner ℂ U V)).re+b^2*‖V‖^2
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  rw [←hB,hCC]
  ring
#print axioms asepGenericTwoAxisGramFactor
end
end ASEPTwoPin
