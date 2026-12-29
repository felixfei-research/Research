import ASEPFiniteRangeGeneratingSupportFormClosedMarkedFCLTCovarianceData
import ASEPFiniteRangeFiniteInvariantWeightedSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeFiniteComplexEnergy {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (f:ι→ℂ):ℝ:=
  ∑i,∑j,q i j*‖f j-f i‖^2

def asepFiniteRangeFiniteComplexPair {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (f g:ι→ℂ):ℂ:=
  ∑i,∑j,(q i j:ℂ)*star (f i)*(g j-g i)

theorem asepFiniteRangeFiniteComplexEnergyParts {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (hq:∀i j,0≤q i j) (f:ι→ℂ):
    asepFiniteRangeFiniteBalancedEnergy q (fun i=>(f i).re)≤asepFiniteRangeFiniteComplexEnergy q f∧
    asepFiniteRangeFiniteBalancedEnergy q (fun i=>(f i).im)≤asepFiniteRangeFiniteComplexEnergy q f:=by
  unfold asepFiniteRangeFiniteBalancedEnergy asepFiniteRangeFiniteComplexEnergy
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> apply Finset.sum_le_sum <;> intro j _ <;>
    apply mul_le_mul_of_nonneg_left _ (hq i j)
  · have H:=pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (f j-f i)) 2
    rw [sq_abs,Complex.sub_re] at H
    exact H
  · have H:=pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (f j-f i)) 2
    rw [sq_abs,Complex.sub_im] at H
    exact H

theorem asepFiniteRangeFiniteComplexSectorFromReal {ι:Type*} [Fintype ι] (q:ι→ι→ℝ) (hq:∀i j,0≤q i j)
    (C:ℝ) (hC:0≤C)
    (h:∀f g:ι→ℝ,|∑i,∑j,q i j*f i*(g j-g i)|≤
      C*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q f)*Real.sqrt (asepFiniteRangeFiniteBalancedEnergy q g)):
    ∀f g:ι→ℂ,‖asepFiniteRangeFiniteComplexPair q f g‖≤
      4*C*Real.sqrt (asepFiniteRangeFiniteComplexEnergy q f)*Real.sqrt (asepFiniteRangeFiniteComplexEnergy q g):=by
  intro f g
  let R:=fun a b:ι→ℝ=>∑i,∑j,q i j*a i*(b j-b i)
  let A:=R (fun i=>(f i).re) (fun i=>(g i).re)
  let B:=R (fun i=>(f i).im) (fun i=>(g i).im)
  let X:=R (fun i=>(f i).re) (fun i=>(g i).im)
  let Y:=R (fun i=>(f i).im) (fun i=>(g i).re)
  have hParts:asepFiniteRangeFiniteComplexPair q f g=(A:ℂ)+(B:ℂ)+(X:ℂ)*Complex.I-(Y:ℂ)*Complex.I:=by
    unfold asepFiniteRangeFiniteComplexPair A B X Y R
    apply Complex.ext
    · simp only [Complex.mul_im,Complex.re_sum,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero,one_mul,mul_one,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sub_im]
      simp_rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [Complex.im_sum,Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,zero_add,mul_one,one_mul,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.mul_re,sub_zero]
      simp_rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  let E:=Real.sqrt (asepFiniteRangeFiniteComplexEnergy q f)
  let F:=Real.sqrt (asepFiniteRangeFiniteComplexEnergy q g)
  have hE:0≤E:=Real.sqrt_nonneg _
  have hF:0≤F:=Real.sqrt_nonneg _
  have hf:=asepFiniteRangeFiniteComplexEnergyParts q hq f
  have hg:=asepFiniteRangeFiniteComplexEnergyParts q hq g
  have hbound(a b:ι→ℝ)(ha:asepFiniteRangeFiniteBalancedEnergy q a≤asepFiniteRangeFiniteComplexEnergy q f)
      (hb:asepFiniteRangeFiniteBalancedEnergy q b≤asepFiniteRangeFiniteComplexEnergy q g):|R a b|≤C*E*F:=
    (h a b).trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) hC) (Real.sqrt_le_sqrt hb)
      (Real.sqrt_nonneg _) (mul_nonneg hC hE))
  have hA:=hbound _ _ hf.1 hg.1
  have hB:=hbound _ _ hf.2 hg.2
  have hX:=hbound _ _ hf.1 hg.2
  have hY:=hbound _ _ hf.2 hg.1
  rw [hParts]
  calc
    _≤‖(A:ℂ)‖+‖(B:ℂ)‖+‖(X:ℂ)*Complex.I‖+‖(Y:ℂ)*Complex.I‖:=
      (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
    _≤4*C*E*F:=by
      simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one]
      change |A|+|B|+|X|+|Y|≤4*C*E*F
      linarith only [hA,hB,hX,hY]

theorem asepFiniteRangeTaggedCycleComplexUniformWeightedSector {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι):
    ∃C:ℝ,0≤C∧∀(w:ASEPFiniteRangeCycleState ι→ℝ),(∀a,0≤w a)→
      (∀a i,w (asepFiniteRangeCycleSwap e i a)=w a)→∀f g,
      ‖asepFiniteRangeFiniteComplexPair (fun a b=>w a*asepFiniteRangeCycleKernel e a b) f g‖≤
        C*Real.sqrt (asepFiniteRangeFiniteComplexEnergy (fun a b=>w a*asepFiniteRangeCycleKernel e a b) f)*
          Real.sqrt (asepFiniteRangeFiniteComplexEnergy (fun a b=>w a*asepFiniteRangeCycleKernel e a b) g):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeTaggedCycleUniformWeightedSector e
  refine ⟨4*C,by positivity,fun w hw hInv=>?_⟩
  exact asepFiniteRangeFiniteComplexSectorFromReal _ (fun a b=>mul_nonneg (hw a) (asepFiniteRangeCycleKernelNonneg e a b)) C hC (H w hw hInv)

#print axioms asepFiniteRangeFiniteComplexEnergyParts
#print axioms asepFiniteRangeFiniteComplexSectorFromReal
#print axioms asepFiniteRangeTaggedCycleComplexUniformWeightedSector
end
end ASEPTwoPin
