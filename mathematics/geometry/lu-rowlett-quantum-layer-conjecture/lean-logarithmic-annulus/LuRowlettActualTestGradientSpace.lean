import LuRowlettActualTestPoincare
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

namespace AnnularSmoothTest

def zeroTest : AnnularSmoothTest where
  φ:=0; dx:=0; dy:=0
  φL2:=MemLp.zero; dxL2:=MemLp.zero; dyL2:=MemLp.zero
  derivX:=fun _ _=>hasDerivAt_const _ _
  derivY:=fun _ _=>hasDerivAt_const _ _
  cutoff:=0
  zeroX:=by simp
  zeroY:=by simp
  support:=by simp [onComplex]

def addTest (A B:AnnularSmoothTest) : AnnularSmoothTest where
  φ:=A.φ+B.φ; dx:=A.dx+B.dx; dy:=A.dy+B.dy
  φL2:=A.φL2.add B.φL2; dxL2:=A.dxL2.add B.dxL2; dyL2:=A.dyL2.add B.dyL2
  derivX:=fun x y=>(A.derivX x y).add (B.derivX x y)
  derivY:=fun x y=>(A.derivY x y).add (B.derivY x y)
  cutoff:=min A.cutoff B.cutoff
  zeroX:=by
    intro x hx y
    simp [A.zeroX x (hx.trans (min_le_left _ _)) y,B.zeroX x (hx.trans (min_le_right _ _)) y]
  zeroY:=by
    intro y hy x
    simp [A.zeroY y (hy.trans (min_le_left _ _)) x,B.zeroY y (hy.trans (min_le_right _ _)) x]
  support:=by
    intro w hw
    obtain ⟨a,b,c⟩:=A.support w hw; obtain ⟨d,e,f⟩:=B.support w hw
    exact ⟨by change onComplex A.φ w+onComplex B.φ w=0; rw [a,d,zero_add],
      by change onComplex A.dx w+onComplex B.dx w=0; rw [b,e,zero_add],
      by change onComplex A.dy w+onComplex B.dy w=0; rw [c,f,zero_add]⟩

def smulTest (c:ℝ) (A:AnnularSmoothTest) : AnnularSmoothTest where
  φ:=c • A.φ; dx:=c • A.dx; dy:=c • A.dy
  φL2:=A.φL2.const_smul c; dxL2:=A.dxL2.const_smul c; dyL2:=A.dyL2.const_smul c
  derivX:=fun x y=>(A.derivX x y).const_mul c
  derivY:=fun x y=>(A.derivY x y).const_mul c
  cutoff:=A.cutoff
  zeroX:=by intro x hx y; change c*A.φ (x,y)=0; rw [A.zeroX x hx y,mul_zero]
  zeroY:=by intro y hy x; change c*A.φ (x,y)=0; rw [A.zeroY y hy x,mul_zero]
  support:=by
    intro w hw
    obtain ⟨a,b,d⟩:=A.support w hw
    exact ⟨by change c*onComplex A.φ w=0; rw [a,mul_zero],
      by change c*onComplex A.dx w=0; rw [b,mul_zero],
      by change c*onComplex A.dy w=0; rw [d,mul_zero]⟩
end AnnularSmoothTest

abbrev AnnularScalarL2 := Lp ℝ 2 annulusMeasure
abbrev AnnularGradientL2 := WithLp 2 (AnnularScalarL2×AnnularScalarL2)

def planarScalarLp (a:ℝ×ℝ→ℝ) (h:MemLp a 2 planarMeasure) : AnnularScalarL2 :=
  (onComplexMemLp2 a h).toLp (onComplex a)

def AnnularSmoothTest.grad (T:AnnularSmoothTest) : AnnularGradientL2 :=
  WithLp.toLp 2 (planarScalarLp T.dx T.dxL2,planarScalarLp T.dy T.dyL2)

def AnnularSmoothTest.value (T:AnnularSmoothTest) : AnnularScalarL2 :=
  planarScalarLp T.φ T.φL2

theorem planarScalarLpAdd (a b:ℝ×ℝ→ℝ) (ha:MemLp a 2 planarMeasure) (hb:MemLp b 2 planarMeasure) :
    planarScalarLp (a+b) (ha.add hb)=planarScalarLp a ha+planarScalarLp b hb := by
  unfold planarScalarLp
  exact (onComplexMemLp2 a ha).toLp_add (onComplexMemLp2 b hb)

theorem planarScalarLpSmul (c:ℝ) (a:ℝ×ℝ→ℝ) (ha:MemLp a 2 planarMeasure) :
    planarScalarLp (c • a) (ha.const_smul c)=c • planarScalarLp a ha := by
  unfold planarScalarLp
  exact (onComplexMemLp2 a ha).toLp_const_smul c

theorem planarScalarLpZero : planarScalarLp 0 (MemLp.zero : MemLp (0:ℝ×ℝ→ℝ) 2 planarMeasure)=0 := by
  unfold planarScalarLp
  exact MemLp.toLp_zero _

theorem AnnularSmoothTest.gradZero : zeroTest.grad=0:=by
  simp [grad,zeroTest,planarScalarLpZero]

theorem AnnularSmoothTest.gradAdd (A B:AnnularSmoothTest) :
    (addTest A B).grad=A.grad+B.grad:=by
  unfold grad addTest
  rw [planarScalarLpAdd A.dx B.dx A.dxL2 B.dxL2,planarScalarLpAdd A.dy B.dy A.dyL2 B.dyL2,←WithLp.toLp_add]
  rfl

theorem AnnularSmoothTest.gradSmul (c:ℝ) (A:AnnularSmoothTest) :
    (smulTest c A).grad=c • A.grad:=by
  unfold grad smulTest
  rw [planarScalarLpSmul c A.dx A.dxL2,planarScalarLpSmul c A.dy A.dyL2,←WithLp.toLp_smul]
  rfl

/-- Actual coordinate gradients of the compactly supported annular smooth
tests form a real linear submodule, without a density assumption. -/
def annularTestGradients : Submodule ℝ AnnularGradientL2 where
  carrier:={v|∃ T:AnnularSmoothTest,T.grad=v}
  zero_mem':=⟨AnnularSmoothTest.zeroTest,AnnularSmoothTest.gradZero⟩
  add_mem':=by
    rintro a b ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨AnnularSmoothTest.addTest A B,AnnularSmoothTest.gradAdd A B⟩
  smul_mem':=by
    rintro c a ⟨A,rfl⟩
    exact ⟨AnnularSmoothTest.smulTest c A,AnnularSmoothTest.gradSmul c A⟩

theorem planarScalarLpNormSq (a:ℝ×ℝ→ℝ) (ha:MemLp a 2 planarMeasure) :
    ‖planarScalarLp a ha‖^2=∫ w in annulus,(onComplex a w)^2:=by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(onComplexMemLp2 a ha).coeFn_toLp] with w hw
  change ⟪(planarScalarLp a ha) w,(planarScalarLp a ha) w⟫_ℝ=_
  rw [show (planarScalarLp a ha) w=onComplex a w from hw,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem AnnularSmoothTest.gradNormSq (T:AnnularSmoothTest) :
    ‖T.grad‖^2=(∫ w in annulus,(onComplex T.dx w)^2)+(∫ w in annulus,(onComplex T.dy w)^2):=by
  unfold grad
  rw [WithLp.prod_norm_eq_of_L2,Real.sq_sqrt (by positivity)]
  change ‖planarScalarLp T.dx T.dxL2‖^2+‖planarScalarLp T.dy T.dyL2‖^2=_
  rw [planarScalarLpNormSq,planarScalarLpNormSq]

theorem AnnularSmoothTest.energyGradBound (T:AnnularSmoothTest) : T.energy≤17*‖T.grad‖^2:=by
  rw [T.gradNormSq]
  unfold energy annularTestEnergy
  linarith [actualAnnularTestPoincare T,integral_nonneg (μ:=annulusMeasure) (fun w=>sq_nonneg (onComplex T.dy w))]

#print axioms annularTestGradients
#print axioms AnnularSmoothTest.energyGradBound
end
end LuRowlettLogPotential
