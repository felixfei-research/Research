import LuRowlettActualFarOutRawDataConstruction
open Set Filter Metric Real
open scoped Topology InnerProductSpace
namespace LuRowlettLogPotential
noncomputable section

def surfaceCross (a b:Fin 3→ℝ):Fin 3→ℝ:=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]

def surfaceCrossSq (a b:Fin 3→ℝ):ℝ:=(surfaceCross a b 0)^2+(surfaceCross a b 1)^2+(surfaceCross a b 2)^2

/-- Strict positivity of the actual normal denominator follows from
independence of the two original coordinate tangent vectors. -/
theorem surfaceCrossSqPositive (a b:Fin 3→ℝ)
    (hIndep:∀ α β:ℝ,(∀ i,α*a i+β*b i=0)→α=0∧β=0):
    0<surfaceCrossSq a b:=by
  by_contra! hn
  unfold surfaceCrossSq at hn
  have h0:surfaceCross a b 0=0:=by nlinarith [sq_nonneg (surfaceCross a b 0),sq_nonneg (surfaceCross a b 1),sq_nonneg (surfaceCross a b 2)]
  have h1:surfaceCross a b 1=0:=by nlinarith [sq_nonneg (surfaceCross a b 0),sq_nonneg (surfaceCross a b 1),sq_nonneg (surfaceCross a b 2)]
  have h2:surfaceCross a b 2=0:=by nlinarith [sq_nonneg (surfaceCross a b 0),sq_nonneg (surfaceCross a b 1),sq_nonneg (surfaceCross a b 2)]
  change a 1*b 2-a 2*b 1=0 at h0
  change a 2*b 0-a 0*b 2=0 at h1
  change a 0*b 1-a 1*b 0=0 at h2
  by_cases hA0:a 0=0
  · by_cases hA1:a 1=0
    · by_cases hA2:a 2=0
      · have he:∀ i:Fin 3,(1:ℝ)*a i+0*b i=0:=by
          intro i;fin_cases i <;> simp [hA0,hA1,hA2]
        have h:=hIndep 1 0 he
        norm_num at h
      · have he:∀ i:Fin 3,b 2*a i+ -a 2*b i=0:=by
          intro i
          fin_cases i
          · change b 2*a 0+ -a 2*b 0=0
            nlinarith only [h1]
          · change b 2*a 1+ -a 2*b 1=0
            nlinarith only [h0]
          · change b 2*a 2+ -a 2*b 2=0;ring
        exact hA2 (neg_eq_zero.mp (hIndep _ _ he).2)
    · have he:∀ i:Fin 3,b 1*a i+ -a 1*b i=0:=by
        intro i
        fin_cases i
        · change b 1*a 0+ -a 1*b 0=0
          nlinarith only [h2]
        · change b 1*a 1+ -a 1*b 1=0;ring
        · change b 1*a 2+ -a 1*b 2=0
          nlinarith only [h0]
      exact hA1 (neg_eq_zero.mp (hIndep _ _ he).2)
  · have he:∀ i:Fin 3,b 0*a i+ -a 0*b i=0:=by
      intro i
      fin_cases i
      · change b 0*a 0+ -a 0*b 0=0;ring
      · change b 0*a 1+ -a 0*b 1=0
        nlinarith only [h2]
      · change b 0*a 2+ -a 0*b 2=0
        nlinarith only [h1]
    exact hA0 (neg_eq_zero.mp (hIndep _ _ he).2)

def chartTangent (X:Fin 3→ℂ→ℝ) (e z:ℂ):Fin 3→ℝ:=fun i=>complexPartial (X i) e z
def chartRawNormal (X:Fin 3→ℂ→ℝ) (i:Fin 3) (z:ℂ):ℝ:=
  surfaceCross (chartTangent X 1 z) (chartTangent X Complex.I z) i
def chartNormalSq (X:Fin 3→ℂ→ℝ) (z:ℂ):ℝ:=
  surfaceCrossSq (chartTangent X 1 z) (chartTangent X Complex.I z)
def originalUnitNormal (X:Fin 3→ℂ→ℝ) (i:Fin 3) (z:ℂ):ℝ:=
  chartRawNormal X i z/Real.sqrt (chartNormalSq X z)

theorem chartRawNormalC1 (X:Fin 3→ℂ→ℝ) (z:ℂ)
    (hX:∀ i,ContDiffAt ℝ 2 (X i) z):∀ i,ContDiffAt ℝ 1 (chartRawNormal X i) z:=by
  have hP:∀ i e,ContDiffAt ℝ 1 (complexPartial (X i) e) z:=fun i e=>
    ((hX i).fderiv_right (show (1:WithTop ℕ∞)+1≤2 by norm_num)).clm_apply contDiffAt_const
  intro i
  fin_cases i
  · exact ((hP 1 1).mul (hP 2 Complex.I)).sub ((hP 2 1).mul (hP 1 Complex.I))
  · exact ((hP 2 1).mul (hP 0 Complex.I)).sub ((hP 0 1).mul (hP 2 Complex.I))
  · exact ((hP 0 1).mul (hP 1 Complex.I)).sub ((hP 1 1).mul (hP 0 Complex.I))

theorem originalUnitNormalC1 (X:Fin 3→ℂ→ℝ) (z:ℂ)
    (hX:∀ i,ContDiffAt ℝ 2 (X i) z)
    (hImm:∀ α β:ℝ,(∀ i,α*complexPartial (X i) 1 z+β*complexPartial (X i) Complex.I z=0)→α=0∧β=0):
    ∀ i,ContDiffAt ℝ 1 (originalUnitNormal X i) z := by
  have hp:0<chartNormalSq X z:=surfaceCrossSqPositive _ _ hImm
  have hraw:=chartRawNormalC1 X z hX
  have hsq:ContDiffAt ℝ 1 (chartNormalSq X) z:=
    (((hraw 0).pow 2).add ((hraw 1).pow 2)).add ((hraw 2).pow 2)
  intro i
  exact (hraw i).div (hsq.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'

/-- The normal of a C² original immersion remains C¹ when transported by a
C¹ isothermal coordinate transition. No C² regularity of the isothermal
coordinate embedding is asserted. The actual normal is obtained from the
original nondegenerate tangent cross product. -/
theorem conformalTransportedNormalC1 (X:Fin 3→ℂ→ℝ) (φ:ℂ→ℂ) (z:ℂ)
    (hφ:ContDiffAt ℝ 1 φ z) (hX:∀ i,ContDiffAt ℝ 2 (X i) (φ z))
    (hImm:∀ α β:ℝ,(∀ i,α*complexPartial (X i) 1 (φ z)+β*complexPartial (X i) Complex.I (φ z)=0)→α=0∧β=0):
    ∀ i,ContDiffAt ℝ 1 (originalUnitNormal X i ∘ φ) z:=fun i=>
  (originalUnitNormalC1 X (φ z) hX hImm i).comp z hφ

#print axioms surfaceCrossSqPositive
#print axioms originalUnitNormalC1
#print axioms conformalTransportedNormalC1
end
end LuRowlettLogPotential
