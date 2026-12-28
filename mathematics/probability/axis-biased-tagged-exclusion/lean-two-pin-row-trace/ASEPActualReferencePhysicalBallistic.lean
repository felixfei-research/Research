import ASEPActualReferenceFiberBallisticCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1200000

theorem actualReferenceSpectrum_finite (n:ℕ) (hn:0<n) (f:FiberPairLp):
    ∀ᵐ z:UnitTorus2 ∂volume,actualFiberMass n (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)≠⊤∧
      actualFiberEnergy n (actualReferenceFiberOfSpectrum n hn f (actualReferenceVecL2 f) z)≠⊤:=by
  have hf:=actualReferenceVecL2 f
  have hM:homogeneousSqMass n f≠⊤:=by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hf]
    unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
  have hE:complexExchangeEnergy n f≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hM) (actualReferenceEnergy_le_mass n f)
  have hm:=ae_lt_top' (actualReferenceFiberMass_measurable n hn f hf) (by rw [actualReferenceMassDirectIntegral];exact hM)
  have he:=ae_lt_top' (actualReferenceFiberEnergy_measurable n hn f hf) (by rw [actualReferenceEnergyDirectIntegral];exact hE)
  filter_upwards [hm,he] with z hz hw
  exact ⟨hz.ne,hw.ne⟩

def actualReferenceFiberDrift (ρ:ℝ) (v:Fin 2→ℝ) (z:UnitTorus2):ℝ:=
  ρ*∑j:Fin 2,v j*Real.sin (actualPrincipalCoord (z j))

theorem actualReferencePhysicalBallistic (n:ℕ) (hn:0<n) (lam t w alpha ρ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hw:0<w) (ha:0<alpha) (ha1:alpha<1)
    (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    ∀ᵐ z:UnitTorus2 ∂volume,
      let dual:=(actualReferenceFiberMassInner n (g z) (f z)).re
      let x:=|actualReferenceFiberDrift ρ v z|
      let ell:=Real.log (2+((n+1:ℕ):ℝ)/physicalMomentumRadius z)
      let Z:=w*x^(1+alpha)*Real.sqrt dual
      0≤dual ∧ x^2*ell^2*(actualFiberMass n (f z)).toReal≤
        Real.sqrt t/w*x^(1-alpha)*ell^2*Real.sqrt (actualReferenceFiberPaperEnergy n lam (f z))*Z:=by
  intro inv f g
  have he:=actualReferenceInverse_fiber_equation n hn lam (t/2) hlam (by positivity) u
  filter_upwards [actualReferenceSpectrum_finite n hn u,actualReferenceSpectrum_finite n hn inv,he] with z hf hg hEq
  intro dual x ell Z
  let χ:=fun p:Fin 2→ℤ=>mFourier (-p) z
  have hcovf:actualFiberCovariant χ (f z):=actualReferenceSpectrum_covariant n hn u (actualReferenceVecL2 u) z
  have hcovg:actualFiberCovariant χ (g z):=actualReferenceSpectrum_covariant n hn inv (actualReferenceVecL2 inv) z
  have hχ:∀p,‖χ p‖=1:=fun p=>mFourier_point_norm (-p) z
  have h:=actualReferenceFiberDualCauchy n hn lam t hlam ht χ (f z) (g z) hcovf hcovg hχ hf.1 hf.2 hg.1 hg.2 hEq
  refine ⟨h.1,?_⟩
  have hx:0≤x:=abs_nonneg _
  change x^2*ell^2*(actualFiberMass n (f z)).toReal≤Real.sqrt t/w*x^(1-alpha)*ell^2*
    Real.sqrt (actualReferenceFiberPaperEnergy n lam (f z))*(w*x^(1+alpha)*Real.sqrt dual)
  rcases hx.eq_or_lt with hz0|hx
  · have hx0:x=0:=hz0.symm
    rw [hx0,Real.zero_rpow (by linarith : 1-alpha≠0)]
    simp
  have hp:x^(1-alpha)*x^(1+alpha)=x^2:=by
    rw [←Real.rpow_add hx,show 1-alpha+(1+alpha)=2 by ring,Real.rpow_two]
  have hh:=mul_le_mul_of_nonneg_left h.2 (by positivity:0≤x^2*ell^2)
  apply hh.trans_eq
  calc
    _=x^(1-alpha)*x^(1+alpha)*ell^2*
      (Real.sqrt t*Real.sqrt (actualReferenceFiberPaperEnergy n lam (f z))*Real.sqrt dual):=by rw [hp]
    _=_:=by field_simp

#print axioms actualReferencePhysicalBallistic
end
end ASEPTwoPin
