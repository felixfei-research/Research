import ASEPActualScalarFourierBound
import Mathlib.MeasureTheory.Integral.Layercake
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem scalarTorusSymbol_continuous:Continuous scalarTorusSymbol:=by
  unfold scalarTorusSymbol
  exact ((continuous_norm.comp ((mFourier _).continuous.sub continuous_const)).pow 2).add
    ((continuous_norm.comp ((mFourier _).continuous.sub continuous_const)).pow 2)

def actualPrincipalCoord (z:UnitAddCircle):ℝ:=
  ((AddCircle.equivIoc (2*Real.pi) (-Real.pi)) (unitToMomentum z)).val

theorem actualPrincipalCoord_abs (z:UnitAddCircle):|actualPrincipalCoord z|≤Real.pi:=by
  have h:=((AddCircle.equivIoc (2*Real.pi) (-Real.pi)) (unitToMomentum z)).property
  change -Real.pi<actualPrincipalCoord z ∧ actualPrincipalCoord z≤-Real.pi+2*Real.pi at h
  exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

theorem actualPrincipalCoord_rep (z:UnitAddCircle):
    (actualPrincipalCoord z:MomentumCircle)=unitToMomentum z:=by
  exact (AddCircle.equivIoc (2*Real.pi) (-Real.pi)).symm_apply_apply (unitToMomentum z)

theorem actualPrincipalCoord_torus (z:UnitTorus2):
    realToUnitTorus (actualPrincipalCoord (z 0),actualPrincipalCoord (z 1))=z:=by
  funext i;fin_cases i
  · change unitToMomentum.symm (actualPrincipalCoord (z 0):MomentumCircle)=z 0
    rw [actualPrincipalCoord_rep,Homeomorph.symm_apply_apply]
  · change unitToMomentum.symm (actualPrincipalCoord (z 1):MomentumCircle)=z 1
    rw [actualPrincipalCoord_rep,Homeomorph.symm_apply_apply]

theorem actualSymbol_principal (z:UnitTorus2):
    scalarTorusSymbol z=2*(1-Real.cos (actualPrincipalCoord (z 0)))+2*(1-Real.cos (actualPrincipalCoord (z 1))):=by
  let K:ℝ×ℝ:=(actualPrincipalCoord (z 0),actualPrincipalCoord (z 1))
  have h:realToUnitTorus K=z:=actualPrincipalCoord_torus z
  unfold scalarTorusSymbol
  conv_lhs => rw [←h,actualPhysical_monomial_axis0,actualPhysical_monomial_axis1,phaseDifference_sq,phaseDifference_sq]

theorem actualSymbol_principal_coercive (z:UnitTorus2):
    4/Real.pi^2*((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2)≤scalarTorusSymbol z:=by
  rw [actualSymbol_principal,mul_add]
  exact add_le_add (actualAxisSymbolLower _ (actualPrincipalCoord_abs _)) (actualAxisSymbolLower _ (actualPrincipalCoord_abs _))

theorem actualSymbol_sublevel_volume (t:ℝ) (ht0:0≤t) (ht:t<4):
    volume {z:UnitTorus2|scalarTorusSymbol z≤t}≤ENNReal.ofReal (t/4):=by
  let δ:ℝ:=Real.pi*√t/2
  have hδ0:0≤δ:=by positivity
  have hδ:δ<Real.pi:=by
    have hs:√t<2:=(Real.sqrt_lt' (by norm_num:0<(2:ℝ))).2 (by norm_num; exact ht)
    dsimp [δ];nlinarith [Real.pi_pos]
  have hsub:{z:UnitTorus2|scalarTorusSymbol z≤t}⊆actualMomentumBall δ:=by
    intro z hz
    change scalarTorusSymbol z≤t at hz
    let x:=actualPrincipalCoord (z 0)
    let y:=actualPrincipalCoord (z 1)
    have h:= (actualSymbol_principal_coercive z).trans hz
    change 4/Real.pi^2*(x^2+y^2)≤t at h
    have hh:x^2+y^2≤δ^2:=by
      dsimp [δ]
      rw [div_pow,mul_pow,Real.sq_sqrt ht0]
      apply (le_div_iff₀ (by positivity:0<(2:ℝ)^2)).2
      have h':4*(x^2+y^2)≤t*Real.pi^2:=by
        have hh:0<Real.pi^2:=by positivity
        calc
          _ = (4/Real.pi^2*(x^2+y^2))*Real.pi^2 := by field_simp [Real.pi_ne_zero]
          _ ≤ _ :=mul_le_mul_of_nonneg_right h hh.le
      nlinarith
    have hx:|x|≤δ:=by apply (sq_le_sq₀ (abs_nonneg _) hδ0).mp;rw [sq_abs];nlinarith [sq_nonneg y]
    have hy:|y|≤δ:=by apply (sq_le_sq₀ (abs_nonneg _) hδ0).mp;rw [sq_abs];nlinarith [sq_nonneg x]
    exact ⟨(x,y),⟨⟨abs_le.mp hx,abs_le.mp hy⟩,hh⟩,actualPrincipalCoord_torus z⟩
  apply (measure_mono hsub).trans
  apply (actualBall_area_bound δ hδ0 hδ).trans
  rw [←ENNReal.ofReal_pow (by positivity) 2]
  apply ENNReal.ofReal_le_ofReal
  have hh:δ/Real.pi=√t/2:=by dsimp [δ];field_simp [Real.pi_ne_zero]
  rw [hh,div_pow,Real.sq_sqrt ht0]
  norm_num

#print axioms actualSymbol_sublevel_volume
end
end ASEPTwoPin
