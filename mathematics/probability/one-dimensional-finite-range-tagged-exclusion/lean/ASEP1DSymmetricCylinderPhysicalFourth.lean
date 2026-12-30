import ASEP1DActualRankWeakEndpointNegligible
import ASEPFiniteRangeSymmetricCylinderIntervalFourthMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def lineSymRate (p:ℤ→ℝ) (z:ℤ):ℝ:=(p z+p (-z))/2
theorem lineSymRate_nonneg (p:ℤ→ℝ) (hp:∀z,0≤p z):∀z,0≤lineSymRate p z:=fun z=>div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)
theorem embeddedRate_symmetric (p:ℤ→ℝ):asepFiniteRangeSymmetricRate (embeddedRate p)=embeddedRate (lineSymRate p):=by
  funext z
  unfold asepFiniteRangeSymmetricRate embeddedRate lineSymRate
  by_cases h:z.2=0
  · have h':(-z).2=0:=by simpa using h
    rw [if_pos h,if_pos h',if_pos h]
    rfl
  · have h':(-z).2≠0:=by simpa using h
    rw [if_neg h,if_neg h',if_neg h]
    norm_num
theorem embeddedSupport_negClosed (S:Finset ℤ) (hS:∀z,-z∈S↔z∈S):
    ∀z,-z∈embeddedSupport S↔z∈embeddedSupport S:=by
  intro z
  unfold embeddedSupport
  constructor
  · intro h
    obtain ⟨x,hx,hEq⟩:=Finset.mem_map.mp h
    refine Finset.mem_map.mpr ⟨-x,(hS x).2 hx,?_⟩
    change lineSite x= -z at hEq
    rw [show z= -(lineSite x) by rw [hEq,neg_neg]]
    rfl
  · intro h
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨-x,(hS x).2 hx,rfl⟩
theorem lineSymCylinderAdditive_eq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (T:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    asepFiniteRangeSymmetricCylinderAdditive (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) T a=
      -lineCylinderIntegral true S (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F) T a:=by
  unfold asepFiniteRangeSymmetricCylinderAdditive lineCylinderIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  unfold asepFiniteRangeMarkedEnvRealObs asepFiniteRangeEnvGeneratorObs
  change (actualCylinderEval ρ _ _ (asepFiniteRangeCylinderGenerator ρ (embeddedSupport S) (asepFiniteRangeSymmetricRate (embeddedRate p)) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1)) _).re=_
  rw [embeddedRate_symmetric,lineCylinder_generator_eval ρ hρ hρ1 S (lineSymRate p) hS R L hR hL hZ F.1 hF,Complex.ofReal_re]
  change lineGeneratorRaw true S (lineSymRate p) R L F.1 (lineObserved true S a v.toNNReal)=_
  rw [←lineGeneratorLinear_evalRadius true S hS _ _ L R hL hR hZ F hF]
theorem lineSymCylinder_fourthMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    ∃C:ℝ,0≤C∧∀r dT:NNReal,∀ε:ℝ,0<ε→
      (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤dT∧ ε < |lineCylinderIntegral true S (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F) (r+t) a-lineCylinderIntegral true S (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F) r a|}≤
        ENNReal.ofReal (C*((dT:ℝ)^2+(dT:ℝ))/ε^4):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) η).im=0:=by
    intro η
    rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF]
    rfl
  have hpos2:0<∑z∈embeddedSupport S,embeddedRate p z:=by rw [embeddedSupport_total];exact hpos
  obtain ⟨C,hC,H⟩:=asepFiniteRangeSymmetricCylinderIntervalFourthMaximal (embeddedSupport S) (embeddedSupport_nonzero S hS) (embeddedSupport_negClosed S hsym) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp) hpos2 (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) (lineCylinderCoeff_support ρ R F.1) hReal
  refine ⟨C,hC,?_⟩
  intro r t ε hε
  specialize H r t ε hε
  simp_rw [lineSymCylinderAdditive_eq ρ hρ hρ1 S hS p hp L R hL hR hZ F hF,neg_sub_neg] at H
  convert H using 1
  congr 1
  ext a
  simp only [Set.mem_setOf_eq,abs_sub_comm]
#print axioms lineSymRate_nonneg
#print axioms embeddedRate_symmetric
#print axioms embeddedSupport_negClosed
#print axioms lineSymCylinderAdditive_eq
#print axioms lineSymCylinder_fourthMaximal
end
end ASEP1D
