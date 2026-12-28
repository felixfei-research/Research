import ASEPActualReferencePhysicalBallisticLow
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 1200000

def actualReferenceFiberAuxEnergy (n:ℕ) (lam t:ℝ) (g:Finset Site→ℂ):ℝ:=
  lam*(actualFiberMass n g).toReal+(t/4)*(actualFiberEnergy n g).toReal

theorem actualReferenceFiber_inverse_dual_energy (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤)
    (he:∀ B:Finset Site,B.card=n→f B=(lam:ℂ)*g B+((t/2:ℝ):ℂ)*actualReferenceQ0 n g B):
    (actualReferenceFiberMassInner n g f).re=actualReferenceFiberAuxEnergy n lam t g:=by
  let G:=actualReferenceFiberPacked n lam (t/2) g hgM hgE
  have hGG:inner ℂ G G=actualReferenceFiberMassInner n g f:=by
    rw [actualReferenceFiberPackedInner_eq n hn lam (t/2) hlam.le (by positivity) χ g g hg hg hχ hgM hgE hgM hgE]
    exact actualReferenceFiberResolventInner_eq n hn lam (t/2) χ g g f hg hχ hgM hgM hgE he
  have h:=congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) G)
  change (inner ℂ G G).re=(((‖G‖:ℝ):ℂ)^2).re at h
  rw [←Complex.ofReal_pow,Complex.ofReal_re,hGG] at h
  rw [h]
  unfold actualReferenceFiberAuxEnergy G
  rw [actualReferenceFiberPackedNorm_sq n lam (t/2) hlam.le (by positivity)]
  ring

theorem actualReferencePhysicalDualEnergy (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    ∀ᵐ z:UnitTorus2 ∂volume,(actualReferenceFiberMassInner n (g z) (f z)).re=
      actualReferenceFiberAuxEnergy n lam t (g z):=by
  intro inv f g
  have he:=actualReferenceInverse_fiber_equation n hn lam (t/2) hlam (by positivity) u
  filter_upwards [actualReferenceSpectrum_finite n hn inv,he] with z hg hEq
  let χ:=fun p:Fin 2→ℤ=>mFourier (-p) z
  exact actualReferenceFiber_inverse_dual_energy n hn lam t hlam ht χ (f z) (g z)
    (actualReferenceSpectrum_covariant n hn inv (actualReferenceVecL2 inv) z)
    (fun p=>mFourier_point_norm (-p) z) hg.1 hg.2 hEq

#print axioms actualReferencePhysicalDualEnergy
end
end ASEPTwoPin
