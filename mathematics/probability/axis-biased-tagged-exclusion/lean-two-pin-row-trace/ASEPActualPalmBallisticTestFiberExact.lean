import ASEPActualPalmNonStripRaisingGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReferenceFiber_inverse_dual_complex (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (χ:(Fin 2→ℤ)→ℂ) (f g:Finset Site→ℂ) (hg:actualFiberCovariant χ g) (hχ:∀p,‖χ p‖=1)
    (hgM:actualFiberMass n g≠⊤) (hgE:actualFiberEnergy n g≠⊤)
    (he:∀ B:Finset Site,B.card=n→f B=(lam:ℂ)*g B+((t/2:ℝ):ℂ)*actualReferenceQ0 n g B):
    actualReferenceFiberMassInner n g f=(actualReferenceFiberAuxEnergy n lam t g:ℂ):=by
  let G:=actualReferenceFiberPacked n lam (t/2) g hgM hgE
  have hGG:inner ℂ G G=actualReferenceFiberMassInner n g f:=by
    rw [actualReferenceFiberPackedInner_eq n hn lam (t/2) hlam.le (by positivity) χ g g hg hg hχ hgM hgE hgM hgE]
    exact actualReferenceFiberResolventInner_eq n hn lam (t/2) χ g g f hg hχ hgM hgM hgE he
  rw [←hGG,inner_self_eq_norm_sq_to_K]
  change (((‖G‖:ℝ):ℂ)^2)=_
  rw [←Complex.ofReal_pow]
  congr 1
  unfold actualReferenceFiberAuxEnergy G
  rw [actualReferenceFiberPackedNorm_sq n lam (t/2) hlam.le (by positivity)]
  ring

theorem actualReferencePhysicalDualComplex (n:ℕ) (hn:0<n) (lam t:ℝ) (hlam:0<lam) (ht:1≤t)
    (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    ∀ᵐ z:UnitTorus2 ∂volume,actualReferenceFiberMassInner n (g z) (f z)=
      (actualReferenceFiberAuxEnergy n lam t (g z):ℂ):=by
  intro inv f g
  have he:=actualReferenceInverse_fiber_equation n hn lam (t/2) hlam (by positivity) u
  filter_upwards [actualReferenceSpectrum_finite n hn inv,he] with z hg hEq
  exact actualReferenceFiber_inverse_dual_complex n hn lam t hlam ht _ (f z) (g z)
    (actualReferenceSpectrum_covariant n hn inv (actualReferenceVecL2 inv) z)
    (fun p=>mFourier_point_norm (-p) z) hg.1 hg.2 hEq

theorem actualReferenceFiberMassInnerScales (n:ℕ) (a b:ℂ) (f g:Finset Site→ℂ):
    actualReferenceFiberMassInner n (fun B=>a*f B) (fun B=>b*g B)=star a*b*actualReferenceFiberMassInner n f g:=by
  unfold actualReferenceFiberMassInner
  rw [←tsum_mul_left]
  apply tsum_congr;intro A
  simp only [star_mul]
  ring

theorem actualPhysicalBallisticFiberTestExact (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ)
    (hlam:0<lam) (ht:1≤t) (v:Fin 2→ℝ) (u:FiberPairLp):
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let f:=fun z=>actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    let H:=fun z B=> -Complex.I*((d z*(Ψ z)^2:ℝ):ℂ)*g z B
    ∀ᵐ z:UnitTorus2 ∂volume,
      (actualReferenceFiberMassInner n (H z) (fun B=>(lam:ℂ)*f z B)).re=0 ∧
      (actualReferenceFiberMassInner n (H z) (fun B=> -Complex.I*(d z:ℂ)*f z B)).re=
        ((d z)^2*(Ψ z)^2)*actualReferenceFiberAuxEnergy n lam t (g z):=by
  intro inv f g d Ψ H
  filter_upwards [actualReferencePhysicalDualComplex n hn lam t hlam ht u] with z hz
  unfold H
  rw [actualReferenceFiberMassInnerScales,actualReferenceFiberMassInnerScales,hz]
  let k:ℝ:=d z*(Ψ z)^2
  let e:ℝ:=actualReferenceFiberAuxEnergy n lam t (g z)
  change (star (-Complex.I*(k:ℂ))*(lam:ℂ)*(e:ℂ)).re=0 ∧
    (star (-Complex.I*(k:ℂ))*(-Complex.I*(d z:ℂ))*(e:ℂ)).re=(d z)^2*(Ψ z)^2*e
  constructor
  · simp [Complex.mul_re,Complex.mul_im]
  · simp [Complex.mul_re,Complex.mul_im]
    unfold k
    ring_nf <;> simp

#print axioms actualReferenceFiber_inverse_dual_complex
#print axioms actualReferencePhysicalDualComplex
#print axioms actualPhysicalBallisticFiberTestExact
end
end ASEPTwoPin
