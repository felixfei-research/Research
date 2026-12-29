import ASEPActualPalmBallisticReferenceRealIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualBallisticTestHomogeneous (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2) (B:Finset Site) (hB:B.card≠n):
    actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u B=0:=by
  unfold actualBallisticTestCloud
  rw [lp.coeFn_smul,Pi.smul_apply,actualPalmMergedSpatialHomogeneous n ρ v _ (fun B hB=>actualFixedCutoffLpHomogeneous n hn _ _ _ _ B hB) B hB,smul_zero]

set_option maxHeartbeats 1800000 in
theorem actualBallisticTestCloudGlobalExactPairing (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    let D:=actualPalmMergedOrdinaryDriftCloud ρ v u
    let inv:=actualReferenceResolventInverse n lam (t/2) hlam (by positivity) u
    let g:=fun z=>actualReferenceFiberOfSpectrum n hn inv (actualReferenceVecL2 inv) z
    let d:=actualReferenceFiberDrift ρ v
    let Ψ:=fun z=>w*|d z|^α
    (inner ℂ H ((lam:ℂ) • u)).re=0 ∧
      (inner ℂ H (-D)).re=∫ z:UnitTorus2,(d z)^2*(Ψ z)^2*actualReferenceFiberAuxEnergy n lam t (g z):=by
  intro H D inv g d Ψ
  have hH:∀ B,B.card≠n→H B=0:=actualBallisticTestHomogeneous n hn lam t w α ρ hlam ht hα v u
  have hs:=actualReferenceFiberScale n hn (lam:ℂ) u
  have hd:=actualReferenceFiberScale n hn (-1:ℂ) D
  have hp:=actualBallisticTestCloudExactPairing n hn lam t w α ρ hlam ht hα v u
  let U:GlobalCloudL2:=(lam:ℂ) • u
  let W:GlobalCloudL2:=-D
  let F:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn H (actualReferenceVecL2 H) z
  let G:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn U (actualReferenceVecL2 U) z
  let J:=fun z:UnitTorus2=>actualReferenceFiberOfSpectrum n hn W (actualReferenceVecL2 W) z
  change (inner ℂ H U).re=0 ∧ (inner ℂ H W).re=_
  constructor
  · rw [actualReferenceFiberMassInnerRealIntegral n hn H U hH]
    change (∫z:UnitTorus2,(actualReferenceFiberMassInner n (F z) (G z)).re)=0
    have he:(fun z:UnitTorus2=>(actualReferenceFiberMassInner n (F z) (G z)).re)=ᵐ[volume] fun _=>0:=by
      filter_upwards [hs,hp] with z hsz hpz
      have hg:G z=(fun B=>(lam:ℂ)*actualReferenceFiberOfSpectrum n hn u (actualReferenceVecL2 u) z B):=funext hsz
      change (actualReferenceFiberMassInner n (F z) (G z)).re=0
      rw [hg]
      exact hpz.1
    rw [integral_congr_ae he];simp
  · rw [actualReferenceFiberMassInnerRealIntegral n hn H W hH]
    change (∫z:UnitTorus2,(actualReferenceFiberMassInner n (F z) (J z)).re)=_
    apply integral_congr_ae
    filter_upwards [hd,hp] with z hdz hpz
    have hj:J z=(fun B=> -actualReferenceFiberOfSpectrum n hn D (actualReferenceVecL2 D) z B):=by
      funext B;simpa only [neg_one_smul,neg_one_mul] using hdz B
    change (actualReferenceFiberMassInner n (F z) (J z)).re=_
    rw [hj]
    exact hpz.2

#print axioms actualBallisticTestHomogeneous
#print axioms actualBallisticTestCloudGlobalExactPairing
end
end ASEPTwoPin
