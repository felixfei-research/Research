import ASEPActualPalmCutPhysicalRaisingForm
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDriftAxisCharacter (j:Fin 2) (z:UnitTorus2):
    mFourier (Pi.single j (1:ℤ)) z-mFourier (-(Pi.single j (1:ℤ))) z=
      2*Complex.I*(Real.sin (actualPrincipalCoord (z j)):ℂ):=by
  rw [mFourier_neg,mFourier_single,(actualDegreeOneCharacterParts (z j)).1]
  simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

def actualFreeOrdinaryAxisSkew (n:ℕ) (j:Fin 2) (u:FreeTupleSequence n):FreeTupleSequence n:=
  freeTupleShift (freeDiagonalIndex (Pi.single j 1)) u-freeTupleShift (freeDiagonalIndex (-(Pi.single j 1))) u

def actualFreeMergedOrdinaryDrift (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:FreeTupleSequence n):FreeTupleSequence n:=
  ∑j:Fin 2,((ρ*v j/2:ℝ):ℂ) • actualFreeOrdinaryAxisSkew n j u

theorem actualFreeOrdinaryAxisSkewSpectrum (n:ℕ) (j:Fin 2) (u:FreeTupleSequence n):
    (freeTupleSpectrum (actualFreeOrdinaryAxisSkew n j u):FreeTupleTorus n→ℂ)=ᵐ[volume]
      fun z=>2*Complex.I*(Real.sin (actualPrincipalCoord (freeTotalMomentum z j)):ℂ)*freeTupleSpectrum u z:=by
  let a:Fin 2→ℤ:=Pi.single j (1:ℤ)
  let U:=freeTupleShift (freeDiagonalIndex a) u
  let V:=freeTupleShift (freeDiagonalIndex (-a)) u
  have he:freeTupleSpectrum (actualFreeOrdinaryAxisSkew n j u)=freeTupleSpectrum U-freeTupleSpectrum V:=by
    unfold actualFreeOrdinaryAxisSkew U V freeTupleSpectrum a
    rw [map_sub]
  rw [he]
  filter_upwards [freeTupleDiagonalFourier a u,freeTupleDiagonalFourier (-a) u,Lp.coeFn_sub (freeTupleSpectrum U) (freeTupleSpectrum V)] with z hu hv hh
  change freeTupleSpectrum U z=mFourier a (freeTotalMomentum z)*freeTupleSpectrum u z at hu
  change freeTupleSpectrum V z=mFourier (-a) (freeTotalMomentum z)*freeTupleSpectrum u z at hv
  rw [hh]
  change freeTupleSpectrum U z-freeTupleSpectrum V z=_
  rw [hu,hv,←sub_mul,actualDriftAxisCharacter]

theorem actualFreeMergedOrdinaryDriftSpectrum (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:FreeTupleSequence n):
    freeTupleSpectrum (actualFreeMergedOrdinaryDrift n ρ v u)=parentDriftLp n ρ v (freeTupleSpectrum u):=by
  unfold actualFreeMergedOrdinaryDrift
  rw [Fin.sum_univ_two]
  have he:freeTupleSpectrum (((ρ*v 0/2:ℝ):ℂ) • actualFreeOrdinaryAxisSkew n 0 u+
      ((ρ*v 1/2:ℝ):ℂ) • actualFreeOrdinaryAxisSkew n 1 u)=
    ((ρ*v 0/2:ℝ):ℂ) • freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 0 u)+
      ((ρ*v 1/2:ℝ):ℂ) • freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 1 u):=by unfold freeTupleSpectrum;rw [map_add,map_smul,map_smul]
  rw [he]
  apply Lp.ext
  filter_upwards [actualFreeOrdinaryAxisSkewSpectrum n 0 u,actualFreeOrdinaryAxisSkewSpectrum n 1 u,
    parentDriftLp_ae n ρ v (freeTupleSpectrum u),
    Lp.coeFn_add (((ρ*v 0/2:ℝ):ℂ) • freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 0 u)) (((ρ*v 1/2:ℝ):ℂ) • freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 1 u)),
    Lp.coeFn_smul ((ρ*v 0/2:ℝ):ℂ) (freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 0 u)),
    Lp.coeFn_smul ((ρ*v 1/2:ℝ):ℂ) (freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 1 u))] with z h0 h1 hD hadd hs0 hs1
  rw [hadd]
  change (((ρ*v 0/2:ℝ):ℂ) • freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 0 u)) z+(((ρ*v 1/2:ℝ):ℂ) • freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 1 u)) z=_
  rw [hs0,hs1]
  change ((ρ*v 0/2:ℝ):ℂ)*freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 0 u) z+((ρ*v 1/2:ℝ):ℂ)*freeTupleSpectrum (actualFreeOrdinaryAxisSkew n 1 u) z=_
  rw [h0,h1,hD]
  unfold parentDriftMultiplier
  rw [Fin.sum_univ_two]
  push_cast
  ring

#print axioms actualFreeOrdinaryAxisSkewSpectrum
#print axioms actualFreeMergedOrdinaryDriftSpectrum
end
end ASEPTwoPin
