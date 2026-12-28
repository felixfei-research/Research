import ASEPActualDegreeOneResidualEquation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle

theorem actualDegreeOneCharacter (m:ℤ) (z:UnitAddCircle):
    fourier m z=Complex.exp ((m:ℂ)*(actualPrincipalCoord z:ℂ)*Complex.I):=by
  rw [←unitToMomentum_fourier m z,←actualPrincipalCoord_rep z,fourier_coe_apply]
  push_cast
  congr 1
  field_simp [Real.pi_ne_zero]

theorem actualDegreeOneCharacterParts (z:UnitAddCircle):
    fourier 1 z=(Real.cos (actualPrincipalCoord z):ℂ)+Complex.I*(Real.sin (actualPrincipalCoord z):ℂ) ∧
      fourier (-1) z=(Real.cos (actualPrincipalCoord z):ℂ)-Complex.I*(Real.sin (actualPrincipalCoord z):ℂ):=by
  constructor
  · rw [actualDegreeOneCharacter];simp only [Int.cast_one,one_mul]
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring
  · rw [actualDegreeOneCharacter]
    rw [show ((-1:ℤ):ℂ)*(actualPrincipalCoord z:ℂ)=-(actualPrincipalCoord z:ℂ) by norm_num]
    rw [Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    rw [←Complex.ofReal_cos,←Complex.ofReal_sin]
    ring

def actualDegreeOneUniformAxisSymbol (ρ p q:ℝ) (z:UnitAddCircle):ℂ:=
  (p:ℂ)*((1-(ρ:ℂ))*(fourier (-1) z-1)+(fourier 1 z-1))+
    (q:ℂ)*((1-(ρ:ℂ))*(fourier 1 z-1)+(fourier (-1) z-1))

theorem actualDegreeOneUniformAxisSymbolExact (ρ p q:ℝ) (z:UnitAddCircle):
    actualDegreeOneUniformAxisSymbol ρ p q z=
      -(((2-ρ)*(p+q)*(1-Real.cos (actualPrincipalCoord z)):ℝ):ℂ)+
      Complex.I*((ρ*(p-q)*Real.sin (actualPrincipalCoord z):ℝ):ℂ):=by
  obtain ⟨h1,h2⟩:=actualDegreeOneCharacterParts z
  unfold actualDegreeOneUniformAxisSymbol
  rw [h1,h2]
  push_cast
  ring

theorem actualPalmTaggedVelocityAxes (p:Fin 4→ℝ):
    actualPalmTaggedVelocity p 0=p 0-p 1 ∧ actualPalmTaggedVelocity p 1=p 2-p 3:=by
  have h00:actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind 0))=(1:ℤ):=by decide
  have h01:actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind 1))=(-1:ℤ):=by decide
  have h02:actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind 2))=(0:ℤ):=by decide
  have h03:actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind 3))=(0:ℤ):=by decide
  have h10:actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind 0))=(0:ℤ):=by decide
  have h11:actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind 1))=(0:ℤ):=by decide
  have h12:actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind 2))=(1:ℤ):=by decide
  have h13:actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind 3))=(-1:ℤ):=by decide
  constructor <;> unfold actualPalmTaggedVelocity <;> rw [Fin.sum_univ_four] <;> norm_num [h00,h01,h02,h03,h10,h11,h12,h13] <;> ring

theorem actualDegreeOneUniformSkewSymbol (ρ:ℝ) (p:Fin 4→ℝ) (z:UnitTorus2):
   actualDegreeOneUniformAxisSymbol ρ (p 0) (p 1) (z 0)+actualDegreeOneUniformAxisSymbol ρ (p 2) (p 3) (z 1)=
      -(((2-ρ)*((p 0+p 1)*(1-Real.cos (actualPrincipalCoord (z 0)))+(p 2+p 3)*(1-Real.cos (actualPrincipalCoord (z 1)))):ℝ):ℂ)+
      Complex.I*(actualReferenceFiberDrift ρ (actualPalmTaggedVelocity p) z:ℂ):=by
  obtain ⟨h0,h1⟩:=actualPalmTaggedVelocityAxes p
  rw [actualDegreeOneUniformAxisSymbolExact,actualDegreeOneUniformAxisSymbolExact]
  unfold actualReferenceFiberDrift
  rw [Fin.sum_univ_two,h0,h1]
  push_cast
  ring

#print axioms actualDegreeOneCharacterParts
#print axioms actualDegreeOneUniformAxisSymbolExact
#print axioms actualPalmTaggedVelocityAxes
#print axioms actualDegreeOneUniformSkewSymbol
end
end ASEPTwoPin
