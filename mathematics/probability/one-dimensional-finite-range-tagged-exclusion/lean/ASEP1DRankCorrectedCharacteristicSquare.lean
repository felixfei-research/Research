import ASEP1DRankCorrectedGaussianCharacteristic
import ASEPGenericTailShiftLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem rankCorrectedCylinder_gaussianCharacteristicSquare (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hmem:∀z:ℤ,(|z|=1∨|z|=2)→z∈S) (hlow:∀z:ℤ,(|z|=1∨|z|=2)→δ≤p z)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
    let c:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2
    Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M ((n^2:ℕ):NNReal) a-M 0 a)) ∂μ)
      atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  obtain ⟨b,hb,H⟩:=rankCorrectedCylinder_gaussianCharacteristic ρ hρ hρ1 S hS hsym p hp hpos R L hR hL hZ δ hδ hmem hlow F hF
  have he:=rankCorrectedArrowVector_normSq ρ hρ hρ1 S hS p hp L R (by omega) hR hZ F hF
  rw [he]
  exact asepNatShiftedLimit _ _ b H
theorem lineMarkedPhysicalLimitDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (j:LineJumpL2 ρ hρ hρ1 S) (F:ℕ→LineCylinderSpace) (R:ℕ→ℤ)
    (hR:∀n,0≤R n∧orderPhysicalSupport (R n) (F n).1)
    (hJ:Tendsto (fun n=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (T:NNReal) (E:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hE:MemLp E 2 (pathLaw S ρ hρ hρ1 p hp))
    (hLim:Tendsto (fun n=>lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ (F n) T) atTop (𝓝 (hE.toLp E))) (n:ℕ):
    (∫a,(E a-asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow (R n)) (lineCylinderCoeff ρ (R n) (F n).1) T a)^2∂pathLaw S ρ hρ hρ1 p hp)=
      (T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n)-j‖^2:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow (R n)
  let g:=lineCylinderCoeff ρ (R n) (F n).1
  let C:=asepFiniteRangeMarkedEnvMartingale D ρ q V g T
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hCI:MemLp C 2 μ:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 q hq hqp V g T
  have he:=lineMarkedLiftedDynkin_L2 ρ hρ hρ1 S hS p hp hpos L (R n) hL (hR n).1 hZ (F n) (hR n).2 T
  have HD:=lineMarkedDynkin_limitDistance ρ hρ hρ1 S hS p hp hpos L hL hZ j F hJ T (hE.toLp E) hLim n
  rw [he] at HD
  change (∫a,(E-C) a^2∂μ)=_
  rw [←actualPalmRealLpSquareIntegral μ _ (hE.sub hCI),MemLp.toLp_sub,norm_sub_rev]
  let c:LinePathL2 S ρ hρ hρ1 p hp:=asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 q hq hqp V g T
  change ‖c-hE.toLp E‖^2=_
  change ‖c-hE.toLp E‖=_ at HD
  rw [HD,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
#print axioms rankCorrectedCylinder_gaussianCharacteristicSquare
#print axioms lineMarkedPhysicalLimitDistance
end
end ASEP1D
