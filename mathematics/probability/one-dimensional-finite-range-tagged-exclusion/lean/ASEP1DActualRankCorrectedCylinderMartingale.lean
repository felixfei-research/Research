import ASEP1DMarkedLiftedDynkin
import ASEP1DLineCylinderInterval
import ASEP1DActualRankMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def actualRankCorrectedCylinderMartingale (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (R:ℤ) (F:LineCylinderSpace)
    (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  actualRankMartingale S p hp t a+asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) t a
theorem actualRankCorrectedCylinderMartingale_natural (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℤ) (F:LineCylinderSpace):
    asepFiniteRangeMarkedNaturalMartingaleProperty (embeddedSupport S) (pathLaw S ρ hρ hρ1 p hp) (actualRankCorrectedCylinderMartingale S ρ p hp R F):=by
  have hpos':0<∑z∈embeddedSupport S,embeddedRate p z:=by rw [embeddedSupport_total];exact hpos
  exact asepFiniteRangeMarkedNaturalMartingaleAdd _ _ _ _ (actualRankMartingale_natural S hS ρ hρ hρ1 p hp hpos)
    (asepFiniteRangeMarkedEnvCylinderMartingale _ ρ hρ hρ1 _ (embeddedRate_nonneg p hp) hpos' _ _ (lineCylinderCoeff_support ρ R F.1))
theorem actualRankCorrectedCylinderMartingale_memLp (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℤ) (F:LineCylinderSpace) (t:NNReal):
    MemLp (actualRankCorrectedCylinderMartingale S ρ p hp R F t) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  have hpos':0<∑z∈embeddedSupport S,embeddedRate p z:=by rw [embeddedSupport_total];exact hpos
  exact (actualRankMartingale_squareIntegrable S hS ρ hρ hρ1 p hp hpos t).add
    (asepFiniteRangeMarkedEnvMartingaleL2 _ ρ hρ hρ1 _ (embeddedRate_nonneg p hp) hpos' _ _ t)
def actualRankCorrectedEndpoint (S:Finset ℤ) (F:LineCylinderSpace) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  actualRankAdapted S t a+F.1 (lineObserved true S a t)
theorem actualRankCorrectedCylinderMartingale_incrementAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,
      actualRankCorrectedEndpoint S F t a-actualRankCorrectedEndpoint S F s a=
      (actualRankCorrectedCylinderMartingale S ρ p hp R F t a-actualRankCorrectedCylinderMartingale S ρ p hp R F s a)+
      actualRankDriftIntegral S p a s t+lineCylinderInterval true S (lineGeneratorLinear true S hS p hp L hL hZ F) s t a:=by
  filter_upwards [actualRankMartingale_exactAllAE S hS ρ hρ hρ1 p hp, actualRankAdapted_exactAllAE S hS ρ hρ hρ1 p hp,
    lineMarkedLiftedDynkin_allAE ρ hρ hρ1 S hS p hp hpos L R hL hR hZ F hF] with a hM hA hE
  intro s t
  let G:=lineGeneratorLinear true S hS p hp L hL hZ F
  unfold actualRankCorrectedEndpoint actualRankCorrectedCylinderMartingale
  rw [←hE t,←hE s,hA s,hA t,hM s,hM t]
  have H:=actualRankDriftIntegral_add S p hp a 0 s t
  have H2:=lineCylinderInterval_add true S G 0 s t a
  unfold lineDynkinIncrement at *
  simp only [zero_add]
  push_cast
  change _ = _ + actualRankDriftIntegral S p a s t+lineCylinderInterval true S G s t a
  change lineCylinderInterval true S G 0 s a+lineCylinderInterval true S G s t a=lineCylinderInterval true S G 0 t a at H2
  unfold G lineCylinderInterval at H2 ⊢
  simp only [NNReal.coe_zero] at H2
  linarith
#print axioms actualRankCorrectedCylinderMartingale_natural
#print axioms actualRankCorrectedCylinderMartingale_memLp
#print axioms actualRankCorrectedCylinderMartingale_incrementAE
end
end ASEP1D
