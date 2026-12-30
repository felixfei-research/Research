import ASEP1DRankCorrectedUnitMoments
import ASEPFiniteRangeMarkedCorrectedIncrementBracket
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem rankCorrectedCylinder_incrementBracket (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ∃C:ℝ,0≤C∧∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀s t:NNReal,s≤t→
      let B:=markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF)
      0≤B t a-B s a∧B t a-B s a≤C*((t:ℝ)-(s:ℝ)):=by
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  obtain ⟨C,hC⟩:=G.2.2.1
  refine ⟨C,(abs_nonneg _).trans (hC default),?_⟩
  filter_upwards [actualRankCorrectedCylinderBracket_path S hS ρ hρ hρ1 p hp R L hR hL hZ F hF,markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G] with a ha hb
  intro s t hst
  dsimp only
  refine ⟨sub_nonneg.mpr (ha.2.2 hst),?_⟩
  rw [hb t,hb s]
  have H:=lineCylinderInterval_add true S G 0 s t a
  have he:lineCylinderInterval true S G 0 t a-lineCylinderInterval true S G 0 s a=lineCylinderInterval true S G s t a:=by linarith
  rw [he]
  have H2:=lineCylinderInterval_bound true S G C hC s t a
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst))] at H2
  exact (le_abs_self _).trans H2
theorem rankCorrectedCylinder_incrementCancellation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (s t:NNReal) (hst:s≤t) (A:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hA:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) A):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
    let B:=markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF)
    (∫a in A,(M t a-M s a)^2-(B t a-B s a)∂μ)=0:=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
  let B:=markedLineCylinderAdaptedIntegral S (rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF)
  have hM:=actualRankCorrectedCylinderMartingale_natural S hS ρ hρ hρ1 p hp hpos R F
  have hB:=actualRankCorrectedCylinderBracket_martingale S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF
  have hL2(u:NNReal):MemLp (M u) 2 μ:=actualRankCorrectedCylinderMartingale_memLp S hS ρ hρ hρ1 p hp hpos R F u
  have hI(u:NNReal):Integrable (B u) μ:=by
    have hM2:= (memLp_two_iff_integrable_sq (hL2 u).aestronglyMeasurable).mp (hL2 u)
    have H:=hM2.sub (hB.2.1 u)
    have he:(fun a=>M u a^2-(M u a^2-B u a))=B u:=by funext a;ring
    exact he ▸ H
  apply asepGenericMartingaleSquareIncrement (asepFiniteRangeMarkedNaturalPastLE _ s) μ (M s) (M t) (B s) (B t) (hL2 s) (hL2 t) (hI s) (hI t) (hM.1 s) _ _ A hA
  · intro C hC
    rw [integral_sub (hM.2.1 t).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s t hst C hC,sub_self]
  · intro C hC
    rw [integral_sub (hB.2.1 t).integrableOn (hB.2.1 s).integrableOn,hB.2.2 s t hst C hC,sub_self]
#print axioms rankCorrectedCylinder_incrementBracket
#print axioms rankCorrectedCylinder_incrementCancellation
end
end ASEP1D
