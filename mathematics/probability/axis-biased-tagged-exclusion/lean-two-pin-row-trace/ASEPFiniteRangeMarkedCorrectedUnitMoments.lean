import ASEPGenericUnitMomentDominance
import ASEPFiniteRangeMarkedWeightedCompletedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    asepFiniteRangeMarkedNaturalMartingaleProperty D (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      (asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have H:asepFiniteRangeMarkedNaturalMartingaleProperty D μ (asepFiniteRangeMarkedWeightedRawMartingale D p k):=by
    apply asepFiniteRangeMarkedNaturalMartingaleFiniteSum
    intro i _
    exact asepFiniteRangeMarkedNaturalMartingaleScale D μ _ (asepFiniteRangeMarkedCompensatedCountMartingale D ρ hρ hρ1 p hp i) _
  exact asepFiniteRangeMarkedNaturalMartingaleAdd D μ _ _ H (asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hg)

def asepFiniteRangeMarkedCorrectedUnitMomentConst (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  let A:ℝ:=(∑i:{z:Site // z∈D},|k i| *(1+p i))+2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+
    ‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖
  16*(1+A^4)*(256*Real.exp (∑i∈D,p i)+1)

theorem asepFiniteRangeMarkedCorrectedUnitMoments (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (s t:NNReal) (hst:s≤t) (hunit:t-s≤1) (r:ℕ) (hr:r≤4):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=fun a=>asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g t a-asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g s a
    Integrable (fun a=>|X a|^r) μ∧(∫a,|X a|^r ∂μ)≤asepFiniteRangeMarkedCorrectedUnitMomentConst D ρ p k V g:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
  let X:=fun a=>M t a-M s a
  let Z:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>(asepFiniteRangeMarkedTotalIncrement D a s t:ℝ)
  let A:ℝ:=(∑i:{z:Site // z∈D},|k i| *(1+p i))+2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+
    ‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖
  have hA:0≤A:=by unfold A; exact add_nonneg (add_nonneg (Finset.sum_nonneg fun i _=>mul_nonneg (abs_nonneg _) (by linarith [hp i])) (by positivity)) (norm_nonneg _)
  have hM:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty D ρ hρ hρ1 p hp hpos k V g hg
  have hX:AEStronglyMeasurable X μ:=((hM.2.1 t).sub (hM.2.1 s)).aestronglyMeasurable
  have hZ:=asepFiniteRangeMarkedTotalIncrementFourthIntegrable D ρ hρ hρ1 p hp s t hst
  have hZ0:∀ᵐa∂μ,0≤Z a:=Eventually.of_forall fun a=>by unfold Z;positivity
  have hb:∀ᵐa∂μ,|X a|≤A*(Z a+1):=by
    filter_upwards [asepFiniteRangeMarkedWeightedCorrectedUnitIncrementBound D ρ hρ hρ1 p hp hpos k V g s t hst hunit] with a ha
    change |X a|≤_
    apply ha.trans
    have hz:0≤Z a:=by unfold Z;positivity
    unfold A
    change (∑i:{z:Site // z∈D},|k i| *(1+p i))*(Z a+1)+2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+
      ‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖≤_
    nlinarith [mul_nonneg hz (norm_nonneg (asepFiniteRangeMarkedEnvCylinder D ρ V g)),
      mul_nonneg hz (norm_nonneg (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)))]
  have H:=asepFiniteRangeMarkedTotalIncrementFourthMeanBound D ρ hρ hρ1 p hp s t hst
  have HH:(∫a,Z a^4 ∂μ)≤256*Real.exp (∑i∈D,p i):=H.trans (by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    have hh:((t:ℝ)-(s:ℝ))≤1:=by rw [←NNReal.coe_sub hst];exact_mod_cast hunit
    simpa using mul_le_mul_of_nonneg_left hh (Finset.sum_nonneg fun i _=>hp i))
  exact asepGenericUniformMomentDominance μ X Z hX hZ hZ0 A _ hA hb HH r hr

#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderMartingaleProperty
#print axioms asepFiniteRangeMarkedCorrectedUnitMoments
end
end ASEPTwoPin
