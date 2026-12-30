import ASEP1DAmbientWeightedShiftDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def ambientShiftDifference (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s r:NNReal) (g h:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (F:(ℤ→Bool)→ℝ) (t:NNReal):ℝ:=
  ambientWeightedMean S ρ hρ hρ1 p hp g F (s+t)-ambientWeightedMean S ρ hρ hρ1 p hp h F (r+t)
theorem ambientShiftDifference_measurable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s r:NNReal) (g h:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (hg:Measurable g) (hh:Measurable h) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (ambientShiftDifference S ρ hρ hρ1 p hp s r g h F):=by
  unfold ambientShiftDifference
  exact ((ambientWeightedMean_measurable S ρ hρ hρ1 p hp g hg F hF).comp (measurable_const.add measurable_id)).sub
    ((ambientWeightedMean_measurable S ρ hρ hρ1 p hp h hh F hF).comp (measurable_const.add measurable_id))
theorem ambientShiftDifference_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s r:NNReal) (g h:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ) (K:ℝ) (hK:0≤K)
    (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (t:NNReal):
    |ambientShiftDifference S ρ hρ hρ1 p hp s r g h F t|≤2*K*C:=by
  unfold ambientShiftDifference
  exact (abs_sub _ _).trans (by linarith [ambientWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK F C hC (s+t),ambientWeightedMean_bound S ρ hρ hρ1 p hp h K hK hhK F C hC (r+t)])
theorem ambientShiftDifference_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s r a b:NNReal) (hab:a≤b) (g h:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g)
    (hh:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) r) h)
    (K:ℝ) (hK:0≤K) (hgK:∀a,|g a|≤K) (hhK:∀a,|h a|≤K):
    ambientShiftDifference S ρ hρ hρ1 p hp s r g h F b-ambientShiftDifference S ρ hρ hρ1 p hp s r g h F a=
      ∫v in (a:ℝ)..(b:ℝ),ambientShiftDifference S ρ hρ hρ1 p hp s r g h (orderEnvGenerator S p R L F) v.toNNReal:=by
  let G:=orderEnvGenerator S p R L F
  let E:ℝ:=(∑z∈S,p z)*(2*((R+L:ℤ):ℝ)+1)*(2*C)
  have hGE:∀η,|G η|≤E:=orderEnvGenerator_bound S p hp R L hR hL F C hC
  have hGM:Measurable G:=orderEnvGenerator_measurable S p R L F hM
  have H1:=ambientWeightedMean_shiftDynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC s a b hab g hg K hK hgK
  have H2:=ambientWeightedMean_shiftDynkin S hS ρ hρ hρ1 p hp hpos R L hR hL hZ F hF hM C hC r a b hab h hh K hK hhK
  have hI1:=boundedTime_intervalIntegrable (fun t=>ambientWeightedMean S ρ hρ hρ1 p hp g G (s+t))
    ((ambientWeightedMean_measurable S ρ hρ hρ1 p hp g (hg.mono (asepFiniteRangeMarkedNaturalPastLE _ s)).measurable G hGM).comp (measurable_const.add measurable_id)) (K*E)
    (fun v=>ambientWeightedMean_bound S ρ hρ hρ1 p hp g K hK hgK G E hGE (s+v)) a b
  have hI2:=boundedTime_intervalIntegrable (fun t=>ambientWeightedMean S ρ hρ hρ1 p hp h G (r+t))
    ((ambientWeightedMean_measurable S ρ hρ hρ1 p hp h (hh.mono (asepFiniteRangeMarkedNaturalPastLE _ r)).measurable G hGM).comp (measurable_const.add measurable_id)) (K*E)
    (fun v=>ambientWeightedMean_bound S ρ hρ hρ1 p hp h K hK hhK G E hGE (r+v)) a b
  unfold ambientShiftDifference
  rw [intervalIntegral.integral_sub hI1 hI2]
  linarith
#print axioms ambientShiftDifference_measurable
#print axioms ambientShiftDifference_bound
#print axioms ambientShiftDifference_Dynkin
end
end ASEP1D
