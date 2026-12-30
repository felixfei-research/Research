import ASEP1DAmbientShiftGlobalZero
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualAmbientStationaryPair_cylinder (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (s r t:NNReal) (G:(ℤ→Bool)→ℝ) (hGM:Measurable G) (K:ℝ) (hK:0≤K) (hG:∀η,|G η|≤K)
    (n:ℕ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport (ambientRadius L n) F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    (∫a,G (actualAmbientOrderEnvAdapted S s a)*F (actualAmbientOrderEnvAdapted S (s+t) a) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫a,G (actualAmbientOrderEnvAdapted S r a)*F (actualAmbientOrderEnvAdapted S (r+t) a) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let g:=fun a=>G (actualAmbientOrderEnvAdapted S s a)
  let h:=fun a=>G (actualAmbientOrderEnvAdapted S r a)
  have hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g:=(hGM.comp (actualAmbientOrderEnvAdapted_measurable S s)).stronglyMeasurable
  have hh:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) r) h:=(hGM.comp (actualAmbientOrderEnvAdapted_measurable S r)).stronglyMeasurable
  have h0:∀m:ℕ,∀H:(ℤ→Bool)→ℝ,orderPhysicalSupport (ambientRadius L m) H→Measurable H→∀E:ℝ,(∀η,|H η|≤E)→ambientShiftDifference S ρ hρ hρ1 p hp s r g h H 0=0:=by
    intro m H hs hHM E hHE
    unfold ambientShiftDifference ambientWeightedMean
    simp only [add_zero]
    change (∫a,(G (actualAmbientOrderEnvAdapted S s a)*H (actualAmbientOrderEnvAdapted S s a)) ∂μ)-(∫a,(G (actualAmbientOrderEnvAdapted S r a)*H (actualAmbientOrderEnvAdapted S r a)) ∂μ)=0
    have hsm:Measurable (actualAmbientOrderEnvAdapted S s):=(actualAmbientOrderEnvAdapted_measurable S s).mono (asepFiniteRangeMarkedNaturalPastLE _ s) le_rfl
    have hrm:Measurable (actualAmbientOrderEnvAdapted S r):=(actualAmbientOrderEnvAdapted_measurable S r).mono (asepFiniteRangeMarkedNaturalPastLE _ r) le_rfl
    have hGH:Measurable (fun η=>G η*H η):=hGM.mul hHM
    rw [←integral_map hsm.aemeasurable hGH.aestronglyMeasurable,←integral_map hrm.aemeasurable hGH.aestronglyMeasurable,
      actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos s,actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos r,sub_self]
  have H:=ambientShiftDifference_globalZero S hS ρ hρ hρ1 p hp hpos L hL hZ s r 0 t (zero_le _) g h hg hh K hK (fun a=>hG _) (fun a=>hG _) h0 n F hF hM C hC
  exact sub_eq_zero.mp H
#print axioms actualAmbientStationaryPair_cylinder
end
end ASEP1D
