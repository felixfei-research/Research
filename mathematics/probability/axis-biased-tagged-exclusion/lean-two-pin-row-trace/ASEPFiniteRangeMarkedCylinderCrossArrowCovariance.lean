import ASEPFiniteRangeMarkedRawAxisL2ArrowCovariance
import ASEPFiniteRangeMarkedPhysicalMartingaleLimitDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCylinderCrossArrowCovariance (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD0 p hp hpos
    let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg
    let r:=asepFiniteRangeMarkedCylinderGraphVector D ρ p W h hh
    inner ℝ (asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T)
      (asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos W h T)=
      (T:ℝ)*(inner ℂ (G q) (G r)).re:=by
  intro G q r
  let X:=asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T
  let Y:=asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos W h T
  let u:=G q
  let v:=G r
  have hu:‖X‖^2=(T:ℝ)*‖u‖^2:=asepFiniteRangeMarkedCylinderL2ArrowNorm D hD0 ρ hρ hρ1 p hp hpos V g hg hRg T
  have hv:‖Y‖^2=(T:ℝ)*‖v‖^2:=asepFiniteRangeMarkedCylinderL2ArrowNorm D hD0 ρ hρ hρ1 p hp hpos W h hh hRh T
  have hD:‖X-Y‖^2=2*(T:ℝ)*actualPalmGraphEnergy (q.1-r.1):=asepFiniteRangeMarkedCylinderMartingaleL2Distance D hD0 ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T
  have hA:‖u-v‖^2=2*actualPalmGraphEnergy (q.1-r.1):=by
    unfold u v
    rw [←map_sub]
    exact asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD0 p hp hpos _ (q-r).2
  rw [norm_sub_sq_real] at hD
  rw [norm_sub_sq (𝕜:=ℂ)] at hA
  change inner ℝ X Y=(T:ℝ)*(inner ℂ u v).re
  change ‖u‖^2-2*(inner ℂ u v).re+‖v‖^2=2*actualPalmGraphEnergy (q.1-r.1) at hA
  have HH:=congrArg (fun z:ℝ=>(T:ℝ)*z) hA
  dsimp only at HH
  linarith only [hu,hv,hD,HH]

#print axioms asepFiniteRangeMarkedCylinderCrossArrowCovariance
end
end ASEPTwoPin
