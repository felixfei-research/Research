import ASEPFiniteRangeMarkedCylinderMartingaleSub
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeMarkedCylinderMartingaleDistance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W h hh,asepFiniteRangeCylinderGeneratorLp ρ D p W h hh)
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a-asepFiniteRangeMarkedEnvMartingale D ρ p W h T a)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=2*(T:ℝ)*actualPalmGraphEnergy (q-r):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let d:=fun B:Finset Site=>g B-h B
  have hd:=actualPalmCylinderUnionSubSupport V W g h hg hh
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V∪W) d η).im=0:=by
    intro η
    change (actualCylinderEval ρ _ (V∪W) (fun B=>g B-h B) η).im=0
    rw [congrFun (actualPalmCylinderUnionSubEval ρ _ V W g h hg hh) η,Pi.sub_apply,Complex.sub_im,hRg,hRh,sub_self]
  have he:(fun a=>(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a-asepFiniteRangeMarkedEnvMartingale D ρ p W h T a)^2)=ᶠ[ae μ]
      (fun a=>(asepFiniteRangeMarkedEnvMartingale D ρ p (V∪W) d T a)^2):=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleUnionSubAE D ρ hρ hρ1 p hp hpos V W g h hg hh] with a ha
    rw [ha T]
  rw [integral_congr_ae he,asepFiniteRangeMarkedEnvMartingaleExactEnergy D hD ρ hρ hρ1 p hp hpos _ d hd hReal T]
  unfold d at *
  rw [actualPalmCylinderUnionSubLp V W g h hg hh,asepFiniteRangeCylinderUnionSubGeneratorLp D ρ hρ hρ1 p V W g h hg hh]
  unfold actualPalmGraphEnergy
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

#print axioms asepFiniteRangeMarkedCylinderMartingaleDistance
end
end ASEPTwoPin
