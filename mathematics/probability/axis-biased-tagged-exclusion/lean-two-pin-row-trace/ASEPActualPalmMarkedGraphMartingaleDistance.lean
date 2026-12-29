import ASEPActualPalmMarkedCylinderMartingaleSub
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedCylinderMartingaleDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W h hh,actualPalmCylinderGeneratorLp ρ p W h hh)
    (∫a,(actualPalmMarkedEnvMartingale ρ p V g T a-actualPalmMarkedEnvMartingale ρ p W h T a)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=2*(T:ℝ)*actualPalmGraphEnergy (q-r):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let d:=fun B:Finset Site=>g B-h B
  have hd:=actualPalmCylinderUnionSubSupport V W g h hg hh
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V∪W) d η).im=0:=by
    intro η
    change (actualCylinderEval ρ _ (V∪W) (fun B=>g B-h B) η).im=0
    rw [congrFun (actualPalmCylinderUnionSubEval ρ _ V W g h hg hh) η,Pi.sub_apply,Complex.sub_im,hRg,hRh,sub_self]
  have he:(fun a=>(actualPalmMarkedEnvMartingale ρ p V g T a-actualPalmMarkedEnvMartingale ρ p W h T a)^2)=ᶠ[ae μ]
      (fun a=>(actualPalmMarkedEnvMartingale ρ p (V∪W) d T a)^2):=by
    filter_upwards [actualPalmMarkedEnvMartingaleUnionSubAE ρ hρ hρ1 p hp hpos V W g h hg hh] with a ha
    rw [ha T]
  rw [integral_congr_ae he,actualPalmMarkedEnvMartingaleExactEnergy ρ hρ hρ1 p hp hpos _ d hd hReal T]
  unfold d at *
  rw [actualPalmCylinderUnionSubLp V W g h hg hh,actualPalmCylinderUnionSubGeneratorLp ρ hρ hρ1 p V W g h hg hh]
  unfold actualPalmGraphEnergy
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

#print axioms actualPalmMarkedCylinderMartingaleDistance
end
end ASEPTwoPin
