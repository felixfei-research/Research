import ASEPActualPalmMarkedCorrectedDensityYoung
import ASEPActualPalmMarkedWeightedCorrectedCylinderDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedWeightedCorrectedDensitySameSupport (ρ:ℝ) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (k:Fin 4→ℝ)
    (V:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V h η).im=0)
    (η:Site→Bool) (e:ℝ) (he:0<e):
    |actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η-actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V h η| ≤
      e*(actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g η+actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V h η)+
      e⁻¹*actualPalmMarkedCylinderBracketDensity ρ p V (fun B=>g B-h B) η:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let H:=actualCylinderEval ρ s V h
  let K:=actualCylinderEval ρ s V (fun B=>g B-h B)
  have hK (ζ:Site→Bool):K ζ=F ζ-H ζ:=actualCylinderEvalSub ρ s V g h ζ
  let a:= fun i:Fin 4=>fun x:Option Site=>(F (actualPalmArrowUpdate (i,x) η)-F η).re
  let b:= fun i:Fin 4=>fun x:Option Site=>(H (actualPalmArrowUpdate (i,x) η)-H η).re
  have hg1 (i:Fin 4) (x:Option Site):‖F (actualPalmArrowUpdate (i,x) η)-F η‖^2=(a i x)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_im,hg,hg,sub_self];unfold a;ring
  have hh1 (i:Fin 4) (x:Option Site):‖H (actualPalmArrowUpdate (i,x) η)-H η‖^2=(b i x)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_im,hh,hh,sub_self];unfold b;ring
  have hk1 (i:Fin 4) (x:Option Site):‖K (actualPalmArrowUpdate (i,x) η)-K η‖^2=(a i x-b i x)^2:=by
    rw [Complex.sq_norm,Complex.normSq_apply,hK,hK]
    have hFi (ζ:Site→Bool):(F ζ).im=0:=hg ζ
    have hHi (ζ:Site→Bool):(H ζ).im=0:=hh ζ
    simp only [Complex.sub_im,hFi,hHi,sub_self,mul_zero,add_zero,Complex.sub_re]
    unfold a b
    simp only [Complex.sub_re]
    ring
  let S:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
  let w:=fun i:Fin 4=>if actualPalmArrowGate (i,none) η=true then k i else 0
  change |(∑i:Fin 4,p i*((∑x∈S i,‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2)+(a i none+w i)^2))-
    (∑i:Fin 4,p i*((∑x∈S i,‖H (actualPalmArrowUpdate (i,some x) η)-H η‖^2)+(b i none+w i)^2))|≤
    e*((∑i:Fin 4,p i*((∑x∈S i,‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2)+(a i none+w i)^2))+
    (∑i:Fin 4,p i*((∑x∈S i,‖H (actualPalmArrowUpdate (i,some x) η)-H η‖^2)+(b i none+w i)^2)))+
    e⁻¹*(∑i:Fin 4,p i*((∑x∈S i,‖K (actualPalmArrowUpdate (i,some x) η)-K η‖^2)+‖K (actualPalmArrowUpdate (i,none) η)-K η‖^2))
  simp_rw [hg1,hh1,hk1,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_sub,abs_mul,abs_of_nonneg (hp i)]
  have Hbulk:(∑x∈S i,|(a i (some x))^2-(b i (some x))^2|)≤
      e*((∑x∈S i,(a i (some x))^2)+(∑x∈S i,(b i (some x))^2))+e⁻¹*(∑x∈S i,(a i (some x)-b i (some x))^2):=by
    simp_rw [←Finset.sum_add_distrib,Finset.mul_sum]
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _=>actualPalmMarkedRealSquareYoung (a i (some x)) (b i (some x)) e he
  have Htag:=actualPalmMarkedRealSquareYoung (a i none+w i) (b i none+w i) e he
  rw [show a i none+w i-(b i none+w i)=a i none-b i none by ring] at Htag
  have Htot: |((∑x∈S i,(a i (some x))^2)+(a i none+w i)^2)-((∑x∈S i,(b i (some x))^2)+(b i none+w i)^2)|≤
    (∑x∈S i,|(a i (some x))^2-(b i (some x))^2|)+|(a i none+w i)^2-(b i none+w i)^2|:=by
    rw [show ((∑x∈S i,(a i (some x))^2)+(a i none+w i)^2)-((∑x∈S i,(b i (some x))^2)+(b i none+w i)^2)=
      (∑x∈S i,((a i (some x))^2-(b i (some x))^2))+((a i none+w i)^2-(b i none+w i)^2) by rw [Finset.sum_sub_distrib];ring]
    exact (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
  have htot:=mul_le_mul_of_nonneg_left (Htot.trans (add_le_add Hbulk Htag)) (hp i)
  convert htot using 1 <;> ring
#print axioms actualPalmMarkedWeightedCorrectedDensitySameSupport
end
end ASEPTwoPin
