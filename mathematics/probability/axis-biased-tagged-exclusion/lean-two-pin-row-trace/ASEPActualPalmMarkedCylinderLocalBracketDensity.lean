import ASEPActualPalmMarkedPhysicalFixedTimeApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCylinderBracketDensity (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℝ:=
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  ∑i:Fin 4,p i*((∑x∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)),
    ‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2)+‖F (actualPalmArrowUpdate (i,none) η)-F η‖^2)

theorem actualPalmMarkedCylinderBracketDensityNonnegative (ρ:ℝ) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    0≤actualPalmMarkedCylinderBracketDensity ρ p V g η:=by
  unfold actualPalmMarkedCylinderBracketDensity
  exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))

theorem actualPalmMarkedCylinderBracketDensityGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let L:=actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    let L2:=actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V (actualCylinderSquaredCoefficient ρ s V g))
    actualPalmMarkedCylinderBracketDensity ρ p V g η=(L2 η).re-2*(F η).re*(L η).re:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let S:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
  let g2:=actualCylinderSquaredCoefficient ρ s V g
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have he1:= (congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g hg (fun i=>Finset.Subset.rfl)) η).symm
  have he2:actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g2) η=
      actualPalmFiniteLocalGenerator p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η:=by
    rw [←congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g2 (actualCylinderSquaredSupport ρ s V g) (fun i=>Finset.Subset.rfl)) η]
    change actualPalmFiniteLocalGenerator p S (actualCylinderEval ρ s V g2) η=_
    rw [show actualCylinderEval ρ s V g2=(fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) from funext (actualCylinderSquaredEval ρ s hs hχ V g)]
  change actualPalmMarkedCylinderBracketDensity ρ p V g η= (actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g2) η).re-2*(F η).re*(actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) η).re
  rw [he1,he2]
  have H:=actualPalmFiniteLocalCarreDuChamp p S F η
  change (actualPalmFiniteLocalGenerator p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η).re-2*(star (F η)*actualPalmFiniteLocalGenerator p S F η).re=actualPalmMarkedCylinderBracketDensity ρ p V g η at H
  rw [←H]
  change _=(actualPalmFiniteLocalGenerator p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η).re-2*(F η).re*(actualPalmFiniteLocalGenerator p S F η).re
  simp [Complex.mul_re,show (F η).im=0 from hR η]
  ring

#print axioms actualPalmMarkedCylinderBracketDensityNonnegative
#print axioms actualPalmMarkedCylinderBracketDensityGenerator
end
end ASEPTwoPin
