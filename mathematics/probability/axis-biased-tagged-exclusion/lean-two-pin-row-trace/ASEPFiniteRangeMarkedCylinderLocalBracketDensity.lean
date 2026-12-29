import ASEPFiniteRangeMarkedTaggedKVActualMartingalePath
import ASEPActualPalmMarkedCylinderLocalBracketDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedCylinderBracketDensity (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℝ:=
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  ∑i∈D,p i*((∑x∈actualPalmBulkAffectedSites V i,
    ‖F (asepFiniteRangeArrowUpdate (i,some x) η)-F η‖^2)+‖F (asepFiniteRangeArrowUpdate (i,none) η)-F η‖^2)

theorem asepFiniteRangeMarkedCylinderBracketDensityNonnegative (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    0≤asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η:=by
  unfold asepFiniteRangeMarkedCylinderBracketDensity
  exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))

theorem asepFiniteRangeMarkedCylinderBracketDensityGenerator (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let L:=actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    let L2:=actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V (actualCylinderSquaredCoefficient ρ s V g))
    asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η=(L2 η).re-2*(F η).re*(L η).re:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let S:=fun i:Site=>actualPalmBulkAffectedSites V i
  let g2:=actualCylinderSquaredCoefficient ρ s V g
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have he1:= (congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S V g hg (fun i _=>Finset.Subset.rfl)) η).symm
  have he2:actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g2) η=
      asepFiniteRangeFiniteLocalGenerator D p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η:=by
    rw [←congrFun (asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S V g2 (actualCylinderSquaredSupport ρ s V g) (fun i _=>Finset.Subset.rfl)) η]
    change asepFiniteRangeFiniteLocalGenerator D p S (actualCylinderEval ρ s V g2) η=_
    rw [show actualCylinderEval ρ s V g2=(fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) from funext (actualCylinderSquaredEval ρ s hs hχ V g)]
  change asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η= (actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g2) η).re-2*(F η).re*(actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g) η).re
  rw [he1,he2]
  have H:=asepFiniteRangeFiniteLocalCarreDuChamp D p S F η
  change (asepFiniteRangeFiniteLocalGenerator D p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η).re-2*(star (F η)*asepFiniteRangeFiniteLocalGenerator D p S F η).re=asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η at H
  rw [←H]
  change _=(asepFiniteRangeFiniteLocalGenerator D p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η).re-2*(F η).re*(asepFiniteRangeFiniteLocalGenerator D p S F η).re
  simp [Complex.mul_re,show (F η).im=0 from hR η]
  ring

#print axioms asepFiniteRangeMarkedCylinderBracketDensityNonnegative
#print axioms asepFiniteRangeMarkedCylinderBracketDensityGenerator
end
end ASEPTwoPin
