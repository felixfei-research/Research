import ASEPActualPalmLocalCarreDuChamp
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

def actualPalmSupArrowDifference (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (a:ActualPalmArrowMark):actualPalmCylinderSupClosure:=
  actualPalmSupLocalObservable (actualPalmArrowUpdateSupport V a) (fun η=>F (actualPalmArrowUpdate a η)-F η)
    (fun η ξ h=>by
      change F (actualPalmArrowUpdate a η)-F η=F (actualPalmArrowUpdate a ξ)-F ξ
      have hu:F (actualPalmArrowUpdate a η)=F (actualPalmArrowUpdate a ξ):=actualPalmArrowUpdateSupportCorrect V a F hF η ξ h
      rw [hu,hF η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))])
    (2*M) (fun η=>(norm_sub_le _ _).trans (by linarith [hM (actualPalmArrowUpdate a η),hM η]))

theorem actualPalmFiniteArrowMarkBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmObservable) (η:Site→Bool) (i:Fin 4) (x:Site) (hx:x∈S i):
    p i*‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2≤
      (actualPalmFiniteLocalGenerator p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η).re-
      2*(star (F η)*actualPalmFiniteLocalGenerator p S F η).re:=by
  rw [actualPalmFiniteLocalCarreDuChamp]
  have h1:‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2≤
     ∑y∈S i,‖F (actualPalmArrowUpdate (i,some y) η)-F η‖^2:=
    Finset.single_le_sum (f:=fun y=>‖F (actualPalmArrowUpdate (i,some y) η)-F η‖^2) (fun _ _=>sq_nonneg _) hx
  have h2:=mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right (sq_nonneg ‖F (actualPalmArrowUpdate (i,none) η)-F η‖))) (hp i)
  exact h2.trans (Finset.single_le_sum (f:=fun j=>p j*((∑x∈S j,‖F (actualPalmArrowUpdate (j,some x) η)-F η‖^2)+‖F (actualPalmArrowUpdate (j,none) η)-F η‖^2)) (fun j _=>mul_nonneg (hp j) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))) (Finset.mem_univ i))

theorem actualPalmActualPhysicalArrowEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (i:Fin 4) (x:Site):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
    p i*‖actualPalmSupClosureL2Map ρ hρ hρ1 D‖^2≤
      -2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let g1:=actualPalmCylinderGenerator ρ p V g
  let V1:=actualPalmCylinderSupport V
  let hG1:=actualPalmCylinderGeneratorSupport ρ p V g hG
  let g2:=actualCylinderSquaredCoefficient ρ s V g
  let H:=actualPalmSupCylinderClosedVector ρ s V1 (actualPalmCylinderGenerator ρ p V g2)
  let Hpair:=actualPalmSupLocalPair V V1 F (actualCylinderEval ρ s V1 g1)
     (actualPalmCylinderEvalObservableSupport ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V1 g1) _ _
     (actualPalmCylinderUniformBoundEval ρ s V g) (actualPalmCylinderUniformBoundEval ρ s V1 g1)
  let D:=actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
  let K:=H-(2:ℂ) • Hpair-(p i:ℂ) • actualPalmSupNormSquare D
  let S:=fun j:Fin 4=>insert x (actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind j)))
  have hS:∀j,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind j))⊆S j:=fun j=>Finset.subset_insert _ _
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  have hK:∀η,0≤((K:ActualPalmBoundedObservable) η).re:=by
    intro η
    have he1:actualCylinderEval ρ s V1 g1 η=actualPalmFiniteLocalGenerator p S F η:=
      (congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g hG hS) η).symm
    have he2:actualCylinderEval ρ s V1 (actualPalmCylinderGenerator ρ p V g2) η=
      actualPalmFiniteLocalGenerator p S (fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) η:=by
      rw [←congrFun (actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S V g2 (actualCylinderSquaredSupport ρ s V g) hS) η]
      change actualPalmFiniteLocalGenerator p S (actualCylinderEval ρ s V g2) η=_
      rw [show actualCylinderEval ρ s V g2=(fun ζ=>((‖F ζ‖^2:ℝ):ℂ)) from funext (actualCylinderSquaredEval ρ s hs hχ V g)]
    change 0≤(actualCylinderEval ρ s V1 (actualPalmCylinderGenerator ρ p V g2) η-
      (2:ℂ)*(star (F η)*actualCylinderEval ρ s V1 g1 η)-
      (p i:ℂ)*((‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2:ℝ):ℂ)).re
    rw [he1,he2,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul]
    rw [show (2:ℂ)=((2:ℝ):ℂ) from by norm_num,Complex.re_ofReal_mul,Complex.ofReal_re]
    linarith [actualPalmFiniteArrowMarkBound p hp S F η i x (Finset.mem_insert_self _ _)]
  have h:=actualPalmSupMeanPositive ρ hρ hρ1 K hK
  have hmean:actualPalmSupMean ρ hρ hρ1 H=0:=by
    unfold H
    rw [actualPalmSupMeanCylinder ρ hρ hρ1 V1 _ (actualPalmCylinderGeneratorSupport ρ p V g2 (actualCylinderSquaredSupport ρ s V g))]
    exact actualPalmGeneratorEmptyCoeffZero ρ hρ hρ1 p V g2 (actualCylinderSquaredSupport ρ s V g)
  have hpair:actualPalmSupMean ρ hρ hρ1 Hpair=
    inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG):=
    actualPalmSupLocalPairInner ρ hρ hρ1 V V1 g g1 hG hG1
  unfold K at h
  rw [map_sub,map_sub,map_smul,map_smul,hmean,hpair] at h
  change 0≤(0-(2:ℂ)*_-(p i:ℂ)*actualPalmSupMean ρ hρ hρ1 (actualPalmSupNormSquare D)).re at h
  rw [Complex.sub_re,Complex.sub_re,Complex.zero_re,Complex.re_ofReal_mul,actualPalmSupMeanNormSquare] at h
  rw [show (2:ℂ)=((2:ℝ):ℂ) from by norm_num,Complex.re_ofReal_mul] at h
  change 0≤0-2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re-p i*‖actualPalmSupClosureL2Map ρ hρ hρ1 D‖^2 at h
  exact (sub_nonneg.mp h).trans_eq (by ring)

#print axioms actualPalmActualPhysicalArrowEnergy
end
end ASEPTwoPin
