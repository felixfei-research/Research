import ASEPActualCutoffTranslationCommutation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 800000

theorem actualDegreeBoundedCutoff_add (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeBoundedCutoff n p hp hb (fun B=>f B+g B) (actualL2_add f g hf hg)=
      (fun B=>actualDegreeBoundedCutoff n p hp hb f hf B+actualDegreeBoundedCutoff n p hp hb g hg B):=by
  have h:=actualDegreeBoundedCutoff_sub n p hp hb f (fun B=>(-1:ℂ)*g B) hf (actualL2_scale (-1) g hg)
  rw [actualDegreeBoundedCutoff_scale n p hp hb (-1) g hg] at h
  convert h using 1
  · congr 1;funext B;ring
  · funext B;ring

theorem actualForwardTaggedDecompose (g:Finset Site→ℂ):
    actualForwardTaggedDifference g=(fun X=>actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) (actualConveyorCloudDifference g) X+
      actualDiagonalCloudDifference (-(Pi.single (1:Fin 2) 1)) g X):=by
  funext X
  unfold actualForwardTaggedDifference actualForwardTaggedShift actualDiagonalCloudTranslate actualDiagonalCloudDifference actualConveyorCloudDifference
  have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  rw [neg_neg,←hp,←tyCloud_joint]
  ring

theorem actualReverseTaggedDecompose (g:Finset Site→ℂ):
    actualReverseTaggedDifference g=(fun X=>actualReverseConveyorCloudDifference (actualDiagonalCloudTranslate (Pi.single (1:Fin 2) 1) g) X+
      actualDiagonalCloudDifference (Pi.single (1:Fin 2) 1) g X):=by
  funext X
  unfold actualReverseTaggedDifference actualReverseTaggedShift actualDiagonalCloudTranslate actualDiagonalCloudDifference actualReverseConveyorCloudDifference
  have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  have ht (B:Finset Site):tyInvCloud B=jointShiftCloud (-(jointIndex 0 1)) B:=by
    rw [tyInvCloud_verticalShift]
    unfold jointShiftCloud
    change verticalShiftCloud (-1) B=verticalShiftCloud (-1) (horizontalShiftCloud 0 B)
    rw [horizontalShiftCloud_zero]
  rw [←hp,ht (predecessorCloud X)]
  ring

def actualConveyorDegreeCommutator (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (rev:Bool) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):Finset Site→ℂ:=
  fun B=>actualOrientedConveyorDifference rev (actualDegreeBoundedCutoff n p hp hb g hg) B-
    actualDegreeBoundedCutoff n p hp hb (actualOrientedConveyorDifference rev g) (actualOrientedConveyorDifference_l2 rev g hg) B

def actualTaggedDegreeCommutator (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (j:TaggedShiftKind) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):Finset Site→ℂ:=
  fun B=>actualTaggedDifference j (actualDegreeBoundedCutoff n p hp hb g hg) B-
    actualDegreeBoundedCutoff n p hp hb (actualTaggedDifference j g) (actualTaggedDifference_l2 j g hg) B

theorem actualTaggedHorizontalForwardCommutator (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualTaggedDegreeCommutator n p hp hb .horizontalForward g hg=0:=by
  unfold actualTaggedDegreeCommutator actualTaggedDifference
  rw [actualDegreeBoundedCutoffDiagonalDifference n p hp hb _ g hg]
  funext B;simp

theorem actualTaggedHorizontalReverseCommutator (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualTaggedDegreeCommutator n p hp hb .horizontalReverse g hg=0:=by
  unfold actualTaggedDegreeCommutator actualTaggedDifference
  rw [actualDegreeBoundedCutoffDiagonalDifference n p hp hb _ g hg]
  funext B;simp

theorem actualTaggedForwardCommutatorFormula (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualTaggedDegreeCommutator n p hp hb .verticalForward g hg=
      actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) (actualConveyorDegreeCommutator n p hp hb false g hg):=by
  let k:Fin 2→ℤ:= -(Pi.single (1:Fin 2) 1)
  let L:=actualDiagonalCloudTranslate k (actualConveyorCloudDifference g)
  let hL:=actualDiagonalCloudTranslate_l2 k _ (actualConveyorCloudDifference_l2 g hg)
  let D:=actualDiagonalCloudDifference k g
  let hD:=actualDiagonalCloudDifference_l2 k g hg
  let F:=actualDegreeBoundedCutoff n p hp hb
  have he:actualForwardTaggedDifference g=(fun X=>L X+D X):=actualForwardTaggedDecompose g
  have hf:F (actualForwardTaggedDifference g) (actualForwardTaggedDifference_l2 g hg)=F (fun X=>L X+D X) (actualL2_add _ _ hL hD):=by congr 1
  unfold actualTaggedDegreeCommutator actualTaggedDifference
  change (fun B=>actualForwardTaggedDifference (F g hg) B-F (actualForwardTaggedDifference g) (actualForwardTaggedDifference_l2 g hg) B)=_
  rw [hf,actualForwardTaggedDecompose,show F (fun X=>L X+D X) (actualL2_add _ _ hL hD)=(fun B=>F L hL B+F D hD B) from actualDegreeBoundedCutoff_add n p hp hb L D hL hD]
  have hF1:F L hL=actualDiagonalCloudTranslate k (F (actualConveyorCloudDifference g) (actualConveyorCloudDifference_l2 g hg)):=actualDegreeBoundedCutoffTranslate n p hp hb k _ _
  have hF2:F D hD=actualDiagonalCloudDifference k (F g hg):=actualDegreeBoundedCutoffDiagonalDifference n p hp hb k _ _
  rw [hF1,hF2]
  funext B
  unfold actualConveyorDegreeCommutator actualDiagonalCloudTranslate
  change _=actualOrientedConveyorDifference false (F g hg) (jointShiftCloud (-k) B)-F (actualOrientedConveyorDifference false g) (actualOrientedConveyorDifference_l2 false g hg) (jointShiftCloud (-k) B)
  change (actualConveyorCloudDifference (F g hg) (jointShiftCloud (-k) B)+actualDiagonalCloudDifference k (F g hg) B)-
    (F (actualConveyorCloudDifference g) (actualConveyorCloudDifference_l2 g hg) (jointShiftCloud (-k) B)+actualDiagonalCloudDifference k (F g hg) B)=_
  change _=actualConveyorCloudDifference (F g hg) (jointShiftCloud (-k) B)-F (actualConveyorCloudDifference g) (actualConveyorCloudDifference_l2 g hg) (jointShiftCloud (-k) B)
  ring

theorem actualTaggedReverseCommutatorFormula (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    actualTaggedDegreeCommutator n p hp hb .verticalReverse g hg=
      actualConveyorDegreeCommutator n p hp hb true (actualDiagonalCloudTranslate (Pi.single (1:Fin 2) 1) g)
        (actualDiagonalCloudTranslate_l2 _ g hg):=by
  let k:Fin 2→ℤ:=Pi.single (1:Fin 2) 1
  let T:=actualDiagonalCloudTranslate k g
  let hT:=actualDiagonalCloudTranslate_l2 k g hg
  let L:=actualReverseConveyorCloudDifference T
  let hL:=actualReverseConveyorCloudDifference_l2 T hT
  let D:=actualDiagonalCloudDifference k g
  let hD:=actualDiagonalCloudDifference_l2 k g hg
  let F:=actualDegreeBoundedCutoff n p hp hb
  have he:actualReverseTaggedDifference g=(fun X=>L X+D X):=actualReverseTaggedDecompose g
  have hf:F (actualReverseTaggedDifference g) (actualReverseTaggedDifference_l2 g hg)=F (fun X=>L X+D X) (actualL2_add _ _ hL hD):=by congr 1
  unfold actualTaggedDegreeCommutator actualTaggedDifference
  change (fun B=>actualReverseTaggedDifference (F g hg) B-F (actualReverseTaggedDifference g) (actualReverseTaggedDifference_l2 g hg) B)=_
  rw [hf,actualReverseTaggedDecompose,show F (fun X=>L X+D X) (actualL2_add _ _ hL hD)=(fun B=>F L hL B+F D hD B) from actualDegreeBoundedCutoff_add n p hp hb L D hL hD]
  have hF1:F T hT=actualDiagonalCloudTranslate k (F g hg):=actualDegreeBoundedCutoffTranslate n p hp hb k _ _
  have hF2:F D hD=actualDiagonalCloudDifference k (F g hg):=actualDegreeBoundedCutoffDiagonalDifference n p hp hb k _ _
  rw [hF2]
  unfold actualConveyorDegreeCommutator
  change _=(fun B=>actualReverseConveyorCloudDifference (F T hT) B-F L hL B)
  rw [hF1]
  funext B;ring

#print axioms actualTaggedForwardCommutatorFormula
#print axioms actualTaggedReverseCommutatorFormula
end
end ASEPTwoPin
