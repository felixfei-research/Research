import ASEPActualVacancyOutputLinearBlocks
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualCenteredCommutator (b:VacancyCenteredKind) (a:Site)
    (V F:ℕ→Finset Site→ℂ) (hV:∀n,Summable fun B=>‖V n B‖^2)
    (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1):Finset Site→ℂ:=
  fun B=>actualVacancyCenteredBlock b a F n B-
    actualDegreeBoundedCutoff n p hp hb (actualVacancyCenteredBlock b a V n) (actualVacancyCenteredBlock_l2 b a V hV n) B

theorem actualCenteredCommutator_l2 (b:VacancyCenteredKind) (a:Site)
    (V F:ℕ→Finset Site→ℂ) (hV:∀n,Summable fun B=>‖V n B‖^2) (hF:∀n,Summable fun B=>‖F n B‖^2)
    (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1):
    Summable fun B=>‖actualCenteredCommutator b a V F hV n p hp hb B‖^2:=
  actualL2_sub _ _ (actualVacancyCenteredBlock_l2 b a F hF n)
    (actualDegreeBoundedCutoffL2 n p hp hb _ (actualVacancyCenteredBlock_l2 b a V hV n))

theorem actualVacancyCommutatorBlocks (ρ:ℝ) (a:Site)
    (V F:ℕ→Finset Site→ℂ) (hV:∀n,Summable fun B=>‖V n B‖^2) (_hF:∀n,Summable fun B=>‖F n B‖^2)
    (hV0:V 0=0) (hF0:F 0=0) (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (hFn:F n=actualDegreeBoundedCutoff n p hp hb (V n) (hV n)):
    (fun B=>actualVacancyDegreeOutput ρ a F n B-
      actualDegreeBoundedCutoff n p hp hb (actualVacancyDegreeOutput ρ a V n) (actualVacancyDegreeOutput_l2 ρ a V hV n) B)=
      (fun B=>-(Real.sqrt (ρ*(1-ρ)):ℂ)*actualCenteredCommutator .raise a V F hV n p hp hb B-
        (Real.sqrt (ρ*(1-ρ)):ℂ)*actualCenteredCommutator .lower a V F hV n p hp hb B-
        (1-2*(ρ:ℂ))*actualCenteredCommutator .number a V F hV n p hp hb B):=by
  have hh:=actualDegreeCutoffVacancyOutput ρ a V hV hV0 n p hp hb
  dsimp only at hh
  rw [actualVacancyDegreeOutput_blocks ρ a F hF0 n,hh]
  funext B
  unfold actualCenteredCommutator
  have he:F n B=actualDegreeBoundedCutoff n p hp hb (V n) (hV n) B:=congrFun hFn B
  dsimp only
  rw [he]
  ring

theorem actualLowOutputWeightedBlocks (n:ℕ) (r:ℝ) (e z:ℂ) (A B D:Finset Site→ℂ)
    (hA:Summable fun X=>‖A X‖^2) (hB:Summable fun X=>‖B X‖^2) (hD:Summable fun X=>‖D X‖^2):
    actualLowOutputBlock n r (fun X=>((-e)*A X-e*B X)-z*D X)
      (actualL2_sub _ _ (actualL2_sub _ _ (actualL2_scale (-e) A hA) (actualL2_scale e B hB)) (actualL2_scale z D hD))=
        (fun X=>((-e)*actualLowOutputBlock n r A hA X-e*actualLowOutputBlock n r B hB X)-z*actualLowOutputBlock n r D hD X):=by
  rw [actualLowOutputBlock_sub n r (fun X=>(-e)*A X-e*B X) (fun X=>z*D X) (actualL2_sub _ _ (actualL2_scale (-e) A hA) (actualL2_scale e B hB)) (actualL2_scale z D hD),
      actualLowOutputBlock_sub n r (fun X=>(-e)*A X) (fun X=>e*B X) (actualL2_scale (-e) A hA) (actualL2_scale e B hB),
      actualLowOutputBlock_scale n r (-e) A hA,actualLowOutputBlock_scale n r e B hB,actualLowOutputBlock_scale n r z D hD]

theorem actualLowOutputThreeBlockMass (n:ℕ) (r:ℝ) (e z:ℂ) (A B D:Finset Site→ℂ)
    (hA:Summable fun X=>‖A X‖^2) (hB:Summable fun X=>‖B X‖^2) (hD:Summable fun X=>‖D X‖^2):
    homogeneousSqMass n (actualLowOutputBlock n r (fun X=>((-e)*A X-e*B X)-z*D X)
      (actualL2_sub _ _ (actualL2_sub _ _ (actualL2_scale (-e) A hA) (actualL2_scale e B hB)) (actualL2_scale z D hD)))≤
      4*ENNReal.ofReal (‖e‖^2)*(homogeneousSqMass n (actualLowOutputBlock n r A hA)+homogeneousSqMass n (actualLowOutputBlock n r B hB))+
      2*ENNReal.ofReal (‖z‖^2)*homogeneousSqMass n (actualLowOutputBlock n r D hD):=by
  rw [actualLowOutputWeightedBlocks n r e z A B D hA hB hD]
  apply (homogeneousSqMass_sub n _ _).trans
  apply (mul_le_mul_left' (add_le_add_right (homogeneousSqMass_sub n _ _) _) 2).trans
  rw [actualHomogeneousMassScale,actualHomogeneousMassScale,actualHomogeneousMassScale,norm_neg]
  ring_nf
  exact le_rfl

#print axioms actualVacancyCommutatorBlocks
#print axioms actualLowOutputThreeBlockMass
end
end ASEPTwoPin
