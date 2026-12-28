import ASEPActualCutoffLinear
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyDegreeOutput_blocks (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (h0:V 0=0) (n:ℕ):
    actualVacancyDegreeOutput ρ a V n=
      (fun B=>(((1-(ρ:ℂ))*V n B-(Real.sqrt (ρ*(1-ρ)):ℂ)*actualVacancyCenteredBlock .raise a V n B)-
        (Real.sqrt (ρ*(1-ρ)):ℂ)*actualVacancyCenteredBlock .lower a V n B)-
        (1-2*(ρ:ℂ))*actualVacancyCenteredBlock .number a V n B):=by
  funext B
  by_cases h:n=0
  · subst n
    unfold actualVacancyDegreeOutput actualVacancyCenteredBlock
    simp [h0,actualPinCreation]
  · simp [actualVacancyDegreeOutput,actualVacancyCenteredBlock,h]

theorem actualDegreeCutoffVacancyOutput (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (hV:∀m,Summable fun B=>‖V m B‖^2) (h0:V 0=0)
    (n:ℕ) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1):
    let C:=fun f hf=>actualDegreeBoundedCutoff n p hp hb f hf
    let A:=actualVacancyCenteredBlock .raise a V n
    let hA:=actualVacancyCenteredBlock_l2 .raise a V hV n
    let B:=actualVacancyCenteredBlock .lower a V n
    let hB:=actualVacancyCenteredBlock_l2 .lower a V hV n
    let D:=actualVacancyCenteredBlock .number a V n
    let hD:=actualVacancyCenteredBlock_l2 .number a V hV n
    C (actualVacancyDegreeOutput ρ a V n) (actualVacancyDegreeOutput_l2 ρ a V hV n)=
      (fun X=>(((1-(ρ:ℂ))*C (V n) (hV n) X-(Real.sqrt (ρ*(1-ρ)):ℂ)*C A hA X)-
          (Real.sqrt (ρ*(1-ρ)):ℂ)*C B hB X)-(1-2*(ρ:ℂ))*C D hD X):=by
  intro C A hA B hB D hD
  let d:ℂ:=1-(ρ:ℂ)
  let e:ℂ:=Real.sqrt (ρ*(1-ρ))
  let z:ℂ:=1-2*(ρ:ℂ)
  let A':=fun X=>d*V n X
  let B':=fun X=>e*A X
  let D':=fun X=>e*B X
  let E':=fun X=>z*D X
  let hA':=actualL2_scale d _ (hV n)
  let hB':=actualL2_scale e _ hA
  let hD':=actualL2_scale e _ hB
  let hE':=actualL2_scale z _ hD
  let T:=fun X=>((A' X-B' X)-D' X)-E' X
  let hT:=actualL2_sub _ _ (actualL2_sub _ _ (actualL2_sub _ _ hA' hB') hD') hE'
  have he:actualVacancyDegreeOutput ρ a V n=T:=actualVacancyDegreeOutput_blocks ρ a V h0 n
  have hh:∀ (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2),f=g→C f hf=C g hg:=by intro f g hf hg h;subst g;rfl
  rw [hh _ _ _ hT he]
  change actualDegreeBoundedCutoff n p hp hb T hT=_
  unfold T
  rw [actualDegreeBoundedCutoff_sub n p hp hb (fun X=>(A' X-B' X)-D' X) E' (actualL2_sub _ _ (actualL2_sub _ _ hA' hB') hD') hE',
      actualDegreeBoundedCutoff_sub n p hp hb (fun X=>A' X-B' X) D' (actualL2_sub _ _ hA' hB') hD',
      actualDegreeBoundedCutoff_sub n p hp hb A' B' hA' hB']
  unfold A' B' D' E'
  rw [actualDegreeBoundedCutoff_scale n p hp hb d _ (hV n),actualDegreeBoundedCutoff_scale n p hp hb e A hA,
    actualDegreeBoundedCutoff_scale n p hp hb e B hB,actualDegreeBoundedCutoff_scale n p hp hb z D hD]

#print axioms actualVacancyDegreeOutput_blocks
#print axioms actualDegreeCutoffVacancyOutput
end
end ASEPTwoPin
