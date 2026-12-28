import ASEPActualRPUnrestrictedL2
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace (Finset Site) := ⊤

theorem actualL2_sub (f g:Finset Site→ℂ) (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖f B-g B‖^2:=by
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ ((hf.mul_left 2).add (hg.mul_left 2))
  intro B
  have h:‖f B-g B‖^2≤(‖f B‖+‖g B‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le _ _)
  exact h.trans (by nlinarith [sq_nonneg (‖f B‖-‖g B‖)])

theorem translatedTerm_sub_left (f h g:Finset Site→ℂ) (B:Finset Site):
    translatedFormTerm (fun B=>f B-h B) g B=translatedFormTerm f g B-translatedFormTerm h g B:=by
  unfold translatedFormTerm;ring

theorem translatedTerm_sub_right (f g h:Finset Site→ℂ) (B:Finset Site):
    translatedFormTerm f (fun B=>g B-h B) B=translatedFormTerm f g B-translatedFormTerm f h B:=by
  unfold translatedFormTerm;rw [star_sub];ring

theorem actualRPForm_sub_left (f h g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hh:Summable fun B=>‖h B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualRPFormL2 (fun B=>f B-h B) g=actualRPFormL2 f g-actualRPFormL2 h g:=by
  unfold actualRPFormL2
  simp_rw [translatedTerm_sub_left,translatedTerm_sub_right]
  rw [integral_sub (translatedTerm_integrable f g hf hg) (translatedTerm_integrable h g hh hg),
      integral_sub (translatedTerm_integrable g f hg hf) (translatedTerm_integrable g h hg hh),star_sub]
  ring

theorem actualRPForm_sub_right (f g h:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2) (hh:Summable fun B=>‖h B‖^2):
    actualRPFormL2 f (fun B=>g B-h B)=actualRPFormL2 f g-actualRPFormL2 f h:=by
  unfold actualRPFormL2
  simp_rw [translatedTerm_sub_left,translatedTerm_sub_right]
  rw [integral_sub (translatedTerm_integrable f g hf hg) (translatedTerm_integrable f h hf hh),
    integral_sub (translatedTerm_integrable g f hg hf) (translatedTerm_integrable h f hh hf),star_sub]
  ring

theorem actualRPForm_difference (f1 f2 g1 g2:Finset Site→ℂ)
    (hf1:Summable fun B=>‖f1 B‖^2) (hf2:Summable fun B=>‖f2 B‖^2)
    (hg1:Summable fun B=>‖g1 B‖^2) (hg2:Summable fun B=>‖g2 B‖^2):
    actualRPFormL2 f1 g1-actualRPFormL2 f2 g2=
      actualRPFormL2 (fun B=>f1 B-f2 B) g1+actualRPFormL2 f2 (fun B=>g1 B-g2 B):=by
  rw [actualRPForm_sub_left f1 f2 g1 hf1 hf2 hg1,actualRPForm_sub_right f2 g1 g2 hf2 hg1 hg2]
  ring

#print axioms actualRPForm_difference
end
end ASEPTwoPin
