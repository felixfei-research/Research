import ASEPActualPalmVacancySpectator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

theorem actualVacancyFiniteSupportLift (S:Finset Site) (a:Site) (ha:a∉S) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆insert a S→g B=0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    ENNReal.ofReal (actualVacancySpectatorForm ρ (Real.sqrt (ρ*(1-ρ))) (actualVacancySiteCoefficients S a g))=
      ∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ a g B‖^2):=by
  rw [actualVacancySpectatorSiteExact S a ha g ρ hρ hρ1,
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),actualVacancyPairMassTsum a]
  simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  let e:({B:Finset Site//B∈S.powerset})↪{B:Finset Site//a∉B}:=
    ⟨fun B=>⟨B.val,fun h=>ha (Finset.mem_powerset.mp B.property h)⟩,fun x y h=>Subtype.ext (congrArg (fun B:{B:Finset Site//a∉B}=>B.val) h)⟩
  let U:Finset {B:Finset Site//a∉B}:=S.powerset.attach.map e
  let F:=fun B:{B:Finset Site//a∉B}=>ENNReal.ofReal (‖actualVacancyBlock ρ a g B.val‖^2)+
    ENNReal.ofReal (‖actualVacancyBlock ρ a g (insert a B.val)‖^2)
  have hout (B:{B:Finset Site//a∉B}) (hB:B∉U):F B=0:=by
    have hsub:¬B.val⊆S:=by
      intro h
      have hm:B.val∈S.powerset:=Finset.mem_powerset.2 h
      apply hB
      exact Finset.mem_map.2 ⟨⟨B.val,hm⟩,Finset.mem_attach _ _,Subtype.ext rfl⟩
    have hd:¬B.val⊆insert a S:=by
      intro h
      apply hsub
      intro z hz
      rcases Finset.mem_insert.mp (h hz) with rfl|hh
      · exact (B.property hz).elim
      · exact hh
    have hdi:¬insert a B.val⊆insert a S:=fun h=>hd (fun z hz=>h (Finset.mem_insert_of_mem hz))
    have h1:=hG _ hd;have h2:=hG _ hdi
    unfold F
    rw [actualVacancyBlock_empty ρ a g B.val B.property,actualVacancyBlock_occ ρ a g (insert a B.val) (Finset.mem_insert_self _ _),
      Finset.erase_insert B.property,h1,h2]
    simp
  change (∑ B∈S.powerset,(ENNReal.ofReal (‖actualVacancyBlock ρ a g B‖^2)+ENNReal.ofReal (‖actualVacancyBlock ρ a g (insert a B)‖^2)))=∑'B,F B
  rw [tsum_eq_sum hout]
  unfold U
  rw [Finset.sum_map]
  change _=∑B∈S.powerset.attach,(ENNReal.ofReal (‖actualVacancyBlock ρ a g B.val‖^2)+ENNReal.ofReal (‖actualVacancyBlock ρ a g (insert a B.val)‖^2))
  exact (Finset.sum_attach S.powerset (fun B=>ENNReal.ofReal (‖actualVacancyBlock ρ a g B‖^2)+ENNReal.ofReal (‖actualVacancyBlock ρ a g (insert a B)‖^2))).symm

#print axioms actualVacancyFiniteSupportLift
end
end ASEPTwoPin
