import ASEPActualPalmCylinderEval
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCylinderEvalInsert (ρ s:ℝ) (S:Finset Site) (a:Site) (ha:a∉S) (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s (insert a S) g η=
      actualCylinderEval ρ s S g η+(actualBulkCentered ρ s (η a):ℂ)*
        actualCylinderEval ρ s S (fun B=>g (insert a B)) η:=by
  unfold actualCylinderEval
  rw [Finset.powerset_insert]
  have hdis:Disjoint S.powerset (S.powerset.image (insert a)):=by
    apply Finset.disjoint_left.mpr
    intro B hB hb
    obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hb
    exact ha ((Finset.mem_powerset.mp hB) (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hdis]
  have hinj:Set.InjOn (insert a) (↑S.powerset:Set (Finset Site)):=by
    intro B hB C hC hh
    have hB':a∉B:=fun h=>ha ((Finset.mem_powerset.mp hB) h)
    have hC':a∉C:=fun h=>ha ((Finset.mem_powerset.mp hC) h)
    simpa [Finset.erase_insert,hB',hC'] using congrArg (fun D:Finset Site=>D.erase a) hh
  rw [Finset.sum_image hinj,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro B hB
  rw [Finset.prod_insert (fun h=>ha ((Finset.mem_powerset.mp hB) h))]
  ring

theorem actualVacancySpectatorEvalExact (ρ s:ℝ) (S:Finset Site) (a:Site) (ha:a∉S)
    (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s (insert a S) g η=
      actualVacancyLocalExpansion ρ s
        (actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a g) (fun x=>η x.val) false)
        (actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a g) (fun x=>η x.val) true) (η a):=by
  rw [actualCylinderEvalInsert ρ s S a ha]
  have h (k:Bool):
      actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a g) (fun x=>η x.val) k=
        actualCylinderEval ρ s S (fun B=>if k then g (insert a B) else g B) η:=by
    rw [actualCylinderEvalMask]
    unfold actualVacancySpectatorSlice actualVacancySiteCoefficients
    apply Finset.sum_congr
    · ext m;simp
    · intros;rfl
  rw [h false,h true]
  simp [actualVacancyLocalExpansion,mul_comm]

theorem actualBulkSpectatorEvalExact (ρ s:ℝ) (S:Finset Site) (a b:Site) (ha:a∉S) (hb:b∉S) (hab:a≠b)
    (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s (insert a (insert b S)) g η=
      actualBulkComplexBasisExpansion ρ s
        (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients S a b g) (fun x=>η x.val)) (η a) (η b):=by
  rw [actualCylinderEvalInsert ρ s (insert b S) a (by simp [ha,hab])]
  rw [actualCylinderEvalInsert ρ s S b hb,actualCylinderEvalInsert ρ s S b hb]
  have h (i:Fin 4):
      actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients S a b g) (fun x=>η x.val) i=
        actualCylinderEval ρ s S (fun B=>g (actualLocalCloud a b B i)) η:=by
    rw [actualCylinderEvalMask]
    unfold actualSpectatorSlice actualSiteSpectatorCoefficients
    apply Finset.sum_congr
    · ext m;simp
    · intros;rfl
  unfold actualBulkComplexBasisExpansion
  simp [Fin.sum_univ_four,h,actualLocalCloud,actualBulkBasis]
  ring

#print axioms actualCylinderEvalInsert
#print axioms actualVacancySpectatorEvalExact
#print axioms actualBulkSpectatorEvalExact
end
end ASEPTwoPin
