import ASEPActualBallMassScale
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualVacancyDegreeOutput (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (n:ℕ) (B:Finset Site):ℂ:=
  (((1-(ρ:ℂ))*V n B-(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPinCreation a (V (n-1)) B)-
    (Real.sqrt (ρ*(1-ρ)):ℂ)*pinSlice a (V (n+1)) B)-
    (1-2*(ρ:ℂ))*actualPinCreation a (pinSlice a (V n)) B

theorem actualVacancyDegreeOutput_exact (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (n:ℕ) (B:Finset Site) (hB:B.card=n):
    actualVacancyBlock ρ a (fun C=>V C.card C) B=actualVacancyDegreeOutput ρ a V n B:=by
  unfold actualVacancyBlock actualVacancyDegreeOutput
  simp_rw [actualNumberProjection]
  unfold actualPinCreation pinSlice
  by_cases ha:a∈B
  · simp [ha,hB,Finset.card_erase_of_mem ha]
  · simp [ha,hB,Finset.card_insert_of_notMem ha]

theorem actualVacancyDegreeOutput_l2 (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ)
    (hV:∀ n,Summable fun B=>‖V n B‖^2) (n:ℕ):
    Summable fun B=>‖actualVacancyDegreeOutput ρ a V n B‖^2:=by
  unfold actualVacancyDegreeOutput
  exact actualL2_sub _ _
    (actualL2_sub _ _
      (actualL2_sub _ _ (actualL2_scale _ _ (hV n)) (actualL2_scale _ _ (actualPinCreation_l2 a _ (hV (n-1)))))
      (actualL2_scale _ _ (pinSlice_l2 _ a (hV (n+1)))))
    (actualL2_scale _ _ (actualPinCreation_l2 a _ (pinSlice_l2 _ a (hV n))))

theorem actualVacancyDegreeRecovery (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ) (n:ℕ) (B:Finset Site):
    (1-(ρ:ℂ))*V n B=
      ((actualVacancyDegreeOutput ρ a V n B+(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPinCreation a (V (n-1)) B)+
        (Real.sqrt (ρ*(1-ρ)):ℂ)*pinSlice a (V (n+1)) B)+
        (1-2*(ρ:ℂ))*actualPinCreation a (pinSlice a (V n)) B:=by
  unfold actualVacancyDegreeOutput
  ring

#print axioms actualVacancyDegreeOutput_exact
#print axioms actualVacancyDegreeRecovery
end
end ASEPTwoPin
