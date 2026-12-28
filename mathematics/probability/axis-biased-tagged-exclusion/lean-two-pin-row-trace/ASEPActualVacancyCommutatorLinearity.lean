import ASEPActualVacancyLowInputDegreeStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualDegreeVacancyCommutator (ρ:ℝ) (a:Site) (V:ℕ→Finset Site→ℂ)
    (hV:∀n,Summable fun B=>‖V n B‖^2) (p:ℕ→UnitTorus2→ℝ)
    (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1) (n:ℕ):Finset Site→ℂ:=
  fun B=>actualVacancyDegreeOutput ρ a (fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (V m) (hV m)) n B-
    actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (actualVacancyDegreeOutput ρ a V n) (actualVacancyDegreeOutput_l2 ρ a V hV n) B

theorem actualDegreeVacancyCommutator_sub (ρ:ℝ) (a:Site) (V W:ℕ→Finset Site→ℂ)
    (hV:∀n,Summable fun B=>‖V n B‖^2) (hW:∀n,Summable fun B=>‖W n B‖^2) 
    (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1) (n:ℕ):
    actualDegreeVacancyCommutator ρ a (fun m B=>V m B-W m B) (fun m=>actualL2_sub _ _ (hV m) (hW m)) p hp hb n=
      (fun B=>actualDegreeVacancyCommutator ρ a V hV p hp hb n B-actualDegreeVacancyCommutator ρ a W hW p hp hb n B):=by
  let FV:=fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (V m) (hV m)
  let FW:=fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (W m) (hW m)
  have hF:(fun m=>actualDegreeBoundedCutoff m (p m) (hp m) (hb m) (fun B=>V m B-W m B) (actualL2_sub _ _ (hV m) (hW m)))=
    (fun m B=>FV m B-FW m B):=by
    funext m
    exact actualDegreeBoundedCutoff_sub m _ _ _ _ _ _ _
  have he:=actualDegreeOutputSub ρ a V W n
  have heF:actualDegreeBoundedCutoff n (p n) (hp n) (hb n)
    (actualVacancyDegreeOutput ρ a (fun m B=>V m B-W m B) n)
    (actualVacancyDegreeOutput_l2 ρ a (fun m B=>V m B-W m B) (fun m=>actualL2_sub _ _ (hV m) (hW m)) n)=
      (fun B=>actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (actualVacancyDegreeOutput ρ a V n)
       (actualVacancyDegreeOutput_l2 ρ a V hV n) B-
        actualDegreeBoundedCutoff n (p n) (hp n) (hb n) (actualVacancyDegreeOutput ρ a W n)
       (actualVacancyDegreeOutput_l2 ρ a W hW n) B):=by
    have hh:=actualDegreeBoundedCutoff_sub n (p n) (hp n) (hb n) (actualVacancyDegreeOutput ρ a V n)
      (actualVacancyDegreeOutput ρ a W n) (actualVacancyDegreeOutput_l2 ρ a V hV n) (actualVacancyDegreeOutput_l2 ρ a W hW n)
    convert hh using 1
    congr 1
  unfold actualDegreeVacancyCommutator
  rw [hF,actualDegreeOutputSub,heF]
  funext B
  ring

#print axioms actualDegreeVacancyCommutator_sub
end
end ASEPTwoPin
