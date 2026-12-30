import ASEP1DVacancyTransportWithin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem transportAllCentralWithin (g:ℤ→ℕ) (n:ℕ) (hg:g 0=n):
    ∃h,NearestVacancyPathWithin 0 1 g h n∧h 0=0∧h 1=g 1+n:=by
  induction n generalizing g with
  | zero=>exact ⟨g,NearestVacancyPathWithin.nil _,hg,by simp⟩
  | succ n ih=>
    let g':=transferVacancy g 0 1
    have hg0:g' 0=n:=by unfold g';rw [transferVacancy_source,hg];omega
    obtain ⟨h,H,h0,h1⟩:=ih g' hg0
    refine ⟨h,NearestVacancyPathWithin.cons ⟨0,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by omega,rfl⟩ H,h0,?_⟩
    have E:g' 1=g 1+1:=transferVacancy_target _ _ _ (by norm_num)
    omega
theorem vacancyActivation_pathWithin (g:ℤ→ℕ) (k:ℤ) (hk:0<g k):
    ∃h n,NearestVacancyPathWithin (min k 0) (max k 1) g h n∧0<gapVacancyWeight h∧n≤g 0+k.natAbs:=by
  by_cases h0:0<g 0
  · obtain ⟨h,H,hz,h1⟩:=transportAllCentralWithin g (g 0) rfl
    exact ⟨h,g 0,nearestVacancyPathWithin_widen H (min_le_right _ _) (le_max_right _ _),vacancyWeight_positive_of_centerZero h hz (Or.inr (by omega)),by omega⟩
  · have hz:g 0=0:=by omega
    have hk0:k≠0:=by intro E;rw [E,hz] at hk;omega
    by_cases hk':0<k
    · by_cases h1:k=1
      · exact ⟨g,0,NearestVacancyPathWithin.nil _,vacancyWeight_positive_of_centerZero g hz (Or.inr (h1 ▸ hk)),by omega⟩
      · let h:=transferVacancy g k 1
        have H:=transportVacancyWithin_any (min k 0) (max k 1) g k 1 (by omega) hk (by omega) (by omega) (by omega) (by omega)
        have H0:h 0=0:=by unfold h;rw [transferVacancy_other _ _ _ _ (Ne.symm hk0) (by norm_num),hz]
        have H1:h 1=g 1+1:=transferVacancy_target _ _ _ (by omega)
        exact ⟨h,(k-1).natAbs,H,vacancyWeight_positive_of_centerZero h H0 (Or.inr (by omega)),by omega⟩
    · by_cases h1:k= -1
      · exact ⟨g,0,NearestVacancyPathWithin.nil _,vacancyWeight_positive_of_centerZero g hz (Or.inl (h1 ▸ hk)),by omega⟩
      · let h:=transferVacancy g k (-1)
        have H:=transportVacancyWithin_any (min k 0) (max k 1) g k (-1) (by omega) hk (by omega) (by omega) (by omega) (by omega)
        have H0:h 0=0:=by unfold h;rw [transferVacancy_other _ _ _ _ (Ne.symm hk0) (by norm_num),hz]
        have H1:h (-1)=g (-1)+1:=transferVacancy_target _ _ _ (by omega)
        exact ⟨h,(k-(-1)).natAbs,H,vacancyWeight_positive_of_centerZero h H0 (Or.inl (by omega)),by omega⟩
#print axioms transportAllCentralWithin
#print axioms vacancyActivation_pathWithin
end
end ASEP1D
