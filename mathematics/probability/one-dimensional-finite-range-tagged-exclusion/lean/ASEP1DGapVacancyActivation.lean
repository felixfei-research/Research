import ASEP1DVacancyTransportPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem transportAllCentral (g:ℤ→ℕ) (n:ℕ) (hg:g 0=n):
    ∃h,NearestVacancyPath g h n∧h 0=0∧h 1=g 1+n:=by
  induction n generalizing g with
  | zero=>exact ⟨g,NearestVacancyPath.nil _,hg,by simp⟩
  | succ n ih=>
    let g':=transferVacancy g 0 1
    have hg0:g' 0=n:=by unfold g';rw [transferVacancy_source,hg];omega
    obtain ⟨h,H,h0,h1⟩:=ih g' hg0
    refine ⟨h,NearestVacancyPath.cons ⟨0,1,by norm_num,by omega,rfl⟩ H,h0,?_⟩
    have E:g' 1=g 1+1:=transferVacancy_target _ _ _ (by norm_num)
    omega
theorem vacancyWeight_positive_of_centerZero (g:ℤ→ℕ) (h0:g 0=0) (h1:0<g (-1)∨0<g 1):0<gapVacancyWeight g:=by
  unfold gapVacancyWeight
  rw [if_pos h0]
  rcases h1 with h|h
  · rw [if_pos h];split_ifs<;>norm_num
  · rw [if_pos h];split_ifs<;>norm_num
theorem vacancyActivation_path (g:ℤ→ℕ) (k:ℤ) (hk:0<g k):
    ∃h n,NearestVacancyPath g h n∧0<gapVacancyWeight h∧n≤g 0+k.natAbs:=by
  by_cases h0:0<g 0
  · obtain ⟨h,H,hz,h1⟩:=transportAllCentral g (g 0) rfl
    exact ⟨h,g 0,H,vacancyWeight_positive_of_centerZero h hz (Or.inr (by omega)),by omega⟩
  · have hz:g 0=0:=by omega
    have hk0:k≠0:=by intro E;rw [E,hz] at hk;omega
    by_cases hk':0<k
    · by_cases h1:k=1
      · exact ⟨g,0,NearestVacancyPath.nil _,vacancyWeight_positive_of_centerZero g hz (Or.inr (h1 ▸ hk)),by omega⟩
      · let h:=transferVacancy g k 1
        have H:=transportVacancy_any g k 1 (by omega) hk
        have H0:h 0=0:=by unfold h;rw [transferVacancy_other _ _ _ _ (Ne.symm hk0) (by norm_num),hz]
        have H1:h 1=g 1+1:=transferVacancy_target _ _ _ (by omega)
        exact ⟨h,(k-1).natAbs,H,vacancyWeight_positive_of_centerZero h H0 (Or.inr (by omega)),by omega⟩
    · by_cases h1:k= -1
      · exact ⟨g,0,NearestVacancyPath.nil _,vacancyWeight_positive_of_centerZero g hz (Or.inl (h1 ▸ hk)),by omega⟩
      · let h:=transferVacancy g k (-1)
        have H:=transportVacancy_any g k (-1) (by omega) hk
        have H0:h 0=0:=by unfold h;rw [transferVacancy_other _ _ _ _ (Ne.symm hk0) (by norm_num),hz]
        have H1:h (-1)=g (-1)+1:=transferVacancy_target _ _ _ (by omega)
        exact ⟨h,(k-(-1)).natAbs,H,vacancyWeight_positive_of_centerZero h H0 (Or.inl (by omega)),by omega⟩
#print axioms transportAllCentral
#print axioms vacancyWeight_positive_of_centerZero
#print axioms vacancyActivation_path
end
end ASEP1D
