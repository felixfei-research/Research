import ASEP1DGapVacancyPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem transferVacancy_comp (g:ℤ→ℕ) (i j k:ℤ) (hij:i≠j) (hik:i≠k) (hjk:j≠k):
    transferVacancy (transferVacancy g i j) j k=transferVacancy g i k:=by
  ext x
  by_cases hi:x=i
  · subst x;simp [transferVacancy,hij,hik]
  · by_cases hj:x=j
    · subst x;simp [transferVacancy,hij.symm,hjk]
    · by_cases hk:x=k
      · subst x;simp [transferVacancy,hik.symm,hjk.symm]
      · simp [transferVacancy,hi,hj,hk]
theorem transportVacancy_right (g:ℤ→ℕ) (i:ℤ) (n:ℕ) (hg:0<g i):
    NearestVacancyPath g (transferVacancy g i (i+(n:ℤ)+1)) (n+1):=by
  induction n generalizing g i with
  | zero=>
    simp only [Nat.cast_zero,add_zero]
    exact NearestVacancyPath.cons ⟨i,i+1,by norm_num [abs_sub_comm],hg,rfl⟩ (NearestVacancyPath.nil _)
  | succ n ih=>
    let g':=transferVacancy g i (i+1)
    have hg':0<g' (i+1):=by unfold g';rw [transferVacancy_target _ _ _ (by omega)];omega
    have H:=ih g' (i+1) hg'
    have H':NearestVacancyPath g (transferVacancy g' (i+1) (i+1+(n:ℤ)+1)) (n+1+1):=
      NearestVacancyPath.cons ⟨i,i+1,by norm_num [abs_sub_comm],hg,rfl⟩ H
    unfold g' at H'
    rw [transferVacancy_comp g i (i+1) (i+1+(n:ℤ)+1) (by omega) (by omega) (by omega)] at H'
    simpa [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using H'
theorem transportVacancy_left (g:ℤ→ℕ) (i:ℤ) (n:ℕ) (hg:0<g i):
    NearestVacancyPath g (transferVacancy g i (i-(n:ℤ)-1)) (n+1):=by
  induction n generalizing g i with
  | zero=>
    simp only [Nat.cast_zero,sub_zero]
    exact NearestVacancyPath.cons ⟨i,i-1,by norm_num,hg,rfl⟩ (NearestVacancyPath.nil _)
  | succ n ih=>
    let g':=transferVacancy g i (i-1)
    have hg':0<g' (i-1):=by unfold g';rw [transferVacancy_target _ _ _ (by omega)];omega
    have H:=ih g' (i-1) hg'
    have H':NearestVacancyPath g (transferVacancy g' (i-1) (i-1-(n:ℤ)-1)) (n+1+1):=
      NearestVacancyPath.cons ⟨i,i-1,by norm_num,hg,rfl⟩ H
    unfold g' at H'
    rw [transferVacancy_comp g i (i-1) (i-1-(n:ℤ)-1) (by omega) (by omega) (by omega)] at H'
    rw [show i-1-(n:ℤ)-1=i-((n+1:ℕ):ℤ)-1 by push_cast;omega] at H'
    exact H'
theorem transportVacancy_any (g:ℤ→ℕ) (i k:ℤ) (h:i≠k) (hg:0<g i):
    NearestVacancyPath g (transferVacancy g i k) (i-k).natAbs:=by
  by_cases hik:i<k
  · let n:ℕ:=(k-i-1).toNat
    have hn:(n:ℤ)=k-i-1:=Int.toNat_of_nonneg (by omega)
    have H:=transportVacancy_right g i n hg
    have E:i+(n:ℤ)+1=k:=by omega
    rw [E] at H
    have Hn:(i-k).natAbs=n+1:=by omega
    rwa [Hn]
  · let n:ℕ:=(i-k-1).toNat
    have hn:(n:ℤ)=i-k-1:=Int.toNat_of_nonneg (by omega)
    have H:=transportVacancy_left g i n hg
    have E:i-(n:ℤ)-1=k:=by omega
    rw [E] at H
    have Hn:(i-k).natAbs=n+1:=by omega
    rwa [Hn]
#print axioms transferVacancy_comp
#print axioms transportVacancy_right
#print axioms transportVacancy_left
#print axioms transportVacancy_any
end
end ASEP1D
