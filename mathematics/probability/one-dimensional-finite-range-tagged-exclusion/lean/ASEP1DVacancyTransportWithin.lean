import ASEP1DVacancyPathWithin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem transportVacancyWithin_right (lo hi:ℤ) (g:ℤ→ℕ) (i:ℤ) (n:ℕ) (hg:0<g i) (hl:lo ≤ i) (hh:i+(n:ℤ)+1 ≤ hi):
    NearestVacancyPathWithin lo hi g (transferVacancy g i (i+(n:ℤ)+1)) (n+1):=by
  induction n generalizing g i with
  | zero=>
    simp only [Nat.cast_zero,add_zero]
    exact NearestVacancyPathWithin.cons ⟨i,i+1,by omega,by omega,by omega,by omega,by norm_num [abs_sub_comm],hg,rfl⟩ (NearestVacancyPathWithin.nil _)
  | succ n ih=>
    let g':=transferVacancy g i (i+1)
    have hg':0<g' (i+1):=by unfold g';rw [transferVacancy_target _ _ _ (by omega)];omega
    have H:=ih g' (i+1) hg' (by omega) (by push_cast at hh;omega)
    have H':NearestVacancyPathWithin lo hi g (transferVacancy g' (i+1) (i+1+(n:ℤ)+1)) (n+1+1):=
      NearestVacancyPathWithin.cons ⟨i,i+1,by omega,by omega,by omega,by omega,by norm_num [abs_sub_comm],hg,rfl⟩ H
    unfold g' at H'
    rw [transferVacancy_comp g i (i+1) (i+1+(n:ℤ)+1) (by omega) (by omega) (by omega)] at H'
    simpa [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using H'
theorem transportVacancyWithin_left (lo hi:ℤ) (g:ℤ→ℕ) (i:ℤ) (n:ℕ) (hg:0<g i) (hl:lo ≤ i-(n:ℤ)-1) (hh:i ≤ hi):
    NearestVacancyPathWithin lo hi g (transferVacancy g i (i-(n:ℤ)-1)) (n+1):=by
  induction n generalizing g i with
  | zero=>
    simp only [Nat.cast_zero,sub_zero]
    exact NearestVacancyPathWithin.cons ⟨i,i-1,by omega,by omega,by omega,by omega,by norm_num,hg,rfl⟩ (NearestVacancyPathWithin.nil _)
  | succ n ih=>
    let g':=transferVacancy g i (i-1)
    have hg':0<g' (i-1):=by unfold g';rw [transferVacancy_target _ _ _ (by omega)];omega
    have H:=ih g' (i-1) hg' (by push_cast at hl;omega) (by omega)
    have H':NearestVacancyPathWithin lo hi g (transferVacancy g' (i-1) (i-1-(n:ℤ)-1)) (n+1+1):=
      NearestVacancyPathWithin.cons ⟨i,i-1,by omega,by omega,by omega,by omega,by norm_num,hg,rfl⟩ H
    unfold g' at H'
    rw [transferVacancy_comp g i (i-1) (i-1-(n:ℤ)-1) (by omega) (by omega) (by omega)] at H'
    rw [show i-1-(n:ℤ)-1=i-((n+1:ℕ):ℤ)-1 by push_cast;omega] at H'
    exact H'
theorem transportVacancyWithin_any (lo hi:ℤ) (g:ℤ→ℕ) (i k:ℤ) (h:i≠k) (hg:0<g i) (hi0:lo ≤ i) (hi1: i ≤ hi) (hk0:lo ≤ k) (hk1: k ≤ hi):
    NearestVacancyPathWithin lo hi g (transferVacancy g i k) (i-k).natAbs:=by
  by_cases hik:i<k
  · let n:ℕ:=(k-i-1).toNat
    have hn:(n:ℤ)=k-i-1:=Int.toNat_of_nonneg (by omega)
    have H:=transportVacancyWithin_right lo hi g i n hg hi0 (by omega)
    have E:i+(n:ℤ)+1=k:=by omega
    rw [E] at H
    have Hn:(i-k).natAbs=n+1:=by omega
    rwa [Hn]
  · let n:ℕ:=(i-k-1).toNat
    have hn:(n:ℤ)=i-k-1:=Int.toNat_of_nonneg (by omega)
    have H:=transportVacancyWithin_left lo hi g i n hg (by omega) hi1
    have E:i-(n:ℤ)-1=k:=by omega
    rw [E] at H
    have Hn:(i-k).natAbs=n+1:=by omega
    rwa [Hn]
#print axioms transportVacancyWithin_right
#print axioms transportVacancyWithin_left
#print axioms transportVacancyWithin_any
end
end ASEP1D
