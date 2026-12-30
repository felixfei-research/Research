import ASEP1DGapAnchorSwapPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def NearestVacancyStepWithin (lo hi:ℤ) (g h:ℤ→ℕ):Prop:=
  ∃i k:ℤ, lo ≤ i ∧ i ≤ hi ∧ lo ≤ k ∧ k ≤ hi ∧ |i-k|=1 ∧ 0<g i ∧ h=transferVacancy g i k
inductive NearestVacancyPathWithin (lo hi:ℤ) : (ℤ→ℕ)→(ℤ→ℕ)→ℕ→Prop
  | nil (g:ℤ→ℕ):NearestVacancyPathWithin lo hi g g 0
  | cons {g h k:ℤ→ℕ} {n:ℕ}:NearestVacancyStepWithin lo hi g h→NearestVacancyPathWithin lo hi h k n→NearestVacancyPathWithin lo hi g k (n+1)
theorem nearestVacancyStepWithin_reverse (lo hi:ℤ) {g h:ℤ→ℕ} (H:NearestVacancyStepWithin lo hi g h):
    NearestVacancyStepWithin lo hi h g:=by
  obtain ⟨i,k,hi0,hi1,hk0,hk1,hd,hpos,rfl⟩:=H
  have hn:i≠k:=by intro E;rw [E,sub_self,abs_zero] at hd;omega
  refine ⟨k,i,hk0,hk1,hi0,hi1,?_,?_,(transferVacancy_inverse g i k hn hpos).symm⟩
  · rw [abs_sub_comm];exact hd
  · rw [transferVacancy_target _ _ _ hn];omega
theorem nearestVacancyPathWithin_append {lo hi:ℤ} {g h k:ℤ→ℕ} {n m:ℕ}
    (H:NearestVacancyPathWithin lo hi g h n) (J:NearestVacancyPathWithin lo hi h k m):NearestVacancyPathWithin lo hi g k (n+m):=by
  induction H with
  | nil=>simpa using J
  | @cons g h l n he hp ih=>
    have K:=NearestVacancyPathWithin.cons he (ih J)
    rw [show n+1+m=n+m+1 by omega];exact K
theorem nearestVacancyPathWithin_reverse {lo hi:ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPathWithin lo hi g h n):
    NearestVacancyPathWithin lo hi h g n:=by
  induction H with
  | nil=>exact NearestVacancyPathWithin.nil _
  | cons h1 h2 ih=>exact nearestVacancyPathWithin_append ih (NearestVacancyPathWithin.cons (nearestVacancyStepWithin_reverse lo hi h1) (NearestVacancyPathWithin.nil _))
theorem nearestVacancyPathWithin_shift {lo hi:ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPathWithin lo hi g h n) (q:ℤ):
    NearestVacancyPathWithin (lo-q) (hi-q) (gapShift q g) (gapShift q h) n:=by
  induction H with
  | nil=>exact NearestVacancyPathWithin.nil _
  | cons he hp ih=>
    obtain ⟨i,k,hi0,hi1,hk0,hk1,hd,hpos,rfl⟩:=he
    apply NearestVacancyPathWithin.cons _ ih
    refine ⟨i-q,k-q,by omega,by omega,by omega,by omega,?_,?_,transferVacancy_gapShift _ i k q⟩
    · rwa [show i-q-(k-q)=i-k by omega]
    · simpa [gapShift,show q+(i-q)=i by omega] using hpos
theorem nearestVacancyPathWithin_widen {lo hi lo' hi':ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPathWithin lo hi g h n)
    (hlo:lo'≤lo) (hhi:hi≤hi'):NearestVacancyPathWithin lo' hi' g h n:=by
  induction H with
  | nil=>exact NearestVacancyPathWithin.nil _
  | cons he hp ih=>
    obtain ⟨i,k,hi0,hi1,hk0,hk1,hd,hpos,h⟩:=he
    exact NearestVacancyPathWithin.cons ⟨i,k,by omega,by omega,by omega,by omega,hd,hpos,h⟩ ih
#print axioms nearestVacancyStepWithin_reverse
#print axioms nearestVacancyPathWithin_append
#print axioms nearestVacancyPathWithin_reverse
#print axioms nearestVacancyPathWithin_shift
#print axioms nearestVacancyPathWithin_widen
end
end ASEP1D
