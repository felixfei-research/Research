import LondonActualRelativeLower
namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 12000000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- The three levels suffice for testing both ordinary creation and
annihilation on states whose actual mode occupancy is at most one. -/
def LondonFockConfig (ι:Type*):=ι→Fin 3

def londonFockShift (i:ι):Equiv.Perm (ι→Fin 3):=
  Equiv.piCongrRight (fun j=>if j=i then Equiv.addRight (1:Fin 3) else Equiv.refl _)

lemma london_fock_shift_apply (i j:ι)(n:ι→Fin 3):
    londonFockShift i n j=(if j=i then n j+1 else n j):=by
  unfold londonFockShift
  rw [Equiv.piCongrRight_apply]
  by_cases h:j=i <;> simp [h,Pi.map,Equiv.addRight]

lemma london_fock_shift_symm_apply (i j:ι)(n:ι→Fin 3):
    (londonFockShift i).symm n j=(if j=i then n j-1 else n j):=by
  have H:=congrFun ((londonFockShift i).apply_symm_apply n) j
  rw [london_fock_shift_apply] at H
  by_cases h:j=i
  · simp only [h,if_pos] at H ⊢
    exact eq_sub_of_add_eq H
  · simpa only [h,if_neg] using H

def londonFockWeight (n:Fin 3):ℝ:=if n=0 then 1 else if n=1 then Real.sqrt 2 else 0

def londonFockAnnihilate (i:ι)(F:(ι→Fin 3)→ℝ)(n:ι→Fin 3):ℝ:=
  londonFockWeight (n i)*F (londonFockShift i n)
def londonFockCreate (i:ι)(F:(ι→Fin 3)→ℝ)(n:ι→Fin 3):ℝ:=
  londonFockWeight ((londonFockShift i).symm n i)*F ((londonFockShift i).symm n)

/-- Literal finite-coordinate Hilbert adjoint, including the sqrt(2)
amplitude of a double occupation. -/
lemma london_fock_adjoint (i:ι)(F G:(ι→Fin 3)→ℝ):
    rowDot (londonFockAnnihilate i F) G=rowDot F (londonFockCreate i G):=by
  unfold rowDot
  apply Fintype.sum_equiv (londonFockShift i)
  intro n
  unfold londonFockAnnihilate londonFockCreate
  rw [(londonFockShift i).symm_apply_apply]
  ring

lemma london_fock_shifts_commute (i j:ι)(n:ι→Fin 3):
    londonFockShift i (londonFockShift j n)=londonFockShift j (londonFockShift i n):=by
  funext k
  simp only [london_fock_shift_apply]
  split <;> split <;> simp_all

lemma london_fock_shift_inverse_commute (i j:ι)(n:ι→Fin 3):
    (londonFockShift j).symm (londonFockShift i n)=londonFockShift i ((londonFockShift j).symm n):=by
  funext k
  simp only [london_fock_shift_apply,london_fock_shift_symm_apply]
  split <;> split <;> simp_all

lemma london_fock_annihilate_commute (i j:ι)(F:(ι→Fin 3)→ℝ):
    londonFockAnnihilate i (londonFockAnnihilate j F)=londonFockAnnihilate j (londonFockAnnihilate i F):=by
  by_cases h:i=j
  · subst j;rfl
  funext n
  unfold londonFockAnnihilate
  rw [london_fock_shifts_commute j i]
  simp only [london_fock_shift_apply,if_neg h,if_neg (Ne.symm h)]
  ring

lemma london_fock_mixed_distinct (i j:ι)(h:i≠j)(F:(ι→Fin 3)→ℝ):
    londonFockAnnihilate i (londonFockCreate j F)=londonFockCreate j (londonFockAnnihilate i F):=by
  funext n
  unfold londonFockAnnihilate londonFockCreate
  rw [london_fock_shift_inverse_commute i j]
  simp only [london_fock_shift_apply,london_fock_shift_symm_apply,if_neg h,if_neg (Ne.symm h),if_pos rfl]
  ring

lemma london_fock_diagonal (i:ι)(F:(ι→Fin 3)→ℝ)(hF:∀n:ι→Fin 3,n i=2→F n=0):
    ∀n,(londonFockAnnihilate i (londonFockCreate i F) n)=
      londonFockCreate i (londonFockAnnihilate i F) n+F n:=by
  intro n
  unfold londonFockAnnihilate londonFockCreate
  simp only [(londonFockShift i).symm_apply_apply,(londonFockShift i).apply_symm_apply]
  rw [london_fock_shift_symm_apply,if_pos rfl]
  have hcases:n i=0∨n i=1∨n i=2:=by omega
  rcases hcases with h|h|h
  · rw [h]
    have hNeg:(0:Fin 3)-1=2:=by decide
    rw [hNeg]
    have h20:(2:Fin 3)≠0:=by decide
    have h21:(2:Fin 3)≠1:=by decide
    simp [londonFockWeight,h20,h21]
  · rw [h]
    have H:Real.sqrt (2:ℝ)*Real.sqrt 2=2:=by
      nlinarith only [Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)]
    norm_num [londonFockWeight]
    rw [←mul_assoc,H]
    ring
  · rw [hF n h]
    ring

/-- Ordinary CCR and annihilation commutation are theorems of the
actual finite Fock coefficients for a physical zero/one mode state. -/
theorem actual_london_fock_CCR (F:(ι→Fin 3)→ℝ)
    (hF:∀n:ι→Fin 3,∀i:ι,n i=2→F n=0):
    (∀i j,rowDot (londonFockAnnihilate i F) (londonFockCreate j F)=
      rowDot (londonFockAnnihilate j F) (londonFockCreate i F)) ∧
    (∀i j,rowDot (londonFockCreate i F) (londonFockCreate j F)=
      rowDot (londonFockAnnihilate j F) (londonFockAnnihilate i F)+
        (if i=j then euclidSq F else 0)):=by
  constructor
  · intro i j
    rw [←london_fock_adjoint j (londonFockAnnihilate i F) F,
      ←london_fock_adjoint i (londonFockAnnihilate j F) F,london_fock_annihilate_commute j i]
  · intro i j
    rw [actual_row_dot_symm (londonFockCreate i F) (londonFockCreate j F),
      ←london_fock_adjoint i (londonFockCreate j F) F]
    by_cases h:i=j
    · subst j
      simp only [if_pos rfl]
      have H:rowDot (londonFockAnnihilate i F) (londonFockAnnihilate i F)=
          rowDot (londonFockCreate i (londonFockAnnihilate i F)) F:=by
        rw [london_fock_adjoint i F (londonFockAnnihilate i F),actual_row_dot_symm]
      rw [H]
      unfold rowDot euclidSq
      simp [london_fock_diagonal i F (fun n=>hF n i),add_mul,Finset.sum_add_distrib,pow_two]
    · rw [london_fock_mixed_distinct i j h]
      simp [h]
      rw [actual_row_dot_symm (londonFockCreate j (londonFockAnnihilate i F)) F]
      exact (london_fock_adjoint j F (londonFockAnnihilate i F)).symm

#print axioms actual_london_fock_CCR
end
end LondonLower
