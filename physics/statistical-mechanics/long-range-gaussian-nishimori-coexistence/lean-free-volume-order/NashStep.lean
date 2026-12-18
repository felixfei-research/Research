import NashBad

noncomputable section
namespace NishimoriOrder
open Finset
open scoped BigOperators

theorem corrected_cross_score {I J : Type*} [Fintype I] [Fintype J]
    (α : ℝ) (r : I×J → ℝ) (a : Spin I) (b : Spin J) (A B : Bool) (y : I×J → ℝ) :
    (∑ e, crossCoeff α r a b A B e * y e) =
      sign A * sign B * (∑ e, crossCoeff α r a b true true e * y e) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [crossCoeff,sign,if_true]
  split <;> split <;> ring

theorem cross_vote_correct (A B : Bool) (S : ℝ) (h : 0 < sign A * sign B * S) :
    (!(decide (0 ≤ S))) = (A ^^ B) := by
  cases A <;> cases B <;> norm_num [sign] at h ⊢
  all_goals first | (exact not_le.mpr (by linarith)) | linarith

theorem merge_count_priority {b : ℕ} (good : Spin (Fin b))
    (h : 3 * NishimoriMerge.size (fun i => !good i) < b) :
    2 * NishimoriMerge.size (fun i => !good i) < NishimoriMerge.size good := by
  have E : NishimoriMerge.size good + NishimoriMerge.size (fun i => !good i) = b := by
    unfold NishimoriMerge.size
    rw [← Finset.sum_add_distrib]
    have H : ∀ i : Fin b, NishimoriMerge.bit (good i) + NishimoriMerge.bit (!good i) = 1 :=
      fun i => by cases hi : good i <;> simp [hi,NishimoriMerge.bit]
    simp [H]
  linarith

#print axioms cross_vote_correct
end NishimoriOrder

namespace NishimoriOrder
open Finset
open scoped BigOperators

def mergedOverlaps {b l : ℕ} (a x : Fin b → Spin (Fin l)) (v : Spin (Fin b)) : ℝ :=
  ∑ i, corrOverlap (a i) (x i) (v i)

theorem corrOverlap_abs_le {l : ℕ} (a x : Spin (Fin l)) (A : Bool) :
    |corrOverlap a x A| ≤ l := by
  unfold corrOverlap
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul])

theorem corrOverlap_xor {l : ℕ} (a x : Spin (Fin l)) (A B : Bool) :
    sign B * corrOverlap a x (A ^^ B) = -corrOverlap a x A := by
  unfold corrOverlap
  rw [Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases A <;> cases B <;> cases a i <;> cases x i <;> norm_num [sign]

theorem merged_overlap_bound {b l : ℕ} (a x : Fin b → Spin (Fin l))
    (v good truth : Spin (Fin b)) (σ : ℝ)
    (hg : ∀ i, good i = true → (l:ℝ)*σ ≤ corrOverlap (a i) (x i) (truth i))
    (h : ∃ s : Bool, ∀ i, good i = true → v i = (truth i ^^ s)) :
    (b:ℝ)*l*σ - (↑(NishimoriMerge.size (fun i => !good i)):ℝ)*l*(σ+1) ≤
      |mergedOverlaps a x v| := by
  obtain ⟨s,hs⟩ := h
  have H (i : Fin b) :
      (l:ℝ)*σ - (↑(NishimoriMerge.bit (!good i)):ℝ)*l*(σ+1) ≤
        -sign s * corrOverlap (a i) (x i) (v i) := by
    by_cases hi : good i = true
    · simp only [hi,Bool.not_true,NishimoriMerge.bit,Bool.false_eq_true,if_false,Int.cast_zero,zero_mul,sub_zero,hs i hi]
      rw [neg_mul,corrOverlap_xor,neg_neg]
      exact hg i hi
    · have hf : good i = false := Bool.eq_false_iff.mpr hi
      simp only [hf,Bool.not_false,NishimoriMerge.bit,if_true,Int.cast_one,one_mul]
      have hb := abs_le.mp (corrOverlap_abs_le (a i) (x i) (v i))
      cases s <;> simp [sign] <;> linarith [show (l:ℝ)*σ - l*(σ+1) = -l by ring]
  have Q := Finset.sum_le_sum (s:=univ) (fun i _ => H i)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at Q
  unfold mergedOverlaps NishimoriMerge.size
  push_cast
  refine Q.trans ?_
  cases s <;> simp [sign, le_abs_self, neg_le_abs]

#print axioms merged_overlap_bound
end NishimoriOrder
