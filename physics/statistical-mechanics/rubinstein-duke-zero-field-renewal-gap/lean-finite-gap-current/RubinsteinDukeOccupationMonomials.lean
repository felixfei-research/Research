import RubinsteinDukeAttainedGap
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset
open scoped BigOperators
namespace RubinsteinDuke
section OccupancyMonomials
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def indicatorAt (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0
def centeredAt (ρ : ℝ) (S : Finset ι) (i : ι) : ℝ := indicatorAt S i - ρ
noncomputable def centeredChar (ρ : ℝ) (J S : Finset ι) : ℝ := ∏ i ∈ J, centeredAt ρ S i
noncomputable def occLift (ρ : ℝ) : (Finset ι → ℝ) →ₗ[ℝ] (Finset ι → ℝ) where
  toFun c S := ∑ J : Finset ι, c J * centeredChar ρ J S
  map_add' c d := by funext S; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a c := by funext S; simp [mul_assoc,Finset.mul_sum]

noncomputable def deltaCoeff (ρ : ℝ) (T J : Finset ι) : ℝ :=
  (∏ i ∈ J, (if i ∈ T then 1 else -1)) *
    ∏ i ∈ (Finset.univ : Finset ι) \ J, (if i ∈ T then ρ else 1-ρ)

theorem centered_delta_expansion (ρ : ℝ) (T S : Finset ι) :
    occLift ρ (deltaCoeff ρ T) S = if T = S then 1 else 0 := by
  classical
  have hprod : (∏ i : ι, (if i ∈ T then indicatorAt S i else 1-indicatorAt S i)) =
      if T = S then 1 else 0 := by
    split_ifs with h
    · subst T
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ S <;> simp [indicatorAt,hi]
    · have hdiff : ∃ i, (i ∈ T ∧ i ∉ S) ∨ (i ∈ S ∧ i ∉ T) := by
        by_contra! hn
        apply h
        ext i
        exact ⟨(hn i).1,(hn i).2⟩
      obtain ⟨i,hi⟩ := hdiff
      apply Finset.prod_eq_zero (mem_univ i)
      rcases hi with ⟨ht,hs⟩|⟨hs,ht⟩ <;> simp [indicatorAt,ht,hs]
  rw [← hprod]
  have ha (i : ι) :
      (if i ∈ T then indicatorAt S i else 1-indicatorAt S i) =
      (if i ∈ T then 1 else -1) * centeredAt ρ S i + (if i ∈ T then ρ else 1-ρ) := by
    by_cases hi : i ∈ T <;> simp [hi,centeredAt]
  simp_rw [ha]
  rw [Finset.prod_add]
  change (∑ J : Finset ι, deltaCoeff ρ T J * centeredChar ρ J S) = _
  have huniv : (Finset.univ : Finset ι).powerset = (Finset.univ : Finset (Finset ι)) := by
    ext J; simp
  rw [huniv]
  apply Finset.sum_congr rfl
  intro J _
  simp only [deltaCoeff,centeredChar,Finset.prod_mul_distrib]
  ring

theorem occLift_surjective (ρ : ℝ) : Function.Surjective (occLift (ι:=ι) ρ) := by
  classical
  intro F
  let c : Finset ι → ℝ := ∑ T : Finset ι, F T • deltaCoeff ρ T
  refine ⟨c,?_⟩
  funext S
  change occLift ρ c S = F S
  rw [show c = ∑ T : Finset ι, F T • deltaCoeff ρ T from rfl,map_sum]
  simp_rw [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,centered_delta_expansion,mul_ite,mul_one,mul_zero]
  simp

theorem occLift_injective (ρ : ℝ) : Function.Injective (occLift (ι:=ι) ρ) :=
  LinearMap.injective_iff_surjective.mpr (occLift_surjective ρ)

def occEdge (i j : ι) (F : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  F (S.map (Equiv.swap i j).toEmbedding) - F S

def occEnd (d : ℝ) (i : ι) (F : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  if i ∈ S then F (S.erase i) - F S else (2*d) * (F (insert i S) - F S)

omit [Fintype ι] in
theorem centeredChar_swap (ρ : ℝ) (i j : ι) (J S : Finset ι) :
    centeredChar ρ J (S.map (Equiv.swap i j).toEmbedding) =
      centeredChar ρ (J.map (Equiv.swap i j).toEmbedding) S := by
  unfold centeredChar
  rw [Finset.prod_map]
  apply Finset.prod_congr rfl
  intro r _
  simp [centeredAt,indicatorAt, Finset.mem_map_equiv]

omit [Fintype ι] in
theorem centeredChar_erase_unmarked (ρ : ℝ) (i : ι) (J S : Finset ι) (h : i ∉ J) :
    centeredChar ρ J (S.erase i) = centeredChar ρ J S := by
  unfold centeredChar
  apply Finset.prod_congr rfl
  intro r hr
  have hri : r ≠ i := fun he => h (he ▸ hr)
  simp [centeredAt,indicatorAt,mem_erase,hri]

omit [Fintype ι] in
theorem centeredChar_insert_unmarked (ρ : ℝ) (i : ι) (J S : Finset ι) (h : i ∉ J) :
    centeredChar ρ J (insert i S) = centeredChar ρ J S := by
  unfold centeredChar
  apply Finset.prod_congr rfl
  intro r hr
  have hri : r ≠ i := fun he => h (he ▸ hr)
  simp [centeredAt,indicatorAt,hri]

omit [Fintype ι] in
theorem centeredChar_factor (ρ : ℝ) (i : ι) (J S : Finset ι) (hi : i ∈ J) :
    centeredChar ρ J S = centeredAt ρ S i * centeredChar ρ (J.erase i) S := by
  unfold centeredChar
  exact (Finset.mul_prod_erase J (centeredAt ρ S) hi).symm

noncomputable def occDensity (d : ℝ) : ℝ := 2*d/(2*d+1)

omit [Fintype ι] in
theorem occEnd_centeredChar (d : ℝ) (hd : 0 ≤ d) (i : ι) (J S : Finset ι) :
    occEnd d i (centeredChar (occDensity d) J) S =
      if i ∈ J then -(2*d+1) * centeredChar (occDensity d) J S else 0 := by
  let ρ := occDensity d
  have hk : (2*d+1) ≠ 0 := by positivity
  have hr : (2*d+1)*ρ = 2*d := by unfold ρ occDensity; field_simp
  have hr' : (2*d+1)*(1-ρ) = 1 := by linarith only [hr]
  by_cases hj : i ∈ J
  · rw [if_pos hj]
    unfold occEnd
    by_cases hs : i ∈ S
    · rw [if_pos hs, centeredChar_factor _ i _ _ hj, centeredChar_factor _ i _ _ hj,
        centeredChar_erase_unmarked _ i _ _ (notMem_erase i J)]
      change (centeredAt ρ (S.erase i) i) * centeredChar ρ (J.erase i) S -
        (centeredAt ρ S i) * centeredChar ρ (J.erase i) S =
        -(2*d+1) * ((centeredAt ρ S i) * centeredChar ρ (J.erase i) S)
      simp only [centeredAt,indicatorAt,notMem_erase,if_false,hs,if_true]
      rw [← mul_assoc,show -(2*d+1)*(1-ρ) = -1 by linarith only [hr']]
      ring
    · rw [if_neg hs, centeredChar_factor _ i _ _ hj, centeredChar_factor _ i _ _ hj,
        centeredChar_insert_unmarked _ i _ _ (notMem_erase i J)]
      change 2*d * (centeredAt ρ (insert i S) i * centeredChar ρ (J.erase i) S -
        centeredAt ρ S i * centeredChar ρ (J.erase i) S) =
        -(2*d+1)*(centeredAt ρ S i * centeredChar ρ (J.erase i) S)
      simp only [centeredAt,indicatorAt,mem_insert_self,if_true,hs,if_false,zero_sub]
      rw [← mul_assoc,show -(2*d+1)*(-ρ)=2*d by linarith only [hr]]
      ring
  · rw [if_neg hj]
    by_cases hs : i ∈ S <;>
      simp [occEnd,hs,centeredChar_erase_unmarked _ i _ _ hj,
      centeredChar_insert_unmarked _ i _ _ hj]

theorem occLift_swap (ρ : ℝ) (i j : ι) (c : Finset ι → ℝ) (S : Finset ι) :
    occLift ρ c (S.map (Equiv.swap i j).toEmbedding) =
      occLift ρ (fun J => c (J.map (Equiv.swap i j).toEmbedding)) S := by
  classical
  let e := (Equiv.swap i j).finsetCongr
  have he (J : Finset ι) : e (e J) = J := by
    change (J.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding = J
    have ht : (Equiv.swap i j).toEmbedding.trans (Equiv.swap i j).toEmbedding =
      Function.Embedding.refl ι := by ext z; simp
    rw [Finset.map_map,ht,Finset.map_refl]
  change (∑ J : Finset ι, c J * centeredChar ρ J (S.map (Equiv.swap i j).toEmbedding)) =
    ∑ J : Finset ι, c (e J) * centeredChar ρ J S
  simp_rw [centeredChar_swap]
  have hh := e.sum_comp (fun J => c J * centeredChar ρ (e J) S)
  simp_rw [he] at hh
  exact hh.symm

theorem occEnd_occLift (d : ℝ) (hd : 0 ≤ d) (i : ι) (c : Finset ι → ℝ) (S : Finset ι) :
    occEnd d i (occLift (occDensity d) c) S =
      occLift (occDensity d) (fun J => if i ∈ J then -(2*d+1)*c J else 0) S := by
  classical
  have hl : occEnd d i (occLift (occDensity d) c) S =
      ∑ J : Finset ι, c J * occEnd d i (centeredChar (occDensity d) J) S := by
    by_cases hs : i∈S
    · simp only [occEnd,if_pos hs]
      change (∑ J : Finset ι, c J * centeredChar (occDensity d) J (S.erase i)) -
         (∑ J : Finset ι, c J * centeredChar (occDensity d) J S) = _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro J _
      ring
    · simp only [occEnd,if_neg hs]
      change (2*d)*((∑ J : Finset ι, c J * centeredChar (occDensity d) J (insert i S)) -
         (∑ J : Finset ι, c J * centeredChar (occDensity d) J S)) = _
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      ring
  rw [hl]
  simp_rw [occEnd_centeredChar d hd]
  change (∑ J : Finset ι, c J * (if i ∈ J then -(2*d+1)*centeredChar (occDensity d) J S else 0)) =
      ∑ J : Finset ι, (if i ∈ J then -(2*d+1)*c J else 0)*centeredChar (occDensity d) J S
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : i ∈ J
  · simp [h]; ring
  · simp [h]

end OccupancyMonomials

def actualOccupancyGenerator (n : ℕ) (d : ℝ) (F : Finset (Fin (n+1)) → ℝ)
    (S : Finset (Fin (n+1))) : ℝ :=
  (∑ i : Fin n, occEdge i.castSucc i.succ F S) + occEnd d 0 F S + occEnd d (Fin.last n) F S

noncomputable def centeredKilledSubsetGenerator (n : ℕ) (d : ℝ) (c : Finset (Fin (n+1)) → ℝ)
    (J : Finset (Fin (n+1))) : ℝ :=
  (∑ i : Fin n, (c (J.map (Equiv.swap i.castSucc i.succ).toEmbedding) - c J)) +
    (if 0 ∈ J then -(2*d+1)*c J else 0) +
    (if Fin.last n ∈ J then -(2*d+1)*c J else 0)

theorem actual_occupancy_centered_subset_intertwining (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (c : Finset (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) :
    actualOccupancyGenerator n d (occLift (occDensity d) c) S =
      occLift (occDensity d) (centeredKilledSubsetGenerator n d c) S := by
  unfold actualOccupancyGenerator occEdge centeredKilledSubsetGenerator
  simp_rw [occLift_swap,occEnd_occLift d hd]
  have h1 (i : Fin n) : occLift (occDensity d) (fun J => c (J.map (Equiv.swap i.castSucc i.succ).toEmbedding)) S -
      occLift (occDensity d) c S =
      occLift (occDensity d) (fun J => c (J.map (Equiv.swap i.castSucc i.succ).toEmbedding) - c J) S := by
    rw [← Pi.sub_def,map_sub,Pi.sub_apply]
  simp_rw [h1]
  rw [← Finset.sum_apply,← map_sum,← Pi.add_apply,← Pi.add_apply,← map_add,← map_add]
  apply congrArg (fun x => occLift (occDensity d) x S)
  funext J
  simp only [Pi.add_apply,Finset.sum_apply]

end RubinsteinDuke

#print axioms RubinsteinDuke.centered_delta_expansion
#print axioms RubinsteinDuke.occLift_injective
#print axioms RubinsteinDuke.occEnd_centeredChar
#print axioms RubinsteinDuke.actual_occupancy_centered_subset_intertwining
