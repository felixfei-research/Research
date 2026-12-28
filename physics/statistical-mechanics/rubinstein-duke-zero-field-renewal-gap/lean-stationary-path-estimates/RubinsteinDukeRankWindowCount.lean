import RubinsteinDukePathWordLaw
open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem rd_rank_window_count {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    ((Finset.univ : Finset {r//r∈S}).filter (fun r=>
      (rdRankWindow S as).1≤(actualRank S r.val:ℤ) ∧
      (actualRank S r.val:ℤ)≤(rdRankWindow S as).2)).card =
      ((rdRankWindow S as).2+1-(rdRankWindow S as).1).toNat:=by
  classical
  rw [←Int.card_Icc]
  apply Finset.card_bij (fun r _=>(actualRank S r.val:ℤ))
  · intro r hr
    exact mem_Icc.mpr (mem_filter.mp hr).2
  · intro a ha b hb he
    apply rd_rank_index_injective S
    apply Fin.ext
    change actualRank S a.val-1=actualRank S b.val-1
    omega
  · intro j hj
    have h:=mem_Icc.mp hj
    have hw:=rd_rank_window_bounds S as
    let k:Fin S.card:=⟨(j-1).toNat,by omega⟩
    let r: {r//r∈S}:=(rdUniformRankEquiv S).symm k
    have hk:rdActualRankIndex S r=k:=(rdUniformRankEquiv S).apply_symm_apply k
    have he:actualRank S r.val-1=(j-1).toNat:=congrArg Fin.val hk
    have hb:=actualRank_valid S r.val r.property
    have hEq:(actualRank S r.val:ℤ)=j:=by omega
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,by simpa [hEq] using h⟩,hEq⟩

/-- Exactly the fraction of initially occupied ranks that survive the complete
native attempt word, including the case of an empty occupation. -/
theorem rd_actual_uniform_rank_word_survival (n:ℕ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    (∑ r:{r//r∈S},if rdAttemptWordMark S (some r.val) as=none then (0:ℝ) else 1)/(S.card:ℝ)=
      (((rdRankWindow S as).2+1-(rdRankWindow S as).1).toNat:ℝ)/(S.card:ℝ):=by
  congr 1
  have H:∀ r:{r//r∈S},(if rdAttemptWordMark S (some r.val) as=none then (0:ℝ) else 1)=
      if (rdRankWindow S as).1≤(actualRank S r.val:ℤ) ∧
      (actualRank S r.val:ℤ)≤(rdRankWindow S as).2 then 1 else 0:=by
    intro r
    have e:=rd_actual_attempt_word_survival_iff S r.val r.property as
    by_cases h:rdAttemptWordMark S (some r.val) as=none
    · have hn:¬((rdRankWindow S as).1≤(actualRank S r.val:ℤ) ∧ (actualRank S r.val:ℤ)≤(rdRankWindow S as).2):=fun hh=>(e.mpr hh) h
      simp [h,hn]
    · simp [h,e.mp h]
  simp_rw [H]
  rw [Finset.sum_boole,rd_rank_window_count]

#print axioms rd_rank_window_count
#print axioms rd_actual_uniform_rank_word_survival
end RubinsteinDuke
