import RKStrictGram
namespace RKUniform
open scoped BigOperators
noncomputable section
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
theorem strict_stage_witness_with_zero_sample
    (A : Tableau n) (hred : ReducedKeys A) (ρ : ℝ) (hρ : 0 < ρ)
    (hground : ∀ i, A.c i = 0 → A.a i ≠ 0)
    (hdim : n ≤ Module.finrank ℝ H) :
    ∃ p : Fin n → H, LinearIndependent ℝ p ∧
      (∀ i, A.c i = 0 → dist (p i) 0 < ρ*dist (∑ l,A.a i l • p l) 0) ∧
      ∀ i j, i ≠ j → A.c i=A.c j →
        dist (p i) (p j) <
          ρ*dist (∑ k,A.a i k • p k) (∑ k,A.a j k • p k) := by
  classical
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ p : Fin k → H, LinearIndependent ℝ p ∧
        (∀ i, A.c (Fin.castLE hk i) = 0 →
          dist (p i) 0 < ρ*dist (∑ l,A.a (Fin.castLE hk i) (Fin.castLE hk l) • p l) 0) ∧
        ∀ i j, i≠j → A.c (Fin.castLE hk i)=A.c (Fin.castLE hk j) →
          dist (p i) (p j) <
            ρ*dist (∑ l, A.a (Fin.castLE hk i) (Fin.castLE hk l) • p l)
              (∑ l,A.a (Fin.castLE hk j) (Fin.castLE hk l) • p l) := by
    induction k with
    | zero => exact ⟨fun i => Fin.elim0 i, linearIndependent_empty_type,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ k ih =>
      have hkn : k ≤ n := by omega
      obtain ⟨p,hp,hanchor,hold⟩ := ih hkn
      let I (j : Fin k) := Fin.castLE hkn j
      let N := Fin.castLE hk (Fin.last k)
      let J := {j : Fin k // A.c (I j)=A.c N}
      let z (i : Fin n) := ∑ l,A.a i (I l) • p l
      have Hnew (j : J) : z N ≠ z (I j) := by
        intro he
        have hsum : (∑ l,A.a N (I l) • p l) = ∑ l,A.a (I j) (I l) • p l := he
        have heach := (Fintype.linearIndependent_iffₛ.mp hp) _ _ hsum
        have hne : N ≠ I j := by
          intro hh
          have hv := congrArg Fin.val hh
          change k = j.val.val at hv
          omega
        apply hred N (I j) hne j.property.symm
        funext l
        by_cases hl : l.val < k
        · exact heach ⟨l.val,hl⟩
        · have hk' : k ≤ l.val := by omega
          rw [A.explicit N l hk', A.explicit (I j) l (by change j.val.val ≤ l.val; omega)]
      let S := Submodule.span ℝ (Set.range p)
      have hS : S ≠ ⊤ := by
        intro h
        have hf : Module.finrank ℝ S = k := by
          simpa [S] using finrank_span_eq_card hp
        rw [h,finrank_top] at hf
        omega
      have hzN (ht : A.c N = 0) : z N ≠ 0 := by
        intro hz
        have hsum : (∑ l,A.a N (I l) • p l) = ∑ l : Fin k,(0 : ℝ) • p l := by
          simpa using hz
        have heach := (Fintype.linearIndependent_iffₛ.mp hp) _ _ hsum
        apply hground N ht
        funext l
        by_cases hl : l.val < k
        · exact heach ⟨l.val,hl⟩
        · exact A.explicit _ _ (by change k ≤ l.val; omega)
      have hnext : ∃ q : H, q ∉ S ∧
          (∀ j : J, dist q (p j) < ρ*dist (z N) (z (I j))) ∧
          (A.c N = 0 → dist q 0 < ρ*dist (z N) 0) := by
        by_cases ht : A.c N = 0
        · let U : Option J → H := fun j => j.elim 0 (fun l => z (I l))
          let V : Option J → H := fun j => j.elim 0 (fun l => p l)
          have hstrict : ∀ i j : Option J, i ≠ j → dist (V i) (V j) < ρ*dist (U i) (U j) := by
            intro i j hij
            cases i with
            | none =>
              cases j with
              | none => exact (hij rfl).elim
              | some j => simpa [U,V,dist_comm] using hanchor j (j.property.trans ht)
            | some i =>
              cases j with
              | none => simpa [U,V] using hanchor i (i.property.trans ht)
              | some j =>
                simpa [U,V] using hold i j (fun e => hij (congrArg some (Subtype.ext e)))
                  (i.property.trans j.property.symm)
          have hznew : ∀ i : Option J, z N ≠ U i := by
            intro i
            cases i with
            | none => exact hzN ht
            | some i => exact Hnew i
          obtain ⟨q,hq,hnq⟩ :=
            RKExactExtension.next_strict_sample_outside_span U V (z N) S hS ρ hρ hstrict hznew
          exact ⟨q,hq,fun j => hnq (some j),fun _ => hnq none⟩
        · obtain ⟨q,hq,hnq⟩ := RKExactExtension.next_strict_sample_outside_span
            (fun j : J => z (I j)) (fun j : J => p j) (z N) S hS ρ hρ
            (fun i j hij => hold i j (fun e => hij (Subtype.ext e)) (i.property.trans j.property.symm)) Hnew
          exact ⟨q,hq,hnq,fun h => (ht h).elim⟩
      obtain ⟨q,hq,hnq,hqa⟩ := hnext
      let p' : Fin (k+1) → H := Fin.snoc p q
      refine ⟨p',linearIndependent_fin_snoc.mpr ⟨hp,hq⟩,?_⟩
      have hstate (i : Fin (k+1)) :
          (∑ l, A.a (Fin.castLE hk i) (Fin.castLE hk l) • p' l) = z (Fin.castLE hk i) := by
        rw [Fin.sum_univ_castSucc]
        have hzero : A.a (Fin.castLE hk i) N = 0 :=
          A.explicit _ _ (by change i.val≤k; omega)
        simp [N] at hzero
        change (∑ l : Fin k, A.a (Fin.castLE hk i) (I l) • p' l.castSucc) +
          A.a (Fin.castLE hk i) N • p' (Fin.last k) = _
        rw [hzero,zero_smul,add_zero]
        simp [p',z]
      constructor
      · intro i
        induction i using Fin.lastCases with
        | last =>
            intro ht
            rw [hstate]
            simpa [p',N] using hqa ht
        | cast j =>
            intro ht
            rw [hstate]
            simpa [p',z,I] using hanchor j ht
      · intro i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> intro hij ht
        · exact (hij rfl).elim
        · rename_i j
          rw [hstate,hstate]
          change A.c N=A.c (I j) at ht
          have h := hnq ⟨j,ht.symm⟩
          simpa [p',N,I] using h
        · rename_i i
          rw [hstate,hstate]
          change A.c (I i)=A.c N at ht
          have h := hnq ⟨i,ht⟩
          simpa [p',N,I,dist_comm] using h
        · rename_i i j
          rw [hstate,hstate]
          change A.c (I i)=A.c (I j) at ht
          have hh : i≠j := fun he' => hij (congrArg Fin.castSucc he')
          simpa [p',z,I] using hold i j hh ht
  obtain ⟨p,hp,hanchor,hq⟩ := aux n (le_refl n)
  refine ⟨p,hp,?_,?_⟩
  · simpa using hanchor
  · simpa using hq

#print axioms strict_stage_witness_with_zero_sample
end
end RKUniform
