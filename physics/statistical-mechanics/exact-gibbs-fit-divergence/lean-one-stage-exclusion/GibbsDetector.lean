import GibbsBlockOrbit
import GibbsFlip
open scoped BigOperators
open Fin.NatCast
namespace GibbsFit.Binary
variable {k : ℕ}
noncomputable def localBlockEnergy (f : Block k → ℝ) (x : Configuration) : ℝ :=
  ∑ j : Fin (k+1), f (fun i => x ((i.val:ℤ)-(j.val:ℤ)))

def castOffset (N : ℕ) [NeZero N] (j : ℤ) : Fin N :=
  (ZMod.finEquiv N).symm (j:ZMod N)
theorem castOffset_zero (N : ℕ) [NeZero N] : castOffset N 0 = 0 := by
  change (ZMod.finEquiv N).symm ((0:ℤ):ZMod N) = 0
  rw [Int.cast_zero,map_zero]

theorem cyclicEmbedding_zero_eq_castOffset {N : ℕ} [NeZero N] (u : Fin N → Bool) (j : ℤ) :
    cyclicEmbedding u 0 j = u (castOffset N j) := by
  unfold cyclicEmbedding castOffset
  rw [show ZMod.finEquiv N (0 : Fin N) = 0 by
    exact (ZMod.finEquiv N).map_zero, zero_add]

theorem castOffset_nat (N : ℕ) [NeZero N] (j : ℕ) : castOffset N (j:ℤ) = (j:Fin N) := by
  apply (ZMod.finEquiv N).injective
  rw [castOffset,RingEquiv.apply_symm_apply,Int.cast_natCast]
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl
theorem castOffset_sub (N : ℕ) [NeZero N] (a b : ℤ) :
    castOffset N (a-b) = castOffset N a-castOffset N b := by
  simp [castOffset,Int.cast_sub,map_sub]
theorem castOffset_add (N : ℕ) [NeZero N] (a b : ℤ) :
    castOffset N (a+b) = castOffset N a+castOffset N b := by
  simp [castOffset,Int.cast_add,map_add]

theorem window_cyclic_cast {n : ℕ} (u : Fin (n+k+1)→Bool) (i : Fin (n+k+1)) (j : Fin (k+1)) :
    cyclicWindow u i j = u (i+(j.val:Fin (n+k+1))) := by
  apply congrArg u
  apply Fin.ext
  dsimp [cyclicWindow]
  simp [Fin.add_def,Nat.add_mod_mod]

theorem cyclicEnergy_update_cost (f : Block k → ℝ) (n : ℕ) (u : Fin (n+k+1) → Bool) :
    cyclicEnergy f (Function.update u 0 true) - cyclicEnergy f (Function.update u 0 false) =
      localBlockEnergy f (cyclicEmbedding (Function.update u 0 true) 0) -
        localBlockEnergy f (cyclicEmbedding (Function.update u 0 false) 0) := by
  classical
  let N := n+k+1
  let c (a : Fin N) := f (cyclicWindow (Function.update u 0 true) a) -
                        f (cyclicWindow (Function.update u 0 false) a)
  let r (j : Fin (k+1)) : Fin N := -(j.val:Fin N)
  have hr : Function.Injective r := by
    intro i j h
    have hh := congrArg Neg.neg h
    have he : (i.val:Fin N) = (j.val:Fin N) := by simpa [r] using hh
    apply Fin.ext
    have hhi : i.val < N := by dsimp [N]; omega
    have hhj : j.val < N := by dsimp [N]; omega
    have hh₁ := congrArg (fun x : Fin N => x.val) he
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt hhi,Nat.mod_eq_of_lt hhj] using hh₁
  have hz (a : Fin N) (ha : a ∉ Finset.univ.image r) : c a = 0 := by
    have h (j : Fin (k+1)) : a+(j.val:Fin N) ≠ 0 := by
      intro he
      have he' : a = r j := by simpa only [r] using eq_neg_of_add_eq_zero_left he
      exact ha (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he'.symm⟩)
    have he : cyclicWindow (Function.update u 0 true) a =
        cyclicWindow (Function.update u 0 false) a := by
      funext j
      rw [window_cyclic_cast,window_cyclic_cast]
      simp [Function.update_of_ne (h j)]
    dsimp [c]; rw [he,sub_self]
  have hsum : (∑ a : Fin N, c a) = ∑ j : Fin (k+1), c (r j) := by
    rw [← Finset.sum_image (fun x _ y _ h => hr h)]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hz a ha)
  have hup (b : Bool) (j : Fin (k+1)) :
      cyclicWindow (Function.update u 0 b) (r j) =
          fun i => cyclicEmbedding (Function.update u 0 b) 0 ((i.val:ℤ)-(j.val:ℤ)) := by
    funext i
    rw [window_cyclic_cast]
    apply congrArg (Function.update u 0 b)
    simp only [cyclicEmbedding,map_zero,zero_add]
    change r j+(i.val:Fin N) = castOffset N ((i.val:ℤ)-(j.val:ℤ))
    rw [castOffset_sub,castOffset_nat,castOffset_nat]
    dsimp [r]
    rw [sub_eq_add_neg,add_comm]
  simp only [cyclicEnergy,localBlockEnergy,← Finset.sum_sub_distrib]
  exact hsum.trans (Finset.sum_congr rfl (fun j _ => by simp only [c,hup]))

theorem signed_offset_injective_in_central {N k : ℕ} [NeZero N] (hn : 2*k<N) :
    Function.Injective (fun j : {j : ℤ // -(k:ℤ) ≤ j ∧ j ≤ k} => castOffset N j.val) := by
  intro i j h
  apply Subtype.ext
  have hEq := congrArg (ZMod.finEquiv N) h
  simp only [castOffset,RingEquiv.apply_symm_apply] at hEq
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i.val j.val N).mp hEq
  have hs : (j.val-i.val).natAbs < (N:ℤ).natAbs := by
    have hi := i.property
    have hj := j.property
    omega
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hs)).symm

theorem cyclic_embedding_realizes_neighborhood (k : ℕ) (x : Configuration) :
    ∃ u : Fin (k+k+1)→Bool, ∀ j : ℤ, -(k:ℤ) ≤ j → j ≤ k →
      cyclicEmbedding u 0 j=x j := by
  classical
  let idx (j : {j : ℤ // -(k:ℤ) ≤ j ∧ j ≤ k}) := castOffset (k+k+1) j.val
  let u := Function.extend idx (fun j => x j.val) (fun _ => false)
  have hIdx : Function.Injective idx := signed_offset_injective_in_central (by omega)
  refine ⟨u,fun j hj hj' => ?_⟩
  have he : cyclicEmbedding u 0 j = u (castOffset (k+k+1) j) := cyclicEmbedding_zero_eq_castOffset u j
  rw [he]
  exact hIdx.extend_apply (fun j => x j.val) (fun _ => false) ⟨j,hj,hj'⟩

theorem cyclic_update_agrees_local (k : ℕ) (x : Configuration) (b : Bool)
    (u : Fin (k+k+1)→Bool)
    (hu : ∀ j : ℤ, -(k:ℤ) ≤ j → j ≤ k → cyclicEmbedding u 0 j=x j) :
    ∀ j : ℤ, -(k:ℤ) ≤ j → j ≤ k →
      cyclicEmbedding (Function.update u 0 b) 0 j=GibbsFlip.put x b j := by
  intro j hj hj'
  have he : cyclicEmbedding (Function.update u 0 b) 0 j =
      (Function.update u 0 b) (castOffset (k+k+1) j) := cyclicEmbedding_zero_eq_castOffset _ _
  rw [he]
  by_cases h : j=0
  · subst j
    rw [castOffset_zero]
    simp [GibbsFlip.put]
  · have h' : castOffset (k+k+1) j ≠ 0 := by
      intro hh
      have hx : castOffset (k+k+1) 0 = 0 := castOffset_zero _
      have hi : Function.Injective
          (fun p : {z : ℤ // -(k:ℤ) ≤ z ∧ z ≤ k} => castOffset (k+k+1) p.val) :=
        signed_offset_injective_in_central (by omega)
      let a : {z : ℤ // -(k:ℤ) ≤ z ∧ z ≤ k} := ⟨j,hj,hj'⟩
      let b : {z : ℤ // -(k:ℤ) ≤ z ∧ z ≤ k} := ⟨0,by omega⟩
      have hab : a = b := @hi a b (show castOffset (k+k+1) j=castOffset (k+k+1) 0 by rw [hh,hx])
      exact h (congrArg (fun z : {z : ℤ // -(k:ℤ) ≤ z ∧ z ≤ k} => z.val) hab)
    rw [Function.update_of_ne h']
    simpa only [cyclicEmbedding_zero_eq_castOffset,GibbsFlip.put,if_neg h] using hu j hj hj'

theorem localBlock_local (f : Block k → ℝ) :
    GibbsFlip.Local k (localBlockEnergy f) := by
  intro x y h
  unfold localBlockEnergy
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg f
  funext i
  exact h _ (by omega) (by omega)
end GibbsFit.Binary
