import GibbsCenteredNeighborhood
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary

theorem castOffset_eq_of_int_modEq {N : ℕ} [NeZero N] {s t : ℤ}
    (h : castOffset N s = castOffset N t) : s % (N:ℤ) = t % (N:ℤ) := by
  have hz : (s:ZMod N) = (t:ZMod N) := by
    simpa [castOffset] using congrArg (ZMod.finEquiv N) h
  exact (ZMod.intCast_eq_intCast_iff' s t N).mp hz

theorem castOffset_injective_of_close {N : ℕ} [NeZero N] {s t : ℤ}
    (hclose : |s-t|<(N:ℤ)) (h : castOffset N s = castOffset N t) : s=t := by
  have he := castOffset_eq_of_int_modEq h
  have hmod : (s-t) % (N:ℤ)=0 := by
    rw [Int.sub_emod,he,sub_self,Int.zero_emod]
  have hn : (0:ℤ)<(N:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hq := Int.emod_add_mul_ediv (s-t) (N:ℤ)
  rw [hmod,zero_add] at hq
  have hd := abs_lt.mp hclose
  have hzero : (s-t)/(N:ℤ)=0 := by
    by_contra hf
    rcases lt_or_gt_of_ne hf with hf | hf
    · have h₁ : (N:ℤ)*((s-t)/(N:ℤ)) ≤ (N:ℤ)*(-1) :=
        mul_le_mul_of_nonneg_left (show (s-t)/(N:ℤ)≤ -1 by omega) hn.le
      linarith [hd.1]
    · have h₁ : (N:ℤ)*1 ≤ (N:ℤ)*((s-t)/(N:ℤ)) :=
        mul_le_mul_of_nonneg_left (show 1≤ (s-t)/(N:ℤ) by omega) hn.le
      linarith [hd.2]
  rw [hzero,mul_zero] at hq
  omega

theorem cyclicEmbedding_eval_castOffset {N : ℕ} [NeZero N] (u : Word (Fin N)) (i : Fin N) (z : ℤ) :
    cyclicEmbedding u i z = u (i+castOffset N z) := by
  unfold cyclicEmbedding castOffset
  rw [map_add,RingEquiv.symm_apply_apply]
theorem cyclicEmbedding_update_local {N : ℕ} [NeZero N] (u : Word (Fin N)) (i : Fin N)
    (z j : ℤ) (h : |j-z| < (N:ℤ)) (b : Bool) :
    cyclicEmbedding (update u (i+castOffset N z) b) i j =
      update (cyclicEmbedding u i) z b j := by
  by_cases hj : j=z
  · subst j
    rw [cyclicEmbedding_eval_castOffset,update_self,update_self]
  · rw [cyclicEmbedding_eval_castOffset,update_of_ne hj,cyclicEmbedding_eval_castOffset,update_of_ne]
    intro hh
    exact hj (castOffset_injective_of_close h (add_left_cancel hh))
#print axioms cyclicEmbedding_update_local
end GibbsFit.Binary

