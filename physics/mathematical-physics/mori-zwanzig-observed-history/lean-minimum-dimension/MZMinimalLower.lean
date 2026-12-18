import MZModeFilter
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped BigOperators
open MeasureTheory Set
namespace MZMemory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [AddCommGroup H] [Module ℂ H]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Isolate any one oscillation by a finite combination of genuine positive
time shifts of the same hidden state. -/
theorem isolateMode (X : ℝ → Module.End ℂ H)
    (hX : ∀ t s, X (t+s) = (X t).comp (X s))
    (B : H →ₗ[ℂ] E) (freq : J → ℝ) (hinj : Function.Injective freq)
    (S : Finset J) (j : J) (hj : j ∈ S)
    (R : J → Module.End ℂ E) (C : E →ₗ[ℂ] H)
    (hfit : ∀ x,
      TailL1 (fun t => B (X t (C x)) - ∑ k ∈ S, phase (freq k) t • R k x)) :
    ∃ F : E →ₗ[ℂ] H, ∀ x, TailL1 (fun t => B (X t (F x)) - phase (freq j) t • R j x) := by
  classical
  induction S using Finset.strongInduction generalizing R C with
  | H S ih =>
    by_cases eq : S = {j}
    · subst S
      exact ⟨C,fun x => by simpa only [Finset.sum_singleton] using hfit x⟩
    · have hex : ∃ k ∈ S, k ≠ j := by
        by_contra! hn
        exact eq (Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,hn⟩)
      obtain ⟨k,hk,hkj⟩ := hex
      obtain ⟨s,hs,hsep⟩ := phase_separate (freq j) (freq k) (fun h => Ne.symm hkj (hinj h))
      let z := phase (freq k) s
      let a := (phase (freq j) s-z)⁻¹
      let R' (l : J) := (a*(phase (freq l) s-z)) • R l
      let C' := a • ((X s).comp C - z • C)
      have he : R' j = R j := by
        have hn : phase (freq j) s-z ≠ 0 := sub_ne_zero.mpr hsep
        simp [R',a,inv_mul_cancel₀ hn]
      have hfit' (x : E) : TailL1 (fun t =>
          B (X t (C' x)) - ∑ l ∈ S.erase k, phase (freq l) t • R' l x) := by
        have hd := tailShift (hfit x) hs
        have hv := (Integrable.fun_smul a (hd.sub (Integrable.fun_smul z (hfit x))))
        have hid : (fun t => a •
             ((B (X (t+s) (C x)) - ∑ l ∈ S, phase (freq l) (t+s) • R l x) -
               z • (B (X t (C x)) - ∑ l ∈ S, phase (freq l) t • R l x))) =
            (fun t => B (X t (C' x)) -
              ∑ l ∈ S.erase k, phase (freq l) t • R' l x) := by
          funext t
          have hsum : (∑ l ∈ S, phase (freq l) t • ((phase (freq l) s-z) • R l x)) =
              ∑ l ∈ S.erase k, phase (freq l) t • ((phase (freq l) s-z) • R l x) := by
            rw [← Finset.sum_erase_add _ _ hk]
            simp [z]
          have hdif : a • ((∑ l ∈ S, phase (freq l) (t+s) • R l x) -
              z • (∑ l ∈ S, phase (freq l) t • R l x)) =
              ∑ l ∈ S.erase k, a • (phase (freq l) t • ((phase (freq l) s-z) • R l x)) := by
            rw [diff_modes,hsum,Finset.smul_sum]
          have hterms :
              (∑ k ∈ S.erase k, phase (freq k) t • R' k x) =
              ∑ k ∈ S.erase k, a • (phase (freq k) t • ((phase (freq k) s-z) • R k x)) := by
            apply Finset.sum_congr rfl
            intro l hl
            simp only [R',LinearMap.smul_apply,mul_smul]
            rw [smul_comm (phase (freq l) t) a]
          rw [hterms,←hdif,hX t s]
          simp only [C',LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub]
          module
        exact hid ▸ hv
      obtain ⟨F,hF⟩ := ih (S.erase k) (Finset.erase_ssubset hk)
        (Finset.mem_erase.mpr ⟨Ne.symm hkj,hj⟩) R' C' hfit'
      exact ⟨F,fun x => by simpa only [he] using hF x⟩

/-- The exact rank lower bound for any finite complex linear realization of
the persistent modes, up to an integrable remainder. -/
theorem hidden_dimension_lower (X : ℝ → Module.End ℂ H)
    (hX : ∀ t s, X (t+s) = (X t).comp (X s)) [Module.Finite ℂ H]
    [Module.Finite ℂ E] (B : H →ₗ[ℂ] E) (C : E →ₗ[ℂ] H)
    (freq : J → ℝ) (hinj : Function.Injective freq)
    (R : J → Module.End ℂ E)
    (hfit : ∀ x, TailL1 (fun t => B (X t (C x)) - ∑ k, phase (freq k) t • R k x)) :
    (∑ j, Module.finrank ℂ (LinearMap.range (R j))) ≤ Module.finrank ℂ H := by
  classical
  have hex (j : J) := isolateMode X hX B freq hinj Finset.univ j (Finset.mem_univ _) R C hfit
  choose F hF using hex
  have hsurj (j : J) : Function.Surjective (R j).rangeRestrict := by
    rintro ⟨v,hv⟩
    obtain ⟨x,hx⟩ := hv
    exact ⟨x,Subtype.ext hx⟩
  have hR (j : J) := (R j).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (hsurj j))
  choose Q hQ using hR
  let S := ∀ j, LinearMap.range (R j)
  let F' : S →ₗ[ℂ] H :=
    ∑ j, (F j).comp ((Q j).comp (LinearMap.proj j))
  have hF' (v : S) : F' v = ∑ j, F j (Q j (v j)) := by
    dsimp only [F']
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  have hQ' (v : S) (j : J) : R j (Q j (v j)) = (v j : E) := by
    have h := LinearMap.congr_fun (hQ j) (v j)
    exact congrArg Subtype.val h
  have hker : LinearMap.ker F' = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hE : TailL1 (fun t => ∑ j,
        (B (X t (F j (Q j (v j)))) - phase (freq j) t • (v j : E))) := by
      apply integrable_finset_sum
      intro j _
      simpa only [hQ'] using hF j (Q j (v j))
    have hzero (t : ℝ) : ∑ j, B (X t (F j (Q j (v j)))) = 0 := by
      simp_rw [← map_sum]
      rw [←hF',hv,map_zero,map_zero]
    simp only [Finset.sum_sub_distrib,hzero,zero_sub] at hE
    have hL := hE.neg
    change TailL1 (fun t => - -(∑ j,phase (freq j) t • (v j : E))) at hL
    simp only [neg_neg] at hL
    funext j
    apply Subtype.ext
    exact modal_integrable_unique Finset.univ freq hinj (fun k => (v k : E)) j (Finset.mem_univ _) hL
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)

end MZMemory
