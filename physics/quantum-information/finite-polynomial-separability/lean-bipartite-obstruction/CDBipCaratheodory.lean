import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

open Set
open scoped BigOperators
noncomputable section
namespace CDBipartite

theorem exact_compact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  by_cases hS' : S.Nonempty
  · obtain ⟨z0,hz0⟩ := hS'
    let n := Module.finrank ℝ E + 1
    let K := stdSimplex ℝ (Fin n) ×ˢ (Set.univ.pi (fun _ : Fin n=>S))
    let g := fun rv : (Fin n→ℝ) × (Fin n→E) => ∑ i, rv.1 i • rv.2 i
    have hK : IsCompact K := (isCompact_stdSimplex (ι := Fin n)).prod
      (by
        convert (isCompact_pi_infinite (fun _ : Fin n => hS)) using 1
        ext v
        simp [Set.mem_pi])
    have hg : Continuous g := by
      unfold g
      fun_prop
    have hEq : g '' K = convexHull ℝ S := by
      apply le_antisymm
      · rintro _ ⟨⟨w,z⟩,⟨hw,hz⟩,rfl⟩
        exact (convex_convexHull ℝ S).sum_mem (fun i _=>hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ S (hz i (by simp)))
      · intro x hx
        obtain ⟨I,hI,z,w,hz,hInd,hw,hws,hwz⟩ := eq_pos_convex_span_of_mem_convexHull hx
        letI : Fintype I := hI
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
          (by
            have h := hInd.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
            simpa [n] using h : Fintype.card I ≤ Fintype.card (Fin n))
        let W := Function.extend e w (fun _=>0)
        let Z := Function.extend e z (fun _=> z0)
        have hW (i : I) : W (e i)=w i := e.injective.extend_apply w _ _
        have hZ (i : I) : Z (e i)=z i := e.injective.extend_apply z _ _
        have hW0 (i : Fin n) (hi : i∉Set.range e) : W i=0 := Function.extend_apply' _ _ _ hi
        have hZ0 (i : Fin n) (hi : i∉Set.range e) : Z i=z0 := Function.extend_apply' _ _ _ hi
        have hWp (i : Fin n) : 0≤W i := by
          by_cases hi : i∈ Set.range e
          · obtain ⟨j,rfl⟩ := hi; rw [hW]; exact (hw j).le
          · rw [hW0 i hi]
        have hZp (i : Fin n) : Z i∈S := by
          by_cases hi : i∈ Set.range e
          · obtain ⟨j,rfl⟩ := hi; rw [hZ]; exact hz ⟨j,rfl⟩
          · rw [hZ0 i hi]; exact hz0
        have sumW : ∑ i, W i = 1 := by
          rw [←hws]
          exact (Fintype.sum_of_injective e e.injective w W
            (fun i hi=>hW0 i hi) (fun i=>(hW i).symm)).symm
        have sumWZ : g (W,Z)=x := by
          rw [←hwz]
          exact (Fintype.sum_of_injective e e.injective (fun i=>w i • z i) (fun i=>W i • Z i)
            (fun i hi=>by simp [hW0 i hi]) (fun i=>by simp [hW,hZ])).symm
        exact ⟨(W,Z),⟨⟨hWp,sumW⟩,fun i _=>hZp i⟩,sumWZ⟩
    rw [←hEq]
    exact hK.image hg
  · rw [Set.not_nonempty_iff_eq_empty.mp hS',convexHull_empty]
    exact isCompact_empty

#print axioms exact_compact_convexHull
end CDBipartite
