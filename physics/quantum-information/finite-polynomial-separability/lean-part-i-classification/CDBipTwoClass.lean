import CDBipTwoUnitary

open Matrix Set Complex
open scoped BigOperators ComplexOrder Kronecker
noncomputable section
namespace CDBipartite
open ChenDokovic
attribute [local instance] Classical.propDecidable
variable {P : Type*} [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)]

theorem two_cone_iff {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (A : MultiMat Y) :
    A∈coneOfMultiSep Y ↔ reindexMap (twoIndex Y e e0 e1).symm A∈sepCone r s := by
  let k := twoIndex Y e e0 e1
  have hInv (B : Matrix (PairIdx r s) (PairIdx r s) ℂ) :
      reindexMap k.symm (reindexMap k B) = B := by
    ext i j
    change B (k (k.symm i)) (k (k.symm j)) = _
    simp
  constructor
  · rintro ⟨t,ht,B,hB,rfl⟩
    refine ⟨t,ht,reindexMap k.symm B,(two_sep_iff Y e e0 e1 B).mp hB,?_⟩
    exact map_smul (reindexMap k.symm) t B
  · rintro ⟨t,ht,B,hB,he⟩
    have hh := two_sep_iff Y e e0 e1 (reindexMap k B)
    change _ ↔ reindexMap k.symm (reindexMap k B)∈sep r s at hh
    refine ⟨t,ht,reindexMap k B,hh.mpr (by rw [hInv]; exact hB),?_⟩
    have h := congrArg (reindexMap k) he
    have hA : reindexMap k (reindexMap k.symm A)=A := by
      ext i j
      change A (k.symm (k i)) (k.symm (k j)) = _
      simp
    exact hA.symm.trans (h.trans (map_smul (reindexMap k) t B))

theorem two_invariant_tests_of_pair {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (h : HasInvariantHomogeneousConeTests r s) : HasMultiHomogeneousInvariantTests Y := by
  classical
  let k := (twoIndex Y e e0 e1).symm
  obtain ⟨S,hI,hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename (coordsToMulti k)),?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨d,hd⟩,hi⟩ := hI q hq
    exact ⟨⟨d,hd.rename_isHomogeneous⟩,two_action_invariant_pullback Y e e0 e1 hi⟩
  · intro A hA
    have hK : (reindexMap k A).IsHermitian := hA.submatrix _
    have hC : A∈coneOfMultiSep Y ↔ reindexMap k A∈sepCone r s := two_cone_iff Y e e0 e1 A
    rw [hC,hS _ hK]
    constructor
    · intro h p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      rw [eval_coordsToMulti]
      exact h q hq
    · intro h p hp
      rw [←eval_coordsToMulti]
      exact h _ (Finset.mem_image_of_mem _ hp)

theorem multiInvariant_to_traceTests (h : HasMultiHomogeneousInvariantTests Y) :
    HasMultiTraceOneTests Y := by
  obtain ⟨S,_,hS⟩ := h
  refine ⟨S,?_⟩
  intro A hA hTr
  rw [normalized_multiSep_iff Y hTr,multi_cone_exact Y]
  exact hS A hA

theorem two_site_classification {r s : ℕ} (e : Fin 2 ≃ P)
    (e0 : Y (e 0) ≃ Fin (r+1)) (e1 : Y (e 1) ≃ Fin (s+1))
    (h22 : LowDimTransposeSufficiency 1) (h23 : LowDimTransposeSufficiency 2) :
    (HasMultiTraceOneTests Y ↔ r*s≤2) ∧ (HasMultiDensityTests Y ↔ r*s≤2) ∧
    (HasMultiHomogeneousInvariantTests Y ↔ r*s≤2) := by
  obtain ⟨_,hd,hc⟩ := bipartite_classification r s h22 h23
  have hD := (two_density_tests_iff Y e e0 e1).trans hd
  have hC (hh : r*s≤2) : HasMultiHomogeneousInvariantTests Y :=
    two_invariant_tests_of_pair Y e e0 e1 (hc.mpr hh)
  exact ⟨⟨fun h=>hD.mp (multiTraceOne_tests_to_density Y h),
    fun h=>multiInvariant_to_traceTests Y (hC h)⟩,hD,
    ⟨fun h=>hD.mp (multiTraceOne_tests_to_density Y (multiInvariant_to_traceTests Y h)),hC⟩⟩

#print axioms two_site_classification
end CDBipartite
