import CDMomentBipMap
import CDChartMomentOpen
import CDBipTwoSites

namespace ChenDokovic
open CDBipartite
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

theorem unitProducts_equal_actual : multiUnitProductOpen24 X = CDBipartite.multiUnitProducts X := by
  ext M
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩

theorem traceOneSep_eq_multiSep_actual {Q₀ : QMat24 X} (h₀ : Q₀∈normalizedProductRays24 X) :
    traceOneSeparableOpen24 X = CDBipartite.multiSep X := by
  rw [traceOneSeparable_eq_convexHullOpen24 h₀,normalizedProductRays_eq_unitOpen24,unitProducts_equal_actual]
  rfl

theorem actualMomentChartMap {Q₀ : QMat24 X} (h₀ : Q₀∈normalizedProductRays24 X)
    (e : Fin 2 ≃ CDBipartite.Active X) (r s : ℕ)
    (e0 : X (e 0).val ≃ Fin (r+1)) (e1 : X (e 1).val ≃ Fin (s+1)) (h : 2<r*s) :
    ∃ E : CDBipartite.V25→ₗ[ℝ] QMat24 X,
      (∀ m, (E m).IsHermitian ∧ realTrace24 (E m)=m 0) ∧
      (∀ m, E m∈traceOneSeparableOpen24 X ↔ m∈CDBipartite.moments) := by
  classical
  obtain ⟨E,hE,hS⟩ := all_actualMomentBipMaps r s h
  let f := CDBipartite.twoIndex (CDBipartite.Retain X) e e0 e1
  let F := (CDBipartite.deleteUnitIndex X).trans f
  let A : CDBipartite.V25→ₗ[ℝ] QMat24 X := (CDBipartite.reindexMap F).comp E
  have htrace (m : CDBipartite.V25) : (A m).trace=(m 0:ℂ) := by
    change (∑ i : FullIdx24 X, E m (F i) (F i)) = _
    rw [← (hE m).2]
    exact Fintype.sum_equiv F _ _ (fun _=>rfl)
  refine ⟨A,fun m=>⟨(hE m).1.submatrix F,?_⟩,?_⟩
  · rw [realTrace_constEqOpen24 _ inferInstance]
    rw [htrace,Complex.ofReal_re]
  · intro m
    rw [traceOneSep_eq_multiSep_actual h₀]
    rw [← CDBipartite.deleteUnit_normalized_iff X (A m)]
    rw [CDBipartite.two_sep_iff (CDBipartite.Retain X) e e0 e1]
    have he : CDBipartite.reindexMap f.symm (CDBipartite.deleteUnitMatrix X (A m)) = E m := by
      ext i j
      change E m (F ((CDBipartite.deleteUnitIndex X).symm (f.symm i)))
        (F ((CDBipartite.deleteUnitIndex X).symm (f.symm j))) = E m i j
      simp [F]
    change CDBipartite.reindexMap f.symm (CDBipartite.deleteUnitMatrix X (A m))∈CDBipartite.sep r s ↔ _
    rw [he]
    exact hS m

#print axioms actualMomentChartMap
end
end ChenDokovic
