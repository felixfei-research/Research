import CDPartIClassification
import PPTDensityFullBridge24

open Matrix Set Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

theorem pureProducts_eq_phys (r s : ℕ) :
    pureProducts r s = ChenDokovic.productProjectors (Fin (r+1)) (Fin (s+1)) := by
  ext M
  rfl

theorem sep_eq_phys (r s : ℕ) :
    sep r s = ChenDokovic.separableStates (Fin (r+1)) (Fin (s+1)) := by
  rw [sep,pureProducts_eq_phys]
  rfl

theorem aliceBlock_eq_secondTranspose (s : ℕ) (A : Matrix (PairIdx 1 s) (PairIdx 1 s) ℂ) :
    ChenDokovic.alicePTBlocks24 (ChenDokovic.productToBlock24 A) =
      (ptr A).transpose.submatrix (ChenDokovic.aliceSumToProd24 (Fin (s+1)))
        (ChenDokovic.aliceSumToProd24 (Fin (s+1))) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem lowDimTransposeSufficiency_actual (s : ℕ) (hs : s+1 ≤ 3) :
    LowDimTransposeSufficiency s := by
  intro A hA hP
  rw [sep_eq_phys]
  apply (ChenDokovic.separable_iff_ppt_phys_2xn24 hs A hA.1 hA.2).mpr
  rw [aliceBlock_eq_secondTranspose]
  exact hP.transpose.submatrix _

theorem partI_actual_full (P : Type*) [Fintype P] (Y : P→Type*) [∀ i,Fintype (Y i)] [∀ i,Nonempty (Y i)] :
    (HasMultiTraceOneTests Y ↔ PartIDimensionCriterion Y) ∧
    (HasMultiDensityTests Y ↔ PartIDimensionCriterion Y) ∧
    (HasMultiHomogeneousInvariantTests Y ↔ PartIDimensionCriterion Y) :=
  partI_classification Y (lowDimTransposeSufficiency_actual 1 (by omega))
    (lowDimTransposeSufficiency_actual 2 (by omega))

#print axioms partI_actual_full
end CDBipartite
