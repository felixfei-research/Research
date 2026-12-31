import GarrigueHilbertColumnMap

noncomputable section
open scoped InnerProductSpace
namespace GarrigueFull
variable {V H K:Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι:Type*}

theorem hilbertColumnMap_sq_eq (T:V→L[ℂ] H) (S:V→L[ℂ] K)
    (h:∀ x,‖T x‖=‖S x‖) (p:lp (fun _:ι=>V) 2) :
    ‖hilbertColumnMap T p‖^2=‖hilbertColumnMap S p‖^2 := by
  rw [hilbertColumn_norm_sq,hilbertColumn_norm_sq]
  congr 1;funext i
  change ‖T (p i)‖^2=‖S (p i)‖^2
  rw [h]

#print axioms hilbertColumnMap_sq_eq
end GarrigueFull
