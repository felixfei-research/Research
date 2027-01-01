import RobinPhysicalRellich
import EndoCompactNormMax

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology NNReal InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ}

theorem H1_physical_rellich (K : Region dim) (u : ℕ → H1 K) (M : ℝ) (hM : ∀ n,‖u n‖≤M) :
    ∃ v : H1 K, ∃ φ : ℕ→ℕ, StrictMono φ ∧ ‖v‖≤M ∧
      Tendsto (fun n=>H1Mass K (u (φ n))) atTop (𝓝 (H1Mass K v)) ∧
      (∀ L : H1 K→L[ℝ]ℝ,Tendsto (fun n=>L (u (φ n))) atTop (𝓝 (L v))) := by
  obtain ⟨v,φ,hφ,hv,hw⟩ := endo_hilbert_weak_subseq u M hM
  exact ⟨v,φ,hφ,hv,H1_weak_mass_strong K (fun n=>u (φ n)) v M (fun n=>hM _) hv hw,hw⟩

theorem H1Mass_compact (K : Region dim) : EndoSequentialCompactLinear (E := H1 K) (F := BulkL2 K.carrier) (H1Mass K) := by
  intro u hu
  obtain ⟨M,hM⟩ := hu
  obtain ⟨v,φ,hφ,hv,h,strong⟩ := H1_physical_rellich K u M hM
  exact ⟨H1Mass K v,φ,hφ,h⟩

#print axioms H1_physical_rellich
#print axioms H1Mass_compact
end RobinFull
