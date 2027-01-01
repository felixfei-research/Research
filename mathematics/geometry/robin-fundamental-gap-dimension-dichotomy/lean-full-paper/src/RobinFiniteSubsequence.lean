import RobinVariableGraphCompact
noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 600000
theorem finite_joint_subsequence {N : ℕ} (P : Fin N→(ℕ→ℕ)→Prop)
    (hextract : ∀ i φ,StrictMono φ→∃ ψ : ℕ→ℕ,StrictMono ψ ∧ P i (φ ∘ ψ))
    (hinherit : ∀ i φ ψ,StrictMono ψ→P i φ→P i (φ ∘ ψ)) :
    ∃ φ : ℕ→ℕ,StrictMono φ ∧ ∀ i,P i φ := by
  induction N with
  | zero => exact ⟨id,strictMono_id,fun i=>Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨φ,hφ,hP⟩ := ih (fun i=>P i.castSucc)
      (fun i φ hφ=>hextract i.castSucc φ hφ)
      (fun i φ ψ hψ h=>hinherit i.castSucc φ ψ hψ h)
    obtain ⟨ψ,hψ,hLast⟩ := hextract (Fin.last N) φ hφ
    refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
    intro i
    refine Fin.lastCases hLast (fun j=>hinherit j.castSucc φ ψ hψ (hP j)) i
#print axioms finite_joint_subsequence
end RobinFull
