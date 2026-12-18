import EndoWindowMinmax
import Mathlib.Topology.Algebra.Module.Basic

open scoped InnerProductSpace BigOperators
open Set Filter Topology
noncomputable section
namespace EndoConnected

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Trial vectors retain their mass and weak gradient in the common
uncut/cut real Hilbert coordinates. -/
def TraceFormAdmissible (A : Submodule ℝ (E×K)) (energy : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→E×K, (∀ i, u i∈A) ∧ Orthonormal ℝ (fun i=>(u i).1) ∧
    ∀ a : Fin d→ℝ, ‖∑ i,a i • (u i).2‖^2≤energy*(∑ i,(a i)^2)

def FormCounts (A : Submodule ℝ (E×K)) (N : ℝ→ℕ) : Prop :=
  ∀ energy d, d≤N energy ↔ TraceFormAdmissible A energy d

def completedGraph (smoothCore : Set (E×K)) : Submodule ℝ (E×K) :=
  (Submodule.span ℝ smoothCore).topologicalClosure

theorem smoothCores_form_bracket (DL DU : Set (E×K)) (M : Submodule ℝ (E×K))
    (closedM : IsClosed (M : Set (E×K))) (cutExtension : DL⊆DU) (globalRestriction : DU⊆M)
    (Nlower N Nupper : ℝ→ℕ)
    (hL : FormCounts (completedGraph DL) Nlower)
    (hN : FormCounts (completedGraph DU) N)
    (hU : FormCounts M Nupper) :
    ∀ energy, Nlower energy≤N energy ∧ N energy≤Nupper energy := by
  have hl : completedGraph DL≤completedGraph DU :=
    Submodule.topologicalClosure_mono (Submodule.span_mono cutExtension)
  have hu : completedGraph DU≤M := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr globalRestriction) closedM
  have adm {A B : Submodule ℝ (E×K)} (hab : A≤B) (energy : ℝ) (d : ℕ) :
      TraceFormAdmissible A energy d → TraceFormAdmissible B energy d := by
    rintro ⟨u,hm,hor,he⟩
    exact ⟨u,fun i=>hab (hm i),hor,he⟩
  intro energy
  exact ⟨(hN _ _).mpr (adm hl _ _ ((hL _ _).mp le_rfl)),
         (hU _ _).mpr (adm hu _ _ ((hN _ _).mp le_rfl))⟩

#print axioms smoothCores_form_bracket
end EndoConnected
