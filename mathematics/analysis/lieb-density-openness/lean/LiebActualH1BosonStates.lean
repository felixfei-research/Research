import LiebActualH1FermionSurjectivity
import LiebActualBosonicLiftInputClassInvariant

/-! The physical normalized symmetric H¹₀ state space and the
nonnegative H¹₀ density-root space as subspaces of actual L²-jet
classes (not a topology postulated on representatives). -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "J" => Fin (m+2)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "B" => ActualSpinString (m+1) s
local notation "Z" => ActualH1Ambient (m+1) d V
local notation "Z1" => ActualH1Ambient 0 d ℝ

def ActualBosonState (m d s : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (Ω : Set (Fin (d+1)→ℝ)) :=
  {z : ActualH1Ambient (m+1) d (ActualSpinFibre (m+1) s K) //
    z∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω) ∧
    (∫ x,‖z.1 x‖^2)=1 ∧
    ∀ σ : Equiv.Perm (Fin (m+2)),∀ᵐ x ∂volume,∀ b : ActualSpinString (m+1) s,
      z.1 (actualPhysicalPermute σ x) (fun j=>b (σ j))=(1:ℝ) • z.1 x b}

local notation "S" => ActualBosonState m d s K
local notation "R" => ActualDensityState m d

instance {Ω : Set E} : TopologicalSpace (S Ω) := inferInstanceAs (TopologicalSpace {z:Z // _})
instance {Ω : Set E} : FirstCountableTopology (S Ω) := inferInstanceAs (FirstCountableTopology {z:Z // _})

def actualBosonRep {Ω : Set E} (p:S Ω) :=
  actualH1GraphRep (actualPhysicalProductDomain (m+1) Ω) p.1 p.2.1

theorem actual_boson_rep_spec {Ω : Set E} (p:S Ω) :
    ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) (actualBosonRep p) ∧
    (actualBosonRep p).ambient=p.1 ∧
    (∫ x,‖(actualBosonRep p).value x‖^2)=1 ∧
    ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ b:B,
      (actualBosonRep p).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=
        (1:ℝ) • (actualBosonRep p).value x b := by
  have h:=actual_H1_graph_rep_spec (actualPhysicalProductDomain (m+1) Ω) p.1 p.2.1
  refine ⟨h.2.2,actual_H1_graph_rep_ambient _ _ _,?_,?_⟩
  · rw [show (actualBosonRep p).value=(fun x=>p.1.1 x) from h.1]
    exact p.2.2.1
  · simp only [show (actualBosonRep p).value=(fun x=>p.1.1 x) from h.1]
    exact p.2.2.2

theorem actual_boson_rep_strong {Ω : Set E} {p:S Ω} {P:ℕ→S Ω}
    (h : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun n=>∫ x,‖(actualBosonRep (P n)).value x-(actualBosonRep p).value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖(actualBosonRep (P n)).jet i x-(actualBosonRep p).jet i x‖^2) atTop (𝓝 0) := by
  apply (actual_H1_ambient_strong_iff (fun n=>actualBosonRep (P n)) (actualBosonRep p)).mp
  simp only [(actual_boson_rep_spec _).2.1]
  exact (tendsto_subtype_rng.mp h)

#print axioms actual_boson_rep_spec
#print axioms actual_boson_rep_strong
end LiebFiniteSpinSewing
