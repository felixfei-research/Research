import LiebActualH1RootStateBridge
import LiebActualLiftInputClassInvariant

/-! The physical normalized antisymmetric H¹₀ state space and the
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

def ActualFermionState (m d s : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (Ω : Set (Fin (d+1)→ℝ)) :=
  {z : ActualH1Ambient (m+1) d (ActualSpinFibre (m+1) s K) //
    z∈actualH1ZeroSet (actualPhysicalProductDomain (m+1) Ω) ∧
    (∫ x,‖z.1 x‖^2)=1 ∧
    ∀ σ : Equiv.Perm (Fin (m+2)),∀ᵐ x ∂volume,∀ b : ActualSpinString (m+1) s,
      z.1 (actualPhysicalPermute σ x) (fun j=>b (σ j))=actualRealPermutationSign σ • z.1 x b}

def ActualDensityState (m d : ℕ) (Ω : Set (Fin (d+1)→ℝ)) :=
  {z : ActualH1Ambient 0 d ℝ // z∈actualH1ZeroSet (actualPhysicalProductDomain 0 Ω) ∧
      (∀ᵐ x ∂volume,0≤z.1 x) ∧ (∫ x,(z.1 x)^2)=((m+2:ℕ):ℝ)}

local notation "S" => ActualFermionState m d s K
local notation "R" => ActualDensityState m d

instance {Ω : Set E} : TopologicalSpace (S Ω) := inferInstanceAs (TopologicalSpace {z:Z // _})
instance {Ω : Set E} : TopologicalSpace (R Ω) := inferInstanceAs (TopologicalSpace {z:Z1 // _})
instance {Ω : Set E} : FirstCountableTopology (S Ω) := inferInstanceAs (FirstCountableTopology {z:Z // _})
instance {Ω : Set E} : FirstCountableTopology (R Ω) := inferInstanceAs (FirstCountableTopology {z:Z1 // _})

def actualFermionRep {Ω : Set E} (p:S Ω) :=
  actualH1GraphRep (actualPhysicalProductDomain (m+1) Ω) p.1 p.2.1

theorem actual_fermion_rep_spec {Ω : Set E} (p:S Ω) :
    ActualConfigDirichletSupported (actualPhysicalProductDomain (m+1) Ω) (actualFermionRep p) ∧
    (actualFermionRep p).ambient=p.1 ∧
    (∫ x,‖(actualFermionRep p).value x‖^2)=1 ∧
    ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,∀ b:B,
      (actualFermionRep p).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=
        actualRealPermutationSign σ • (actualFermionRep p).value x b := by
  have h:=actual_H1_graph_rep_spec (actualPhysicalProductDomain (m+1) Ω) p.1 p.2.1
  refine ⟨h.2.2,actual_H1_graph_rep_ambient _ _ _,?_,?_⟩
  · rw [show (actualFermionRep p).value=(fun x=>p.1.1 x) from h.1]
    exact p.2.2.1
  · simp only [show (actualFermionRep p).value=(fun x=>p.1.1 x) from h.1]
    exact p.2.2.2

def actualDensityRep {Ω : Set E} (t:R Ω) :=
  Classical.choose (actual_H1_nonnegative_root_rep_exists Ω t.1 t.2.1 t.2.2.1)

theorem actual_density_rep_spec {Ω : Set E} (t:R Ω) :
    ActualRootDirichletSupported Ω (actualDensityRep t) ∧
    (∀ x,0≤(actualDensityRep t).f x) ∧
    (actualDensityRep t).singletonConfig.ambient=t.1 ∧
    (∫ x,((actualDensityRep t).f x)^2)=((m+2:ℕ):ℝ) := by
  have h:=Classical.choose_spec (actual_H1_nonnegative_root_rep_exists Ω t.1 t.2.1 t.2.2.1)
  exact ⟨h.1,h.2.1,h.2.2,(actual_root_singleton_ambient_mass _ _ h.2.2).trans t.2.2.2⟩

theorem actual_fermion_rep_strong {Ω : Set E} {p:S Ω} {P:ℕ→S Ω}
    (h : Tendsto P atTop (𝓝 p)) :
    Tendsto (fun n=>∫ x,‖(actualFermionRep (P n)).value x-(actualFermionRep p).value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖(actualFermionRep (P n)).jet i x-(actualFermionRep p).jet i x‖^2) atTop (𝓝 0) := by
  apply (actual_H1_ambient_strong_iff (fun n=>actualFermionRep (P n)) (actualFermionRep p)).mp
  simp only [(actual_fermion_rep_spec _).2.1]
  exact (tendsto_subtype_rng.mp h)

theorem actual_density_rep_strong {Ω : Set E} {t:R Ω} {T:ℕ→R Ω}
    (h : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun n=>∫ x,((actualDensityRep (T n)).f x-(actualDensityRep t).f x)^2) atTop (𝓝 0) ∧
    ∀ j,Tendsto (fun n=>∫ x,((actualDensityRep (T n)).df j x-(actualDensityRep t).df j x)^2) atTop (𝓝 0) := by
  apply (actual_root_singleton_strong_iff (fun n=>actualDensityRep (T n)) (actualDensityRep t)).mp
  simp only [(actual_density_rep_spec _).2.2.1]
  exact (tendsto_subtype_rng.mp h)

#print axioms actual_fermion_rep_spec
#print axioms actual_density_rep_spec
#print axioms actual_fermion_rep_strong
#print axioms actual_density_rep_strong
end LiebFiniteSpinSewing
