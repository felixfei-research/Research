import NativeFockR160
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

theorem physical_test_graph_ae_fermionic {q n:ℕ}(F:PhysicalSectorTest ι q n):
    physicalAEFermionic F.graph.1:=by
  intro i j hij s
  have h0:F.graph.1=ᵐ[physicalSectorMeasure ι n] F.value:=(physical_sector_test_memLp F).1.coeFn_toLp
  have h1:∀ᵐ x ∂physicalSectorMeasure ι n,F.graph.1 (physicalJointPermEquiv (Equiv.swap i j) 1 x)=
      F.value (physicalJointPermEquiv (Equiv.swap i j) 1 x):=
    (physical_joint_perm_preserving (Equiv.swap i j) (1:Equiv.Perm (Fin n))).quasiMeasurePreserving.ae_eq h0
  filter_upwards [h0,h1] with x h0x h1x
  rw [physical_joint_perm_equiv_apply] at h1x
  rw [h1x,h0x]
  exact F.fermionic x.1 x.2 s i j hij

theorem physical_test_graph_ae_bosonic {q n:ℕ}(F:PhysicalSectorTest ι q n):
    physicalAEBosonic F.graph.1:=by
  intro τ s
  have h0:F.graph.1=ᵐ[physicalSectorMeasure ι n] F.value:=(physical_sector_test_memLp F).1.coeFn_toLp
  have h1:∀ᵐ x ∂physicalSectorMeasure ι n,F.graph.1 (physicalJointPermEquiv 1 τ x)=
      F.value (physicalJointPermEquiv 1 τ x):=
    (physical_joint_perm_preserving (1:Equiv.Perm ι) τ).quasiMeasurePreserving.ae_eq h0
  filter_upwards [h0,h1] with x h0x h1x
  rw [physical_joint_perm_equiv_apply] at h1x
  rw [h1x,h0x]
  exact congrArg (fun a:ComplexSpinTensor ι q=>a s) (F.bosonic x.1 τ x.2)

theorem physical_joint_graph_symmetry_forward {q n:ℕ}(g:PhysicalSectorGraph ι q n)
    (h:g∈physicalSectorKineticDomain ι q n):physicalAEFermionic g.1∧physicalAEBosonic g.1:=by
  let S:Set (PhysicalSectorGraph ι q n):={g|physicalAEFermionic g.1∧physicalAEBosonic g.1}
  have hS:IsClosed S:= (physical_ae_fermionic_closed.preimage continuous_fst).inter
    (physical_ae_bosonic_closed.preimage continuous_fst)
  have hR:Set.range (PhysicalSectorTest.graph (ι:=ι) (q:=q) (n:=n))⊆S:=by
    rintro _ ⟨F,rfl⟩
    exact ⟨physical_test_graph_ae_fermionic F,physical_test_graph_ae_bosonic F⟩
  have hGS:g∈S:=closure_minimal hR hS h
  exact hGS

/-- Exact equivalence, on the physical electron/phonon sector L² graph,
between the closure of the symmetry-preserving test core and the usual
electron-weak-H¹ graph with electronic and phononic almost-everywhere
exchange symmetry. No derivative in the phonon variables is imposed. -/
theorem physical_joint_graph_domain_iff [Nonempty ι]{q n:ℕ}(g:PhysicalSectorGraph ι q n):
    g∈physicalSectorKineticDomain ι q n ↔
      physicalWeakJointGraph g ∧ physicalAEFermionic g.1 ∧ physicalAEBosonic g.1:=by
  constructor
  · intro h
    exact ⟨physical_joint_graph_weak_forward g h,physical_joint_graph_symmetry_forward g h⟩
  · rintro ⟨hW,hA,hB⟩
    exact physical_weak_joint_graph_reverse g hW hA hB

/-- For the whole infinite bosonic Fock space at any nonzero finite number
of electrons, the previously completed kinetic graph form domain is exactly
the physical distributional domain with finite number-energy and electronic
kinetic-energy graph norm. -/
theorem physical_fock_graph_domain_iff [Nonempty ι]{q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    g∈physicalFockFormDomain ι q ↔
      (∀ n,physicalWeakJointGraph (g n)∧physicalAEFermionic (g n).1∧physicalAEBosonic (g n).1)∧
      Summable (fun n=>physicalSectorGraphNormSq (g n)):=by
  constructor
  · intro h
    exact ⟨fun n=>(physical_joint_graph_domain_iff (g n)).mp (h.1 n),h.2⟩
  · rintro ⟨h,hS⟩
    exact ⟨fun n=>(physical_joint_graph_domain_iff (g n)).mpr (h n),hS⟩

end NeutralFrohlichFock
