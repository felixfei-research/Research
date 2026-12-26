import NativeFockR178
import NativeFockR179
noncomputable section
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _
local instance (n:ℕ):Measure.IsAddHaarMeasure (physicalSectorMeasure ι n):=physical_sector_measure_haar n
local instance (n:ℕ):(physicalSectorMeasure ι n).Regular:=physical_sector_measure_regular n

theorem physical_momentum_fermion_iff {q n:ℕ}(g:PhysicalSectorL2 ι q n):
    physicalAEFermionic (physicalSectorSpinMomentumFourier g)↔physicalAEFermionic g:=by
  constructor
  · intro h
    apply (physical_AE_fermion_iff_Lp _).mpr
    intro i j hij s
    apply (physicalSectorScalarMomentumFourier (ι:=ι) n).injective
    rw [←physical_sector_spin_momentum_fourier_unitary_readout,physical_spin_momentum_perm_comm,
      map_neg,←physical_sector_spin_momentum_fourier_unitary_readout]
    exact (physical_AE_fermion_iff_Lp _).mp h i j hij s
  · exact physical_momentum_preserves_fermion g

theorem physical_momentum_boson_iff {q n:ℕ}(g:PhysicalSectorL2 ι q n):
    physicalAEBosonic (physicalSectorSpinMomentumFourier g)↔physicalAEBosonic g:=by
  constructor
  · intro h
    apply (physical_AE_boson_iff_Lp _).mpr
    intro τ s
    apply (physicalSectorScalarMomentumFourier (ι:=ι) n).injective
    rw [←physical_sector_spin_momentum_fourier_unitary_readout,physical_spin_momentum_perm_comm,
      ←physical_sector_spin_momentum_fourier_unitary_readout]
    exact (physical_AE_boson_iff_Lp _).mp h τ s
  · exact physical_momentum_preserves_boson g

theorem physical_spin_momentum_inverse_DQ_comm {q n:ℕ}(v:ι→PhysSpace)(m:ℕ)(g:PhysicalSectorL2 ι q n):
    (physicalSectorSpinMomentumFourier (ι:=ι) (q:=q) (n:=n)).symm (physicalDiffQ (physicalSectorMeasure ι n) (v,0) m g)=
      physicalDiffQ (physicalSectorMeasure ι n) (v,0) m ((physicalSectorSpinMomentumFourier (ι:=ι) (q:=q) (n:=n)).symm g):=by
  apply (physicalSectorSpinMomentumFourier (ι:=ι) (q:=q) (n:=n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,physical_spin_momentum_DQ_comm,LinearIsometryEquiv.apply_symm_apply]

def physicalGraphUnitary {q n:ℕ}(U:PhysicalSectorL2 ι q n≃ₗᵢ[ℂ]PhysicalSectorL2 ι q n)
    (g:PhysicalSectorGraph ι q n):PhysicalSectorGraph ι q n:=(U g.1,fun j=>U (g.2 j))

theorem physical_graph_unitary_continuous {q n:ℕ}(U:PhysicalSectorL2 ι q n≃ₗᵢ[ℂ]PhysicalSectorL2 ι q n):
    Continuous (physicalGraphUnitary U):=
  (U.continuous.comp continuous_fst).prodMk (continuous_pi (fun j=>U.continuous.comp ((continuous_apply j).comp continuous_snd)))

theorem physical_graph_unitary_core_weak {q n:ℕ}(U:PhysicalSectorL2 ι q n≃ₗᵢ[ℂ]PhysicalSectorL2 ι q n)
    (hD:∀(v:ι→PhysSpace)(m:ℕ)(g:PhysicalSectorL2 ι q n),
      U (physicalDiffQ (physicalSectorMeasure ι n) (v,0) m g)=
        physicalDiffQ (physicalSectorMeasure ι n) (v,0) m (U g))
    (F:PhysicalSectorTest ι q n):
    physicalWeakJointGraph (physicalGraphUnitary U F.graph):=by
  intro j L
  let v:ι→PhysSpace:=electronicDirection j.1 (physBasis j.2)
  let μ:=physicalSectorMeasure ι n
  have H:Tendsto (fun m=>physicalDiffQ μ (v,0) m F.graph.1) atTop (𝓝 (F.graph.2 j)):=
    physical_directional_DQ_strong μ F.value F.smooth F.compact (v,0)
  have HU:Tendsto (fun m=>physicalDiffQ μ (v,0) m (U F.graph.1)) atTop (𝓝 (U (F.graph.2 j))):=by
    have hU:=(U.continuous.continuousAt (x:=F.graph.2 j)).tendsto.comp H
    exact hU.congr (fun m=>hD v m F.graph.1)
  exact physical_diffQ_vector_weak_readout μ (v,0) (U F.graph.1) (U (F.graph.2 j)) HU L

theorem physical_graph_unitary_preserves_domain [Nonempty ι]{q n:ℕ}
    (U:PhysicalSectorL2 ι q n≃ₗᵢ[ℂ]PhysicalSectorL2 ι q n)
    (hD:∀(v:ι→PhysSpace)(m:ℕ)(g:PhysicalSectorL2 ι q n),
      U (physicalDiffQ (physicalSectorMeasure ι n) (v,0) m g)=
        physicalDiffQ (physicalSectorMeasure ι n) (v,0) m (U g))
    (hA:∀g,physicalAEFermionic g→physicalAEFermionic (U g))
    (hB:∀g,physicalAEBosonic g→physicalAEBosonic (U g))
    (g:PhysicalSectorGraph ι q n)(hg:g∈physicalSectorKineticDomain ι q n):
    physicalGraphUnitary U g∈physicalSectorKineticDomain ι q n:=by
  let K:=physicalSectorKineticDomain ι q n
  let S:=(physicalGraphUnitary U)⁻¹' K
  have hS:IsClosed S:=(isClosed_closure).preimage (physical_graph_unitary_continuous U)
  have HR:Set.range (PhysicalSectorTest.graph (ι:=ι) (q:=q) (n:=n))⊆S:=by
    rintro _ ⟨F,rfl⟩
    exact (physical_joint_graph_domain_iff _).mpr
      ⟨physical_graph_unitary_core_weak U hD F,hA _ (physical_test_graph_ae_fermionic F),hB _ (physical_test_graph_ae_bosonic F)⟩
  exact closure_minimal HR hS hg

def physicalMomentumGraph {q n:ℕ}(g:PhysicalSectorGraph ι q n):PhysicalSectorGraph ι q n:=
  physicalGraphUnitary physicalSectorSpinMomentumFourier g

theorem physical_momentum_graph_domain_iff [Nonempty ι]{q n:ℕ}(g:PhysicalSectorGraph ι q n):
    physicalMomentumGraph g∈physicalSectorKineticDomain ι q n↔g∈physicalSectorKineticDomain ι q n:=by
  constructor
  · intro h
    let U:=physicalSectorSpinMomentumFourier (ι:=ι) (q:=q) (n:=n)
    have hA(a:PhysicalSectorL2 ι q n)(ha:physicalAEFermionic a):physicalAEFermionic (U.symm a):=by
      apply (physical_momentum_fermion_iff (U.symm a)).mp
      change physicalAEFermionic (U (U.symm a))
      rwa [LinearIsometryEquiv.apply_symm_apply]
    have hB(a:PhysicalSectorL2 ι q n)(ha:physicalAEBosonic a):physicalAEBosonic (U.symm a):=by
      apply (physical_momentum_boson_iff (U.symm a)).mp
      change physicalAEBosonic (U (U.symm a))
      rwa [LinearIsometryEquiv.apply_symm_apply]
    have H:=physical_graph_unitary_preserves_domain U.symm physical_spin_momentum_inverse_DQ_comm hA hB (physicalMomentumGraph g) h
    have hInv:physicalGraphUnitary U.symm (physicalMomentumGraph g)=g:=by
      apply Prod.ext
      · exact U.symm_apply_apply _
      · funext j
        exact U.symm_apply_apply _
    rwa [hInv] at H
  · exact physical_graph_unitary_preserves_domain physicalSectorSpinMomentumFourier physical_spin_momentum_DQ_comm
      physical_momentum_preserves_fermion physical_momentum_preserves_boson g

theorem physical_momentum_graph_normSq {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    physicalSectorGraphNormSq (physicalMomentumGraph g)=physicalSectorGraphNormSq g:=by
  unfold physicalSectorGraphNormSq physicalMomentumGraph physicalGraphUnitary
  simp only [LinearIsometryEquiv.norm_map]

/-- Exact momentum/position electronic weak-H¹ and number-energy graph-domain
identification for the true infinite Fock space, after the actual normalized
phonon Fourier transform. -/
theorem physical_momentum_fock_domain_iff [Nonempty ι]{q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    (fun n=>physicalMomentumGraph (g n))∈physicalFockFormDomain ι q ↔g∈physicalFockFormDomain ι q:=by
  constructor
  · intro h
    refine ⟨fun n=>(physical_momentum_graph_domain_iff (g n)).mp (h.1 n),?_⟩
    simpa only [physical_momentum_graph_normSq] using h.2
  · intro h
    refine ⟨fun n=>(physical_momentum_graph_domain_iff (g n)).mpr (h.1 n),?_⟩
    simpa only [physical_momentum_graph_normSq] using h.2

theorem physical_momentum_fock_mass {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    physicalFockGraphMass (fun n=>physicalMomentumGraph (g n))=physicalFockGraphMass g:=by
  unfold physicalFockGraphMass physicalSectorGraphMass physicalMomentumGraph physicalGraphUnitary
  simp only [LinearIsometryEquiv.norm_map]

theorem physical_momentum_fock_kinetic {q:ℕ}(g:∀n,PhysicalSectorGraph ι q n):
    physicalFockGraphKinetic (fun n=>physicalMomentumGraph (g n))=physicalFockGraphKinetic g:=by
  unfold physicalFockGraphKinetic physicalSectorGraphKinetic physicalMomentumGraph physicalGraphUnitary
  simp only [LinearIsometryEquiv.norm_map]

end NeutralFrohlichFock
