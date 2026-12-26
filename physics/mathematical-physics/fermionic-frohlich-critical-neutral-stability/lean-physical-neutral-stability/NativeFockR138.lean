import NativeFockR137

/-! Concrete free electronic kinetic graph on the actual joint
electron/phonon Lebesgue L² sector. Not merely three scalar energies:
the graph coordinates are the physical wavefunction and every
electronic derivative as L² classes. A sector carries the actual
(n+1) mass weight, including phonon number and ordinary L² mass. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

def physicalSectorMeasure (ι:Type*)[Fintype ι](n:ℕ):Measure ((ι→PhysSpace)×Sector n):=
  (particleVolume ι).prod (ν n)

abbrev PhysicalSectorL2 (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):=
  Lp (ComplexSpinTensor ι q) 2 (physicalSectorMeasure ι n)

abbrev PhysicalSectorGraph (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):=
  PhysicalSectorL2 ι q n × ((ι×Fin 3)→PhysicalSectorL2 ι q n)

structure PhysicalSectorTest (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ) where
  value:(ι→PhysSpace)×Sector n→ComplexSpinTensor ι q
  smooth:ContDiff ℝ 1 value
  compact:HasCompactSupport value
  fermionic:ComplexFermionic value
  bosonic:∀ X,Bosonic (fun z=>value (X,z))

def PhysicalSectorTest.jet {q n:ℕ}(F:PhysicalSectorTest ι q n)(j:ι×Fin 3)
    (p:(ι→PhysSpace)×Sector n):ComplexSpinTensor ι q :=
  fderiv ℝ F.value p (electronicDirection j.1 (physBasis j.2),0)

theorem physical_sector_test_jet_continuous {q n:ℕ}(F:PhysicalSectorTest ι q n)(j:ι×Fin 3):
    Continuous (F.jet j):=(F.smooth.continuous_fderiv le_rfl).clm_apply continuous_const

theorem physical_sector_test_jet_compact {q n:ℕ}(F:PhysicalSectorTest ι q n)(j:ι×Fin 3):
    HasCompactSupport (F.jet j):=F.compact.fderiv_apply ℝ _

theorem physical_sector_test_memLp {q n:ℕ}(F:PhysicalSectorTest ι q n):
    MemLp F.value 2 (physicalSectorMeasure ι n)∧∀ j,MemLp (F.jet j) 2 (physicalSectorMeasure ι n) := by
  unfold physicalSectorMeasure ν
  rw [particleVolume_eq_volume,particleVolume_eq_volume]
  letI : IsFiniteMeasureOnCompacts ((volume:Measure (ι→PhysSpace)).prod (volume:Measure (Sector n))) := Measure.prod.instIsFiniteMeasureOnCompacts _ _
  exact ⟨F.smooth.continuous.memLp_of_hasCompactSupport F.compact,
    fun j=>(physical_sector_test_jet_continuous F j).memLp_of_hasCompactSupport (physical_sector_test_jet_compact F j)⟩

def PhysicalSectorTest.graph {q n:ℕ}(F:PhysicalSectorTest ι q n):PhysicalSectorGraph ι q n:=
  ((physical_sector_test_memLp F).1.toLp F.value,fun j=>((physical_sector_test_memLp F).2 j).toLp (F.jet j))

/-- Friedrichs electronic kinetic graph closure on the actual L²
sector, restricted to fermionic electronic and bosonic phonon
symmetry. This has nonsmooth wavefunction and derivative classes. -/
def physicalSectorKineticDomain (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):Set (PhysicalSectorGraph ι q n):=
  closure (Set.range (PhysicalSectorTest.graph (ι:=ι) (q:=q) (n:=n)))

def physicalSectorGraphNormSq {q n:ℕ}(g:PhysicalSectorGraph ι q n):ℝ:=
  (n+1:ℝ)*‖g.1‖^2+∑ j:ι×Fin 3,‖g.2 j‖^2

theorem physical_sector_graph_normSq_nonneg {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    0≤ physicalSectorGraphNormSq g:=by
  unfold physicalSectorGraphNormSq
  exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Finset.sum_nonneg (fun _ _=>sq_nonneg _))

theorem physical_sector_graph_normSq_le {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    physicalSectorGraphNormSq g≤((n+1:ℝ)+(Fintype.card (ι×Fin 3):ℝ))*‖g‖^2 := by
  have h1:‖g.1‖≤‖g‖:=by rw [Prod.norm_def];exact le_max_left _ _
  have h2(j:ι×Fin 3):‖g.2 j‖≤‖g‖:=(norm_le_pi_norm _ _).trans (by rw [Prod.norm_def];exact le_max_right _ _)
  unfold physicalSectorGraphNormSq
  have hA:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity:(0:ℝ)≤n+1)
  have hB:=Finset.sum_le_sum (s:=Finset.univ) (fun j (_:j∈Finset.univ)=>pow_le_pow_left₀ (norm_nonneg _) (h2 j) 2)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hB
  linarith only [hA,hB]

theorem physical_sector_graph_mass_exact {q n:ℕ}(F:PhysicalSectorTest ι q n):
    ‖F.graph.1‖^2=∫ X,sectorEnergy (fun z=>F.value (X,z)) ∂particleVolume ι := by
  unfold PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral]
  have h:=((physical_sector_test_memLp F).1.integrable_norm_pow (by norm_num))
  unfold physicalSectorMeasure at h ⊢
  rw [integral_prod _ h]
  rfl

theorem physical_sector_graph_kinetic_exact {q n:ℕ}(F:PhysicalSectorTest ι q n)(j:ι×Fin 3):
    ‖F.graph.2 j‖^2=∫ X,sectorEnergy (jointPartial F.value X (electronicDirection j.1 (physBasis j.2))) ∂particleVolume ι := by
  unfold PhysicalSectorTest.graph
  rw [lp_sq_norm_actual_integral]
  have h:=((physical_sector_test_memLp F).2 j).integrable_norm_pow (by norm_num)
  unfold physicalSectorMeasure at h ⊢
  rw [integral_prod _ h]
  rfl

theorem physical_sector_graph_energy_exact {q n:ℕ}(F:PhysicalSectorTest ι q n):
    physicalSectorGraphNormSq F.graph=(n+1:ℝ)*(∫ X,sectorEnergy (fun z=>F.value (X,z)) ∂particleVolume ι)+
      ∑ i:ι,∑ l:Fin 3,∫ X,sectorEnergy (jointPartial F.value X (electronicDirection i (physBasis l))) ∂particleVolume ι := by
  unfold physicalSectorGraphNormSq
  rw [physical_sector_graph_mass_exact]
  simp_rw [physical_sector_graph_kinetic_exact]
  rw [←Finset.univ_product_univ,Finset.sum_product]

def physicalFockFormDomain (ι:Type*)[Fintype ι][DecidableEq ι](q:ℕ):
    Set (∀ n:ℕ,PhysicalSectorGraph ι q n):=
  {g|(∀ n,g n∈physicalSectorKineticDomain ι q n)∧Summable (fun n=>physicalSectorGraphNormSq (g n))}

def physicalFockFormNormSq {q:ℕ}(g:∀ n:ℕ,PhysicalSectorGraph ι q n):ℝ:=
  ∑' n,physicalSectorGraphNormSq (g n)

def physicalFockTruncatedGraph {q:ℕ}(K:ℕ)(F:∀ n:ℕ,PhysicalSectorTest ι q n)(n:ℕ):PhysicalSectorGraph ι q n:=
  if n<K then (F n).graph else 0

theorem physical_sector_graph_zero_normSq {q n:ℕ}:
    physicalSectorGraphNormSq (0:PhysicalSectorGraph ι q n)=0 := by
  unfold physicalSectorGraphNormSq
  simp

theorem physical_sector_domain_zero {q n:ℕ}:
    (0:PhysicalSectorGraph ι q n)∈physicalSectorKineticDomain ι q n := by
  let F:PhysicalSectorTest ι q n:={
    value:=0
    smooth:=contDiff_const
    compact:=HasCompactSupport.zero
    fermionic:=by intro X t s i j hij;simp
    bosonic:=by intro X e z;rfl}
  apply subset_closure
  refine ⟨F,?_⟩
  apply Prod.ext
  · change (physical_sector_test_memLp F).1.toLp F.value=0
    exact MemLp.toLp_zero _
  · funext j
    change ((physical_sector_test_memLp F).2 j).toLp (F.jet j)=0
    apply Lp.ext
    filter_upwards [((physical_sector_test_memLp F).2 j).coeFn_toLp,Lp.coeFn_zero (ComplexSpinTensor ι q) 2 (physicalSectorMeasure ι n)] with p hp hz
    rw [hp,hz]
    unfold PhysicalSectorTest.jet
    simp [F]

end NeutralFrohlichFock
