import FrohlichActualSectorL2Density
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

def complexPhysicalScaleTest {q n:ℕ}(c:ℂ)(u:PhysicalSectorTest ι q n):PhysicalSectorTest ι q n:={
  value:=c•u.value
  smooth:=u.smooth.const_smul c
  compact:=u.compact.smul_left
  fermionic:=by
    intro X z s i j hij
    change c•u.value (X∘Equiv.swap i j,z) (s∘Equiv.swap i j)= -(c•u.value (X,z) s)
    rw [u.fermionic X z s i j hij,smul_neg]
  bosonic:=by
    intro X e z
    change c•u.value (X,z∘e)=c•u.value (X,z)
    rw [show u.value (X,z∘e)=u.value (X,z) from u.bosonic X e z]
}

theorem complex_physical_scale_jet {q n:ℕ}(c:ℂ)(u:PhysicalSectorTest ι q n)(j:ι×Fin 3):
    (complexPhysicalScaleTest c u).jet j=c•u.jet j:=by
  funext p
  unfold PhysicalSectorTest.jet complexPhysicalScaleTest
  simp only [Pi.smul_apply]
  change (fderiv ℝ (c•u.value) p) _=_
  rw [fderiv_const_smul]
  · rfl
  · exact u.smooth.differentiable le_rfl p

theorem complex_physical_scale_graph {q n:ℕ}(c:ℂ)(u:PhysicalSectorTest ι q n):
    (complexPhysicalScaleTest c u).graph=c•u.graph:=by
  apply Prod.ext
  · change (physical_sector_test_memLp (complexPhysicalScaleTest c u)).1.toLp (c•u.value)=
      c•(physical_sector_test_memLp u).1.toLp u.value
    rw [←MemLp.toLp_const_smul c (physical_sector_test_memLp u).1]
  · funext j
    change ((physical_sector_test_memLp (complexPhysicalScaleTest c u)).2 j).toLp ((complexPhysicalScaleTest c u).jet j)=
      c•((physical_sector_test_memLp u).2 j).toLp (u.jet j)
    apply Lp.ext
    filter_upwards [((physical_sector_test_memLp (complexPhysicalScaleTest c u)).2 j).coeFn_toLp,
      ((physical_sector_test_memLp u).2 j).coeFn_toLp,Lp.coeFn_smul c (((physical_sector_test_memLp u).2 j).toLp (u.jet j))] with p hp hu ht
    rw [hp,ht,Pi.smul_apply,hu,complex_physical_scale_jet]
    rfl

def actualSectorTestGraphSubmodule (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):
    Submodule ℂ (PhysicalSectorGraph ι q n) where
  carrier:=Set.range (PhysicalSectorTest.graph (ι:=ι) (q:=q) (n:=n))
  zero_mem':=⟨zeroPhysicalSectorTest ι q n,zero_physical_sector_test_graph⟩
  add_mem':=by
    rintro g h ⟨F,rfl⟩ ⟨G,rfl⟩
    exact ⟨combinePhysicalSectorTest F G 1,by rw [combine_physical_sector_graph,one_smul]⟩
  smul_mem':=by
    rintro c g ⟨F,rfl⟩
    exact ⟨complexPhysicalScaleTest c F,complex_physical_scale_graph c F⟩

def actualSectorGraphSubmodule (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):
    Submodule ℂ (PhysicalSectorGraph ι q n):=(actualSectorTestGraphSubmodule ι q n).topologicalClosure

theorem actual_sector_graph_submodule_eq {q n:ℕ}:
    (actualSectorGraphSubmodule ι q n:Set (PhysicalSectorGraph ι q n))=physicalSectorKineticDomain ι q n:=rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.complex_physical_scale_graph
#print axioms NeutralFrohlichFock.actual_sector_graph_submodule_eq
