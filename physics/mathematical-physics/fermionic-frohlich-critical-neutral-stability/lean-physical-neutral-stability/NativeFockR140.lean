import NativeFockR139

/-! The concrete physical graph approximation is linear at the
wavefunction and actual derivative level; finite Fock differences
are represented by genuine antisymmetric/bosonic smooth tests. -/
noncomputable section
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local instance (q:ℕ):InnerProductSpace ℝ (ComplexSpinTensor ι q):=InnerProductSpace.rclikeToReal ℂ _

def zeroPhysicalSectorTest (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):PhysicalSectorTest ι q n:={
  value:=0
  smooth:=contDiff_const
  compact:=HasCompactSupport.zero
  fermionic:=by intro X t s i j hij;simp
  bosonic:=by intro X e z;rfl}

theorem zero_physical_sector_test_graph {q n:ℕ}:
    (zeroPhysicalSectorTest ι q n).graph=0 := by
  let F:=zeroPhysicalSectorTest ι q n
  apply Prod.ext
  · change (physical_sector_test_memLp F).1.toLp F.value=0
    exact MemLp.toLp_zero _
  · funext j
    change ((physical_sector_test_memLp F).2 j).toLp (F.jet j)=0
    apply Lp.ext
    filter_upwards [((physical_sector_test_memLp F).2 j).coeFn_toLp,Lp.coeFn_zero (ComplexSpinTensor ι q) 2 (physicalSectorMeasure ι n)] with p hp hz
    rw [hp,hz]
    unfold PhysicalSectorTest.jet
    simp [F,zeroPhysicalSectorTest]

def combinePhysicalSectorTest {q n:ℕ}(u v:PhysicalSectorTest ι q n)(t:ℝ):PhysicalSectorTest ι q n:={
  value:=u.value+t•v.value
  smooth:=u.smooth.add (v.smooth.const_smul t)
  compact:=u.compact.add v.compact.smul_left
  fermionic:=by
    intro X z s i j hij
    change u.value (X∘Equiv.swap i j,z) (s∘Equiv.swap i j)+t•v.value (X∘Equiv.swap i j,z) (s∘Equiv.swap i j)=
      -(u.value (X,z) s+t•v.value (X,z) s)
    rw [u.fermionic X z s i j hij,v.fermionic X z s i j hij,smul_neg,neg_add]
  bosonic:=by
    intro X e z
    change u.value (X,z∘e)+t•v.value (X,z∘e)=u.value (X,z)+t•v.value (X,z)
    rw [show u.value (X,z∘e)=u.value (X,z) from u.bosonic X e z,
      show v.value (X,z∘e)=v.value (X,z) from v.bosonic X e z]}

theorem combine_physical_sector_jet {q n:ℕ}(u v:PhysicalSectorTest ι q n)(t:ℝ)(j:ι×Fin 3):
    (combinePhysicalSectorTest u v t).jet j=u.jet j+t•v.jet j := by
  funext p
  unfold PhysicalSectorTest.jet combinePhysicalSectorTest
  simp only [Pi.add_apply,Pi.smul_apply]
  change (fderiv ℝ (u.value + fun x=>t•v.value x) p) _ = _
  rw [fderiv_add (u.smooth.differentiable le_rfl p) ((v.smooth.const_smul t).differentiable le_rfl p)]
  change (fderiv ℝ u.value p + fderiv ℝ (t • v.value) p) _ = _
  rw [fderiv_const_smul_of_field,ContinuousLinearMap.add_apply]
  rfl

theorem combine_physical_sector_graph {q n:ℕ}(u v:PhysicalSectorTest ι q n)(t:ℝ):
    (combinePhysicalSectorTest u v t).graph=u.graph+t•v.graph := by
  apply Prod.ext
  · change (physical_sector_test_memLp (combinePhysicalSectorTest u v t)).1.toLp (u.value+t•v.value)=
      (physical_sector_test_memLp u).1.toLp u.value+t•(physical_sector_test_memLp v).1.toLp v.value
    rw [←MemLp.toLp_const_smul t (physical_sector_test_memLp v).1,←MemLp.toLp_add]
  · funext j
    change ((physical_sector_test_memLp (combinePhysicalSectorTest u v t)).2 j).toLp ((combinePhysicalSectorTest u v t).jet j)=
      ((physical_sector_test_memLp u).2 j).toLp (u.jet j)+t•((physical_sector_test_memLp v).2 j).toLp (v.jet j)
    apply Lp.ext
    filter_upwards [((physical_sector_test_memLp (combinePhysicalSectorTest u v t)).2 j).coeFn_toLp,
      ((physical_sector_test_memLp u).2 j).coeFn_toLp,((physical_sector_test_memLp v).2 j).coeFn_toLp,
      Lp.coeFn_add (((physical_sector_test_memLp u).2 j).toLp (u.jet j)) (t•((physical_sector_test_memLp v).2 j).toLp (v.jet j)),
      Lp.coeFn_smul t (((physical_sector_test_memLp v).2 j).toLp (v.jet j))] with p hp hu hv ha ht
    rw [hp,ha,Pi.add_apply,ht,Pi.smul_apply,hu,hv]
    rw [combine_physical_sector_jet]
    rfl

def truncatePhysicalSectorTest {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(n:ℕ):PhysicalSectorTest ι q n:=
  if n<K then F n else zeroPhysicalSectorTest ι q n

theorem truncate_physical_sector_graph {q:ℕ}(K:ℕ)(F:∀ n,PhysicalSectorTest ι q n)(n:ℕ):
    (truncatePhysicalSectorTest K F n).graph=physicalFockTruncatedGraph K F n := by
  unfold truncatePhysicalSectorTest physicalFockTruncatedGraph
  split_ifs
  · rfl
  · exact zero_physical_sector_test_graph

theorem physical_fock_trunc_difference_graph {q:ℕ}(K L:ℕ)(F G:∀ n,PhysicalSectorTest ι q n)(n:ℕ):
    physicalFockTruncatedGraph K F n-physicalFockTruncatedGraph L G n=
      physicalFockTruncatedGraph (max K L)
        (fun n=>combinePhysicalSectorTest (truncatePhysicalSectorTest K F n) (truncatePhysicalSectorTest L G n) (-1)) n := by
  by_cases hn:n<max K L
  · unfold physicalFockTruncatedGraph
    rw [if_pos hn,combine_physical_sector_graph,truncate_physical_sector_graph,truncate_physical_sector_graph]
    rw [neg_one_smul,sub_eq_add_neg]
    rfl
  · unfold physicalFockTruncatedGraph
    rw [if_neg hn,if_neg (by omega : ¬n<K),if_neg (by omega : ¬n<L),sub_zero]

end NeutralFrohlichFock
