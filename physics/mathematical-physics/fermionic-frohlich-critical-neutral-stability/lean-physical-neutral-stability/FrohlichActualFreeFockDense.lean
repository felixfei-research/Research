import FrohlichActualFreeFockEmbedding
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι]

def actualWeightedCoreTest {q n:ℕ}(F:PhysicalSectorTest ι q n):
    actualSectorWeightedSubmodule ι q n:=
  ⟨actualSectorGraphEncode F.graph,by
    apply (actual_sector_weighted_mem _).2
    rw [actual_sector_graph_read_encode]
    exact subset_closure ⟨F,rfl⟩⟩

def actualSectorCoreWave {q n:ℕ}(F:PhysicalSectorTest ι q n):
    actualPhysicalSectorSubmodule ι q n:=
  ⟨F.graph.1,⟨physical_test_graph_ae_fermionic F,physical_test_graph_ae_bosonic F⟩⟩

theorem actual_free_sector_core_read {q n:ℕ}(F:PhysicalSectorTest ι q n):
    actualFreeSectorWave (actualWeightedCoreTest F)=actualSectorCoreWave F:=by
  apply Subtype.ext
  change (actualSectorGraphRead ι q n (actualSectorGraphEncode F.graph)).1=F.graph.1
  rw [actual_sector_graph_read_encode]

theorem actual_free_sector_wave_zero {q n:ℕ}:
    actualFreeSectorWave (0:actualSectorWeightedSubmodule ι q n)=0:=by
  apply Subtype.ext
  change (actualSectorGraphRead ι q n 0).1=0
  rw [map_zero]
  rfl

theorem actual_free_fock_core_single {q n:ℕ}(F:PhysicalSectorTest ι q n):
    actualFreeFockEmbedding (ι:=ι) (q:=q) (lp.single (E:=fun k:ℕ=>actualSectorWeightedSubmodule ι q k) 2 n (actualWeightedCoreTest F))=
      lp.single (E:=fun k:ℕ=>actualPhysicalSectorSubmodule ι q k) 2 n (actualSectorCoreWave F):=by
  apply Subtype.ext
  funext k
  change actualFreeSectorWave ((lp.single (E:=fun k:ℕ=>actualSectorWeightedSubmodule ι q k) 2 n (actualWeightedCoreTest F)) k)=_
  by_cases h:k=n
  · subst k
    simp only [lp.coeFn_single,Pi.single_eq_same]
    exact actual_free_sector_core_read F
  · simp only [lp.coeFn_single,Pi.single_eq_of_ne h,actual_free_sector_wave_zero]

theorem actual_free_fock_single_in_closure {q n:ℕ}(x:actualPhysicalSectorSubmodule ι q n):
    lp.single (E:=fun k:ℕ=>actualPhysicalSectorSubmodule ι q k) 2 n x ∈
      closure (Set.range (actualFreeFockEmbedding (ι:=ι) (q:=q))):=by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨F,hF⟩:=actual_physical_sector_l2_dense x.val x.property.1 x.property.2 ε he
  let T:=lp.single (E:=fun k:ℕ=>actualSectorWeightedSubmodule ι q k) 2 n (actualWeightedCoreTest F)
  refine ⟨actualFreeFockEmbedding (ι:=ι) (q:=q) T,⟨T,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm,show actualFreeFockEmbedding (ι:=ι) (q:=q) T=lp.single 2 n (actualSectorCoreWave F) from actual_free_fock_core_single F]
  have H:(lp.single 2 n (actualSectorCoreWave F)-lp.single 2 n x:ActualPhysicalFock ι q)=
      lp.single 2 n (actualSectorCoreWave F-x):=by
    exact (map_sub (lp.lsingle (𝕜:=ℂ) (E:=fun k:ℕ=>actualPhysicalSectorSubmodule ι q k) 2 n) (actualSectorCoreWave F) x).symm
  rw [H,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
  exact hF

theorem actual_free_fock_embedding_dense {q:ℕ}:
    DenseRange (actualFreeFockEmbedding (ι:=ι) (q:=q)):=by
  let S:Submodule ℂ (ActualPhysicalFock ι q):=
    (LinearMap.range (actualFreeFockEmbedding (ι:=ι) (q:=q)).toLinearMap).topologicalClosure
  have hC:IsClosed (S:Set (ActualPhysicalFock ι q)):=Submodule.isClosed_topologicalClosure _
  intro x
  change x∈S
  have H:=lp.hasSum_single (p:=2) (by norm_num) x
  apply hC.mem_of_tendsto H
  apply Eventually.of_forall
  intro s
  exact Submodule.sum_mem S fun n _=>actual_free_fock_single_in_closure (x n)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_free_fock_embedding_dense
