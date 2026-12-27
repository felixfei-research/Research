import FrohlichActualFreeFockHilbert
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def actualFreeSectorWave {q n:ℕ}(x:actualSectorWeightedSubmodule ι q n):
    actualPhysicalSectorSubmodule ι q n:=
  ⟨(actualSectorGraphRead ι q n x).1,physical_joint_graph_symmetry_forward _
    ((actual_sector_weighted_mem x.val).1 x.property)⟩

theorem actual_free_sector_wave_bound {q n:ℕ}(x:actualSectorWeightedSubmodule ι q n):
    ‖actualFreeSectorWave x‖≤‖x‖:=by
  let g:=actualSectorGraphRead ι q n x.val
  have H:‖g.1‖^2≤physicalSectorGraphNormSq g:= (sector_graph_mass_bounds g).2
  rw [←actual_sector_weighted_normSq x] at H
  change ‖g.1‖≤‖x‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 H

def actualFreeFockWave {q:ℕ}(x:ActualFreeFockGraph ι q):ActualPhysicalFock ι q:=
  ⟨fun n=>actualFreeSectorWave (x n),memℓp_gen (by
    have H:Summable (fun n:ℕ=>‖x n‖^(2:ℝ)):= (lp.memℓp x).summable (by norm_num)
    change Summable (fun n:ℕ=>‖actualFreeSectorWave (x n)‖^(2:ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat]
    exact Summable.of_nonneg_of_le (fun n=>Real.rpow_nonneg (norm_nonneg _) _) (fun n=>
      Real.rpow_le_rpow (norm_nonneg _) (actual_free_sector_wave_bound (x n)) (by norm_num)) H)⟩

theorem actual_free_fock_wave_normSq {q:ℕ}(x:ActualFreeFockGraph ι q):
    ‖actualFreeFockWave x‖^2=physicalFockGraphMass (actualFreeFockRead x):=by
  rw [actual_physical_fock_norm_sq]
  rfl

theorem actual_free_fock_wave_bound {q:ℕ}(x:ActualFreeFockGraph ι q):
    ‖actualFreeFockWave x‖≤‖x‖:=by
  have H:‖actualFreeFockWave x‖^(2:ℝ)≤‖x‖^(2:ℝ):=by
    rw [←show (2:ℝ≥0∞).toReal=(2:ℝ) by norm_num,lp.norm_rpow_eq_tsum (by norm_num),lp.norm_rpow_eq_tsum (by norm_num)]
    exact Summable.tsum_le_tsum (fun n:ℕ=>Real.rpow_le_rpow (norm_nonneg _) (actual_free_sector_wave_bound (x n)) (by norm_num))
      ((lp.memℓp (actualFreeFockWave x)).summable (by norm_num))
      ((lp.memℓp x).summable (by norm_num))
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by norm_num : (0:ℝ)<2)).1 H

def actualFreeFockWaveLinear {q:ℕ}:ActualFreeFockGraph ι q→ₗ[ℂ] ActualPhysicalFock ι q where
  toFun:=actualFreeFockWave
  map_add' x y:=by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact congrArg Prod.fst (congrFun (actual_free_fock_read_add x y) n)
  map_smul' c x:=by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact congrArg Prod.fst (congrFun (actual_free_fock_read_smul c x) n)

def actualFreeFockEmbedding {q:ℕ}:ActualFreeFockGraph ι q→L[ℂ] ActualPhysicalFock ι q:=
  actualFreeFockWaveLinear.mkContinuous 1 (fun x=>by simpa only [one_mul] using actual_free_fock_wave_bound x)

theorem actual_free_fock_embedding_injective {q:ℕ}:
    Function.Injective (actualFreeFockEmbedding (ι:=ι) (q:=q)):=by
  intro x y h
  have he(n:ℕ):(actualFreeFockRead x n).1=(actualFreeFockRead y n).1:=
    congrArg (fun f:ActualPhysicalFock ι q=>(f n:PhysicalSectorL2 ι q n)) h
  have hg:=physical_fock_graph_unique_derivatives _ _ (actual_free_fock_read_domain x) (actual_free_fock_read_domain y) he
  apply Subtype.ext
  funext n
  apply Subtype.ext
  have H:=congrArg (fun g:PhysicalSectorGraph ι q n=>actualSectorGraphEncode g) (congrFun hg n)
  exact (actual_sector_graph_encode_read (x n).val).symm.trans (H.trans (actual_sector_graph_encode_read (y n).val))

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_free_sector_wave_bound
#print axioms NeutralFrohlichFock.actual_free_fock_wave_normSq
#print axioms NeutralFrohlichFock.actual_free_fock_embedding_injective
