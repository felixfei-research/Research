import FrohlichActualComplexTestGraph
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

abbrev ActualSectorWeightedGraph (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):=
  PiLp 2 (fun _:Option (ι×Fin 3)=>PhysicalSectorL2 ι q n)

def actualSectorWeight (n:ℕ):ℂ:=(Real.sqrt (n+1:ℝ):ℝ)
theorem actual_sector_weight_ne (n:ℕ):actualSectorWeight n≠0:=by
  unfold actualSectorWeight
  exact Complex.ofReal_ne_zero.mpr ((Real.sqrt_pos.2 (by positivity)).ne')
theorem actual_sector_weight_norm_sq (n:ℕ):‖actualSectorWeight n‖^2=(n+1:ℝ):=by
  unfold actualSectorWeight
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]

def actualSectorGraphRead (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):
    ActualSectorWeightedGraph ι q n→L[ℂ] PhysicalSectorGraph ι q n:=
  let P:Option (ι×Fin 3)→(ActualSectorWeightedGraph ι q n→L[ℂ] PhysicalSectorL2 ι q n):=
    fun j=>PiLp.proj (p:=2) (𝕜:=ℂ) (β:=fun _:Option (ι×Fin 3)=>PhysicalSectorL2 ι q n) j
  ((actualSectorWeight n)⁻¹ • P none).prod (ContinuousLinearMap.pi (fun j:ι×Fin 3=>P (some j)))

theorem actual_sector_graph_read_apply {q n:ℕ}(x:ActualSectorWeightedGraph ι q n):
    actualSectorGraphRead ι q n x=((actualSectorWeight n)⁻¹•x none,fun j=>x (some j)):=rfl

def actualSectorGraphEncode {q n:ℕ}(g:PhysicalSectorGraph ι q n):ActualSectorWeightedGraph ι q n:=
  WithLp.toLp 2 (fun j:Option (ι×Fin 3)=>j.elim (actualSectorWeight n•g.1) g.2)

theorem actual_sector_graph_read_encode {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    actualSectorGraphRead ι q n (actualSectorGraphEncode g)=g:=by
  rw [actual_sector_graph_read_apply]
  apply Prod.ext
  · change (actualSectorWeight n)⁻¹•(actualSectorWeight n•g.1)=g.1
    rw [smul_smul,inv_mul_cancel₀ (actual_sector_weight_ne n),one_smul]
  · rfl

theorem actual_sector_graph_encode_read {q n:ℕ}(x:ActualSectorWeightedGraph ι q n):
    actualSectorGraphEncode (actualSectorGraphRead ι q n x)=x:=by
  apply PiLp.ext
  intro j
  cases j with
  | none =>
    change actualSectorWeight n•((actualSectorGraphRead ι q n x).1)=x none
    rw [actual_sector_graph_read_apply,smul_smul,mul_inv_cancel₀ (actual_sector_weight_ne n),one_smul]
  | some j => rfl

theorem actual_sector_graph_encode_normSq {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    ‖actualSectorGraphEncode g‖^2=physicalSectorGraphNormSq g:=by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option]
  change ‖actualSectorWeight n•g.1‖^2+∑ j:ι×Fin 3,‖g.2 j‖^2=_
  rw [norm_smul,mul_pow,actual_sector_weight_norm_sq]
  rfl

def actualSectorWeightedSubmodule (ι:Type*)[Fintype ι][DecidableEq ι](q n:ℕ):
    Submodule ℂ (ActualSectorWeightedGraph ι q n):=
  (actualSectorGraphSubmodule ι q n).comap (actualSectorGraphRead ι q n).toLinearMap

theorem actual_sector_weighted_mem {q n:ℕ}(x:ActualSectorWeightedGraph ι q n):
    x∈actualSectorWeightedSubmodule ι q n↔actualSectorGraphRead ι q n x∈physicalSectorKineticDomain ι q n:=Iff.rfl

theorem actual_sector_weighted_closed {q n:ℕ}:
    IsClosed (actualSectorWeightedSubmodule ι q n:Set (ActualSectorWeightedGraph ι q n)):=
  (Submodule.isClosed_topologicalClosure (actualSectorTestGraphSubmodule ι q n)).preimage (actualSectorGraphRead ι q n).continuous

instance actualSectorWeightedComplete (q n:ℕ):CompleteSpace (actualSectorWeightedSubmodule ι q n):=
  actual_sector_weighted_closed.completeSpace_coe

theorem actual_sector_weighted_normSq {q n:ℕ}(x:actualSectorWeightedSubmodule ι q n):
    ‖x‖^2=physicalSectorGraphNormSq (actualSectorGraphRead ι q n x):=by
  rw [←actual_sector_graph_encode_normSq,actual_sector_graph_encode_read]
  rfl

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_sector_graph_encode_normSq
#print axioms NeutralFrohlichFock.actual_sector_graph_read_encode
#print axioms NeutralFrohlichFock.actual_sector_graph_encode_read
#print axioms NeutralFrohlichFock.actual_sector_weighted_closed
#print axioms NeutralFrohlichFock.actual_sector_weighted_normSq
