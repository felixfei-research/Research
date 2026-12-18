import MZSingularRawCriterion
import Mathlib.Analysis.InnerProductSpace.LinearPMap

open Set Filter MeasureTheory
open scoped Topology InnerProduct
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (L : H →ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
variable (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖) (hg : MZRawDyson.GeneratedBy L U)
def singularEmbedding : H→L[ℂ] H :=
  generatorLaplaceOne U hU.1 hc hU.2.2 hU.2.1
local notation "B" => (singularEmbedding U hU hc)

include hU hc hg in

theorem singular_generator_domain_dense : Dense (L.domain : Set H) := by
  have hD : MZYosida.Dissipative L := by
    intro y
    exact generatorGraph_dissipative U hc hU.2.1 ((hg _ _).mp (L.mem_graph y))
  apply MZYosida.dense_domain_of_range L hD (l:=1) (by norm_num)
  intro v
  have hD' : (B v,B v-v)∈L.graph := by
    apply (hg _ _).mpr
    simpa only [singularEmbedding,generatorLaplaceOne_apply,one_smul] using
      actual_laplace_generator_pair U hU.1 hc hU.2.2 hU.2.1 (1:ℂ) (by norm_num) v
  obtain ⟨y,hy,hL⟩ := L.mem_graph_iff.mp hD'
  refine ⟨y,?_⟩
  rw [MZYosida.shift_apply,hL,hy]
  simp

include hg in
theorem singular_extrapolation_dense_embedding : DenseRange B := by
  apply (singular_generator_domain_dense L U hU hc hg).mono
  intro x hx
  let y : L.domain := ⟨x,hx⟩
  refine ⟨x-L y,?_⟩
  have h := actual_laplace_recovers_generator_pair U hU.1 hc hU.2.2 hU.2.1 (1:ℂ) (by norm_num)
    ((hg _ _).mp (L.mem_graph y))
  simpa only [singularEmbedding,generatorLaplaceOne_apply,one_smul] using h

include hg in

theorem singular_adjoint_resolvent_graph (v : H) :
    ((B).adjoint v,(B).adjoint v-v)∈L.adjoint.graph := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (singular_generator_domain_dense L U hU hc hg),
    Submodule.mem_adjoint_iff]
  intro a b hab
  change inner ℂ b ((B).adjoint v)-inner ℂ a ((B).adjoint v-v)=0
  have he : B (a-b)=a := by
    simpa only [singularEmbedding,generatorLaplaceOne_apply,one_smul] using
      actual_laplace_recovers_generator_pair U hU.1 hc hU.2.2 hU.2.1 (1:ℂ) (by norm_num)
        ((hg _ _).mp hab)
  have hI := congrArg (fun x : H=>inner ℂ x v) he
  change inner ℂ (B (a-b)) v=inner ℂ a v at hI
  rw [map_sub,inner_sub_left] at hI
  rw [inner_sub_right,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  linear_combination -hI

theorem singular_extrapolation_pivot_pairing
    (w : ℝ→H) (g : H) (t : ℝ) (v : H) :
    inner ℂ (singularForceCoordinate B w g t) v =
      inner ℂ (primitive w t) ((B).adjoint v-v) - inner ℂ (w t-g) ((B).adjoint v) := by
  unfold singularForceCoordinate
  rw [inner_sub_left,inner_sub_left,inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right]

include hg in
theorem singular_adjoint_test_coordinates (y z : H) (h : (y,z)∈L.adjoint.graph) :
    (B).adjoint (y-z)=y := by
  have hd : Dense (L.domain : Set H) := singular_generator_domain_dense L U hU hc hg
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd,Submodule.mem_adjoint_iff] at h
  apply ext_inner_left ℂ
  intro v
  have hD : (B v,B v-v)∈L.graph := by
    apply (hg _ _).mpr
    simpa only [singularEmbedding,generatorLaplaceOne_apply,one_smul] using
      actual_laplace_generator_pair U hU.1 hc hU.2.2 hU.2.1 (1:ℂ) (by norm_num) v
  have hE := h _ _ hD
  change inner ℂ (B v-v) y-inner ℂ (B v) z=0 at hE
  rw [inner_sub_left] at hE
  rw [ContinuousLinearMap.adjoint_inner_right,inner_sub_right]
  linear_combination hE

include hg in
theorem singular_extrapolation_on_original_adjoint_test
    (w : ℝ→H) (g : H) (t : ℝ) (y z : H) (h : (y,z)∈L.adjoint.graph) :
    inner ℂ (singularForceCoordinate B w g t) (y-z) =
      inner ℂ (primitive w t) z - inner ℂ (w t-g) y := by
  rw [singular_extrapolation_pivot_pairing,
    singular_adjoint_test_coordinates L U hU hc hg y z h,sub_sub_cancel]

#print axioms singular_extrapolation_dense_embedding
#print axioms singular_adjoint_resolvent_graph
#print axioms singular_extrapolation_on_original_adjoint_test
end MZResidue
