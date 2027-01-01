import RobinTraceGraphReadout
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
def graphPairMap (P : E→L[ℝ] F) (Q : E→L[ℝ]G) : E→L[ℝ]WithLp 2 (F×G) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F G).symm.toContinuousLinearMap.comp (P.prod Q)
theorem graph_pair_fst (P : E→L[ℝ] F) (Q : E→L[ℝ]G) (u : E) :
    ((WithLp.prodContinuousLinearEquiv 2 ℝ F G) (graphPairMap P Q u)).1=P u := rfl
theorem graph_pair_snd (P : E→L[ℝ] F) (Q : E→L[ℝ]G) (u : E) :
    ((WithLp.prodContinuousLinearEquiv 2 ℝ F G) (graphPairMap P Q u)).2=Q u := rfl
#print axioms graph_pair_fst
#print axioms graph_pair_snd
end RobinFull
