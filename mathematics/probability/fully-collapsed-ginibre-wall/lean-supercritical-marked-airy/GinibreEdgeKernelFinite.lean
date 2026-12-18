import GinibreEdgeGramInverse
import GinibreEdgeEvaluation

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

lemma edgeHermiteMode_scaled_bulk (n j : ℕ) (v : ℝ) :
    edgeHermiteMode n j v = (Real.sqrt (edgeScale n) : ℂ) *
      bulkPhysicalSchwartz (bulkN n) (bulkN_pos n) (Real.sqrt 2) j (edgeScale n*v) := by
  rw [edgeHermiteMode_normalization,bulkPhysicalSchwartz_apply,bulkPhysicalValue_normalization _ (bulkN_pos n),
    bulkChart_eq_edgeY,← mul_assoc,← Complex.ofReal_mul]
  congr 1
  have hN := bulkN_pos n
  have hD := edgeDen_pos n
  unfold edgeScale
  rw [Real.sqrt_div hN.le]
  field_simp [(Real.sqrt_pos.2 hN).ne',(Real.sqrt_pos.2 hD).ne']
  
lemma edgeChartUnitary_basis (n j : ℕ) :
    edgeChartUnitary n (bulkPhysicalBasis (bulkN n) (bulkN_pos n) (Real.sqrt 2) j) =
      edgePhysicalBasis n j := by
  unfold edgeChartUnitary
  rw [LinearIsometryEquiv.trans_apply,HilbertBasis.repr_self]
  apply (edgePhysicalBasis n).repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply,HilbertBasis.repr_self]

theorem edgeRawEval_chart_identity (n : ℕ) (v : ℝ) :
    edgeRawEval n v = (Real.sqrt (edgeScale n) : ℂ) • edgeChartUnitary n
      (bulkRawEvaluationVector n (Real.sqrt 2) (edgeScale n * v)) := by
  unfold edgeRawEval bulkRawEvaluationVector
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [edgeHermiteMode_scaled_bulk (n := n) (j := j) v,map_smul,edgeChartUnitary_basis,smul_smul]
  change (starRingEnd ℂ) (_ * _) • _ = _
  rw [map_mul,Complex.conj_ofReal]
  rfl

def edgeKernelFinite (n : ℕ) (a u v s w : ℝ) : ℂ :=
    ((bulkFactor n a u * bulkFactor n a s : ℝ):ℂ) *
      ⟪edgeTranslationStar n u (edgeRawEval n v),
        Ring.inverse (edgeGram n a) (edgeTranslationStar n s (edgeRawEval n w))⟫_ℂ

theorem edgeKernel_actual_scaled (n : ℕ) (a u v s w : ℝ) (ha : Real.sqrt 2 < a) :
    edgeKernelFinite n a u v s w =
      (edgeScale n : ℂ) * bulkKernelFinite n (Real.sqrt 2) a u (edgeScale n*v) s (edgeScale n*w) := by
  unfold edgeKernelFinite bulkKernelFinite
  simp only [edgeRawEval_chart_identity,map_smul,edgeChartUnitary_translationStar,edgeChartUnitary_GramInverse n a ha,
    inner_smul_left,inner_smul_right,LinearIsometryEquiv.inner_map_map]
  have hc : starRingEnd ℂ (Real.sqrt (edgeScale n) : ℂ) = (Real.sqrt (edgeScale n) : ℂ) := Complex.conj_ofReal _
  rw [hc]
  have hh : (Real.sqrt (edgeScale n) : ℂ) * (Real.sqrt (edgeScale n) : ℂ) = (edgeScale n : ℂ) := by
    exact_mod_cast (show √(edgeScale n) * √(edgeScale n) = edgeScale n by
      rw [← sq, Real.sq_sqrt (edgeScale_pos n).le])
  unfold bulkFiniteEval
  rw [show ∀ a b c x : ℂ, a*(b*(c*x))=a*x*(b*c) by intros; ring,hh]
  ring

#print axioms edgeKernel_actual_scaled
end
end GinibreWall
