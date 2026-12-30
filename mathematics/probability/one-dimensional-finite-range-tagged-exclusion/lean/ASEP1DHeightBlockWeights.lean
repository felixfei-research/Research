import ASEP1DHeightBlockGeometry
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
theorem heightAffineClip_measurable (y c:ℝ) (T:NNReal):Measurable (heightAffineClip y c T):=by unfold heightAffineClip;fun_prop
theorem heightMovingBoxWeight_lipschitz (N:ℕ) (y c:ℝ) (T s t:NNReal) (k:ℤ):
    |heightBoxWeight N (heightAffineClip y c T s) k-heightBoxWeight N (heightAffineClip y c T t) k|≤
      (2*|c|/N)*|(s:ℝ)-(t:ℝ)|:=by
  apply (heightBoxWeight_timeLipschitz N _ _ _).trans
  have H:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (heightAffineClip_lipschitz y c T s t) (by norm_num:0≤(2:ℝ))) (Nat.cast_nonneg (α:=ℝ) N)
  convert H using 1 <;> ring
theorem heightMovingBoxWeight_measurable (N:ℕ) (y c:ℝ) (T:NNReal) (k:ℤ):
    Measurable (fun v:ℝ=>heightBoxWeight N (heightAffineClip y c T v.toNNReal) k):=
  (heightBoxWeight_measurable N k).comp ((heightAffineClip_measurable y c T).comp (show Measurable Real.toNNReal by fun_prop))
theorem heightMovingBoxWeight_squareMass (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal):
    ∑k∈heightAffineClipBox N y c T,(heightBoxWeight N (heightAffineClip y c T t) k)^2≤1/(N:ℝ):=
  heightBoxWeight_squareMass N hN _ _ (heightAffineClipBox_support N y c T t)
#print axioms heightMovingBoxWeight_lipschitz
#print axioms heightMovingBoxWeight_measurable
#print axioms heightMovingBoxWeight_squareMass
end
end ASEP1D
