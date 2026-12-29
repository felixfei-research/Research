import ASEPFiniteRangeActualNearestSourceDual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepStrongMovingSource {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A:ℕ→E→L[ℂ] F) (A₀:E→L[ℂ] F) (C:ℝ) (hC:0≤C)
    (hA:∀n,‖A n‖≤C) (hlim:∀b,Tendsto (fun n=>A n b) atTop (𝓝 (A₀ b))) (b:ℕ→E) (b₀:E)
    (hb:Tendsto b atTop (𝓝 b₀)):Tendsto (fun n=>A n (b n)) atTop (𝓝 (A₀ b₀)):=by
  have hZ:Tendsto (fun n=>A n (b n-b₀)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n=>norm_nonneg _) (fun n=> (A n).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)))
    have H:= (tendsto_const_nhds (x:=C) (f:=atTop)).mul (hb.sub (tendsto_const_nhds (x:=b₀))).norm
    simpa using H
  have H := (hlim b₀).add hZ
  rw [add_zero] at H
  apply H.congr
  intro n
  rw [map_sub]
  abel

#print axioms asepStrongMovingSource
end
end ASEPTwoPin
