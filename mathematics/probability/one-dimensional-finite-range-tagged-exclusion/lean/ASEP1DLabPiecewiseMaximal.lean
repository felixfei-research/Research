import ASEP1DLabPiecewiseEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem labPieceForward_countableMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ε:ℝ) (hε:0<ε) (times:ℕ→NNReal):
    (labMixtureLaw S ρ hρ hρ1 p hp) {a|∃j:ℕ,ε < |labPieceForward S p R L F τ n (times j) a|}≤
      ENNReal.ofReal (labPieceEnergy S ρ hρ hρ1 p R L F τ n/ε^2):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let M:=labPieceForward S p R L F τ n
  let B:=labPieceBound S p R L C τ n
  have hMp(t:NNReal):@Measurable _ _ (labPast t) _ (M t):=labPieceForward_past S p R L F hM τ hτ n t
  have hLp(t:NNReal):MemLp (M t) 2 μ:=MemLp.of_bound ((hMp t).mono (labPast_le t) le_rfl).stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labPieceForward_absBound S p hp R hR L (by omega) F C hC τ hτ n t a)
  have hMar:∀t:NNReal,∀D,@MeasurableSet _ (labPast t) D→∫a in D,M (τ n) a-M t a∂μ=0:=by
    intro t D hD
    have H:=labPieceForward_weightZero S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n t (D.indicator (fun _=>1)) (measurable_const.indicator hD) 1 (by norm_num) (fun a=>by by_cases ha:a∈D<;>simp [ha])
    let E:=fun a=>M (τ n) a-M t a
    change (∫a,D.indicator (fun _=>(1:ℝ)) a*E a∂μ)=0 at H
    have he:(fun a=>D.indicator (fun _=>(1:ℝ)) a*E a)=D.indicator E:=by ext a;by_cases ha:a∈D<;>simp [ha]
    rw [he,integral_indicator (labPast_le t D hD)] at H
    exact H
  have H:=actualPalmL2CountableTimeMaximal μ labPast labPast_mono labPast_le M (M (τ n)) hLp (hLp _) (fun t=>(hMp t).stronglyMeasurable) hMar ε hε times
  exact H.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (labPieceForward_energy S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n) (sq_nonneg ε)))
theorem labPieceBackward_countableMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R:ℕ→ℤ) (hR:∀i,0≤R i) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,labPhysicalSupport (R i) (F i)) (hM:∀i,Measurable (F i)) (C:ℕ→ℝ) (hC:∀i η,|F i η|≤C i)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ε:ℝ) (hε:0<ε) (times:ℕ→NNReal):
    (labMixtureLaw S ρ hρ hρ1 p hp) {a|∃j:ℕ,ε < |labPieceBackward S p R L F τ n (times j) a|}≤
      ENNReal.ofReal (labPieceEnergy S ρ hρ hρ1 p R L F τ n/ε^2):=by
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=labMixtureLaw_probability _ ρ hρ hρ1 _ _
  let M:=labPieceBackward S p R L F τ n
  let B:=labPieceBound S (reversedLineRate p) R L C τ n
  have hMp(t:NNReal):@Measurable _ _ (labFuture t) _ (M t):=labPieceBackward_future S p R L F hM τ hτ n t
  have hLp(t:NNReal):MemLp (M t) 2 μ:=MemLp.of_bound ((hMp t).mono (labFuture_le t) le_rfl).stronglyMeasurable.aestronglyMeasurable B (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact labPieceBackward_absBound S p hp R hR L (by omega) F C hC τ hτ n t a)
  have hMar:∀t:NNReal,∀D,@MeasurableSet _ (labFuture t) D→∫a in D,M (τ 0) a-M t a∂μ=0:=by
    intro t D hD
    have H:=labPieceBackward_weightZero S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n t (D.indicator (fun _=>1)) (measurable_const.indicator hD) 1 (by norm_num) (fun a=>by by_cases ha:a∈D<;>simp [ha])
    let E:=fun a=>M (τ 0) a-M t a
    change (∫a,D.indicator (fun _=>(1:ℝ)) a*E a∂μ)=0 at H
    have he:(fun a=>D.indicator (fun _=>(1:ℝ)) a*E a)=D.indicator E:=by ext a;by_cases ha:a∈D<;>simp [ha]
    rw [he,integral_indicator (labFuture_le t D hD)] at H
    exact H
  let I:=OrderDual NNReal
  let ms:=fun t:I=>labFuture (OrderDual.ofDual t)
  have hmono:Monotone ms:=fun t u htu=>labFuture_anti (show OrderDual.ofDual u≤OrderDual.ofDual t from htu)
  have H:=actualPalmL2CountableTimeMaximal (ι:=I) μ ms hmono (fun t=>labFuture_le (OrderDual.ofDual t)) (fun t=>M (OrderDual.ofDual t)) (M (τ 0)) (fun t=>hLp (OrderDual.ofDual t)) (hLp _) (fun t=>(hMp (OrderDual.ofDual t)).stronglyMeasurable) (fun t=>hMar (OrderDual.ofDual t)) ε hε (fun j=>OrderDual.toDual (times j))
  exact H.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (labPieceBackward_energy S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ F hF hM C hC τ hτ n) (sq_nonneg ε)))
#print axioms labPieceForward_countableMaximal
#print axioms labPieceBackward_countableMaximal
end
end ASEP1D
