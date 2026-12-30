import ASEP1DGenericHilbertTransfer
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lineDynkinArrow_transfer (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal):
    ∃K:LineJumpL2 ρ hρ hρ1 S→L[ℝ]LinePathL2 S ρ hρ hρ1 p hp,
      ∀F,K (lineJumpVector m ρ hρ hρ1 S hS p L hZ F)=lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T:=by
  let A:=lineJumpLinear m ρ hρ hρ1 S hS p L hZ
  let B:=lineDynkinLinear m S hS ρ hρ hρ1 p hp L hL hZ T
  have h(F:LineCylinderSpace):‖B F‖≤Real.sqrt (T:ℝ)*‖A F‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T‖^2≤(Real.sqrt (T:ℝ)*‖lineJumpVector m ρ hρ hρ1 S hS p L hZ F‖)^2
    rw [lineDynkinL2_normSq m S hS ρ hρ hρ1 p hp hpos L hL hZ F T,mul_pow,Real.sq_sqrt (NNReal.coe_nonneg T)]
  exact hilbertRangeFactorization A B _ (Real.sqrt_nonneg _) h
theorem lineDynkinArrow_weakConvergence (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal)
    (F:ℕ→ℕ→LineCylinderSpace) (J:ℕ→LineJumpL2 ρ hρ hρ1 S) (j:LineJumpL2 ρ hρ hρ1 S)
    (hF:∀n,Tendsto (fun k=>lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (J n)))
    (hJ:∀v,Tendsto (fun n=>inner ℝ v (J n)) atTop (𝓝 (inner ℝ v j))):
    ∃M:ℕ→LinePathL2 S ρ hρ hρ1 p hp,∃M₀:LinePathL2 S ρ hρ hρ1 p hp,
      (∀n,Tendsto (fun k=>lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ (F n k) T) atTop (𝓝 (M n)))∧
      ∀w,Tendsto (fun n=>inner ℝ w (M n)) atTop (𝓝 (inner ℝ w M₀)):=by
  obtain ⟨K,hK⟩:=lineDynkinArrow_transfer m S hS ρ hρ hρ1 p hp hpos L hL hZ T
  refine ⟨K ∘ J,K j,?_,hilbertFactor_weakTransfer K J j hJ⟩
  intro n
  have E:=K.continuous.continuousAt.tendsto.comp (hF n)
  change Tendsto (fun k=>K (lineJumpVector m ρ hρ hρ1 S hS p L hZ (F n k))) atTop (𝓝 (K (J n))) at E
  simpa only [hK] using E
#print axioms lineDynkinArrow_transfer
#print axioms lineDynkinArrow_weakConvergence
end
end ASEP1D
