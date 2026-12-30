import ASEP1DOrderArrowQMP
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem lp_coordinate_tendsto {ι E:Type*} [NormedAddCommGroup E] (X:ℕ→lp (fun _:ι=>E) 2) (x:lp (fun _:ι=>E) 2)
    (hX:Tendsto X atTop (𝓝 x)) (i:ι):Tendsto (fun n=>X n i) atTop (𝓝 (x i)):=by
  rw [Metric.tendsto_atTop] at hX ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hX ε hε
  refine ⟨N,fun n hn=>?_⟩
  rw [dist_eq_norm]
  have H:=lp.norm_apply_le_norm (by norm_num:(2:ENNReal)≠0) (X n-x) i
  rw [lp.coeFn_sub,Pi.sub_apply] at H
  exact H.trans_lt (by simpa only [dist_eq_norm] using hN n hn)
theorem ambientGradient_coordinateAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→LineCylinderSpace) (u:LineL2 ρ hρ hρ1) (j:LineJumpL2 ρ hρ hρ1 S)
    (hF:Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 u))
    (hJ:Tendsto (fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n)) atTop (𝓝 j))
    (e:S×ℤ):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,j e η=Real.sqrt (p e.1)*(u (orderArrowUpdate η e.2 e.1)-u η):=by
  let μ:=palmMeasure ρ hρ hρ1
  let A:=fun n=>lineCylinderToLp ρ hρ hρ1 (F n)
  let B:=fun n=>lineJumpVector false ρ hρ hρ1 S hS p L hZ (F n) e
  have hB:Tendsto B atTop (𝓝 (j e)):=lp_coordinate_tendsto _ _ hJ e
  obtain ⟨φ,hφ,hA⟩:=(tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,hB'⟩:=(tendstoInMeasure_of_tendsto_Lp (hB.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hA0:∀ᵐη∂μ,Tendsto (fun n=>A (φ (ψ n)) η) atTop (𝓝 (u η)):=hA.mono fun η h=>h.comp hψ.tendsto_atTop
  have hA1:∀ᵐη∂μ,Tendsto (fun n=>A (φ (ψ n)) (orderArrowUpdate η e.2 e.1)) atTop (𝓝 (u (orderArrowUpdate η e.2 e.1))):=
    (orderArrowUpdate_QMP ρ hρ hρ1 e.2 e.1).tendsto_ae.eventually hA0
  have hC:∀ᵐη∂μ,∀n,A n η=(F n).1 η:=ae_all_iff.mpr fun n=>MemLp.coeFn_toLp (lineCylinder_memLp ρ hρ hρ1 (F n))
  have hC':∀ᵐη∂μ,∀n,A n (orderArrowUpdate η e.2 e.1)=(F n).1 (orderArrowUpdate η e.2 e.1):=
    (orderArrowUpdate_QMP ρ hρ hρ1 e.2 e.1).tendsto_ae.eventually hC
  have hD:∀ᵐη∂μ,∀n,B n η=lineJumpRaw false p (F n) e.2 e.1 η:=ae_all_iff.mpr fun n=>MemLp.coeFn_toLp (lineJumpRaw_memLp false ρ hρ hρ1 p (F n) e.2 e.1)
  filter_upwards [hA0,hA1,hB',hC,hC',hD] with η ha hb hc hd he hf
  have E:= (ha.const_mul (Real.sqrt (p e.1)))
  have E':Tendsto (fun n=>Real.sqrt (p e.1)*(A (φ (ψ n)) (orderArrowUpdate η e.2 e.1)-A (φ (ψ n)) η)) atTop (𝓝 (Real.sqrt (p e.1)*(u (orderArrowUpdate η e.2 e.1)-u η))):=(hb.sub ha).const_mul _
  apply tendsto_nhds_unique hc
  convert E' using 1
  funext n
  change B (φ (ψ n)) η=_
  rw [hf,hd,he]
  rfl
#print axioms lp_coordinate_tendsto
#print axioms ambientGradient_coordinateAE
end
end ASEP1D
