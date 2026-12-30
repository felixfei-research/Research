import ASEP1DLabPairOperator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 500000
theorem labHilbertMoment_bound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (h:LineL2 ρ hρ hρ1) (F:LineCylinderSpace) (C:ℝ) (hC:∀η,|F.1 η|≤C) (t:NNReal):
    |inner ℝ h (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))|≤‖h‖*C:=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((labPairOperator_contract S hS hSym ρ hρ hρ1 p hp hpos t _).trans (lineCylinderToLp_bound ρ hρ hρ1 F C hC)) (norm_nonneg _))
theorem labHilbertMoment_measurableCylinder (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (H F:LineCylinderSpace):
    Measurable (fun t:NNReal=>inner ℝ (lineCylinderToLp ρ hρ hρ1 H) (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))):=by
  simp_rw [labPairOperator_pairCylinder]
  obtain ⟨hH,⟨C,hC⟩,_⟩:=H.2
  obtain ⟨hF,⟨D,hD⟩,_⟩:=F.2
  have hC0:0≤C:=(abs_nonneg _).trans (hC default)
  exact labMixtureWeightedMean_measurable S ρ hρ hρ1 p hp (fun a=>H.1 (a 0)) (hH.comp (measurable_pi_apply 0)) C hC0 (fun a=>hC _) F.1 hF D hD
theorem lineCylinderCore_seqApproxBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (h:LineL2 ρ hρ hρ1)
    (hh:h∈(lineCylinderL2Core ρ hρ hρ1).topologicalClosure):
    ∃F:ℕ→LineCylinderSpace,Tendsto (fun n=>lineCylinderToLp ρ hρ hρ1 (F n)) atTop (𝓝 h) ∧∀n,‖lineCylinderToLp ρ hρ hρ1 (F n)‖≤‖h‖+1:=by
  obtain ⟨f,hf,hlim⟩:=mem_closure_iff_seq_limit.mp hh
  have hx:∀n,∃F:LineCylinderSpace,lineCylinderToLp ρ hρ hρ1 F=f n:=fun n=>hf n
  choose g hg using hx
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hlim 1 (by norm_num)
  let F:=fun n=>g (n+N)
  refine ⟨F,?_,?_⟩
  · have he:(fun n=>lineCylinderToLp ρ hρ hρ1 (F n))=(fun n=>f (n+N)):=funext fun n=>hg _
    rw [he]
    exact hlim.comp (tendsto_add_atTop_nat N)
  · intro n
    unfold F
    rw [hg]
    have hsmall:=hN (n+N) (by omega)
    rw [dist_eq_norm] at hsmall
    have H:=norm_add_le (f (n+N)-h) h
    rw [sub_add_cancel] at H
    exact H.trans (by simpa only [add_comm] using add_le_add_right hsmall.le ‖h‖)
theorem realInner_tendstoLeft {α E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (l:Filter α) (f:α→E) (h y:E) (hf:Tendsto f l (𝓝 h)):
    Tendsto (fun n=>inner ℝ (f n) y) l (𝓝 (inner ℝ h y)):=by
  exact (continuous_inner.tendsto (h,y)).comp (hf.prodMk_nhds tendsto_const_nhds)
theorem labHilbertMoment_measurable (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (h:LineL2 ρ hρ hρ1) (hh:h∈(lineCylinderL2Core ρ hρ hρ1).topologicalClosure) (F:LineCylinderSpace):
    Measurable (fun t:NNReal=>inner ℝ h (labPairOperator S hS hSym ρ hρ hρ1 p hp hpos t (lineCylinderToLp ρ hρ hρ1 F))):=by
  obtain ⟨G,hG,hB⟩:=lineCylinderCore_seqApproxBound ρ hρ hρ1 h hh
  let P:=labPairOperator S hS hSym ρ hρ hρ1 p hp hpos
  let J:=lineCylinderToLp ρ hρ hρ1
  let f:=fun n t=>inner ℝ (J (G n)) (P t (J F))
  let g:=fun t=>inner ℝ h (P t (J F))
  have hconv(t:NNReal):Tendsto (fun n=>f n t) atTop (𝓝 (g t)):=by
    exact realInner_tendstoLeft atTop (fun n=>J (G n)) h (P t (J F)) hG
  have he:(fun t=>Filter.limsup (fun n=>f n t) atTop)=g:=funext fun t=>(hconv t).limsup_eq
  change Measurable g
  rw [←he]
  exact Measurable.limsup (fun n=>labHilbertMoment_measurableCylinder S hS hSym ρ hρ hρ1 p hp hpos (G n) F)
#print axioms labHilbertMoment_bound
#print axioms labHilbertMoment_measurableCylinder
#print axioms lineCylinderCore_seqApproxBound
#print axioms labHilbertMoment_measurable
#print axioms realInner_tendstoLeft
end
end ASEP1D
