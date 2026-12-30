import ASEP1DLabMovingCrudeMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem labPieceDual_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→LineCylinderSpace) (C:ℕ→ℝ) (hC:∀i,0≤C i)
    (hDual:∀i (G:LineCylinderSpace),(inner ℝ (lineCylinderToLp ρ hρ hρ1 (F i)) (lineCylinderToLp ρ hρ hρ1 G))^2≤(C i)^2*labCylinderEnergy S p L ρ hρ hρ1 G)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labPieceActual S (fun i=>(F i).1) τ n t a|}≤
      ENNReal.ofReal (192*(∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))*(C i)^2)/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let U:={a|∃t:NNReal,t≤T∧ε < |labPieceActual S (fun i=>(F i).1) τ n t a|}
  let E:=∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))*(C i)^2
  let D:=∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))
  have hτ0(i:ℕ):0≤(τ (i+1):ℝ)-(τ i:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ i)))
  have hE:0≤E:=Finset.sum_nonneg fun i _=>mul_nonneg (hτ0 i) (sq_nonneg _)
  have hD:0≤D:=Finset.sum_nonneg fun i _=>hτ0 i
  have H(d:ℝ)(hd:0<d):ENNReal.ofReal ρ*μ U≤ENNReal.ofReal (48*(4*E+d*D)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2):=by
    have ha:∀i,∃G:LineCylinderSpace,‖lineCylinderToLp ρ hρ hρ1 (F i+labGeneratorLinear S (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ G)‖<d∧labCylinderEnergy S p L ρ hρ hρ1 G<4*(C i)^2+d:=fun i=>labSymmetricDual_approxCylinder ρ hρ hρ1 S hS hSym p hp hpos L hL hZ (F i) (C i) (hC i) (hDual i) d hd
    choose G hG using ha
    let P:=fun i=>labGeneratorLinear S (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ (G i)
    let R:=fun i=>physicalCylinderRadius (G i)
    have hR(i:ℕ):0≤R i:=(physicalCylinderRadius_spec (G i)).1
    have hSup(i:ℕ):labPhysicalSupport (R i) (G i).1:=orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec (G i)).2
    have hGM(i:ℕ):Measurable (G i).1:=(G i).2.1
    have hC':∀i,∃K:ℝ,∀η,|(G i).1 η|≤K:=fun i=>(G i).2.2.1
    choose K hK using hC'
    let U₁:={a|∃t:NNReal,t≤T∧ε/2 < |labPieceActual S (fun i=>(P i).1) τ n t a|}
    let U₂:={a|∃t:NNReal,t≤T∧ε/2 < |labPieceActual S (fun i=>(F i+P i).1) τ n t a|}
    have hEq(i:ℕ):(P i).1=labEnvGenerator S (lineSymRate p) (R i) L (G i).1:=labGeneratorLinear_evalRadius S (lineSymRate p) (lineSymRate_nonneg p hp) L (R i) (by omega) (hR i) hZ (G i) (hSup i)
    have h1:ENNReal.ofReal ρ*μ U₁≤ENNReal.ofReal (12*labPieceEnergy S ρ hρ hρ1 p R L (fun i=>(G i).1) τ n/(ε/2)^2):=by
      unfold U₁
      simp_rw [hEq]
      exact labPieceSymmetric_physicalMaximal S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ (fun i=>(G i).1) hSup hGM K hK τ hτ n T (ε/2) (by positivity)
    have hEn:labPieceEnergy S ρ hρ hρ1 p R L (fun i=>(G i).1) τ n≤4*E+d*D:=by
      unfold labPieceEnergy E D
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have H:=mul_le_mul_of_nonneg_left (hG i).2.le (hτ0 i)
      change ((τ (i+1):ℝ)-(τ i:ℝ))*labCylinderEnergy S p L ρ hρ hρ1 (G i)≤_ 
      linarith only [H]
    have h1':ENNReal.ofReal ρ*μ U₁≤ENNReal.ofReal (48*(4*E+d*D)/ε^2):=by
      apply h1.trans
      apply ENNReal.ofReal_le_ofReal
      calc
        _≤12*(4*E+d*D)/(ε/2)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEn (by norm_num)) (sq_nonneg _)
        _=_:=by ring
    have h2:ENNReal.ofReal ρ*μ U₂≤ENNReal.ofReal ((T:ℝ)^2*d^2/(ε/2)^2):=
      labPieceActual_crudeMaximal S hS hSym ρ hρ hρ1 p hp hpos τ hτ n (fun i=>F i+P i) d hd.le (fun i hi=>(hG i).1.le) T (ε/2) (by positivity)
    have hAdd(t:NNReal)(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
        labPieceActual S (fun i=>(F i+P i).1) τ n t a=labPieceActual S (fun i=>(F i).1) τ n t a+labPieceActual S (fun i=>(P i).1) τ n t a:=by
      have hF0:∀i,∃A:ℝ,∀η,|(F i).1 η|≤A:=fun i=>(F i).2.2.1
      have hP0:∀i,∃A:ℝ,∀η,|(P i).1 η|≤A:=fun i=>(P i).2.2.1
      choose A hA using hF0;choose B hB using hP0
      exact labPieceActual_add S (fun i=>(F i).1) (fun i=>(P i).1) (fun i=>(F i).2.1) (fun i=>(P i).2.1) A B hA hB τ n t a
    have hInc:U⊆U₁∪U₂:=by
      intro a ha
      obtain ⟨t,ht,ha⟩:=ha
      by_contra h
      have hU₁:|labPieceActual S (fun i=>(P i).1) τ n t a|≤ε/2:=le_of_not_gt (fun hv=>h (Or.inl ⟨t,ht,hv⟩))
      have hU₂:|labPieceActual S (fun i=>(F i+P i).1) τ n t a|≤ε/2:=le_of_not_gt (fun hv=>h (Or.inr ⟨t,ht,hv⟩))
      rw [hAdd] at hU₂
      have H:=abs_sub (labPieceActual S (fun i=>(F i).1) τ n t a+labPieceActual S (fun i=>(P i).1) τ n t a) (labPieceActual S (fun i=>(P i).1) τ n t a)
      rw [add_sub_cancel_right] at H
      linarith
    apply (mul_le_mul_left' (measure_mono hInc) _).trans
    apply (mul_le_mul_left' (measure_union_le U₁ U₂) _).trans
    rw [mul_add]
    apply (add_le_add h1' h2).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hLim:Tendsto (fun d:ℝ=>ENNReal.ofReal (48*(4*E+d*D)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (192*E/ε^2))):=by
    have hc:Continuous (fun d:ℝ=>48*(4*E+d*D)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2):=by fun_prop
    have h:=(ENNReal.continuous_ofReal.comp hc).continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto (fun d:ℝ=>ENNReal.ofReal (48*(4*E+d*D)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (48*(4*E+0*D)/ε^2+(T:ℝ)^2*0^2/(ε/2)^2))) at h
    rw [show 48*(4*E+0*D)/ε^2+(T:ℝ)^2*0^2/(ε/2)^2=192*E/ε^2 by ring] at h
    exact h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by filter_upwards [self_mem_nhdsWithin] with d hd;exact H d hd)
#print axioms labPieceDual_physicalMaximal
end
end ASEP1D
