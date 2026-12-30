import ASEP1DLineCylinderCrudeMaximal
import ASEP1DLineSymmetricDualApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineMarkedDual_maximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (C:ℝ) (hC:0≤C)
    (hDual:∀G:LineCylinderSpace,|inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G)|≤C*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |lineCylinderIntegral true S F t a|}
      ≤ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:={a|∃t:NNReal,t≤T∧ε < |lineCylinderIntegral true S F t a|}
  have H(d:ℝ)(hd:0<d):μ A≤ENNReal.ofReal (32*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)*d/(ε/2)):=by
    obtain ⟨G,herr,hEn⟩:=lineSymmetricDual_approxCylinder ρ hρ hρ1 S hS hsym p hp hpos L hL hZ F C hC hDual d hd
    let P:=lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ G
    let A₁:={a|∃t:NNReal,t≤T∧ε/2 < |lineCylinderIntegral true S P t a|}
    let A₂:={a|∃t:NNReal,t≤T∧ε/2 < |lineCylinderIntegral true S (F+P) t a|}
    have h1:=lineSymCylinder_maximal ρ hρ hρ1 S hS hsym p hp hpos L (by omega) hZ G T (ε/2) (by positivity)
    have h2:=lineCylinder_crudeMaximal ρ hρ hρ1 S hS p hp hpos (F+P) d hd herr.le T (ε/2) (by positivity)
    have hInc:A⊆A₁∪A₂:=by
      intro a ha
      obtain ⟨t,ht,ha⟩:=ha
      by_contra h
      have hA₁:|lineCylinderIntegral true S P t a|≤ε/2:=le_of_not_gt (fun hv=>h (Or.inl ⟨t,ht,hv⟩))
      have hA₂:|lineCylinderIntegral true S (F+P) t a|≤ε/2:=le_of_not_gt (fun hv=>h (Or.inr ⟨t,ht,hv⟩))
      rw [lineCylinderIntegral_add_exact] at hA₂
      have H:=abs_sub_le (lineCylinderIntegral true S F t a+lineCylinderIntegral true S P t a) 0 (lineCylinderIntegral true S P t a)
      rw [sub_zero,zero_sub,abs_neg] at H
      have H':|lineCylinderIntegral true S F t a|≤|lineCylinderIntegral true S F t a+lineCylinderIntegral true S P t a|+|lineCylinderIntegral true S P t a|:=by
        convert H using 1 <;> congr 1 <;> ring
      linarith
    have hh:8*(T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖^2/(ε/2)^2≤32*(T:ℝ)*(4*C^2+d)/ε^2:=by
      calc
        _≤8*(T:ℝ)*(4*C^2+d)/(ε/2)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEn.le (by positivity)) (sq_nonneg _)
        _=_:=by ring
    change μ A₁≤_ at h1
    change μ A₂≤_ at h2
    apply (measure_mono hInc).trans
    apply (measure_union_le A₁ A₂).trans
    apply (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal hh)) h2).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hlim:Tendsto (fun d:ℝ=>ENNReal.ofReal (32*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)*d/(ε/2))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (128*(T:ℝ)*C^2/ε^2))):=by
    have hc:Continuous (fun d:ℝ=>32*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)*d/(ε/2)):=by fun_prop
    have h:=(ENNReal.continuous_ofReal.comp hc).continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto (fun d:ℝ=>ENNReal.ofReal (32*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)*d/(ε/2))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (32*(T:ℝ)*(4*C^2+0)/ε^2+(T:ℝ)*0/(ε/2)))) at h
    rw [show 32*(T:ℝ)*(4*C^2+0)/ε^2+(T:ℝ)*0/(ε/2)=128*(T:ℝ)*C^2/ε^2 by ring] at h
    exact h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by filter_upwards [self_mem_nhdsWithin] with d hd;exact H d hd)
#print axioms lineMarkedDual_maximal
end
end ASEP1D
