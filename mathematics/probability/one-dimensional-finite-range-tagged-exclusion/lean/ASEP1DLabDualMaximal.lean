import ASEP1DLabCrudeMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem labDual_physicalMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (C:ℝ) (hC:0≤C)
    (hDual:∀G:LineCylinderSpace,(inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 G))^2≤C^2*labCylinderEnergy S p L ρ hρ hρ1 G)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labCylinderIntegral S F t a|}≤
      ENNReal.ofReal (192*(T:ℝ)*C^2/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:={a|∃t:NNReal,t≤T∧ε < |labCylinderIntegral S F t a|}
  have H(d:ℝ)(hd:0<d):ENNReal.ofReal ρ*μ A≤ENNReal.ofReal (48*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2):=by
    obtain ⟨G,herr,hEn⟩:=labSymmetricDual_approxCylinder ρ hρ hρ1 S hS hSym p hp hpos L hL hZ F C hC hDual d hd
    let P:=labGeneratorLinear S (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ G
    let A₁:={a|∃t:NNReal,t≤T∧ε/2 < |labCylinderIntegral S P t a|}
    let A₂:={a|∃t:NNReal,t≤T∧ε/2 < |labCylinderIntegral S (F+P) t a|}
    let R:=physicalCylinderRadius G
    have hG:labPhysicalSupport R G.1:=orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec G).2
    obtain ⟨hM,⟨K,hK⟩,_⟩:=G.2
    have h1:=labSymmetric_physicalMaximal S hS hSym ρ hρ hρ1 p hp hpos R L (physicalCylinderRadius_spec G).1 hL hZ G.1 hG hM K hK T (ε/2) (by positivity)
    have h1':ENNReal.ofReal ρ*μ A₁≤ENNReal.ofReal (12*(T:ℝ)*labCylinderEnergy S p L ρ hρ hρ1 G/(ε/2)^2):=by
      unfold A₁ labCylinderIntegral P
      simp_rw [labGeneratorLinear_evalRadius S (lineSymRate p) (lineSymRate_nonneg p hp) L R (by omega) (physicalCylinderRadius_spec G).1 hZ G hG]
      exact h1
    have h2:=labCylinder_crudeMaximal S hS hSym ρ hρ hρ1 p hp hpos (F+P) T (ε/2) (by positivity)
    have h2':ENNReal.ofReal ρ*μ A₂≤ENNReal.ofReal ((T:ℝ)^2*d^2/(ε/2)^2):=by
      apply h2.trans
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hd.le).mpr herr.le) (sq_nonneg _)
    have hInc:A⊆A₁∪A₂:=by
      intro a ha
      obtain ⟨t,ht,ha⟩:=ha
      by_contra h
      have hA₁:|labCylinderIntegral S P t a|≤ε/2:=le_of_not_gt (fun hv=>h (Or.inl ⟨t,ht,hv⟩))
      have hA₂:|labCylinderIntegral S (F+P) t a|≤ε/2:=le_of_not_gt (fun hv=>h (Or.inr ⟨t,ht,hv⟩))
      rw [labCylinderIntegral_add] at hA₂
      have H:=abs_sub (labCylinderIntegral S F t a+labCylinderIntegral S P t a) (labCylinderIntegral S P t a)
      rw [add_sub_cancel_right] at H
      linarith
    have hh:12*(T:ℝ)*labCylinderEnergy S p L ρ hρ hρ1 G/(ε/2)^2≤48*(T:ℝ)*(4*C^2+d)/ε^2:=by
      calc
        _≤12*(T:ℝ)*(4*C^2+d)/(ε/2)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEn.le (by positivity)) (sq_nonneg _)
        _=_:=by ring
    apply (mul_le_mul_left' (measure_mono hInc) _).trans
    apply (mul_le_mul_left' (measure_union_le A₁ A₂) _).trans
    rw [mul_add]
    apply (add_le_add (h1'.trans (ENNReal.ofReal_le_ofReal hh)) h2').trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hlim:Tendsto (fun d:ℝ=>ENNReal.ofReal (48*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (192*(T:ℝ)*C^2/ε^2))):=by
    have hc:Continuous (fun d:ℝ=>48*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2):=by fun_prop
    have h:=(ENNReal.continuous_ofReal.comp hc).continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    change Tendsto (fun d:ℝ=>ENNReal.ofReal (48*(T:ℝ)*(4*C^2+d)/ε^2+(T:ℝ)^2*d^2/(ε/2)^2)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (48*(T:ℝ)*(4*C^2+0)/ε^2+(T:ℝ)^2*0^2/(ε/2)^2))) at h
    rw [show 48*(T:ℝ)*(4*C^2+0)/ε^2+(T:ℝ)^2*0^2/(ε/2)^2=192*(T:ℝ)*C^2/ε^2 by ring] at h
    exact h
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by filter_upwards [self_mem_nhdsWithin] with d hd;exact H d hd)
#print axioms labDual_physicalMaximal
end
end ASEP1D
