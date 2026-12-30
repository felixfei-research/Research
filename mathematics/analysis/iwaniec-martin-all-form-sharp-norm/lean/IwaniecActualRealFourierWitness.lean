import IwaniecActualHodgeLpSharpAboveTwo
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
theorem actual_all_degree_real_Lp_Fourier_lower_witness (m r : ℕ) (hr : r≤m) (p C : ℝ)
    (hp : 2<p) (hC : C<p-1) :
    ∃ f g : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))),
      ∃ hf : MemLp f (ENNReal.ofReal p),∃ hg : MemLp g (ENNReal.ofReal p),
      HasCompactSupport f ∧ HasCompactSupport g ∧ MemLp f 2 ∧ MemLp g 2 ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
      (∀ x,actualComplexExteriorImag (f x)=0) ∧ (∀ x,actualComplexExteriorImag (g x)=0) ∧
      (∀ ξ,actualCoordinateFourier g ξ=actualLiteralComplexHodgeSymbol ξ (actualCoordinateFourier f ξ)) ∧
      0<‖hf.toLp f‖ ∧ C*‖hf.toLp f‖<‖hg.toLp g‖ := by
  have h := actual_all_degree_exterior_lower_witness m r hr p C hp hC
  rw [Nat.add_comm 2 m] at h
  obtain ⟨F,G,c,hc,hF,hG,hFj,hGj,hFd,hGd,hXd,hYd,hP,hR⟩ := h
  let X := actualEuclideanExteriorContinuous actualExteriorWedge F
  let Y := actualEuclideanExteriorContinuous (fun j=>(actualExteriorWedge j).adjoint) G
  let f : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))) :=
    ⟨fun x=>actualRealExteriorEmbed (X x+Y x),actual_real_exterior_embed_continuous.comp (X.continuous.add Y.continuous)⟩
  let g : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))) :=
    ⟨fun x=>actualRealExteriorEmbed (X x-Y x),actual_real_exterior_embed_continuous.comp (X.continuous.sub Y.continuous)⟩
  have hX := actual_euclidean_exterior_support actualExteriorWedge F c hFj
  have hY := actual_euclidean_exterior_support (fun j=>(actualExteriorWedge j).adjoint) G c hGj
  have hZero : actualRealExteriorEmbed (0:ActualExteriorSpace (Fin (m+2)))=0 := by
    unfold actualRealExteriorEmbed
    exact actual_complex_exterior_pair_zero
  have hfC : ActualCubeSupport c f := by
    intro x hx
    change actualRealExteriorEmbed (X x+Y x)=0
    rw [hX x hx,hY x hx,add_zero,hZero]
  have hgC : ActualCubeSupport c g := by
    intro x hx
    change actualRealExteriorEmbed (X x-Y x)=0
    rw [hX x hx,hY x hx,sub_self,hZero]
  have hfK := actual_cube_support_compact f c hc hfC
  have hgK := actual_cube_support_compact g c hc hgC
  have hf := f.continuous.memLp_of_hasCompactSupport (μ:=volume) (p:=ENNReal.ofReal p) hfK
  have hg := g.continuous.memLp_of_hasCompactSupport (μ:=volume) (p:=ENNReal.ofReal p) hgK
  refine ⟨f,g,hf,hg,hfK,hgK,f.continuous.memLp_of_hasCompactSupport (μ:=volume) hfK,g.continuous.memLp_of_hasCompactSupport (μ:=volume) hgK,
    fun x=>?_,fun x=>?_,fun x=>?_,fun x=>?_,fun ξ=>?_,?_,?_⟩
  · apply actual_real_exterior_embed_degree
    intro S hS
    change X x S+Y x S=0
    rw [hXd x S hS,hYd x S hS,add_zero]
  · apply actual_real_exterior_embed_degree
    intro S hS
    change X x S-Y x S=0
    rw [hXd x S hS,hYd x S hS,sub_self]
  · exact actual_complex_exterior_pair_imag (X x+Y x) 0
  · exact actual_complex_exterior_pair_imag (X x-Y x) 0
  · rw [actual_literal_complex_Hodge_symbol_eq]
    exact (actual_real_compact_Fourier_Hodge_all_frequencies F G c hc hF hG hFj hGj ξ).symm
  · rw [actual_Lp_norm_eq_power_root volume p (by linarith) f hf]
    change 0 < (∫ x,‖actualRealExteriorEmbed (X x+Y x)‖^p)^(1/p)
    simp_rw [actual_real_exterior_embed_norm]
    exact hP
  · rw [actual_Lp_norm_eq_power_root volume p (by linarith) f hf,
      actual_Lp_norm_eq_power_root volume p (by linarith) g hg]
    change C*(∫ x,‖actualRealExteriorEmbed (X x+Y x)‖^p)^(1/p)<
      (∫ x,‖actualRealExteriorEmbed (X x-Y x)‖^p)^(1/p)
    simp_rw [actual_real_exterior_embed_norm]
    exact hR

#print axioms IwaniecMartin.actual_all_degree_real_Lp_Fourier_lower_witness
end IwaniecMartin
