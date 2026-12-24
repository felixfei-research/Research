import IwaniecActualLiteralComplexSymbolUpper
/-! Connect the real-power integrals already used in the manuscript to
the actual Mathlib Lp quotient norm, and ensure the sharp lower witnesses
are genuine compactly supported Lp and L2 fields. -/
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 140000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

theorem actual_Lp_norm_eq_power_root (μ : Measure α) (p : ℝ) (hp : 0<p)
    (f : α→E) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ‖hf.toLp f‖=(∫ x,‖f x‖^p ∂μ)^(1/p) := by
  have hz : ENNReal.ofReal p≠0 := by simp [hp.not_le]
  have ht : ENNReal.ofReal p≠⊤ := ENNReal.ofReal_ne_top
  have hI := hf.integrable_norm_rpow hz ht
  rw [ENNReal.toReal_ofReal hp.le] at hI
  rw [Lp.norm_def,eLpNorm_congr_ae hf.coeFn_toLp,eLpNorm_eq_lintegral_rpow_enorm hz ht,
    ENNReal.toReal_ofReal hp.le,←ENNReal.toReal_rpow]
  have hEq (x : α) : ‖f x‖ₑ^p=ENNReal.ofReal (‖f x‖^p) := by
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp_rw [hEq]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun x=>Real.rpow_nonneg (norm_nonneg _) _)),
    ENNReal.toReal_ofReal (integral_nonneg fun x=>Real.rpow_nonneg (norm_nonneg _) _)]

variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "U" => ActualExteriorSpace d
local notation "V" => ActualComplexExteriorSpace d

theorem actual_cube_support_compact {W : Type*} [NormedAddCommGroup W]
    (F : (d→ℝ)→W) (c : ℝ) (hc : 0≤c) (hF : ActualCubeSupport c F) :
    HasCompactSupport F := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:d→ℝ) c)
  intro x hx
  have hn : ¬‖x‖≤c := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  rw [pi_norm_le_iff_of_nonneg hc] at hn
  push_neg at hn
  obtain ⟨j,hj⟩ := hn
  exact hF x ⟨j,by simpa [Real.norm_eq_abs] using hj.le⟩

theorem actual_all_degree_Lp_Fourier_lower_witness (m r : ℕ) (hr : r≤m) (p C : ℝ)
    (hp : 2<p) (hC : C<p-1) :
    ∃ f g : C(Fin (m+2)→ℝ,ActualComplexExteriorSpace (Fin (m+2))),
      ∃ hf : MemLp f (ENNReal.ofReal p),∃ hg : MemLp g (ENNReal.ofReal p),
      HasCompactSupport f ∧ HasCompactSupport g ∧ MemLp f 2 ∧ MemLp g 2 ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (f x)) ∧
      (∀ x,ActualComplexExteriorDegree (r+1) (g x)) ∧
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
    fun x=>?_,fun x=>?_,fun ξ=>?_,?_,?_⟩
  · apply actual_real_exterior_embed_degree
    intro S hS
    change X x S+Y x S=0
    rw [hXd x S hS,hYd x S hS,add_zero]
  · apply actual_real_exterior_embed_degree
    intro S hS
    change X x S-Y x S=0
    rw [hXd x S hS,hYd x S hS,sub_self]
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

#print axioms IwaniecMartin.actual_Lp_norm_eq_power_root
#print axioms IwaniecMartin.actual_all_degree_Lp_Fourier_lower_witness
end IwaniecMartin
