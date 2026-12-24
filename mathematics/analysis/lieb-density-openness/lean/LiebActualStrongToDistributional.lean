import LiebActualWholeSpaceWeakToStrong

/-! Conversely every strong Cartesian H¹ graph satisfies the actual
Hilbert-valued distributional identities. Apply a real Hilbert
functional, the genuine compact-C¹ integration-by-parts identity and
strong-L² passage, and then recover the vector identity by testing
the sum against itself. Together this identifies the whole-space
smooth-test completion with the standard weak Sobolev graph. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap Function
open scoped ENNReal ContDiff RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_strong_graph_distributional (F:ActualPhysicalConfigApprox N d H) :
    ActualDistributionalConfigurationPair F.value F.jet := by
  have hScalar (a:H):ActualConfigurationScalarPair volume
      (fun φ:ActualScalarSmoothTest X=>φ.value)
      (fun i:I=>fun φ x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2))
      (fun x=>inner ℝ a (F.value x)) (fun i x=>inner ℝ a (F.jet i x)) := by
    let G:=F.mapCLM (innerSL ℝ a)
    refine actual_configuration_scalar_pair_strong_limit volume _ _
      (fun φ=>actual_smooth_test_value_L2 volume φ)
      (fun i φ=>actual_smooth_test_direction_L2 volume φ (actualParticleCoordinateDirection i.1 i.2))
      G.approx G.approxJet G.value G.jet
      (fun n=>(G.approxContinuous n).memLp_of_hasCompactSupport (G.approxCompact n))
      (fun n i=>(G.approxJetContinuous n i).memLp_of_hasCompactSupport (G.approxJetCompact n i))
      G.valueMem G.jetMem
      (by simpa only [Real.norm_eq_abs,sq_abs] using G.approxStrong)
      (fun i=>by simpa only [Real.norm_eq_abs,sq_abs] using G.approxJetStrong i) ?_
    intro n i φ
    exact actual_compact_C1_configuration_coordinate_weak i.1 i.2 (G.approx n) (G.approxJet n i)
      φ.value (fun x=>fderiv ℝ φ.value x (actualParticleCoordinateDirection i.1 i.2))
      (G.approxContinuous n) (G.approxJetContinuous n i) φ.smooth.continuous
      ((φ.smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const))
      (G.approxCompact n) (G.approxJetCompact n i) φ.compact (φ.compact.fderiv_apply ℝ _)
      (G.approxDerivative n i) (actual_particle_smooth_test_line_derivative i.1 i.2 φ)
  intro i φ
  let e:=actualParticleCoordinateDirection i.1 i.2
  let A (x:X):=(fderiv ℝ φ.value x e) • F.value x
  let B (x:X):=φ.value x • F.jet i x
  let z:=(∫ x,A x)+(∫ x,B x)
  have hA:Integrable A:=(memLp_one_iff_integrable).mp
    (F.valueMem.smul (r:=1) (actual_smooth_test_direction_L2 volume φ e))
  have hB:Integrable B:=(memLp_one_iff_integrable).mp
    ((F.jetMem i).smul (r:=1) (actual_smooth_test_value_L2 volume φ))
  have hz:inner ℝ z z=0:=by
    change (innerSL ℝ z) ((∫ x,A x)+(∫ x,B x))=0
    rw [map_add,←(innerSL ℝ z).integral_comp_comm hA,←(innerSL ℝ z).integral_comp_comm hB]
    change (∫ x,inner ℝ z (A x))+(∫ x,inner ℝ z (B x))=0
    simpa only [A,B,e,inner_smul_right,conj_trivial] using hScalar z i φ
  have hn:‖z‖=0:=by
    rw [real_inner_self_eq_norm_sq] at hz
    exact pow_eq_zero hz
  exact norm_eq_zero.mp hn

theorem actual_smooth_completion_distributional (Ω:Set X) (v:X→H) (w:I→X→H)
    (h:ActualConfigSmoothDirichletGraph Ω v w) :ActualDistributionalConfigurationPair v w := by
  obtain ⟨F,rfl,rfl,_,_,_⟩:=h
  exact actual_strong_graph_distributional F

theorem actual_whole_space_H1_iff_distributional (z:ActualH1Ambient N d H) :
    z∈actualH1ZeroSet (H:=H) (Set.univ:Set X) ↔
      ActualDistributionalConfigurationPair (fun x=>z.1 x) (fun i x=>z.2 i x) := by
  rw [actual_H1_zero_iff_smooth_dirichlet_graph]
  constructor
  · exact actual_smooth_completion_distributional Set.univ _ _
  · exact actual_whole_space_weak_to_strong _ _ (Lp.memLp z.1) (fun i=>Lp.memLp (z.2 i))

#print axioms actual_strong_graph_distributional
#print axioms actual_smooth_completion_distributional
#print axioms actual_whole_space_H1_iff_distributional
end LiebFiniteSpinSewing
