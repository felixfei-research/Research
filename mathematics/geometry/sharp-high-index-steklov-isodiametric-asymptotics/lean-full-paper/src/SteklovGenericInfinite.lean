import SteklovCoherentEigenSequence
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
theorem steklov_generic_infinite (J : E→L[ℝ] F)
    (h : ∀ n : ℕ,∃ u : Fin n→E,LinearIndependent ℝ (J ∘ u)) :
    ¬FiniteDimensional ℝ (steklovGenericHarmonic J) := by
  intro hfinite
  letI := hfinite
  let n:=Module.finrank ℝ (steklovGenericHarmonic J)+1
  obtain ⟨u,hU⟩:=h n
  let v (i : Fin n):=steklovGenericPart J (u i)
  have HV (i : Fin n) : steklovGenericTrace J (v i)=J (u i) :=
    steklov_generic_part_trace J (u i)
  have hLI : LinearIndependent ℝ (fun i=>steklovGenericTrace J (v i)) := by
    simp_rw [HV]
    exact hU
  have hLI' : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    apply Fintype.linearIndependent_iff.mp hLI a _ i
    have H:=congrArg (steklovGenericTrace J) ha
    simpa only [map_sum,map_smul,map_zero] using H
  have H := hLI'.fintype_card_le_finrank
  simp only [Fintype.card_fin,n] at H
  omega

theorem steklov_eigenVector_span_dense (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) :
    (Submodule.span ℝ (range (steklovEigenVector J hi hc hInf))).topologicalClosure=⊤ := by
  let S:=(Submodule.span ℝ (range (steklovEigenVector J hi hc hInf))).topologicalClosure
  haveI : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hBot : Sᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    by_contra hne
    have hJw : 0<‖J w‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (fun h=>hne (hi (by rw [h,map_zero]))))
    have hη : 0<‖J w‖^2/‖w‖^2 := div_pos hJw (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
    have Ht:=steklov_eigenMu_tendsto_zero J hi hc hInf
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp Ht (‖J w‖^2/‖w‖^2) hη
    let P:=steklovCoherentPrefix J hi hc hInf (N+1)
    have H:=P.maximal (Fin.last N) w (fun i _=>by
      unfold P
      rw [steklov_coherent_vector_eq]
      exact (Submodule.mem_orthogonal S w).mp hw _ (Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_range_self i.val))))
    have he := steklov_eigenMu_eq_prefix J hi hc hInf N P
    rw [←he] at H
    have hL:=hN N le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_pos (steklov_eigenMu_pos J hi hc hInf N)] at hL
    exact (not_lt_of_ge H) ((lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))).mp hL)
  exact Submodule.orthogonal_eq_bot_iff.mp hBot
#print axioms steklov_generic_infinite
#print axioms steklov_eigenVector_span_dense
end SharpSteklov
