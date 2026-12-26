import LondonActualAtomicCoulombClosed
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_atomic_literal_graph_smul (a:ℝ)(f:E→ℝ)(hf:ContDiff ℝ 1 f)(hF:HasCompactSupport f):
    londonAtomicLiteralGraph μ (a•f) (contDiff_const.smul hf) (hF.smul_left)=a•londonAtomicLiteralGraph μ f hf hF:=by
  apply Prod.ext
  · exact MemLp.toLp_const_smul a (hf.continuous.memLp_of_hasCompactSupport hF)
  · have H:∀x:E,londonAtomicGradient (a•f) x=a•londonAtomicGradient f x:=by
      intro x
      have H:=((london_atomic_gradient_actual f hf).2 x).const_mul a
      have HH:HasFDerivAt (a•f) (innerSL ℝ (a•londonAtomicGradient f x)) x:=by convert H using 1;simp [Pi.smul_apply,smul_eq_mul]
      exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (a•f) (contDiff_const.smul hf)).2 x).unique HH)
    change ((london_atomic_grad_memLp μ (a•f) (contDiff_const.smul hf) (hF.smul_left)).toLp _)=a•(london_atomic_grad_memLp μ f hf hF).toLp _
    rw [←MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall H

lemma london_atomic_closed_graph_smul (a:ℝ)(u:LondonAtomicH1Graph μ)(hu:u∈londonAtomicClosedH1Set μ):
    a•u∈londonAtomicClosedH1Set μ:=by
  let S:Set (LondonAtomicH1Graph μ):={p | a•p∈londonAtomicClosedH1Set μ}
  have hS:IsClosed S:=isClosed_closure.preimage (continuous_const.smul continuous_id)
  have H:londonAtomicCoreSet μ⊆S:=by
    intro p hp
    obtain ⟨f,hf,hF,rfl⟩:=hp
    change a•londonAtomicLiteralGraph μ f hf hF∈londonAtomicClosedH1Set μ
    rw [←london_atomic_literal_graph_smul μ a f hf hF]
    exact london_atomic_core_in_closed μ _ _ _
  exact closure_minimal H hS hu

lemma london_atomic_closed_graph_sub (u v:LondonAtomicH1Graph μ)(hu:u∈londonAtomicClosedH1Set μ)(hv:v∈londonAtomicClosedH1Set μ):
    u-v∈londonAtomicClosedH1Set μ:=by
  obtain ⟨a,ha,hA⟩:=mem_closure_iff_seq_limit.mp hu
  obtain ⟨b,hb,hB⟩:=mem_closure_iff_seq_limit.mp hv
  have hS:∀n:ℕ,a n-b n∈londonAtomicCoreSet μ:=by
    intro n
    obtain ⟨f,hf,hF,hread⟩:=ha n
    obtain ⟨g,hg,hG,hread2⟩:=hb n
    rw [hread,hread2,←london_atomic_literal_graph_sub μ]
    exact ⟨_,_,_,rfl⟩
  exact isClosed_closure.mem_of_tendsto (hA.sub hB) (Eventually.of_forall (fun n=>subset_closure (hS n)))

lemma london_atomic_normalized_ground_l2_scale (hDim:Module.finrank ℝ E=3):
    londonAtomicGroundL2 μ hDim=(Real.sqrt (londonHydrogenMass μ))⁻¹ • londonAtomicRawGroundL2 μ hDim:=by
  unfold londonAtomicGroundL2 londonAtomicRawGroundL2
  rw [←MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards [] with x
  unfold londonHydrogenOrbital
  rw [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The normalized unsmoothed hydrogen orbital is an actual closed
physical H¹ wave of shifted energy zero. All nonsharp gap and exact
Coulomb identities apply to this very graph; it is not a symbolic
orbital supplied to the form model. -/
theorem actual_london_normalized_atomic_ground_graph (hDim:Module.finrank ℝ E=3):
    londonAtomicNormalizedGroundGraph μ hDim∈londonAtomicClosedH1Set μ ∧
    ‖(londonAtomicNormalizedGroundGraph μ hDim).1‖=1 ∧
    londonAtomicGraphEnergy μ (londonAtomicNormalizedGroundGraph μ hDim)=0:=by
  let u:=londonAtomicNormalizedGroundGraph μ hDim
  let v:=londonAtomicRawGroundGraph μ hDim
  let a:ℝ:=(Real.sqrt (londonHydrogenMass μ))⁻¹
  have hR:=actual_london_raw_ground_graph μ hDim
  have hEq:u=a•v:=by
    apply Prod.ext
    · exact london_atomic_normalized_ground_l2_scale μ hDim
    · unfold u v londonAtomicNormalizedGroundGraph londonAtomicRawGroundGraph
      change -londonAtomicRadialCLM μ (londonAtomicGroundL2 μ hDim)=a•(-londonAtomicRadialCLM μ (londonAtomicRawGroundL2 μ hDim))
      rw [london_atomic_normalized_ground_l2_scale μ hDim,map_smul,smul_neg]
  change u∈londonAtomicClosedH1Set μ ∧ ‖u.1‖=1 ∧ londonAtomicGraphEnergy μ u=0
  refine ⟨hEq ▸ london_atomic_closed_graph_smul μ a v hR.1,london_atomic_ground_l2_norm μ hDim,?_⟩
  unfold londonAtomicGraphEnergy
  rw [hEq,map_smul,norm_smul,mul_pow]
  have H:‖londonAtomicCovCLM μ v‖^2/2=0:=hR.2
  nlinarith only [H]

#print axioms actual_london_normalized_atomic_ground_graph
end
end LondonLower
