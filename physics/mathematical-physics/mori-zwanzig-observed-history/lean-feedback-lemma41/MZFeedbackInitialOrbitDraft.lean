import MZFeedbackEnergyH2Draft

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

def feedbackOrbit (U : ℝ → H →L[ℂ] H) (v : H) (t : ℝ) : H := U (max t 0) v

theorem feedbackOrbit_continuous (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0)) (v : H) :
    Continuous (feedbackOrbit U v) := by
  apply (hU v).comp_continuous (continuous_id.max continuous_const)
  intro x
  exact le_max_right x (0:ℝ)

set_option maxHeartbeats 1000000 in
theorem feedback_semigroup_primitive_graph (U : ℝ → H →L[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (v : H) (t : ℝ) (ht : 0≤t) :
    InGeneratorGraph U (primitive (feedbackOrbit U v) t) (U t v-v) := by
  let f := feedbackOrbit U v
  have hf := feedbackOrbit_continuous U hU v
  have ht0 : f t=U t v := by simp [f,feedbackOrbit,max_eq_left ht]
  have hzero : f 0=v := by simp [f,feedbackOrbit,h0]
  have hEq (s : ℝ) (hs : 0≤s) : U s (primitive f t)=primitive f (s+t)-primitive f s := by
    change U s (∫ x in (0:ℝ)..t, f x) = (∫ x in (0:ℝ)..s+t, f x) - ∫ x in (0:ℝ)..s, f x
    rw [← (U s).intervalIntegral_comp_comm (hf.intervalIntegrable _ _),
      intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (s+t)) (hf.intervalIntegrable 0 s)]
    have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=t) f s
    rw [zero_add,add_comm t s] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxn : 0≤x := (show x∈Icc (0:ℝ) t by simpa [uIcc_of_le ht] using hx).1
    simp only [f,feedbackOrbit,max_eq_left hxn,max_eq_left (show 0≤x+s by linarith)]
    rw [hu s hs x hxn,add_comm s x]
  have hShift : HasDerivAt (fun s : ℝ => s+t) 1 0 := (hasDerivAt_id 0).add_const t
  have hDer := (continuous_primitive_deriv f hf t).hasFDerivAt.comp_hasDerivAt_of_eq 0 hShift
    (zero_add t).symm
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,one_smul,Function.comp_def] at hDer
  have hd := (hDer.sub (continuous_primitive_deriv f hf 0)).hasDerivWithinAt (s:=Ici 0)
  rw [ht0,hzero] at hd
  exact hd.congr (fun s hs => hEq s hs) (hEq 0 le_rfl)

omit [CompleteSpace H] in
theorem feedback_semigroup_graph_invariant (U : ℝ → H →L[ℂ] H)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    {v w : H} (hvw : InGeneratorGraph U v w) (t : ℝ) (ht : 0≤t) :
    InGeneratorGraph U (U t v) (U t w) := by
  unfold InGeneratorGraph at *
  have hd := ((U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hvw
  exact hd.congr (fun s hs => by
    change U s (U t v)=U t (U s v)
    rw [hu s hs t ht,hu t ht s hs,add_comm]) (by
    change U 0 (U t v)=U t (U 0 v)
    rw [hu 0 le_rfl t ht,hu t ht 0 le_rfl,add_comm])

set_option maxHeartbeats 1000000 in
theorem feedback_adjoint_isometry_left (J : E →ₗᵢ[ℂ] H) (x : E) :
    J.toContinuousLinearMap.adjoint (J x)=x := by
  let A : E →L[ℂ] H := J.toContinuousLinearMap
  have h : ∀ v, ‖A v‖=‖v‖ := J.norm_map
  have he : A.adjoint.comp A = ContinuousLinearMap.id ℂ E :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).mp h
  exact DFunLike.congr_fun he x

#print axioms feedback_semigroup_primitive_graph
#print axioms feedback_semigroup_graph_invariant
end MZResidue
