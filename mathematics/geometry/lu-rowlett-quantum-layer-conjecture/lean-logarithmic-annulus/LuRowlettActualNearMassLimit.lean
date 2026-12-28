import LuRowlettActualNearPush

open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential

theorem ballMassAtZero {μ:Measure ℂ} [IsFiniteMeasure μ] (h0:μ {0}=0) :
    Tendsto (fun r:ℝ=>μ.real (closedBall 0 r)) (𝓝 0) (𝓝 0) := by
  let s:ℕ→Set ℂ:=fun n=>closedBall 0 ((n+1:ℝ)⁻¹)
  have hrad:Tendsto (fun n:ℕ=>(n+1:ℝ)⁻¹) atTop (𝓝 0):=by
    have hnat:Tendsto (fun n:ℕ=>(n+1:ℝ)) atTop atTop:=by
      simpa [Function.comp_def, Nat.cast_add] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_inv_atTop_zero.comp hnat
  have hs:Antitone s:=by
    intro i j hij
    apply closedBall_subset_closedBall
    exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr (by exact_mod_cast Nat.succ_le_succ hij)
  have hInter:(⋂ n,s n)=({0}:Set ℂ):=by
    ext x; simp only [mem_iInter,mem_singleton_iff]
    refine ⟨?_,?_⟩
    · intro hx
      by_contra hne
      have hxpos:0<‖x‖:=norm_pos_iff.mpr hne
      obtain ⟨n,hn⟩:∃ n:ℕ,(n+1:ℝ)⁻¹<‖x‖:=(hrad.eventually_lt_const hxpos).exists
      have hnx:‖x‖≤(n+1:ℝ)⁻¹:=by simpa [s,mem_closedBall,dist_eq_norm] using hx n
      exact (not_lt_of_ge hnx) hn
    · intro h; subst x; intro n; simp [s,mem_closedBall,show 0≤(n+1:ℝ)⁻¹ by positivity]
  have hm:Tendsto (fun n=>μ (s n)) atTop (𝓝 0):=by
    have h:=tendsto_measure_iInter_atTop (μ:=μ) (fun n=>(isClosed_closedBall.measurableSet).nullMeasurableSet) hs ⟨0,measure_ne_top _ _⟩
    change Tendsto (fun n=>μ (s n)) atTop (𝓝 (μ (⋂ n,s n))) at h
    rwa [hInter,h0] at h
  have hreal:Tendsto (fun n=>μ.real (s n)) atTop (𝓝 0):=by
    simpa [Measure.real] using (ENNReal.tendsto_toReal (show (0:ℝ≥0∞)≠⊤ by simp)).comp hm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩:∃ n,μ.real (s n)<ε:=(hreal.eventually_lt_const hε).exists
  filter_upwards [(tendsto_id : Tendsto (fun r:ℝ=>r) (𝓝 0) (𝓝 0)).eventually_lt_const (show 0<(n+1:ℝ)⁻¹ by positivity)] with r hr
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0≤μ.real (closedBall 0 r) from ENNReal.toReal_nonneg)]
  exact (measureReal_mono (closedBall_subset_closedBall hr.le)).trans_lt hn

theorem actualNearMassTendsto (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) :
    Tendsto (fun r:{r:ℝ // 0<r}=>variationMass (nearSigned r.1 r.2 μ))
    ((𝓝[>] (0:ℝ)).comap Subtype.val) (𝓝 0) := by
  simp_rw [nearSignedMass,nearBall]
  letI : IsFiniteMeasure μ.totalVariation := by unfold SignedMeasure.totalVariation; infer_instance
  have h:=ballMassAtZero (μ:=μ.totalVariation) h0
  have hv:Tendsto (fun r:{r:ℝ // 0<r}=>r.val) ((𝓝[>] (0:ℝ)).comap Subtype.val) (𝓝 0):=
    (tendsto_comap : Tendsto Subtype.val _ (𝓝[>] (0:ℝ))).mono_right nhdsWithin_le_nhds
  have h4:Tendsto (fun r:{r:ℝ // 0<r}=>4*r.val) ((𝓝[>] (0:ℝ)).comap Subtype.val) (𝓝 0):=by
    simpa using tendsto_const_nhds.mul hv
  exact h.comp h4

#print axioms ballMassAtZero
#print axioms actualNearMassTendsto
end LuRowlettLogPotential
