import MZFilteredWeightedPrimitiveDraft

open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction SchwartzMap
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

theorem unweight_unweight (a : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℝ → F) : unweight a (unweight (-a) f) = f := by
  funext t
  unfold unweight
  rw [smul_smul,← Real.exp_add,show a*t+ -a*t=0 by ring,Real.exp_zero,one_smul]

theorem tendsto_q_primitive (a t : ℝ) (ht : 0≤t) (v : ℕ → ℝ →ᵇ H) (w : ℝ →ᵇ H)
    (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => primitive (unweight a (v n)) t) atTop
      (𝓝 (primitive (unweight a w) t)) := by
  simp only [primitive,intervalIntegral.integral_of_le ht]
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto v hv).exists_norm_le
  let μ := volume.restrict (Ioc (0:ℝ) t)
  change Tendsto (fun n => ∫ s, unweight a (v n) s ∂μ) atTop (𝓝 (∫ s, unweight a w s ∂μ))
  apply tendsto_integral_of_dominated_convergence (fun s=>B*Real.exp (a*s))
  · intro n
    exact (((continuous_const.mul continuous_id).rexp).smul (v n).continuous).aestronglyMeasurable
  · exact (continuous_const.mul (continuous_const.mul continuous_id).rexp).integrableOn_Ioc
  · intro n
    filter_upwards [] with s
    have h : ‖v n s‖≤B := ((v n).norm_coe_le_norm s).trans (hB _ (mem_range_self n))
    change ‖Real.exp (a*s) • v n s‖≤_
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
  · filter_upwards [] with s
    have he : Tendsto (fun n=>v n s) atTop (𝓝 (w s)) :=
      BoundedContinuousFunction.continuous_eval_const.continuousAt.tendsto.comp hv
    exact tendsto_const_nhds.smul he

theorem primitive_add_observed (J : E →ₗᵢ[ℂ] H) (t : ℝ) (ht : 0≤t)
    (q : ℝ → H) (r : ℝ → E) (hq : Continuous q) (hr : IntegrableOn r (Ioc 0 t)) :
    primitive (fun s => q s+J (r s)) t = primitive q t+J (primitive r t) := by
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  have hi : IntegrableOn (fun s => j (r s)) (Ioc 0 t) := j.integrable_comp hr
  unfold primitive
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  change (∫ s in Ioc 0 t, q s+j (r s)) = _
  rw [integral_add hq.integrableOn_Ioc hi,j.integral_comp_comm hr]
  rfl

theorem weightedPrimitive_of_weightedHalf (a t : ℝ) (ha : 0≤a) (ht : 0≤t) (r : ℝ → E)
    (hr : MemLp (weightedHalf a r) 2 volume) :
    weightedPrimitiveCLM a t ha (hr.toLp (weightedHalf a r))=primitive r t := by
  rw [weightedPrimitiveCLM_exact a t ha ht,primitive,primitive,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [hr.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioc] with s hs hst
  change Real.exp (a*s) • (hr.toLp (weightedHalf a r)) s = _
  rw [hs,weightedHalf,indicator_of_mem (show s∈Ioi (0:ℝ) from hst.1),smul_smul,← Real.exp_add,
    show a*s+ -a*s=0 by ring,Real.exp_zero,one_smul]

set_option maxHeartbeats 1500000 in
theorem actual_causal_graph_history_all_weighted
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    (f : L2) (hf : Causal f) :
    let r₀ := filteredLineMap U J hU hc hu h0 a ρ ha hρ f
    let r := unweight a r₀
    ∃ q : ℝ → H, Continuous q ∧ (∀ t≤0,q t=0) ∧
      (∀ t,J.toContinuousLinearMap.adjoint (q t)=0) ∧
      (∀ t≥0, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive (unweight a f) t))) := by
  let T : L2 → L2 := filteredLineMap U J hU hc hu h0 a ρ ha hρ
  let j : E →L[ℂ] H := J.toContinuousLinearMap
  obtain ⟨inp,hinp,hi⟩ := mem_closure_iff_seq_limit.mp (causal_positiveCore_closure f hf)
  choose g hgcomp hgzero hgin using hinp
  have hdata (n : ℕ) := smooth_core_actual_graph_solution U J hU hc hu h0 a ρ ha hρ (g n) (hgcomp n) (hgzero n)
  choose q r rM hq hr hz hp hG hResp using hdata
  let x (n : ℕ) : SmoothFilteredHistory U J ρ (unweight a (g n)) :=
    ⟨q n,r n,hq n,hr n,hz n,hp n,hG n⟩
  let qd (n : ℕ) := smoothHistoryWeightedQ U J hU hc hu h0 a ρ ha.le hρ (g n) (g n).continuous
    ((g n).memLp 2 volume) (x n)
  have hdq (n m : ℕ) :
      dist (qd n) (qd m)≤Real.sqrt ρ⁻¹*dist (inp n) (inp m) := by
    rw [dist_eq_norm,dist_eq_norm,← hgin n,← hgin m]
    exact weighted_Q_difference_bound U J hU hc hu h0 a ρ ha.le hρ
      (g n) (g m) (g n).continuous (g m).continuous ((g n).memLp 2 volume) ((g m).memLp 2 volume) (x n) (x m)
  have hC : CauchySeq qd := by
    have hiC := Metric.cauchySeq_iff.mp hi.cauchySeq
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let d := Real.sqrt ρ⁻¹
    have hd : 0<d := by dsimp [d]; positivity
    obtain ⟨N,hN⟩ := hiC (ε/d) (div_pos hε hd)
    refine ⟨N,?_⟩
    intro n hn m hm
    exact (hdq n m).trans_lt ((mul_lt_mul_of_pos_left (hN n hn m hm) hd).trans_eq (by field_simp [hd.ne']))
  obtain ⟨Q,hQ⟩ := cauchySeq_tendsto_of_complete hC
  let qLimit : ℝ → H := unweight a Q
  have hqc : Continuous qLimit := ((continuous_const.mul continuous_id).rexp).smul Q.continuous
  have hqu (n : ℕ) : unweight a (qd n) = q n := unweight_unweight a (q n)
  have hqval (t : ℝ) : Tendsto (fun n => q n t) atTop (𝓝 (qLimit t)) := by
    have h : Tendsto (fun n => qd n t) atTop (𝓝 (Q t)) :=
      BoundedContinuousFunction.continuous_eval_const.continuousAt.tendsto.comp hQ
    have he := tendsto_const_nhds (x:=Real.exp (a*t)) |>.smul h
    exact he.congr (fun n=>congrFun (hqu n) t)
  have hqzero t (ht : t≤0) : qLimit t=0 := by
    exact tendsto_nhds_unique (hqval t) (tendsto_const_nhds.congr (fun n => ((hz n t ht).1).symm))
  have hqorth t : j.adjoint (qLimit t)=0 := by
    exact tendsto_nhds_unique (j.adjoint.continuous.continuousAt.tendsto.comp (hqval t))
      (tendsto_const_nhds.congr (fun n => (hp n t).symm))
  refine ⟨qLimit,hqc,hqzero,hqorth,?_⟩
  intro t ht
  let A : L2 →L[ℂ] E := weightedPrimitiveCLM a t ha.le
  have hqp : Tendsto (fun n=>primitive (q n) t) atTop (𝓝 (primitive qLimit t)) := by
    exact (tendsto_q_primitive a t ht qd Q hQ).congr
      (fun n => congrArg (fun w => primitive w t) (hqu n))
  have hri : Tendsto (fun n=>A (T (inp n))) atTop (𝓝 (A (T f))) :=
    A.continuous.continuousAt.tendsto.comp
      ((filteredLineMap_lipschitz U J hU hc hu h0 a ρ ha hρ).continuous.continuousAt.tendsto.comp hi)
  have hfi : Tendsto (fun n=>A (inp n)) atTop (𝓝 (A f)) := A.continuous.continuousAt.tendsto.comp hi
  have hgpr (n : ℕ) : A (inp n)=primitive (unweight a (g n)) t := by
    rw [← hgin n]
    change weightedPrimitiveCLM a t ha.le ((g n).toLp 2 volume)=_
    rw [weightedPrimitiveCLM_exact a t ha.le ht]
    apply primitive_unweight_respects_ae a t ht
    exact ((g n).memLp 2 (volume : Measure ℝ)).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
  have hrpr (n : ℕ) : A (T (inp n))=primitive (r n) t := by
    rw [← hgin n]
    change A (filteredLineMap U J hU hc hu h0 a ρ ha hρ ((g n).toLp 2 volume))=_
    rw [←hResp n]
    exact weightedPrimitive_of_weightedHalf a t ha.le ht (r n) (rM n)
  have Hn (n : ℕ) :
      InGeneratorGraph U (primitive (q n) t+j (A (T (inp n))))
        (q n t+j ((ρ:ℂ) • A (T (inp n))-A (inp n))) := by
    rw [hrpr n,hgpr n]
    change InGeneratorGraph U (primitive (q n) t+J (primitive (r n) t))
      (q n t+J ((ρ:ℂ) • primitive (r n) t-primitive (unweight a (g n)) t))
    rw [← primitive_add_observed J t ht (q n) (r n) (hq n).continuous (hr n).integrableOn_Ioc]
    exact hG n t
  have hLimit : InGeneratorGraph U (primitive qLimit t+j (A (T f)))
      (qLimit t+j ((ρ:ℂ) • A (T f)-A f)) := by
    have h₁ := hqp.add (j.continuous.continuousAt.tendsto.comp hri)
    have h₂ := (hqval t).add (j.continuous.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(ρ:ℂ))).smul hri |>.sub hfi))
    exact (generatorGraph_closed U hU hc hu h0).mem_of_tendsto (h₁.prodMk_nhds h₂)
      (Filter.Eventually.of_forall Hn)
  change InGeneratorGraph U (primitive (fun s=>qLimit s+J (unweight a (T f) s)) t)
    (qLimit t+J ((ρ:ℂ) • primitive (unweight a (T f)) t-primitive (unweight a f) t))
  rw [primitive_add_observed J t ht qLimit (unweight a (T f)) hqc (unweight_integrableOn_Ioc a t ha.le _)]
  simp only [A,weightedPrimitiveCLM_exact a t ha.le ht] at hLimit
  exact hLimit

#print axioms actual_causal_graph_history_all_weighted
end MZResidue
