import FA1FFrontGlobalOperators
import Mathlib.Analysis.Normed.Operator.Completeness
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

lemma liftedFrontOperator_le (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : ‖liftedFrontOperator N hq hQ ht f‖ ≤ ‖f‖ :=
  liftedFrontLinear_norm N hq hQ ht f

lemma liftedFrontOperator_dist (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : FrontContinuumObs) :
    dist (liftedFrontOperator N hq hQ ht f) (liftedFrontOperator N hq hQ ht g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact liftedFrontOperator_le N hq hQ ht (f-g)

lemma liftedFrontOperator_on_cylinder (m : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ht' : t<1/2) (f : FrontContinuumObs) (hm : prefixObservable m f) :
    ∃ g : FrontContinuumObs, Tendsto (fun N=>liftedFrontOperator N hq hQ ht f) atTop (𝓝 g) := by
  obtain ⟨H,Hc,_⟩ := front_finite_semigroups_short_time_feller_limit m q t f hq hQ (norm_nonneg f)
    (fun x=>by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) hm ht ht'
  let g := BoundedContinuousFunction.mkOfCompact ⟨fullFrontTaylor m q t f,Hc⟩
  refine ⟨g,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(Metric.tendstoUniformly_iff.mp H) (ε/2) (by positivity)] with N HN
  have D : dist (liftedFrontOperator N hq hQ ht f) g ≤ ε/2 :=
    (BoundedContinuousFunction.dist_le (by positivity)).mpr (fun x=>by
      change dist (liftedFrontSemigroup N q t f x) (fullFrontTaylor m q t f x) ≤ _
      rw [dist_comm]
      exact (HN x).le)
  linarith

theorem actual_front_short_time_strong_limit {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (ht' : t<1/2) (f : FrontContinuumObs) :
    ∃ g : FrontContinuumObs, Tendsto (fun N=>liftedFrontOperator N hq hQ ht f) atTop (𝓝 g) := by
  let P (N : ℕ) := liftedFrontOperator N hq hQ ht
  have HC : CauchySeq (fun N=>P N f) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨m,hm⟩ := ((Metric.tendsto_nhds.mp (truncateObservable_norm_limit f))
      (ε/4) (by positivity)).exists
    let f' := truncateObservable m f
    have Hf : dist f f'<ε/4 := by simpa only [f',dist_comm] using hm
    obtain ⟨g,T⟩ := liftedFrontOperator_on_cylinder m hq hQ ht ht' f' (truncate_cylinder m f)
    have TC : CauchySeq (fun N=>P N f') := T.cauchySeq
    obtain ⟨N,HN⟩ := (Metric.cauchySeq_iff.mp TC) (ε/4) (by positivity)
    refine ⟨N,?_⟩
    intro i hi j hj
    have H1 := liftedFrontOperator_dist i hq hQ ht f f'
    have H2 := liftedFrontOperator_dist j hq hQ ht f' f
    have H3 := HN i hi j hj
    have H4 := dist_triangle (P i f) (P i f') (P j f)
    have H5 := dist_triangle (P i f') (P j f') (P j f)
    rw [dist_comm f' f] at H2
    change dist (P i f) (P i f')≤dist f f' at H1
    change dist (P j f') (P j f)≤dist f f' at H2
    linarith
  exact cauchySeq_tendsto_of_complete HC

#print axioms actual_front_short_time_strong_limit
end FA1FFront
