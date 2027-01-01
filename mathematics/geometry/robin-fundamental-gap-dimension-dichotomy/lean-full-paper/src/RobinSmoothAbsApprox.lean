import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1800000

/-- Smooth positive approximation used on the actual Robin graph including its trace. -/
def robinSmoothAbs (δ x : ℝ) := Real.sqrt (x^2+δ^2)-δ

theorem robin_smoothAbs_diff {δ : ℝ} (hδ : 0<δ) :
    ContDiff ℝ 1 (robinSmoothAbs δ) := by
  unfold robinSmoothAbs
  exact (ContDiff.sqrt (by fun_prop) (fun x=>by positivity)).sub contDiff_const

theorem robin_smoothAbs_bounds {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    0≤robinSmoothAbs δ x ∧ robinSmoothAbs δ x≤|x| ∧ |x|-δ≤robinSmoothAbs δ x := by
  have H:Real.sqrt (x^2+δ^2)^2=x^2+δ^2:=Real.sq_sqrt (by positivity)
  have H0:=Real.sqrt_nonneg (x^2+δ^2)
  have H1:robinSmoothAbs δ x≥0 := by
    unfold robinSmoothAbs
    nlinarith [sq_nonneg (Real.sqrt (x^2+δ^2)-δ)]
  have HA:|x|^2=x^2:=sq_abs x
  have H2:Real.sqrt (x^2+δ^2)≤|x|+δ := by
    apply (sq_le_sq₀ H0 (by positivity)).mp
    nlinarith [mul_nonneg (abs_nonneg x) hδ.le]
  have H3:|x|≤Real.sqrt (x^2+δ^2) := by
    apply (sq_le_sq₀ (abs_nonneg _) H0).mp
    linarith [sq_nonneg δ]
  exact ⟨H1,by unfold robinSmoothAbs;linarith,by unfold robinSmoothAbs;linarith⟩

theorem robin_smoothAbs_partial_bound {δ : ℝ} (hδ : 0<δ) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin dim) (z : Point dim) :
    |bulkPartial i (robinSmoothAbs δ ∘ f) z|≤|bulkPartial i f z| := by
  have hp:0<(f z)^2+δ^2:=by positivity
  have hd : HasDerivAt (robinSmoothAbs δ) (f z/Real.sqrt ((f z)^2+δ^2)) (f z) := by
    have H := ((hasDerivAt_pow 2 (f z)).add_const (δ^2)).sqrt hp.ne'
    convert H.sub_const δ using 1
    field_simp [(Real.sqrt_pos.2 hp).ne']
    ring
  have H := (hd.comp_hasFDerivAt z (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).fderiv
  have h : |f z/Real.sqrt ((f z)^2+δ^2)|≤1 := by
    rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hp)).mpr
    rw [one_mul]
    have H':Real.sqrt ((f z)^2+δ^2)^2=(f z)^2+δ^2:=Real.sq_sqrt hp.le
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,H']
    linarith [sq_nonneg δ]
  unfold bulkPartial
  rw [H,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem robin_smoothAbs_graph_bounds (K : CenteredRegion dim) {δ : ℝ} (hδ : 0<δ)
    (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    let u:=H1SmoothValue K.region f hf
    let w:=H1SmoothValue K.region (robinSmoothAbs δ ∘ f) ((robin_smoothAbs_diff hδ).comp hf)
    (∀ᵐ x ∂BulkMeasure K.region.carrier,0≤H1Mass K.region w x) ∧
    ‖H1Mass K.region w‖≤‖H1Mass K.region u‖ ∧
    (∀ i,‖partialMap K.region.carrier i w.val‖≤‖partialMap K.region.carrier i u.val‖) ∧
    ‖H1Trace K w‖≤‖H1Trace K u‖ := by
  let u:=H1SmoothValue K.region f hf
  let hg := (robin_smoothAbs_diff hδ).comp hf
  let w:=H1SmoothValue K.region (robinSmoothAbs δ ∘ f) hg
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [H1_smooth_mass_ae K.region _ hg] with x hx
    change 0≤H1Mass K.region w x
    rw [hx]
    exact (robin_smoothAbs_bounds hδ _).1
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [H1_smooth_mass_ae K.region _ hg,H1_smooth_mass_ae K.region f hf] with x hx hxu
    rw [hx,hxu,Function.comp_apply,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (robin_smoothAbs_bounds hδ _).1]
    exact (robin_smoothAbs_bounds hδ _).2.1
  · intro i
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [H1_smooth_partial_ae K.region _ hg i,H1_smooth_partial_ae K.region f hf i] with x hx hxu
    rw [hx,hxu,Real.norm_eq_abs,Real.norm_eq_abs]
    exact robin_smoothAbs_partial_bound hδ hf i x
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [H1_smooth_trace_ae K _ hg,H1_smooth_trace_ae K f hf] with x hx hxu
    rw [hx,hxu,Function.comp_apply,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (robin_smoothAbs_bounds hδ _).1]
    exact (robin_smoothAbs_bounds hδ _).2.1

#print axioms robin_smoothAbs_partial_bound
#print axioms robin_smoothAbs_graph_bounds
end RobinFull
