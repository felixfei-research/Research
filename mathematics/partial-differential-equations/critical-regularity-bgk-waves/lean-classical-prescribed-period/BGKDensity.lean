import BGKDominated

noncomputable section
namespace BGKEnergyOrbit
open MeasureTheory Filter Set
open scoped Topology SchwartzMap

def response (g : ℝ → ℝ) (y : ℝ) : ℝ := (∫ v, signedBranch g y v)-1

def dielectric (g : ℝ → ℝ) : ℝ := ∫ v, deriv g v/v

theorem signed_measurable (g : 𝓢(ℝ,ℝ)) (y : ℝ) : Measurable (signedBranch g y) := by
  have hm : Measurable (fun v : ℝ => if v<0 then (-1:ℝ) else 1) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  unfold signedBranch branch
  exact g.continuous.measurable.comp (hm.mul (by fun_prop))

theorem signed_derivative_measurable (g : 𝓢(ℝ,ℝ)) (y : ℝ) :
    Measurable (signedBranchD g y) := by
  have hd : Continuous (deriv (g : ℝ → ℝ)) := (g.smooth 1).continuous_deriv le_rfl
  let s := fun v : ℝ => if v<0 then (-1:ℝ) else 1
  have hm : Measurable s := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hz : Measurable (fun v : ℝ => v^2/2-y) := by fun_prop
  let r := fun v : ℝ => Real.sqrt (2*(v^2/2-y))
  have hr : Measurable r := by dsimp [r]; fun_prop
  change Measurable (fun v => if v^2/2-y≤0 then 0 else deriv g (s v*r v)*s v/r v)
  exact Measurable.ite (measurableSet_le hz measurable_const) measurable_const
    (((hd.measurable.comp (hm.mul hr)).mul hm).div hr)

theorem response_deriv (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (y : ℝ) :
    Integrable (signedBranch g y) ∧
      HasDerivAt (response g) (-(∫ v, signedBranchD g y v)) y := by
  obtain ⟨C,D,hC,hD,hb⟩ := actual_profile_dominators g hq (show 0≤ |y|+1 by positivity) hf
  have hb₀ (v) := (hb y v (by linarith)).1
  have hi (A : ℝ) : Integrable (fun v : ℝ => A/(1+v^2)) := by
    simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul A
  have H : Integrable (signedBranch g y) :=
    (hi C).mono' (signed_measurable g y).aestronglyMeasurable (.of_forall hb₀)
  refine ⟨H,?_⟩
  have W := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := y)
    (F := signedBranch g) (F' := fun y v => -signedBranchD g y v)
    (bound := fun v : ℝ => D/(1+v^2)) (by norm_num : 0<(1:ℝ))
    (.of_forall fun t => (signed_measurable g t).aestronglyMeasurable)
    H (signed_derivative_measurable g y).neg.aestronglyMeasurable
    (.of_forall fun v t ht => ?_) (hi D)
    (.of_forall fun v t _ => signed_y_deriv hq hf (g.differentiable) t v)
  · exact (show HasDerivAt (response g) _ y from W.2.sub_const 1) |>.congr_deriv (by rw [integral_neg])
  · rw [norm_neg]
    exact (hb t v (by
      rw [Metric.mem_ball,Real.dist_eq] at ht
      have A := abs_sub_abs_le_abs_sub t y
      linarith)).2

theorem dielectric_response (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0)
    (hm : (∫ v, g v)=1) :
    response g 0=0 ∧ HasDerivAt (response g) (-(dielectric g)) 0 := by
  have H (v) : signedBranch g 0 v = g v := by
    simpa only [signedBranch,sub_zero] using signed_profile_recovery g v
  have Hd (v) : signedBranchD g 0 v = deriv g v/v := by
    by_cases hv : v=0
    · simp [hv,signedBranchD,branchD]
    have hn : ¬v^2/2 ≤ 0 := not_le.mpr (by positivity)
    simp only [signedBranchD,sub_zero,branchD,if_neg hn]
    rw [show 2*(v^2/2)=v^2 by ring, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hv with hh|hh
    · simp [hh,abs_of_neg hh]
    · simp [hh.not_gt,abs_of_pos hh]
  refine ⟨by simp [response,H,hm],?_⟩
  simpa only [dielectric,Hd] using (response_deriv g hq hf 0).2

end BGKEnergyOrbit
