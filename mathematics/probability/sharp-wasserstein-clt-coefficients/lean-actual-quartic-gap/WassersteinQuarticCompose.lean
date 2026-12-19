import WassersteinQuarticEditedCost
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace HermiteGap

theorem compose_drift_eq (A B : ℕ → Plane → Plane) (n : ℕ) :
    driftVelocity (fun i => A i ∘ B i) n = driftVelocity A n ∘ B n + driftVelocity B n := by
  funext z
  apply WithLp.ofLp_injective
  change (_,_) = (_+_,_+_)
  congr 1 <;> change (_ - _) / _ = (_ - _) / _ + (_ - _) / _ <;> simp only [Function.comp_apply] <;> ring

theorem drift_L4_compose (A B : ℕ → Plane → Plane) (Am : ∀ n, Measurable (A n))
    (Bm : ∀ n, Measurable (B n)) (BP : ∀ᶠ n in atTop, MeasurePreserving (B n) gaussian2 gaussian2)
    (U V : Plane → E2) (Vm : Measurable V) (uX uY : Plane → ℝ) (uXm : Continuous uX)
    (uYm : Continuous uY) (uEq : ∀ z, U z = E2mk (uX z) (uY z))
    (M : ℝ) (M0 : 0≤M) (uBound : ∀ z, |uX z|≤M ∧ |uY z|≤M)
    (B0 : ∀ z, Tendsto (fun n => B n z) atTop (𝓝 z))
    (LA : Tendsto (fun n => eLpNorm (driftVelocity A n - U) 4 gaussian2) atTop (𝓝 0))
    (LB : Tendsto (fun n => eLpNorm (driftVelocity B n - V) 4 gaussian2) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (driftVelocity (fun i => A i ∘ B i) n - (U+V)) 4 gaussian2)
      atTop (𝓝 0) := by
  have uM : Measurable U := by
    rw [show U = (fun z => E2mk (uX z) (uY z)) from funext uEq]
    unfold E2mk
    fun_prop
  have dm (T : ℕ → Plane → Plane) (m : ∀ n, Measurable (T n)) (n : ℕ) :
      Measurable (driftVelocity T n) := by unfold driftVelocity E2mk; fun_prop
  have LA' : Tendsto (fun n => eLpNorm ((driftVelocity A n-U) ∘ B n) 4 gaussian2) atTop (𝓝 0) := by
    refine LA.congr' ?_
    filter_upwards [BP] with n hn
    exact (eLpNorm_comp_measurePreserving ((dm A Am n).sub uM).aestronglyMeasurable hn).symm
  have shift (w : Plane → ℝ) (wm : Continuous w) (wb : ∀ z, |w z|≤M) :
      Tendsto (fun n => eLpNorm (w ∘ B n-w) 4 gaussian2) atTop (𝓝 0) := by
    apply eLpNorm_zero_of_eventually_bounded _ (by norm_num) (by simp) _ (2*M) (by positivity)
    · exact .of_forall fun n => (wm.measurable.comp (Bm n)).sub wm.measurable
    · refine .of_forall fun n z => (abs_sub _ _).trans ?_
      have := wb (B n z)
      have := wb z
      change |w (B n z)| + |w z| ≤ 2*M
      linarith
    · intro z
      simpa using (wm.continuousAt.tendsto.comp (B0 z)).sub (tendsto_const_nhds (x := w z))
  have hx := shift uX uXm (fun z => (uBound z).1)
  have hy := shift uY uYm (fun z => (uBound z).2)
  have LU : Tendsto (fun n => eLpNorm (U ∘ B n-U) 4 gaussian2) atTop (𝓝 0) := by
    have hh := hx.add hy
    rw [zero_add] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (.of_forall fun _ => zero_le _) (.of_forall fun n => ?_)
    have ee : U ∘ B n-U = fun z => E2mk ((uX ∘ B n-uX) z) ((uY ∘ B n-uY) z) := by
      funext z
      simp only [Pi.sub_apply,Function.comp_apply,uEq]
      apply WithLp.ofLp_injective
      rfl
    rw [ee]
    exact E2_pair_eLpNorm_le _ (by norm_num) ((uXm.measurable.comp (Bm n)).sub uXm.measurable).aestronglyMeasurable
      ((uYm.measurable.comp (Bm n)).sub uYm.measurable).aestronglyMeasurable
  have hh := (LA'.add LU).add LB
  simp only [zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => zero_le _) (.of_forall fun n => ?_)
  have ee : driftVelocity (fun i => A i ∘ B i) n - (U+V) =
    ((driftVelocity A n-U) ∘ B n + (U ∘ B n-U)) + (driftVelocity B n-V) := by
      rw [compose_drift_eq]
      funext z
      simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply]
      abel
  rw [ee]
  have h1 := (((dm A Am n).sub uM).comp (Bm n)).aestronglyMeasurable (μ := gaussian2)
  have h2 := ((uM.comp (Bm n)).sub uM).aestronglyMeasurable (μ := gaussian2)
  have h3 := ((dm B Bm n).sub Vm).aestronglyMeasurable (μ := gaussian2)
  exact (eLpNorm_add_le (h1.add h2) h3 (by norm_num)).trans
    (add_le_add_right (eLpNorm_add_le h1 h2 (by norm_num)) _)

end HermiteGap
