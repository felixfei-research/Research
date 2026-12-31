import RKUniform
import RKLocalProductExtension
open Filter Set
open scoped Topology BigOperators
namespace RKFullPaper
open RKUniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem local_continuous_sum {J : Type*} [Fintype J] (f : J → ℝ → E)
    (hf : ∀ j, ContinuousAt (f j) 0) : ContinuousAt (fun h => ∑ j,f j h) 0 := by
  classical
  have hg (s : Finset J) : ContinuousAt (fun h => ∑ j ∈ s, f j h) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const (x:=(0:ℝ)) (y:=(0:E)))
    | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (hf j).add ih
  exact hg Finset.univ

theorem generic_stage_zero {n} (A : Tableau n) (t : ℝ) (u : E) (f : ℝ → E → E) (i : Fin n) :
    stage A t 0 u f i = u := by rw [stage]; simp

theorem generic_stage_continuous_zero {n} (A : Tableau n) (t : ℝ) (u : E)
    (f : ℝ → E → E) (hf : ContinuousAt (Function.uncurry f) (t,u)) (i : Fin n) :
    ContinuousAt (fun h : ℝ => stage A t h u f i) 0 := by
  conv_lhs => enter [h]; rw [stage]
  apply continuousAt_const.add
  apply continuousAt_id.smul
  apply local_continuous_sum
  intro j
  split_ifs with hj
  · apply continuousAt_const.smul
    have hc : ContinuousAt (fun h : ℝ => (t + A.c j * h, stage A t h u f j)) 0 :=
      (by fun_prop : ContinuousAt (fun h : ℝ => t + A.c j*h) 0).prodMk
        (generic_stage_continuous_zero A t u f hf j)
    have he : (fun h : ℝ => (t + A.c j * h, stage A t h u f j)) 0 = (t,u) := by simp [generic_stage_zero]
    exact (hf.comp_of_eq hc he)
  · exact continuousAt_const
termination_by i.val

theorem generic_stage_eventually_eq {n} (A : Tableau n) (t : ℝ) (u : E)
    (f g : ℝ → E → E) (hf : ContinuousAt (Function.uncurry f) (t,u))
    (he : Function.uncurry g =ᶠ[𝓝 (t,u)] Function.uncurry f) (i : Fin n) :
    (fun h : ℝ => stage A t h u g i) =ᶠ[𝓝 0] (fun h : ℝ => stage A t h u f i) := by
  have hEach : ∀ j : Fin n, (fun h : ℝ => if _hj : j.val < i.val then
      A.a i j • g (t+A.c j*h) (stage A t h u g j) else 0) =ᶠ[𝓝 0]
      (fun h : ℝ => if _hj : j.val < i.val then A.a i j • f (t+A.c j*h) (stage A t h u f j) else 0) := by
    intro j
    by_cases hj : j.val < i.val
    · have hc : ContinuousAt (fun h : ℝ => (t+A.c j*h, stage A t h u f j)) 0 :=
        (by fun_prop : ContinuousAt (fun h : ℝ => t+A.c j*h) 0).prodMk
          (generic_stage_continuous_zero A t u f hf j)
      have hc' : Tendsto (fun h : ℝ => (t+A.c j*h, stage A t h u f j)) (𝓝 0) (𝓝 (t,u)) := by
        simpa [ContinuousAt, generic_stage_zero] using hc
      filter_upwards [generic_stage_eventually_eq A t u f g hf he j, he.comp_tendsto hc'] with h hstage hfield
      simp only [hj, dif_pos, if_pos, hstage]
      exact congrArg (A.a i j • ·) hfield
    · simp [hj]
  have hAll : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j : Fin n, (if _hj : j.val < i.val then
      A.a i j • g (t+A.c j*h) (stage A t h u g j) else 0) =
      (if _hj : j.val < i.val then A.a i j • f (t+A.c j*h) (stage A t h u f j) else 0) :=
    Filter.eventually_all.mpr hEach
  filter_upwards [hAll] with h hh
  rw [stage, stage]
  exact congrArg (fun z : E => u + h • z) (Finset.sum_congr rfl fun j _ => hh j)
termination_by i.val

theorem generic_step_eventually_eq {n} (A : Tableau n) (t : ℝ) (u : E)
    (f g : ℝ → E → E) (hf : ContinuousAt (Function.uncurry f) (t,u))
    (he : Function.uncurry g =ᶠ[𝓝 (t,u)] Function.uncurry f) :
    (fun h : ℝ => step A t h u g) =ᶠ[𝓝 0] (fun h : ℝ => step A t h u f) := by
  have hEach : ∀ i : Fin n, (fun h : ℝ => slope A t h u g i) =ᶠ[𝓝 0]
      (fun h : ℝ => slope A t h u f i) := by
    intro i
    have hc : ContinuousAt (fun h : ℝ => (t+A.c i*h, stage A t h u f i)) 0 :=
      (by fun_prop : ContinuousAt (fun h : ℝ => t+A.c i*h) 0).prodMk
        (generic_stage_continuous_zero A t u f hf i)
    have hc' : Tendsto (fun h : ℝ => (t+A.c i*h, stage A t h u f i)) (𝓝 0) (𝓝 (t,u)) := by
      simpa [ContinuousAt, generic_stage_zero] using hc
    filter_upwards [generic_stage_eventually_eq A t u f g hf he i, he.comp_tendsto hc'] with h hstage hfield
    change g _ _ = f _ _
    rw [hstage]
    exact hfield
  filter_upwards [Filter.eventually_all.mpr hEach] with h hh
  unfold step
  exact congrArg (fun z : E => u+h•z) (Finset.sum_congr rfl fun i _ => congrArg (A.b i • ·) (hh i))

end RKFullPaper
#print axioms RKFullPaper.generic_stage_continuous_zero
#print axioms RKFullPaper.generic_step_eventually_eq
