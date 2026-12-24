import LiebActualCanonicalFillerChoiceInvariant

/-! In any off-diagonal sequence converging to positive E, the actual
manuscript delta and radius are jointly continuous and admit uniform
positive lower bounds. No extra positive-slack assumption is imposed
on the input beyond inequivalence and positive limiting E. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)

theorem actual_positive_sequence_uniform_lower (a : ℕ→ℝ) (a0 : ℝ)
    (hA : ∀ n,0<a n) (ha0 : 0<a0) (h : Tendsto a atTop (𝓝 a0)) :
    ∃ e:ℝ,0<e ∧ e≤a0 ∧ ∀ n,e≤a n := by
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (h.eventually (Ioi_mem_nhds (show a0/2<a0 by linarith)))
  let t := Finset.range (k+1)
  have hNE : t.Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let m := t.inf' hNE a
  have hm : 0<m := (Finset.lt_inf'_iff hNE).mpr (fun n _=>hA n)
  let e := min (a0/2) m
  refine ⟨e,lt_min (by positivity) hm,(min_le_left _ _).trans (by linarith),fun n=>?_⟩
  by_cases hn : k≤n
  · exact (min_le_left _ _).trans (hk n hn).le
  · exact (min_le_right _ _).trans (Finset.inf'_le a (show n∈t from Finset.mem_range.mpr (by omega)))

theorem actual_root_positive_slack_scales_joint (r t : ℕ→ActualPhysicalRootApprox d) (r0 t0 : ActualPhysicalRootApprox d)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x) (ht0 : ∀ x,0≤t0.f x)
    (hOff : ∀ n,¬((r n).f=ᵐ[volume] (t n).f)) (hOff0 : ¬(r0.f=ᵐ[volume] t0.f))
    (hR : Tendsto (fun n=>∫ x,((r n).f x-r0.f x)^2) atTop (𝓝 0))
    (hT : Tendsto (fun n=>∫ x,((t n).f x-t0.f x)^2) atTop (𝓝 0))
    (hRJ : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTJ : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-t0.df j x)^2) atTop (𝓝 0)) :
    (∃ ε:ℝ,0<ε ∧ ε≤actualRootSlackDelta r0 t0 ∧ actualRootSlackDelta r0 t0≤1 ∧ ∀ n,ε≤actualRootSlackDelta (r n) (t n) ∧ actualRootSlackDelta (r n) (t n)≤1) ∧
    (∃ e:ℝ,0<e ∧ e≤actualRootSlackRadius r0 t0 ∧ ∀ n,e≤actualRootSlackRadius (r n) (t n)) ∧
    Tendsto (fun n=>actualRootSlackDelta (r n) (t n)) atTop (𝓝 (actualRootSlackDelta r0 t0)) ∧
    Tendsto (fun n=>actualRootSlackRadius (r n) (t n)) atTop (𝓝 (actualRootSlackRadius r0 t0)) := by
  have hEn n : 0<actualRootSlackE (r n) (t n) := lt_of_le_of_ne (actual_root_slack_E_bounds (r n) (t n)).2.2.1
    (Ne.symm (fun h=>hOff n (actual_root_slack_E_zero_implies_eq _ _ h)))
  have hE0 : 0<actualRootSlackE r0 t0 := lt_of_le_of_ne (actual_root_slack_E_bounds r0 t0).2.2.1
    (Ne.symm (fun h=>hOff0 (actual_root_slack_E_zero_implies_eq _ _ h)))
  have hE := actual_root_slack_E_joint_continuity r t r0 t0 hr ht hr0 ht0 hR hT hRJ hTJ
  have hSqrt := (Real.continuous_sqrt.tendsto _).comp hE
  have hD : Tendsto (fun n=>actualRootSlackDelta (r n) (t n)) atTop (𝓝 (actualRootSlackDelta r0 t0)) :=
    (tendsto_const_nhds (x:=(1/2:ℝ))).min hSqrt
  have hL : Tendsto (fun n=>actualRootSlackRadius (r n) (t n)) atTop (𝓝 (actualRootSlackRadius r0 t0)) :=
    (Real.continuous_sqrt.tendsto _).comp hSqrt
  obtain ⟨ε,hε,hε0,hεn⟩ := actual_positive_sequence_uniform_lower _ _
    (fun n=>lt_min (by norm_num) (Real.sqrt_pos.mpr (hEn n))) (lt_min (by norm_num) (Real.sqrt_pos.mpr hE0)) hD
  obtain ⟨e,he,he0,hen⟩ := actual_positive_sequence_uniform_lower _ _
    (fun n=>Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hEn n))) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hE0)) hL
  exact ⟨⟨ε,hε,hε0,(min_le_left _ _).trans (by norm_num),fun n=>⟨hεn n,(min_le_left _ _).trans (by norm_num)⟩⟩,
    ⟨e,he,he0,hen⟩,hD,hL⟩

#print axioms actual_positive_sequence_uniform_lower
#print axioms actual_root_positive_slack_scales_joint
end LiebFiniteSpinSewing
