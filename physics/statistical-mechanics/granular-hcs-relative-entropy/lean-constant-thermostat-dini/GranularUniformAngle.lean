import GranularPositiveAngle

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace GranularLocal

theorem gainAngular_continuous (e : ℝ) : Continuous (fun p : UnitSphere×UnitSphere => gainAngular e p.1 p.2) := by
  unfold gainAngular kick
  change Continuous (fun p : UnitSphere×UnitSphere => max 0 ⟪p.1.val,p.2.val⟫ *
    (‖p.1.val - ((((1+e)/2)*⟪p.1.val-0,p.2.val⟫) • p.2.val)‖+
      ‖(((1+e)/2)*⟪p.1.val-0,p.2.val⟫) • p.2.val‖-1))
  fun_prop

noncomputable def incidenceMass (u : UnitSphere) : ℝ :=
  ∫ n : UnitSphere, max 0 ⟪u.val,n.val⟫ ∂physicalArea

theorem incidence_upper (u n : UnitSphere) : max 0 ⟪u.val,n.val⟫ ≤ 1 := by
  have hu : ‖u.val‖=1 := mem_sphere_zero_iff_norm.mp u.property
  have hn : ‖n.val‖=1 := mem_sphere_zero_iff_norm.mp n.property
  exact max_le one_pos.le (by simpa [hu,hn] using real_inner_le_norm u.val n.val)

theorem gainAngular_bound {e : ℝ} (he : 0≤e) (he1 : e≤1) (u n : UnitSphere) :
    ‖gainAngular e u n‖≤2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (gainAngular_nonneg e u n)]
  have hu : ‖u.val‖=1 := mem_sphere_zero_iff_norm.mp u.property
  have hk := kick_bound he he1 u.val 0 (impactOfSphere n)
  rw [hu,norm_zero,add_zero] at hk
  have hV := norm_sub_le u.val (kick e u.val 0 (impactOfSphere n))
  rw [hu] at hV
  exact (mul_le_mul_of_nonneg_left (show
    ‖u.val-kick e u.val 0 (impactOfSphere n)‖+‖kick e u.val 0 (impactOfSphere n)‖-1≤2 by linarith)
    (le_max_left _ _)).trans (by simpa using mul_le_mul_of_nonneg_right (incidence_upper u n) (show (0:ℝ)≤2 by norm_num))

theorem uniform_physical_angular_gain {e : ℝ} (he : 0≤e) (he1 : e≤1) (u₀ : UnitSphere) :
    ∃ a : ℝ, 0<a ∧ ∀ u : UnitSphere, a≤∫ n, gainAngular e u n ∂physicalArea := by
  letI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc := gainAngular_continuous e
  have hInt : Continuous (fun u : UnitSphere => ∫ n, gainAngular e u n ∂physicalArea) :=
    continuous_of_dominated (bound:=fun _ => 2)
      (fun u => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun u => Filter.Eventually.of_forall (gainAngular_bound he he1 u))
      (integrable_const _) (Filter.Eventually.of_forall (fun n => hc.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨u,hu,hmin⟩ := isCompact_univ.exists_isMinOn (show (univ : Set UnitSphere).Nonempty from ⟨u₀, mem_univ _⟩) hInt.continuousOn
  exact ⟨_,positive_gainAngular_integral he he1 u,fun u' => hmin (mem_univ u')⟩

end GranularLocal
