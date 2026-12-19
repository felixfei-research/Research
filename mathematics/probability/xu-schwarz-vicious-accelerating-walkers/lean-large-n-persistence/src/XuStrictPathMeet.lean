import XuBlockRecompose
import Mathlib.Topology.Order.Rolle
open MeasureTheory Set
namespace XuLargeN

theorem rational_test_closed_interval {x : ℝ → ℝ} (hx : Continuous x) {c : ℝ}
    (h : ∀ q : ℚ, ((q : ℝ) ∈ Icc 0 1) → x q ≤ c) :
    ∀ t ∈ Icc (0:ℝ) 1, x t ≤ c := by
  intro t ht
  by_cases h0 : t = 0
  · subst t
    simpa using h 0 (by norm_num [mem_Icc])
  by_cases h1 : t = 1
  · subst t
    simpa using h 1 (by norm_num [mem_Icc])
  by_contra! hbad
  have hd : DenseRange (fun q : ℚ => (q : ℝ)) :=
    dense_of_exists_between fun _ _ hlt => exists_range_iff.2 (exists_rat_btwn hlt)
  have ho : IsOpen (Ioo (0:ℝ) 1 ∩ x ⁻¹' Ioi c) :=
    isOpen_Ioo.inter (isOpen_Ioi.preimage hx)
  have hne : (Ioo (0:ℝ) 1 ∩ x ⁻¹' Ioi c).Nonempty :=
    ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩,hbad⟩
  obtain ⟨q, hq, hq'⟩ := hd.exists_mem_open ho hne
  exact (not_lt_of_ge (h q ⟨hq.1.le,hq.2.le⟩)) hq'

theorem strict_path_test_iff {x : ℝ → ℝ} (hx : Continuous x) :
    (∀ t ∈ Icc (0:ℝ) 1, |x t| < 1) ↔
    ∃ r : ℚ, (r : ℝ) < 1 ∧ ∀ q : ℚ, ((q : ℝ) ∈ Icc 0 1) → |x q| ≤ (r : ℝ) := by
  constructor
  · intro h
    have hne : (Icc (0:ℝ) 1).Nonempty := ⟨0, by norm_num [mem_Icc]⟩
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hx.abs.continuousOn
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (h t ht)
    exact ⟨r, hr₂, fun q hq => (hmax hq).trans hr₁.le⟩
  · rintro ⟨r,hr,hrq⟩ t ht
    exact (rational_test_closed_interval hx.abs hrq t ht).trans_lt hr

theorem measurable_strict_path {A : Type*} [MeasurableSpace A] {x : A → ℝ → ℝ}
    (hc : ∀ u, Continuous (x u)) (hm : ∀ t, Measurable (fun u => x u t)) :
    MeasurableSet {u | ∀ t ∈ Icc (0:ℝ) 1, |x u t| < 1} := by
  classical
  have he : {u | ∀ t ∈ Icc (0:ℝ) 1, |x u t| < 1} =
      ⋃ r : ℚ, if (r : ℝ) < 1 then
        ⋂ q : ℚ, if (q : ℝ) ∈ Icc (0:ℝ) 1 then {u | |x u q| ≤ (r : ℝ)} else univ
        else ∅ := by
    ext u
    rw [mem_setOf_eq, strict_path_test_iff (hc u), mem_iUnion]
    constructor
    · rintro ⟨r,hr,h⟩
      use r
      simp only [hr, if_true, mem_iInter]
      intro q
      split_ifs with hq
      · exact h q hq
      · exact mem_univ _
    · rintro ⟨r,h⟩
      split_ifs at h with hr
      · refine ⟨r,hr,fun q hq => ?_⟩
        exact (mem_iInter.mp h q : u ∈ _) |> fun h' => by simpa [hq] using h'
      · exact False.elim h
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  split_ifs
  · apply MeasurableSet.iInter
    intro q
    split_ifs
    · exact measurableSet_le (continuous_abs.measurable.comp (hm _)) measurable_const
    · exact MeasurableSet.univ
  · exact MeasurableSet.empty

theorem physicalPosition_continuous (δ a b : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (physicalPosition δ a b w) := by
  have hV := physicalVelocity_continuous δ b hw
  have hE (t s : ℝ) : Real.exp (-(3*δ/2)*(t-s))*physicalVelocity δ b w s =
      Real.exp (-(3*δ/2)*t)*(Real.exp ((3*δ/2)*s)*physicalVelocity δ b w s) := by
    rw [← mul_assoc,← Real.exp_add]; congr 2; ring
  have hc : Continuous (fun s : ℝ => Real.exp ((3*δ/2)*s)*physicalVelocity δ b w s) := by fun_prop
  have hI := intervalIntegral.continuous_primitive (μ := volume) hc.intervalIntegrable (a := (0:ℝ))
  unfold physicalPosition
  simp_rw [hE, intervalIntegral.integral_const_mul]
  fun_prop

theorem measurable_physical_return {A : Type*} [MeasurableSpace A] (δ : ℝ)
    {a b : A → ℝ} (ha : Measurable a) (hb : Measurable b)
    {B : A × ℝ → ℝ} (hB : Measurable B) (hpath : ∀ z, Continuous fun t => B (z,t)) :
    MeasurableSet {z | KineticBoxReturn (physicalPosition δ (a z) (b z) (fun s => B (z,s)))
      (physicalVelocity δ (b z) (fun s => B (z,s)))} := by
  exact (measurable_strict_path (fun z => physicalPosition_continuous δ _ _ (hpath z))
      (fun t => measurable_physicalPosition δ ha hb (T := fun _ => t) measurable_const hB)).inter
    ((measurableSet_le (continuous_abs.measurable.comp
      (measurable_physicalPosition δ ha hb (T := fun _ => 1) measurable_const hB)) measurable_const).inter
    (measurableSet_le (continuous_abs.measurable.comp
      (measurable_physicalVelocity δ hb (T := fun _ => 1) measurable_const hB)) measurable_const))

end XuLargeN
