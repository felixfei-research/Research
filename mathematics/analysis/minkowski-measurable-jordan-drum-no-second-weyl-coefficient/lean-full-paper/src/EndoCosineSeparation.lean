import EndoCosineAlgebra
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_cos_coordinate_inj {a : ℝ} (ha : 0<a) :
    InjOn (fun x : ℝ => Real.cos (endoFrequency a 1*x)) (Icc 0 a) := by
  have hp : 0<endoFrequency a 1 := by unfold endoFrequency;norm_num;positivity
  have H : endoFrequency a 1*a=Real.pi := by unfold endoFrequency;norm_num;field_simp
  intro x hx y hy h
  have hx' : endoFrequency a 1*x∈Icc 0 Real.pi :=
    ⟨mul_nonneg hp.le hx.1, by rw [←H]; exact mul_le_mul_of_nonneg_left hx.2 hp.le⟩
  have hy' : endoFrequency a 1*y∈Icc 0 Real.pi :=
    ⟨mul_nonneg hp.le hy.1, by rw [←H]; exact mul_le_mul_of_nonneg_left hy.2 hp.le⟩
  exact mul_left_cancel₀ hp.ne' (Real.strictAntiOn_cos.injOn hx' hy' h)

theorem endo_cos_algebra_separates {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (endoCosAlgebra a b).SeparatesPoints := by
  intro x y hxy
  by_cases hx : x.val.1=y.val.1
  · have hy : x.val.2≠y.val.2 := by
      intro H
      exact hxy (Subtype.ext (Prod.ext hx H))
    refine ⟨endoCosCompact a b (0,1),⟨endoCosCompact a b (0,1),endo_cos_span_mode _ _ _,rfl⟩,?_⟩
    change endoRawCos a b (0,1) x.val ≠ endoRawCos a b (0,1) y.val
    simp only [endoRawCos,endoFrequency,Int.cast_zero,zero_mul,zero_div,Real.cos_zero,one_mul]
    intro H
    exact hy (endo_cos_coordinate_inj hb x.property.2 y.property.2 H)
  · refine ⟨endoCosCompact a b (1,0),⟨endoCosCompact a b (1,0),endo_cos_span_mode _ _ _,rfl⟩,?_⟩
    change endoRawCos a b (1,0) x.val ≠ endoRawCos a b (1,0) y.val
    simp only [endoRawCos,endoFrequency,Int.cast_zero,zero_mul,zero_div,Real.cos_zero,mul_one]
    intro H
    exact hx (endo_cos_coordinate_inj ha x.property.1 y.property.1 H)

theorem endo_cos_uniform_dense {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (f : C(EndoRectCompact a b,ℝ)) (ε : ℝ) (hε : 0<ε) :
    ∃ g : C(EndoRectCompact a b,ℝ),g ∈ endoCosSpan a b ∧ ∀ z, ‖g z-f z‖ < ε := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (endoCosAlgebra a b) (endo_cos_algebra_separates ha hb) f f.continuous ε hε
  exact ⟨g.val,g.property,hg⟩

#print axioms endo_cos_algebra_separates
#print axioms endo_cos_uniform_dense
end EndoConnected
