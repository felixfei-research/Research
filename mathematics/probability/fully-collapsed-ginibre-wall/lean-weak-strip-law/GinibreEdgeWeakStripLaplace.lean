import GinibreEdgeWeakReferenceWeight
import GinibreEdgeMaxMarkJoint

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (K : ℝ → ℝ → ℂ) (F₂ : ℝ → ℝ) (D : EdgeUnmarkedAiryStripData ν K F₂)

def edgeAiryStripLaplace (a s : ℝ) (ha : 0 < a) (f : ℝ × ℝ → ℝ) : ℂ :=
  ∫ z : Ω × (ℕ → ℝ), ∏ i ∈ Finset.range (D.count s z.1),
      (Real.exp (-f (z.2 i,D.height s i z.1)) : ℂ) ∂(ν.prod (edgeExpMarks a ha))

theorem edgeAiryStrip_box_Laplace_identity (hK : Continuous fun p : ℝ × ℝ => K p.1 p.2)
    (a s U V : ℝ) (ha : 0 < a) (f : ℝ × ℝ → ℝ)
    (hf : Measurable f) (hn : ∀ p, 0 ≤ f p) :
    edgeAiryStripLaplace ν K F₂ D a s ha ((edgeStripWindow s U V).indicator f) =
      bulkFredholmSeries (bulkHalfPlane.restrict (edgeStripWindow s U V))
        (bulkPhysicalLaplaceWeight ((edgeStripWindow s U V).indicator f))
        (fun x y => edgeMarkedKernel K a x.1 x.2 y.1 y.2) := by
  let B := edgeStripWindow s U V
  let g := B.indicator f
  let w := bulkPhysicalLaplaceWeight g
  have hmB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hg : Measurable g := hf.indicator hmB
  have hg0 (p) : 0 ≤ g p := indicator_nonneg (fun p _ => hn p) _
  have hb (p) : Real.exp (-g p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hg0 p])
  have he (p) : 1+w p = (Real.exp (-g p) : ℂ) := by
    simp [w,bulkPhysicalLaplaceWeight]
  have H := edgeAiryMarked_compact_weighted_expectation ν K F₂ D hK a s U V ha w
    (Complex.continuous_ofReal.measurable.comp ((Real.continuous_exp.measurable.comp hg.neg).sub measurable_const))
    (fun p => by
      change ‖((Real.exp (-g p)-1:ℝ):ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [hb p,Real.exp_pos (-g p)])
    (fun p => by rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact hb p)
    (fun p hp => by have hb : p ∉ B := hp; simp [w,bulkPhysicalLaplaceWeight,g,hb])
  simpa only [he,edgeAiryStripLaplace,g,B,w] using H

theorem edgeAiryStrip_box_Laplace_tendsto
    (a s : ℝ) (ha : 0 < a) (f : ℝ × ℝ → ℝ)
    (hf : Measurable f) (hn : ∀ p, 0 ≤ f p) :
    Tendsto (fun m : ℕ => edgeAiryStripLaplace ν K F₂ D a s ha
      ((edgeStripWindow s (m:ℝ) (s+m)).indicator f)) atTop
      (𝓝 (edgeAiryStripLaplace ν K F₂ D a s ha f)) := by
  let μ := edgeExpMarks a ha
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a ha
  let B (m : ℕ) := edgeStripWindow s (m:ℝ) (s+m)
  let G (g : ℝ × ℝ → ℝ) (z : Ω × (ℕ → ℝ)) : ℂ :=
    ∏ i ∈ Finset.range (D.count s z.1), (Real.exp (-g (z.2 i,D.height s i z.1)) : ℂ)
  have hm (g : ℝ × ℝ → ℝ) (hg : Measurable g) : Measurable (G g) :=
    measurable_variable_finite_prod _ ((D.count_measurable s).comp measurable_fst) _
      (fun i => Complex.continuous_ofReal.measurable.comp
       (Real.continuous_exp.measurable.comp (hg.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((D.height_measurable s i).comp measurable_fst))).neg))
  change Tendsto (fun m => ∫ z, G ((B m).indicator f) z ∂ν.prod μ) atTop
    (𝓝 (∫ z, G f z ∂ν.prod μ))
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun m => (hm _ (hf.indicator (measurableSet_Icc.prod measurableSet_Icc))).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro m
    filter_upwards [] with z
    unfold G
    rw [norm_prod]
    apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (indicator_nonneg (fun p _ => hn p) _)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (D.height_lower s),
          Measure.quasiMeasurePreserving_snd.ae (edgeExpMarks_nonneg a ha)] with z hz hu
    apply Tendsto.congr' _ tendsto_const_nhds
    have hbox (i : ℕ) (hi : i ∈ Finset.range (D.count s z.1)) :
        ∀ᶠ m : ℕ in atTop, (z.2 i,D.height s i z.1) ∈ B m := by
      obtain ⟨r,hr⟩ := exists_nat_ge (max (z.2 i) (D.height s i z.1-s))
      filter_upwards [eventually_ge_atTop r] with m hm
      have hmr : (r:ℝ) ≤ m := by exact_mod_cast hm
      exact ⟨⟨hu i,(le_max_left _ _).trans (hr.trans hmr)⟩,
        ⟨(hz i (Finset.mem_range.mp hi)).le,by linarith [(le_max_right _ _).trans (hr.trans hmr)]⟩⟩
    filter_upwards [(Finset.eventually_all _).2 hbox] with m hm
    apply Finset.prod_congr rfl
    intro i hi
    rw [Set.indicator_of_mem (hm i hi)]

theorem edgeActual_strip_Laplace_to_actual_marked_Airy
    (P : BulkEnd) (Ai : ℝ → ℝ) (H : EdgeHermiteInput P (edgeAiryReference Ai))
    (hcut : EdgeCriticalDenseness P) (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a s : ℝ) (ha : Real.sqrt 2 ≤ a) (HT : ∀ r, EdgeHermiteStripInput r)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hn : ∀ p, 0 ≤ f p)
    (h0 : ∀ p ∉ edgeStrip s, f p = 0) :
    Tendsto (fun n => edgeActualMicroscopicLaplace n a f) atTop
      (𝓝 (edgeAiryStripLaplace ν (edgeAiryReference Ai) F₂ D a s
        ((Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha) f)) := by
  have hpa : 0 < a := (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).trans_le ha
  obtain ⟨z,hz,hB⟩ := if he : a = Real.sqrt 2 then by
    subst a
    exact edgeCritical_actual_ginibre_marked_Airy_strip_Laplace P Ai H hcut s (HT (s-1)) f hf hn h0
    else edge_actual_ginibre_marked_Airy_strip_Laplace P Ai H a s (lt_of_le_of_ne ha (Ne.symm he)) (HT s) f hf hn h0
  have hA := edgeAiryStrip_box_Laplace_tendsto ν (edgeAiryReference Ai) F₂ D a s hpa f hf hn
  simp_rw [edgeAiryStrip_box_Laplace_identity ν (edgeAiryReference Ai) F₂ D H.continuousKernel
    a s _ _ hpa f hf hn] at hA
  rw [tendsto_nhds_unique hB hA] at hz
  exact hz

#print axioms edgeActual_strip_Laplace_to_actual_marked_Airy
end
end GinibreWall
