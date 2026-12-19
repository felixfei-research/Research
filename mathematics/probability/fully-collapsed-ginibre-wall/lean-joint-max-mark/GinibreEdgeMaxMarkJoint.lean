import GinibreEdgeMaxMarkActual
import GinibreEdgeMaxMarkReferenceTop

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 5200000

def edgeActualScaledPoint (n : ℕ) (a : ℝ) (z : ℂ) : ℝ × ℝ :=
  (bulkN n * (z.re-a),edgeDen n*(z.im-Real.sqrt 2))

/-- Conditional CDF of the scaled tangential maximum and its maximizing mark.
A tie is resolved in favor of a good mark; the limiting proof is insensitive
to mixed-mark ties, by the exact bin ambiguity bound. -/
def edgeActualMaxMarkCDF (n : ℕ) (a t q : ℝ) : ℂ :=
  (∫ z : Fin (n+1) → ℂ, ({z : Fin (n+1) → ℂ |
      edgeGoodTopWithin (Set.range (fun i => edgeActualScaledPoint n a (z i)))
        Set.univ (t/Real.sqrt 2) q}.indicator (fun _ => (1:ℂ)) z) *
      (dens (bulkN n) z:ℂ) ∂bulkWallProductMeasure n a) /
    (∫ z : Fin (n+1) → ℂ, (dens (bulkN n) z:ℂ) ∂bulkWallProductMeasure n a)

theorem edgeActualMaxMarkCDF_chart (n : ℕ) (a t q : ℝ) :
    edgeActualMaxMarkCDF n a t q =
      ((edgeChartProbability n a).real {x |
        edgeGoodTopWithin (Set.range (edgeChartPoint n x)) univ (t/Real.sqrt 2) q}:ℂ) := by
  let A := {x : EdgeConfig n | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) univ (t/Real.sqrt 2) q}
  rw [←edgeChart_indicator_expectation n a A (edgeChart_box_good_top_measurable n _ MeasurableSet.univ _ _)]
  let E := bulkProductCoordinateEquiv n (Real.sqrt 2) a
  let c := (ENNReal.ofReal ((bulkN n)^2))^(n+1)
  let F := {z : Fin (n+1) → ℂ |
    edgeGoodTopWithin (Set.range (fun i => edgeActualScaledPoint n a (z i)))
        Set.univ (t/Real.sqrt 2) q}.indicator (fun _ => (1:ℂ))
  let f := fun (z : Fin (n+1) → ℂ) => F z*(dens (bulkN n) z:ℂ)
  let g := fun (z : Fin (n+1) → ℂ) => (dens (bulkN n) z:ℂ)
  have hmap : Measure.map E (bulkPhysicalMu (n+1)) = c • bulkWallProductMeasure n a :=
    bulk_actual_wall_product_chart_measure n _ _
  have hInt (h : (Fin (n+1) → ℂ) → ℂ) :
      (∫ x, h (E x) ∂bulkPhysicalMu (n+1)) =
        c.toReal • (∫ z,h z ∂bulkWallProductMeasure n a) := by
    rw [←integral_map_equiv E,hmap,integral_smul_measure]
  have hEq (x : EdgeConfig n) (i : Fin (n+1)) :
      edgeActualScaledPoint n a (E x i) = edgeChartPoint n x i := by
    have h := (edge_actual_physical_coordinates n a (E x i)).symm
    change edgeActualScaledPoint n a (E x i) =
      edgeChartEquiv n ((bulkCoordinateEquiv n (Real.sqrt 2) a).symm
        ((bulkCoordinateEquiv n (Real.sqrt 2) a) (x i))) at h
    rwa [MeasurableEquiv.symm_apply_apply] at h
  have hE (x : EdgeConfig n) : (fun i => bulkPhysicalPoint n (Real.sqrt 2) a (x i)) = E x :=
    funext (fun i => (bulkCoordinateEquiv_apply _ _ _ _).symm)
  have hx (x : EdgeConfig n) : A.indicator (fun _ => (1:ℂ)) x = F (E x) := by
    unfold F
    have he : x ∈ A ↔ E x ∈ {z : Fin (n+1) → ℂ | edgeGoodTopWithin
        (Set.range (fun i => edgeActualScaledPoint n a (z i))) univ (t/Real.sqrt 2) q} := by
      change edgeGoodTopWithin (Set.range (edgeChartPoint n x)) univ (t/Real.sqrt 2) q ↔
        edgeGoodTopWithin (Set.range (fun i => edgeActualScaledPoint n a (E x i))) univ (t/Real.sqrt 2) q
      simp only [hEq]
    by_cases hz : x ∈ A
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (he.1 hz)]
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (fun h => hz (he.2 h))]
  change (∫ z, f z ∂bulkWallProductMeasure n a)/(∫ z,g z ∂bulkWallProductMeasure n a) =
    bulkOriginalChartExpectation n (Real.sqrt 2) a (A.indicator (fun _ => (1:ℂ)))
  unfold bulkOriginalChartExpectation
  simp_rw [hE,hx]
  change _ = (∫ x, f (E x) ∂bulkPhysicalMu (n+1))/(∫ x, g (E x) ∂bulkPhysicalMu (n+1))
  rw [hInt,hInt,Complex.real_smul,Complex.real_smul]
  have hc : (c.toReal:ℂ) ≠ 0 := by
    unfold c
    rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (sq_nonneg _)]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (bulkN_pos n).ne'))
  rw [mul_div_mul_left _ _ hc]

/-- Joint CDF at every threshold and every nonnegative mark cutoff.  The limit
is the product of the GUE largest-point CDF and the independent exponential mark CDF. -/
theorem edgeActual_ginibre_joint_max_mark {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hcut : EdgeCriticalDenseness P)
    (hScalar : ClassicalUnmarkedAiryFredholmCDF Ai F₂)
    (D : EdgeUnmarkedAiryStripData ν (edgeAiryReference Ai) F₂)
    (a t q : ℝ) (ha : Real.sqrt 2 ≤ a) (hq : 0 ≤ q) (HT : ∀ s, EdgeHermiteStripInput s) :
    Tendsto (fun n => (edgeActualMaxMarkCDF n a t q).re) atTop
      (𝓝 (F₂ t*(1-Real.exp (-2*a*q)))) := by
  let t₀ := t/Real.sqrt 2
  let G := 1-Real.exp (-2*a*q)
  have hR : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpa : 0 < a := hR.trans_le ha
  have ht₀ : Real.sqrt 2*t₀ = t := by unfold t₀; field_simp [hR.ne']
  have hG : 0 ≤ G ∧ G ≤ 1 := by
    unfold G
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hpa.le hq])),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hCDF (s : ℝ) : 0 ≤ F₂ (Real.sqrt 2*s) := by
    rw [← D.no_points_CDF s]
    exact measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : Tendsto (fun s : ℝ => F₂ (Real.sqrt 2*s)) atBot (𝓝 0) := by
    apply D.left_CDF.comp
    have h := tendsto_id.const_mul_atTop hR
    have h' := (tendsto_neg_atTop_atBot.comp h).comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def,mul_neg,neg_neg] using h'
  obtain ⟨s,hs,hst⟩ := ((hsmall.eventually (Iio_mem_nhds (show (0:ℝ) < ε/8 by positivity))).and
    (eventually_le_atBot t₀)).exists
  have hT : EdgeActualStripTight a s := by
    rcases ha.eq_or_lt with hc | hh
    · subst a
      exact fun δ hδ => edgeCritical_strip_actual_noescape s (HT (s-1)) δ hδ
    · exact fun δ hδ => edge_strip_actual_noescape a s hh (HT s) δ hδ
  obtain ⟨U,hU,V,hV,hNo⟩ := hT (ε/8) (by positivity)
  let μ := edgeExpMarks a hpa
  letI : IsProbabilityMeasure μ := edgeExpMarks_prob a hpa
  have hRef := edgeAiryReference_boxes_tendsto ν (edgeAiryReference Ai) F₂ D a s t₀ q hpa
  rw [edgeAiryReference_top_joint ν (edgeAiryReference Ai) F₂ D a s t₀ q hpa hst hq,ht₀] at hRef
  obtain ⟨m,hm⟩ := exists_nat_ge (max U (V-s))
  have he := (Metric.tendsto_nhds.mp hRef (ε/8) (by positivity)).and (eventually_ge_atTop m)
  obtain ⟨k,hk,hklarge⟩ := he.exists
  have hMK : (m:ℝ) ≤ (k:ℝ) := by exact_mod_cast hklarge
  have hUk : U ≤ (k:ℝ) := (le_max_left _ _).trans (hm.trans hMK)
  have hVk : V ≤ s+(k:ℝ) := by linarith [(le_max_right U (V-s)).trans (hm.trans hMK)]
  have hsub : edgeStrip s \ edgeStripWindow s k (s+k) ⊆ edgeStrip s \ edgeStripWindow s U V := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,fun hb => hx' ⟨⟨hb.1.1,hb.1.2.trans hUk⟩,⟨hb.2.1,hb.2.2.trans hVk⟩⟩⟩
  have hbox := edge_compact_selected_mark_limit P (edgeAiryReference Ai) H hcut
    a s k (s+(k:ℝ)) t₀ q ha (ν.prod μ) (edgeAiryMarksPoints D s)
    (edgeAiryMarked_reference_box ν (edgeAiryReference Ai) F₂ D H.continuousKernel a s k (s+(k:ℝ)) hpa)
  have hMax := edgeActual_ginibre_max_tracy_widom_all P Ai F₂ H hcut hScalar a (Real.sqrt 2*s) ha HT
  have hMaxR := (Complex.continuous_re.tendsto _).comp hMax
  have hMaxR' : Tendsto (fun n => (edgeActualMaxCDF n a (Real.sqrt 2*s)).re) atTop (𝓝 (F₂ (Real.sqrt 2*s))) := by
    simpa only [Function.comp_def,Complex.ofReal_re] using hMaxR
  filter_upwards [hNo,Metric.tendsto_nhds.mp hbox (ε/8) (by positivity),
    hMaxR'.eventually (Iio_mem_nhds (show F₂ (Real.sqrt 2*s) < ε/8 from hs))] with n hn hnb hnm
  have hme (U V : ℝ) : MeasurableSet (edgeStrip s \ edgeStripWindow s U V) :=
    (measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)
  have hE := (edgeExistsPoint_mono n a _ _ (hme k (s+k)) (hme U V) hsub).trans hn
  let x := (edgeChartProbability n a).real
      {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) univ t₀ q}
  let y := (edgeChartProbability n a).real
      {x | edgeGoodTopWithin (Set.range (edgeChartPoint n x)) (edgeStripWindow s k (s+k)) t₀ q}
  let z := (ν.prod μ).real {x | edgeGoodTopWithin (edgeAiryMarksPoints D s x)
        (edgeStripWindow s k (s+k)) t₀ q}
  let w := (F₂ t-F₂ (Real.sqrt 2*s))*G
  let r := F₂ t*G
  have hxy : dist x y ≤ ε/4 := by
    rw [dist_comm,Real.dist_eq]
    have h := edgeActual_joint_clip_error n a s k (s+k) t₀ q
    change |y-x| ≤ _ at h
    linarith
  have hyz : dist y z < ε/8 := hnb
  have hzw : dist z w < ε/8 := hk
  have hwr : dist w r ≤ ε/8 := by
    rw [Real.dist_eq,show w-r = -(F₂ (Real.sqrt 2*s)*G) by unfold w r; ring,abs_neg,
      abs_of_nonneg (mul_nonneg (hCDF _) hG.1)]
    exact (mul_le_of_le_one_right (hCDF _) hG.2).trans hs.le
  rw [edgeActualMaxMarkCDF_chart,Complex.ofReal_re]
  change dist x r < ε
  have ht1 := dist_triangle x y r
  have ht2 := dist_triangle y z r
  have ht3 := dist_triangle z w r
  linarith

#print axioms edgeActual_ginibre_joint_max_mark
end
end GinibreWall
