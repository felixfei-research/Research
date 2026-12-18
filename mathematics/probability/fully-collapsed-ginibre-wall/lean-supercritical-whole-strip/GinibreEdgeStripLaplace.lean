import GinibreEdgeStripApproximation

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 2200000

/-- The exact finite chart expectation has total mass one. -/
theorem edgeOriginalChart_normalized (n : ℕ) (a : ℝ) :
    edgeOriginalChartExpectation n a (fun _ => (1:ℂ)) = 1 := by
  unfold edgeOriginalChartExpectation
  rw [bulkOriginalChartExpectation_det]
  simp only [Function.comp_def,one_mul,bulk_actual_density_total]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1))

lemma edgeExistsPoint_mono (n : ℕ) (a : ℝ) (A B : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) :
    edgeExistsPoint n a A ≤ edgeExistsPoint n a B := by
  let M := edgeChartProductEquiv n (n+1)
  let has (D : Set (ℝ × ℝ)) := {x : Fin (n+1) → ℝ × ℝ | ∃ i, x i ∈ D}
  let F (D : Set (ℝ × ℝ)) (x : Fin (n+1) → ℝ × ℝ) := (has D).indicator (fun _ => (1:ℝ)) x
  have hF (D : Set (ℝ × ℝ)) (hD : MeasurableSet D) : Measurable (F D) := by
    apply measurable_const.indicator
    have he : has D = ⋃ i : Fin (n+1), (fun x : Fin (n+1) → ℝ × ℝ => x i) ⁻¹' D := by
      ext; simp [has]
    rw [he]
    exact MeasurableSet.iUnion (fun i => measurable_pi_apply i hD)
  have hBnd (D : Set (ℝ × ℝ)) (x : Fin (n+1) → ℝ × ℝ) : |F D x| ≤ 1 := by
    unfold F
    by_cases x ∈ has D <;> simp [*]
  have hFG (x : Fin (n+1) → ℝ × ℝ) : F A x ≤ F B x := by
    unfold F
    have hinc : has A ⊆ has B := fun _ ⟨i,hi⟩ => ⟨i,hAB hi⟩
    by_cases h : x ∈ has A
    · simp [h,hinc h]
    · by_cases hh : x ∈ has B <;> simp [h,hh]
  have h1 (D : Set (ℝ × ℝ)) (x : Fin (n+1) → ℝ × ℝ) :
      (F D x:ℂ) = (has D).indicator (fun _ => (1:ℂ)) x := by
    unfold F
    by_cases x ∈ has D <;> simp [*]
  have h := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a (F A ∘ M) (F B ∘ M)
    ((hF A hA).comp M.measurable) ((hF B hB).comp M.measurable)
    1 1 (fun x => hBnd A _) (fun x => hBnd B _) (fun x => hFG _)
  simpa [edgeExistsPoint,edgeOriginalChartExpectation,M,has,Function.comp_def,h1] using h

private theorem strip_limits_of_box_limits {Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y]
    (f : ℕ → Y) (g : ℕ → ℕ → Y) (b : ℕ → Y)
    (hbox : ∀ m, Tendsto (g m) atTop (𝓝 (b m)))
    (hclose : ∀ ε > (0:ℝ), ∀ᶠ m in (atTop : Filter ℕ), ∀ᶠ n in (atTop : Filter ℕ),
      dist (g m n) (f n) ≤ ε) :
    ∃ z, Tendsto f atTop (𝓝 z) ∧ Tendsto b atTop (𝓝 z) := by
  have hc : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨m,hm⟩ := (hclose (ε/4) (by positivity)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp hm
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp (hbox m) (ε/4) (by positivity)
    refine ⟨max N M,fun i hi j hj => ?_⟩
    have h1 : dist (f i) (g m i) ≤ ε/4 := (dist_comm _ _).trans_le (hN i (le_trans (le_max_left _ _) hi))
    have h2 : dist (g m i) (b m) < ε/4 := hM i (le_trans (le_max_right _ _) hi)
    have h3 : dist (b m) (g m j) < ε/4 := (dist_comm _ _).trans_lt (hM j (le_trans (le_max_right _ _) hj))
    have h4 : dist (g m j) (f j) ≤ ε/4 := hN j (le_trans (le_max_left _ _) hj)
    linarith [dist_triangle (f i) (g m i) (f j),dist_triangle (g m i) (b m) (f j),
      dist_triangle (b m) (g m j) (f j)]
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,hz,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [hclose (ε/2) (by positivity)] with m hm
  have hh : dist (b m) z ≤ ε/2 := le_of_tendsto ((hbox m).dist hz) hm
  linarith

theorem edge_actual_ginibre_marked_Airy_strip_Laplace (P : BulkEnd) (Ai : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (a s : ℝ) (ha : Real.sqrt 2 < a)
    (HT : EdgeHermiteStripInput s)
    (f : ℝ × ℝ → ℝ) (hm : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (hsupp : ∀ x ∉ edgeStrip s, f x = 0) :
    ∃ z : ℂ, Tendsto (fun n => edgeActualMicroscopicLaplace n a f) atTop (𝓝 z) ∧
      Tendsto (fun m : ℕ => bulkFredholmSeries
        (bulkHalfPlane.restrict (edgeStripWindow s m (s+m)))
        (bulkPhysicalLaplaceWeight ((edgeStripWindow s m (s+m)).indicator f))
        (fun x y => edgeMarkedKernel (edgeAiryReference Ai) a x.1 x.2 y.1 y.2))
        atTop (𝓝 z) := by
  let W (m : ℕ) := edgeStripWindow s (m:ℝ) (s+(m:ℝ))
  let D (m : ℕ) := edgeStrip s \ W m
  let fw (m : ℕ) := (W m).indicator f
  let B := fun m : ℕ => bulkFredholmSeries (bulkHalfPlane.restrict (W m))
        (bulkPhysicalLaplaceWeight (fw m)) (fun x y => edgeMarkedKernel (edgeAiryReference Ai) a x.1 x.2 y.1 y.2)
  have hW (m : ℕ) : MeasurableSet (W m) := measurableSet_Icc.prod measurableSet_Icc
  have hD (m : ℕ) : MeasurableSet (D m) := (measurableSet_Ici.prod measurableSet_Ici).diff (hW m)
  change ∃ z : ℂ, Tendsto (fun n => edgeActualMicroscopicLaplace n a f) atTop (𝓝 z) ∧
      Tendsto B atTop (𝓝 z)
  apply strip_limits_of_box_limits (g := fun m n => edgeActualMicroscopicLaplace n a (fw m))
  · intro m
    have hfin : bulkHalfPlane (W m) < ∞ := by
      unfold bulkHalfPlane W edgeStripWindow
      rw [Measure.prod_prod]
      have hle : (volume : Measure ℝ).restrict (Ioi 0) ≤ volume := Measure.restrict_le_self
      exact ENNReal.mul_lt_top
        ((hle _).trans_lt (by simp [Real.volume_Icc]))
        (by simp [Real.volume_Icc])
    exact edge_actual_ginibre_marked_Airy_compact_Laplace P Ai H a m ha (Icc s (s+m))
      isCompact_Icc (fw m) (hm.indicator (hW m))
      (fun x => by unfold fw; by_cases x ∈ W m <;> simp [*,hpos])
      (W m) (hW m) hfin
      (fun x hx => by
        have hx' : x.1 ∈ Icc 0 (m:ℝ) ∧ x.2 ∈ Icc s (s+m) := hx
        exact ⟨by rw [abs_of_nonneg hx'.1.1]; exact hx'.1.2, hx'.2⟩)
      (fun x hx => Set.indicator_of_notMem hx _)
  · intro ε hε
    obtain ⟨U,hU,V,hV,hN⟩ := edge_strip_actual_noescape a s ha HT ε hε
    obtain ⟨m,hmN⟩ := exists_nat_ge (max U (V-s))
    filter_upwards [eventually_ge_atTop m] with j hj
    have hJM : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
    have hUW : U ≤ (j:ℝ) := (le_max_left _ _).trans (hmN.trans hJM)
    have hVW : V ≤ s+(j:ℝ) := by linarith [(le_max_right U (V-s)).trans (hmN.trans hJM)]
    have hsub : D j ⊆ edgeStrip s \ edgeStripWindow s U V := by
      rintro x ⟨hx,hn⟩
      refine ⟨hx,fun hw => hn ?_⟩
      exact ⟨⟨hw.1.1,hw.1.2.trans hUW⟩,⟨hw.2.1,hw.2.2.trans hVW⟩⟩
    filter_upwards [hN] with n hn
    rw [dist_eq_norm]
    exact (edgeActual_strip_clip_distance n a s j (s+j) f hm hpos hsupp).trans
      ((edgeExistsPoint_mono n a _ _ (hD j)
        ((measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)) hsub).trans hn)

#print axioms edge_actual_ginibre_marked_Airy_strip_Laplace
end
end GinibreWall
