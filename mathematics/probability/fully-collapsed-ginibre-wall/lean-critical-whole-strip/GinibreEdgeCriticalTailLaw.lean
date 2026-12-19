import GinibreEdgeCriticalTailNoEscape
import GinibreEdgeCriticalLaplace
import GinibreEdgeStripLaplace

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 4700000

theorem edgeCritical_originalChart_expected_count(n : ℕ) (a : ℝ)
    (h : ℝ × ℝ → ℂ) (hm : Measurable h) (hb : ∀ x, ‖h x‖ ≤ 1) :
    edgeOriginalChartExpectation n a (fun x => ∑ i, h (x i)) =
      ∫ x : ℝ × ℝ, h x * edgePhysicalK n a x x ∂bulkHalfPlane := by
  unfold edgeOriginalChartExpectation
  change bulkOriginalChartExpectation n (Real.sqrt 2) a (fun x => ∑ i, (h ∘ edgeChartEquiv n) (x i)) = _
  rw [bulkOriginalChart_expected_count n _ a _ (hm.comp (edgeChartEquiv n).measurable) (fun _ => hb _)]
  let E := edgeChartEquiv n
  let F (x : ℝ × ℝ) : ℂ := h x * bulkPhysicalK n (Real.sqrt 2) a (E.symm x) (E.symm x)
  have hF (x : ℝ × ℝ) : (h ∘ E) x * bulkPhysicalK n (Real.sqrt 2) a x x = F (E x) := by
    unfold F
    rw [E.symm_apply_apply]
    rfl
  change (∫ x, (h ∘ E) x * bulkPhysicalK n (Real.sqrt 2) a x x ∂bulkHalfPlane) = _
  simp_rw [hF]
  rw [← integral_map_equiv E,show Measure.map E bulkHalfPlane = _ from edgeChart_map n, integral_smul_measure,
    ENNReal.toReal_ofReal (edgeScale_pos n).le, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold F edgePhysicalK bulkPhysicalK
  rw [edgeCritical_kernel_actual_scaled n a _ _ _ _,Complex.real_smul]
  change _ * (h x * bulkKernelFinite n (Real.sqrt 2) a x.1 (edgeScale n*x.2) x.1 (edgeScale n*x.2)) =
    h x * (_ * _)
  ring

lemma edgeCritical_kernel_diag_nonneg(n : ℕ) (a : ℝ) (z : ℝ × ℝ) :
    0 ≤ (edgePhysicalK n a z z).re := by
  unfold edgePhysicalK
  rw [edgeCritical_kernel_actual_scaled n a _ _ _ _,bulkKernelFinite_pairing,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (edgeScale_pos n).le ((bulkKernelPairing n (Real.sqrt 2) a).diagonal_nonneg _)

theorem edgeCritical_actual_markov_tail(n : ℕ) (a : ℝ)
    (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    ENNReal.ofReal (edgeExistsPoint n a A) ≤ edgeDiagMeasure n a A := by
  let M := edgeChartProductEquiv n (n+1)
  let Y := {x : Fin (n+1) → ℝ × ℝ | ∃ i, x i ∈ A}
  let F := Y.indicator (fun _ => (1:ℝ))
  let g := A.indicator (fun _ => (1:ℝ))
  let G : (Fin (n+1) → ℝ × ℝ) → ℝ := fun x => ∑ i, g (x i)
  have hg : Measurable g := measurable_const.indicator hA
  have hY : MeasurableSet Y := by
    have hy : Y = ⋃ i : Fin (n+1), (fun x : Fin (n+1) → ℝ × ℝ => x i) ⁻¹' A := by
      ext; simp [Y]
    rw [hy]
    exact MeasurableSet.iUnion (fun i => measurable_pi_apply i hA)
  have hp (z : ℝ × ℝ) : 0 ≤ g z := by unfold g; by_cases h : z ∈ A <;> simp [h]
  have h1 (z : ℝ × ℝ) : g z ≤ 1 := by unfold g; by_cases h : z ∈ A <;> simp [h]
  have habF (x : Fin (n+1) → ℝ × ℝ) : |F x| ≤ 1 := by unfold F; by_cases h : x ∈ Y <;> simp [h]
  have habG (x : Fin (n+1) → ℝ × ℝ) : |G x| ≤ (n+1:ℕ) := by
    have hpG : 0 ≤ G x := Finset.sum_nonneg (fun i _ => hp (x i))
    rw [abs_of_nonneg hpG]
    exact (Finset.sum_le_sum (fun i _ => h1 (x i))).trans_eq (by simp)
  have hFG (x : Fin (n+1) → ℝ × ℝ) : F x ≤ G x := by
    by_cases hxy : x ∈ Y
    · have hFx : F x = 1 := Set.indicator_of_mem hxy _
      obtain ⟨i,hi⟩ := hxy
      have hs : g (x i) ≤ G x := Finset.single_le_sum (fun j _ => hp (x j)) (Finset.mem_univ i)
      rw [hFx]; simpa [g,hi] using hs
    · rw [show F x = 0 by simp [F,hxy]]
      exact Finset.sum_nonneg (fun i _ => hp (x i))
  have hGm : Measurable G := Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))
  have hmono := bulkOriginalChartExpectation_mono n (Real.sqrt 2) a (F ∘ M) (G ∘ M)
    ((measurable_const.indicator hY).comp M.measurable) (hGm.comp M.measurable)
    1 (n+1:ℕ) (fun x => habF _) (fun x => habG _) (fun x => hFG _)
  let h : ℝ × ℝ → ℂ := A.indicator (fun _ => 1)
  have hb (z : ℝ × ℝ) : ‖h z‖ ≤ 1 := by unfold h; by_cases z ∈ A <;> simp [*]
  have hcount := edgeCritical_originalChart_expected_count n a h (measurable_const.indicator hA) hb
  have hE (x : Fin (n+1) → ℝ × ℝ) : ((G x:ℝ):ℂ) = ∑ i,h (x i) := by
    unfold G
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold g h
    by_cases hi : x i ∈ A <;> simp [hi]
  have hF (x : Fin (n+1) → ℝ × ℝ) : ((F x:ℝ):ℂ) = Y.indicator (fun _ => (1:ℂ)) x := by
    unfold F
    by_cases hi : x ∈ Y <;> simp [hi]
  have hineq : edgeExistsPoint n a A ≤ (∫ x, h x * edgePhysicalK n a x x ∂bulkHalfPlane).re := by
    unfold edgeOriginalChartExpectation at hcount
    rw [← hcount]
    simp_rw [← hE]
    simpa [edgeExistsPoint,edgeOriginalChartExpectation,Function.comp_def,Y,hF,M] using hmono
  refine (ENNReal.ofReal_le_ofReal hineq).trans ?_
  have hEq (x : ℝ × ℝ) :
      h x * edgePhysicalK n a x x = A.indicator (fun y => edgePhysicalK n a y y) x := by
    unfold h
    by_cases hi : x ∈ A <;> simp [hi]
  simp_rw [hEq]
  rw [integral_indicator hA]
  refine (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans ?_
  unfold edgeDiagMeasure
  rw [withDensity_apply _ hA]
  rw [ofReal_norm]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
  apply lintegral_congr
  intro x
  have hR : edgePhysicalK n a x x = ((edgePhysicalK n a x x).re : ℂ) := by
    unfold edgePhysicalK
    rw [edgeCritical_kernel_actual_scaled n a _ _ _ _,bulkKernelFinite_pairing]
    have hh := (bulkKernelPairing n (Real.sqrt 2) a).diagonal_real
      (bulkWeightedEval n (Real.sqrt 2) a x.1 (edgeScale n*x.2))
    conv_lhs => rw [hh]
    rw [Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.ofReal_mul]
  conv_lhs => rw [hR]
  rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (edgeCritical_kernel_diag_nonneg n a x)]

theorem edgeCritical_strip_actual_noescape(s : ℝ) (H : EdgeHermiteStripInput (s-1))
    (ε : ℝ) (he : 0 < ε) :
    ∃ U ≥ 0, ∃ V ≥ s, ∀ᶠ n in (atTop : Filter ℕ),
      edgeExistsPoint n (Real.sqrt 2) (edgeStrip s \ edgeStripWindow s U V) ≤ ε := by
  obtain ⟨U,hU,V,hV,h⟩ := edgeCritical_diag_noescape s ε he H
  refine ⟨U,hU,V,hV,?_⟩
  have hs : MeasurableSet (edgeStrip s \ edgeStripWindow s U V) :=
    (measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)
  filter_upwards [h] with n hn
  have h := (edgeCritical_actual_markov_tail n (Real.sqrt 2) _ hs).trans hn
  exact (ENNReal.ofReal_le_ofReal_iff he.le).mp h

private theorem critical_strip_limits_of_box_limits{Y : Type*} [PseudoMetricSpace Y] [CompleteSpace Y]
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

theorem edgeCritical_actual_ginibre_marked_Airy_strip_Laplace(P : BulkEnd) (Ai : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai)) (hcut : EdgeCriticalDenseness P) (s : ℝ)
    (HT : EdgeHermiteStripInput (s-1))
    (f : ℝ × ℝ → ℝ) (hm : Measurable f) (hpos : ∀ x, 0 ≤ f x)
    (hsupp : ∀ x ∉ edgeStrip s, f x = 0) :
    ∃ z : ℂ, Tendsto (fun n => edgeActualMicroscopicLaplace n (Real.sqrt 2) f) atTop (𝓝 z) ∧
      Tendsto (fun m : ℕ => bulkFredholmSeries
        (bulkHalfPlane.restrict (edgeStripWindow s m (s+m)))
        (bulkPhysicalLaplaceWeight ((edgeStripWindow s m (s+m)).indicator f))
        (fun x y => edgeMarkedKernel (edgeAiryReference Ai) (Real.sqrt 2) x.1 x.2 y.1 y.2))
        atTop (𝓝 z) := by
  let W (m : ℕ) := edgeStripWindow s (m:ℝ) (s+(m:ℝ))
  let D (m : ℕ) := edgeStrip s \ W m
  let fw (m : ℕ) := (W m).indicator f
  let B := fun m : ℕ => bulkFredholmSeries (bulkHalfPlane.restrict (W m))
        (bulkPhysicalLaplaceWeight (fw m)) (fun x y => edgeMarkedKernel (edgeAiryReference Ai) (Real.sqrt 2) x.1 x.2 y.1 y.2)
  have hW (m : ℕ) : MeasurableSet (W m) := measurableSet_Icc.prod measurableSet_Icc
  have hD (m : ℕ) : MeasurableSet (D m) := (measurableSet_Ici.prod measurableSet_Ici).diff (hW m)
  change ∃ z : ℂ, Tendsto (fun n => edgeActualMicroscopicLaplace n (Real.sqrt 2) f) atTop (𝓝 z) ∧
      Tendsto B atTop (𝓝 z)
  apply critical_strip_limits_of_box_limits (g := fun m n => edgeActualMicroscopicLaplace n (Real.sqrt 2) (fw m))
  · intro m
    have hfin : bulkHalfPlane (W m) < ∞ := by
      unfold bulkHalfPlane W edgeStripWindow
      rw [Measure.prod_prod]
      have hle : (volume : Measure ℝ).restrict (Ioi 0) ≤ volume := Measure.restrict_le_self
      exact ENNReal.mul_lt_top
        ((hle _).trans_lt (by simp [Real.volume_Icc]))
        (by simp [Real.volume_Icc])
    exact edgeCritical_actual_ginibre_marked_Airy_compact_Laplace P Ai H hcut m (Icc s (s+m))
      isCompact_Icc (fw m) (hm.indicator (hW m))
      (fun x => by unfold fw; by_cases x ∈ W m <;> simp [*,hpos])
      (W m) (hW m) hfin
      (fun x hx => by
        have hx' : x.1 ∈ Icc 0 (m:ℝ) ∧ x.2 ∈ Icc s (s+m) := hx
        exact ⟨by rw [abs_of_nonneg hx'.1.1]; exact hx'.1.2, hx'.2⟩)
      (fun x hx => Set.indicator_of_notMem hx _)
  · intro ε hε
    obtain ⟨U,hU,V,hV,hN⟩ := edgeCritical_strip_actual_noescape s HT ε hε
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
    exact (edgeActual_strip_clip_distance n (Real.sqrt 2) s j (s+j) f hm hpos hsupp).trans
      ((edgeExistsPoint_mono n (Real.sqrt 2) _ _ (hD j)
        ((measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)) hsub).trans hn)

#print axioms edgeCritical_strip_actual_noescape
#print axioms edgeCritical_actual_ginibre_marked_Airy_strip_Laplace
end
end GinibreWall
