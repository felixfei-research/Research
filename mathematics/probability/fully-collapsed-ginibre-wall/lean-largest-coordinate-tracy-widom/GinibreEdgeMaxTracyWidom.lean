import GinibreEdgeMaxFubini

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 4500000

/-- Classical unmarked Airy Fredholm box generating functions in the edge coordinate
v=x/√2, with a scalar thinning tending to one. No wall law is an input. -/
def ClassicalUnmarkedAiryFredholmCDF (Ai : ℝ → ℝ) (F₂ : ℝ → ℝ) : Prop :=
  ∀ (s : ℝ) (r : ℕ → ℝ), (∀ m, 0 ≤ r m ∧ r m ≤ 1) → Tendsto r atTop (𝓝 1) →
    Tendsto (fun m : ℕ => edgeUnmarkedVoidSeries
      (volume.restrict (Ioc s (s+m))) (r m:ℂ) (edgeAiryReference Ai))
      atTop (𝓝 ((F₂ (Real.sqrt 2*s):ℝ):ℂ))

/-- The finite conditional CDF of the largest tangential coordinate at the
GUE scale √2 N^(2/3). The integral uses the original n+1 complex points. -/
def edgeActualMaxCDF (n : ℕ) (a t : ℝ) : ℂ :=
  (∫ z : Fin (n+1) → ℂ,
    ({z : Fin (n+1) → ℂ | ∀ i, Real.sqrt 2*edgeDen n*((z i).im-Real.sqrt 2) ≤ t}.indicator
      (fun _ => (1:ℂ)) z) * ((dens (bulkN n) z:ℝ):ℂ) ∂bulkWallProductMeasure n a) /
    (∫ z : Fin (n+1) → ℂ, ((dens (bulkN n) z:ℝ):ℂ) ∂bulkWallProductMeasure n a)

lemma edgeActualMaxCDF_void (n : ℕ) (a s : ℝ) :
    edgeActualMaxCDF n a (Real.sqrt 2*s) =
      edgeNoPoint n a (Ici (0:ℝ) ×ˢ Ioi s) := by
  rw [←edgeOfficial_void_eq]
  unfold edgeActualMaxCDF edgeOfficialLaplace bulkOfficialConditionedLaPlace
  congr 1
  apply integral_congr_ae
  have ha : ∀ᵐ z ∂bulkWallProductMeasure n a, ∀ i, a ≤ (z i).re := by
    have hS : MeasurableSet {x : ℂ | a ≤ x.re} :=
      measurableSet_le measurable_const Complex.continuous_re.measurable
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n+1) =>
      (volume : Measure ℂ).restrict {x | a ≤ x.re}) i).ae (ae_restrict_mem hS)
  filter_upwards [ha] with z hz
  congr 1
  simp_rw [Function.comp_def,edge_actual_physical_coordinates]
  let T := {z : Fin (n+1) → ℂ | ∀ i, Real.sqrt 2*edgeDen n*((z i).im-Real.sqrt 2) ≤ Real.sqrt 2*s}
  let S := Ici (0:ℝ) ×ˢ Ioi s
  change T.indicator (fun _ => (1:ℂ)) z =
    ∏ i, (1+edgeVoidWeight S (bulkN n*((z i).re-a),edgeDen n*((z i).im-Real.sqrt 2)))
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h0 (i : Fin (n+1)) : 0 ≤ bulkN n * ((z i).re-a) :=
    mul_nonneg (bulkN_pos n).le (sub_nonneg.mpr (hz i))
  have he (i : Fin (n+1)) : (bulkN n*((z i).re-a),edgeDen n*((z i).im-Real.sqrt 2)) ∉ S ↔
      Real.sqrt 2*edgeDen n*((z i).im-Real.sqrt 2) ≤ Real.sqrt 2*s := by
    change ¬ (0 ≤ bulkN n*((z i).re-a) ∧ s < edgeDen n*((z i).im-Real.sqrt 2)) ↔ _
    rw [and_iff_right (h0 i),not_lt, mul_assoc,mul_le_mul_iff_right₀ hs2]
  by_cases h : z ∈ T
  · rw [Set.indicator_of_mem h]
    symm
    apply Finset.prod_eq_one
    intro i _
    simp [edgeVoidWeight,(he i).2 (h i)]
  · rw [Set.indicator_of_notMem h]
    symm
    have ht : ∃ i, (bulkN n*((z i).re-a),edgeDen n*((z i).im-Real.sqrt 2)) ∈ S := by
      by_contra hn
      push_neg at hn
      exact h (fun i => (he i).1 (hn i))
    obtain ⟨i,hi⟩ := ht
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [edgeVoidWeight,hi])

def EdgeActualStripTight (a s : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ U ≥ 0, ∃ V ≥ s, ∀ᶠ n in (atTop : Filter ℕ),
      edgeExistsPoint n a (edgeStrip s \ edgeStripWindow s U V) ≤ ε

theorem edgeActual_ginibre_max_tracy_widom (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai))
    (hcut : EdgeCriticalDenseness P) (hTW : ClassicalUnmarkedAiryFredholmCDF Ai F₂)
    (a s : ℝ) (ha : Real.sqrt 2 ≤ a) (htight : EdgeActualStripTight a s) :
    Tendsto (fun n => edgeActualMaxCDF n a (Real.sqrt 2*s))
      atTop (𝓝 (F₂ (Real.sqrt 2*s):ℂ)) := by
  let S := Ici (0:ℝ) ×ˢ Ioi s
  let W (m : ℕ) := edgeStripWindow s m (s+m)
  let B (m : ℕ) := Icc (0:ℝ) m ×ˢ Ioc s (s+m)
  let r (m : ℕ) := 1-Real.exp (-2*a*m)
  let f (m n : ℕ) := edgeNoPoint n a (B m)
  let q (m : ℕ) := edgeUnmarkedVoidSeries (volume.restrict (Ioc s (s+m))) (r m:ℂ) (edgeAiryReference Ai)
  have hpa : 0 < a := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).trans_le ha
  have hS : MeasurableSet S := measurableSet_Ici.prod measurableSet_Ioi
  have hW (m : ℕ) : MeasurableSet (W m) := measurableSet_Icc.prod measurableSet_Icc
  have hB (m : ℕ) : MeasurableSet (B m) := measurableSet_Icc.prod measurableSet_Ioc
  have hbox (m : ℕ) : S ∩ W m = B m := by
    ext x
    constructor
    · intro h; exact ⟨h.2.1,⟨h.1.2,h.2.2.2⟩⟩
    · intro h; exact ⟨⟨h.1.1,h.2.1⟩,⟨h.1,⟨h.2.1.le,h.2.2⟩⟩⟩
  have hnorm (m : ℕ) (x : ℝ × ℝ) : ‖edgeVoidWeight (B m) x‖ ≤ 1 :=
    edgeVoidWeight_bound _ x
  have hQ (m : ℕ) : Tendsto (f m) atTop (𝓝 (q m)) := by
    have hfin : bulkHalfPlane (B m) < ∞ := by
      unfold B bulkHalfPlane
      rw [Measure.prod_prod]
      have hle : (volume : Measure ℝ).restrict (Ioi 0) ≤ volume := Measure.restrict_le_self
      exact ENNReal.mul_lt_top ((hle _).trans_lt (by simp [Real.volume_Icc])) (by simp [Real.volume_Ioc])
    have hcoord (x : ℝ × ℝ) (hx : x ∈ B m) :
      |x.1| ≤ (m:ℝ) ∧ x.2 ∈ Icc s (s+m) :=
      ⟨by rw [abs_of_nonneg hx.1.1]; exact hx.1.2,⟨hx.2.1.le,hx.2.2⟩⟩
    have hsup (x : ℝ × ℝ) (hx : x ∉ B m) : edgeVoidWeight (B m) x = 0 :=
      Set.indicator_of_notMem hx _
    have he := edge_marked_void_box (edgeAiryReference Ai) a m s (s+m) hpa (by positivity)
    change bulkFredholmSeries (bulkHalfPlane.restrict (B m)) (edgeVoidWeight (B m))
      (fun x y => edgeMarkedKernel (edgeAiryReference Ai) a x.1 x.2 y.1 y.2) = q m at he
    rcases ha.eq_or_lt with hc | hs
    · subst a
      have h := edgeCritical_actual_compact_Laplace P (edgeAiryReference Ai) H hcut m _ isCompact_Icc
        (edgeVoidWeight (B m)) (edgeVoidWeight_measurable _ (hB m)) (hnorm m)
        (B m) (hB m) hfin hcoord hsup
      simpa only [edgeOfficial_void_eq,he,f] using h
    · have h := edge_actual_compact_Laplace P (edgeAiryReference Ai) H a m hs _ isCompact_Icc
        (edgeVoidWeight (B m)) (edgeVoidWeight_measurable _ (hB m)) (hnorm m)
        (B m) (hB m) hfin hcoord hsup
      simpa only [edgeOfficial_void_eq,he,f] using h
  have hr (m : ℕ) : 0 ≤ r m ∧ r m ≤ 1 := by
    unfold r
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hpa.le,Nat.cast_nonneg (α:=ℝ) m])),
      sub_le_self _ (Real.exp_pos _).le⟩
  have hR : Tendsto r atTop (𝓝 1) := by
    have hna : 0 < 2*a := by positivity
    have hL : Tendsto (fun m : ℕ => -2*a*(m:ℝ)) atTop atBot := by
      have hh : Tendsto (fun m : ℕ => (2*a)*(m:ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hna
      simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp hh
    simpa [r,neg_mul] using (Real.tendsto_exp_atBot.comp hL).const_sub 1
  have hq : Tendsto q atTop (𝓝 (F₂ (Real.sqrt 2*s):ℂ)) := hTW s r hr hR
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U,hU,V,hV,hT⟩ := htight (ε/3) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_ge (max U (V-s))
  have hlarge := (Metric.tendsto_nhds.mp hq (ε/3) (by positivity)).and (eventually_ge_atTop m)
  obtain ⟨j,hj,hj'⟩ := hlarge.exists
  have hMJ : (m:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj'
  have hUW : U ≤ (j:ℝ) := (le_max_left _ _).trans (hm.trans hMJ)
  have hVW : V ≤ s+(j:ℝ) := by linarith [(le_max_right U (V-s)).trans (hm.trans hMJ)]
  have hsub : S \ W j ⊆ edgeStrip s \ edgeStripWindow s U V := by
    rintro x ⟨hx,hn⟩
    exact ⟨⟨hx.1,(show x.2 ∈ Ici s from le_of_lt (show s < x.2 from hx.2))⟩,fun hw => hn ⟨⟨hw.1.1,hw.1.2.trans hUW⟩,⟨hw.2.1,hw.2.2.trans hVW⟩⟩⟩
  filter_upwards [hT,Metric.tendsto_nhds.mp (hQ j) (ε/3) (by positivity)] with n hn hnq
  rw [edgeActualMaxCDF_void]
  have hnear := edgeNoPoint_clip n a S (W j) hS (hW j)
  rw [hbox] at hnear
  have he := (edgeExistsPoint_mono n a _ _ (hS.diff (hW j))
    ((measurableSet_Ici.prod measurableSet_Ici).diff (measurableSet_Icc.prod measurableSet_Icc)) hsub).trans hn
  have hin : dist (edgeNoPoint n a S) (f j n) ≤ ε/3 := by
    rw [dist_comm,dist_eq_norm]
    exact hnear.trans he
  have hdist := dist_triangle (edgeNoPoint n a S) (f j n) ((F₂ (Real.sqrt 2*s):ℝ):ℂ)
  have hdist' := dist_triangle (f j n) (q j) ((F₂ (Real.sqrt 2*s):ℝ):ℂ)
  exact lt_of_le_of_lt hdist (by linarith)

theorem edgeActual_ginibre_max_tracy_widom_all (P : BulkEnd) (Ai F₂ : ℝ → ℝ)
    (H : EdgeHermiteInput P (edgeAiryReference Ai))
    (hcut : EdgeCriticalDenseness P) (hTW : ClassicalUnmarkedAiryFredholmCDF Ai F₂)
    (a t : ℝ) (ha : Real.sqrt 2 ≤ a) (HT : ∀ s, EdgeHermiteStripInput s) :
    Tendsto (fun n => edgeActualMaxCDF n a t) atTop (𝓝 (F₂ t:ℂ)) := by
  let s := t/Real.sqrt 2
  have hst : Real.sqrt 2*s = t := by
    unfold s
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne']
  have he : EdgeActualStripTight a s := by
    rcases ha.eq_or_lt with hc | hs
    · subst a
      exact fun ε hε => edgeCritical_strip_actual_noescape s (HT (s-1)) ε hε
    · exact fun ε hε => edge_strip_actual_noescape a s hs (HT s) ε hε
  simpa only [hst] using edgeActual_ginibre_max_tracy_widom P Ai F₂ H hcut hTW a s ha he

#print axioms edgeActual_ginibre_max_tracy_widom_all
end
end GinibreWall
