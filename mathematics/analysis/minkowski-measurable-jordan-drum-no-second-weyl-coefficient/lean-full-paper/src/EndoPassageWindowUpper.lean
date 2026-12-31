import EndoLocalPhysicalSpectrum
import EndoTileData
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_vertical_ae_interior (e : ℝ) :
    ∀ᵐ z ∂endoBoundaryVertical 1 e,z.2∈Ioo (0:ℝ) 1 := by
  unfold endoBoundaryVertical
  rw [ae_map_iff (f:=fun y : ℝ => (e,y)) (μ:=volume.restrict (Icc (0:ℝ) 1))
    (p:=fun z : ℝ×ℝ=>z.2∈Ioo (0:ℝ) 1) (by fun_prop) (measurable_snd measurableSet_Ioo)]
  have HA : ∀ᵐ x ∂(volume : Measure ℝ), x≠0 := by rw [ae_iff]; simpa only [not_not] using (measure_singleton (μ:=(volume : Measure ℝ)) 0)
  have HB : ∀ᵐ x ∂(volume : Measure ℝ), x≠1 := by rw [ae_iff]; simpa only [not_not] using (measure_singleton (μ:=(volume : Measure ℝ)) 1)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (s:=Icc 0 1) HA,
    ae_restrict_of_ae (s:=Icc 0 1) HB] with x hx h0 h1
  exact ⟨lt_of_le_of_ne hx.1 h0.symm,lt_of_le_of_ne hx.2 h1⟩

theorem endo_horizontal_ae_interior (e : ℝ) :
    ∀ᵐ z ∂endoBoundaryHorizontal 1 e,z.1∈Ioo (0:ℝ) 1 := by
  unfold endoBoundaryHorizontal
  rw [ae_map_iff (f:=fun x : ℝ => (x,e)) (μ:=volume.restrict (Icc (0:ℝ) 1))
    (p:=fun z : ℝ×ℝ=>z.1∈Ioo (0:ℝ) 1) (by fun_prop) (measurable_fst measurableSet_Ioo)]
  have HA : ∀ᵐ x ∂(volume : Measure ℝ), x≠0 := by rw [ae_iff]; simpa only [not_not] using (measure_singleton (μ:=(volume : Measure ℝ)) 0)
  have HB : ∀ᵐ x ∂(volume : Measure ℝ), x≠1 := by rw [ae_iff]; simpa only [not_not] using (measure_singleton (μ:=(volume : Measure ℝ)) 1)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (s:=Icc 0 1) HA,
    ae_restrict_of_ae (s:=Icc 0 1) HB] with x hx h0 h1
  exact ⟨lt_of_le_of_ne hx.1 h0.symm,lt_of_le_of_ne hx.2 h1⟩

theorem endo_passage_trace_vertical (u : endoRectH1 1 1)
    (h : TraceIn (endoH1Trace 1 1) {z | z.2=0 ∨ z.2=1} u) : EndoDirX u := by
  constructor
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [endo_Lp_restrict_coe (endo_v0_le 1 1) (endoRectTraceMap 1 1 u.val),
      endo_vertical_ae_interior 0,h.filter_mono (ae_mono (endo_v0_le 1 1))] with z h1 h2 h3
    rw [h1]
    exact h3 (fun he=>he.elim (ne_of_gt h2.1) (ne_of_lt h2.2))
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [endo_Lp_restrict_coe (endo_va_le 1 1) (endoRectTraceMap 1 1 u.val),
      endo_vertical_ae_interior 1,h.filter_mono (ae_mono (endo_va_le 1 1))] with z h1 h2 h3
    rw [h1]
    exact h3 (fun he=>he.elim (ne_of_gt h2.1) (ne_of_lt h2.2))

theorem endo_passage_trace_horizontal (u : endoRectH1 1 1)
    (h : TraceIn (endoH1Trace 1 1) {z | z.1=0 ∨ z.1=1} u) : EndoDirY u := by
  constructor
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [endo_Lp_restrict_coe (endo_h0_le 1 1) (endoRectTraceMap 1 1 u.val),
      endo_horizontal_ae_interior 0,h.filter_mono (ae_mono (endo_h0_le 1 1))] with z h1 h2 h3
    rw [h1]
    exact h3 (fun he=>he.elim (ne_of_gt h2.1) (ne_of_lt h2.2))
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [endo_Lp_restrict_coe (endo_hb_le 1 1) (endoRectTraceMap 1 1 u.val),
      endo_horizontal_ae_interior 1,h.filter_mono (ae_mono (endo_hb_le 1 1))] with z h1 h2 h3
    rw [h1]
    exact h3 (fun he=>he.elim (ne_of_gt h2.1) (ne_of_lt h2.2))

theorem endo_passage_mode_swap (E : ℝ) :
    (endoModeFinset 1 1 false true E).card=(endoModeFinset 1 1 true false E).card := by
  let e : (ℕ×ℕ) ↪ (ℕ×ℕ) := ⟨Prod.swap,Prod.swap_injective⟩
  have H : (endoModeFinset 1 1 false true E).map e=endoModeFinset 1 1 true false E := by
    ext k
    rcases k with ⟨i,j⟩
    change e (j,i)∈_ ↔ _
    rw [Finset.mem_map',endo_modeFinset_mem (by norm_num) (by norm_num),endo_modeFinset_mem (by norm_num) (by norm_num)]
    simp [endoModeEigenvalue,add_comm]
  rw [←H,Finset.card_map]

theorem endo_passage_window_count_upper {q : ℕ} (k : EndoJordan.PassageId q) (E : ℝ) :
    endoMixedCount 1 1 E (endoPassageWindow k)≤(windowSquareModes Real.pi E).card := by
  let m:=endoMixedCount 1 1 E (endoPassageWindow k)
  obtain ⟨u,hO,hT,hE⟩:= (endo_mixed_count_exact (by norm_num : 0<(1:ℝ)) (by norm_num : 0<(1:ℝ))
    (endoPassageWindow k) m).mp le_rfl
  have H : m≤(endoModeFinset 1 1 true false E).card := by
    rcases k with ⟨n,(⟨i,j⟩|i|v)⟩
    · rw [←endo_passage_mode_swap]
      apply endo_rect_count_upper (by norm_num) (by norm_num)
      exact ⟨u,hO,fun i=>⟨fun h=>Bool.noConfusion h,fun _=>endo_passage_trace_horizontal _ (hT i)⟩,hE⟩
    · apply endo_rect_count_upper (by norm_num) (by norm_num)
      exact ⟨u,hO,fun i=>⟨fun _=>endo_passage_trace_vertical _ (hT i),fun h=>Bool.noConfusion h⟩,hE⟩
    · rw [←endo_passage_mode_swap]
      apply endo_rect_count_upper (by norm_num) (by norm_num)
      exact ⟨u,hO,fun i=>⟨fun h=>Bool.noConfusion h,fun _=>endo_passage_trace_horizontal _ (hT i)⟩,hE⟩
  have HH := congrArg Finset.card (endo_passage_mode_finset (a:=1) (E:=E) (by norm_num))
  rw [Finset.card_map,div_one] at HH
  exact H.trans_eq HH

#print axioms endo_passage_trace_vertical
#print axioms endo_passage_trace_horizontal
#print axioms endo_passage_window_count_upper
end EndoConnected
