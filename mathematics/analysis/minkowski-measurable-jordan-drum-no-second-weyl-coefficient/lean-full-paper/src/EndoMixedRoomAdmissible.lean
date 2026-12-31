import EndoRectCountExact
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_traceIn_empty_iff {a b : ℝ} (u : endoRectH1 a b) :
    TraceIn (endoH1Trace a b) ∅ u ↔ endoH1Trace a b u=0 := by
  unfold TraceIn
  rw [Lp.eq_zero_iff_ae_eq_zero]
  simp only [mem_empty_iff_false, not_false_eq_true, true_implies]
  rfl

theorem endo_trace_zero_BC {a b : ℝ} (u : endoRectH1 a b) (hu : endoH1Trace a b u=0) :
    EndoModeBC true true u := by
  change endoRectTraceMap a b u.val=0 at hu
  constructor <;> intro h <;> constructor <;> rw [hu,map_zero]

theorem endo_BC_trace_zero {a b : ℝ} (u : endoRectH1 a b) (hu : EndoModeBC true true u) :
    endoH1Trace a b u=0 := by
  obtain ⟨h1,h2⟩ := hu.1 rfl
  obtain ⟨h3,h4⟩ := hu.2 rfl
  let T := endoRectTraceMap a b u.val
  change T=0
  have Q (ν : Measure (ℝ×ℝ)) (hν : ν≤endoBoundaryVolume a b) (h : endoLpRestrict hν T=0) :
      ∀ᵐ z ∂ν,T z=0 := by
    have H := endo_Lp_restrict_coe hν T
    rw [h] at H
    filter_upwards [H,Lp.coeFn_zero ℝ 2 ν] with z h1 h2
    rw [←h1,h2]; rfl
  rw [Lp.eq_zero_iff_ae_eq_zero]
  change ∀ᵐ _ ∂endoBoundaryVolume a b, _ 
  unfold endoBoundaryVolume
  rw [ae_add_measure_iff,ae_add_measure_iff,ae_add_measure_iff]
  exact ⟨⟨⟨Q _ _ h1,Q _ _ h2⟩,Q _ _ h3⟩,Q _ _ h4⟩

theorem endo_rect_empty_admissible {a b E : ℝ} (ha : 0<a) (hb : 0<b) (d : ℕ) :
    d≤(endoModeFinset a b true true E).card ↔
      Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) ∅ E d := by
  rw [endo_rect_count_exact ha hb]
  constructor
  · rintro ⟨u,hO,hBC,hE⟩
    exact ⟨u,hO,fun i=>(endo_traceIn_empty_iff _).mpr (endo_BC_trace_zero _ (hBC i)),hE⟩
  · rintro ⟨u,hO,hT,hE⟩
    exact ⟨u,hO,fun i=>endo_trace_zero_BC _ ((endo_traceIn_empty_iff _).mp (hT i)),hE⟩

theorem endo_rect_window_neumann_bound {a b E : ℝ} (ha : 0<a) (hb : 0<b)
    (W : Set (ℝ×ℝ)) (d : ℕ)
    (H : Admissible (endoH1Mass a b) (endoH1Grad a b) (endoH1Trace a b) W E d) :
    d≤(endoModeFinset a b false false E).card := by
  obtain ⟨u,hO,hT,hE⟩:=H
  have hBC (i : Fin d) : EndoModeBC false false (u i) := by
    constructor
    · intro h; cases h
    · intro h; cases h
  exact endo_rect_count_upper ha hb false false d ⟨u,hO,hBC,hE⟩

#print axioms endo_traceIn_empty_iff
#print axioms endo_rect_empty_admissible
#print axioms endo_rect_window_neumann_bound
end EndoConnected
