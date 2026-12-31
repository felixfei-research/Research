import EndoDirichletDerivativeCoeffs
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoModeJet (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) : endoRectH1 a b :=
  ⟨endoSmoothRectJet a b (endoRectMode a b s t k) (endo_rectMode_C1 a b s t k),
    Submodule.le_topologicalClosure _ ⟨_,_,rfl⟩⟩

theorem endo_modeJet_mass (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) :
    endoRectMassMap a b (endoModeJet a b s t k).val = endoModeLp a b s t k := rfl
theorem endo_modeJet_trace (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) :
    endoRectTraceMap a b (endoModeJet a b s t k).val =
      (endo_boundary_cont_memLp (endo_rectMode_cont a b s t k)).toLp (endoRectMode a b s t k) := rfl

theorem endo_boundary_vertical_support (b e : ℝ) :
    ∀ᵐ z ∂endoBoundaryVertical b e,z.1=e := by
  unfold endoBoundaryVertical
  rw [ae_map_iff (by fun_prop)]
  · exact ae_of_all _ fun _=>rfl
  · exact measurableSet_eq_fun measurable_fst measurable_const

theorem endo_boundary_horizontal_support (a e : ℝ) :
    ∀ᵐ z ∂endoBoundaryHorizontal a e,z.2=e := by
  unfold endoBoundaryHorizontal
  rw [ae_map_iff (by fun_prop)]
  · exact ae_of_all _ fun _=>rfl
  · exact measurableSet_eq_fun measurable_snd measurable_const

theorem endo_modeJet_dirX {a b : ℝ} (ha : 0<a) (t : Bool) (k : ℕ×ℕ) :
    EndoDirX (endoModeJet a b true t k) := by
  constructor
  · rw [endo_modeJet_trace,endo_Lp_restrict_actual]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [((endo_boundary_cont_memLp (endo_rectMode_cont a b true t k)).mono_measure (endo_v0_le a b)).coeFn_toLp,
      endo_boundary_vertical_support b 0] with z hz he
    rw [hz]
    simp [endoRectMode,endoTrig,he,endo_sin_edge_zero]
  · rw [endo_modeJet_trace,endo_Lp_restrict_actual]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [((endo_boundary_cont_memLp (endo_rectMode_cont a b true t k)).mono_measure (endo_va_le a b)).coeFn_toLp,
      endo_boundary_vertical_support b a] with z hz he
    rw [hz]
    simp [endoRectMode,endoTrig,he,endo_sin_edge_end ha]

theorem endo_modeJet_dirY {a b : ℝ} (hb : 0<b) (s : Bool) (k : ℕ×ℕ) :
    EndoDirY (endoModeJet a b s true k) := by
  constructor
  · rw [endo_modeJet_trace,endo_Lp_restrict_actual]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [((endo_boundary_cont_memLp (endo_rectMode_cont a b s true k)).mono_measure (endo_h0_le a b)).coeFn_toLp,
      endo_boundary_horizontal_support a 0] with z hz he
    rw [hz]
    simp [endoRectMode,endoTrig,he,endo_sin_edge_zero]
  · rw [endo_modeJet_trace,endo_Lp_restrict_actual]
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [((endo_boundary_cont_memLp (endo_rectMode_cont a b s true k)).mono_measure (endo_hb_le a b)).coeFn_toLp,
      endo_boundary_horizontal_support a b] with z hz he
    rw [hz]
    simp [endoRectMode,endoTrig,he,endo_sin_edge_end hb]

#print axioms endo_modeJet_mass
#print axioms endo_modeJet_dirX
#print axioms endo_modeJet_dirY
end EndoConnected
