import EndoRectWeakGraph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoRectInterior (a b : ℝ) : Set (ℝ×ℝ) := Ioo 0 a ×ˢ Ioo 0 b

theorem endo_rect_measure_interior (a b : ℝ) :
    endoRectVolume a b = volume.restrict (endoRectInterior a b) := by
  unfold endoRectVolume endoRectInterior
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=volume) (a:=(0:ℝ)) (b:=a)),
      ← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=volume) (a:=(0:ℝ)) (b:=b)),
      Measure.prod_restrict, ← Measure.volume_eq_prod]

instance (a b : ℝ) : IsLocallyFiniteMeasure (endoRectVolume a b) := by
  rw [endo_rect_measure_interior]
  infer_instance

theorem endo_rect_mass_unique {a b : ℝ} (u : EndoRectL2 a b)
    (H : ∀ φ : ℝ×ℝ→ℝ, ∀ hφ : ContDiff ℝ ∞ φ, HasCompactSupport φ →
         tsupport φ ⊆ endoRectInterior a b → endoRectPair φ hφ.continuous u = 0) : u=0 := by
  have ho : IsOpen (endoRectInterior a b) := isOpen_Ioo.prod isOpen_Ioo
  have hloc : LocallyIntegrableOn (fun z => u z) (endoRectInterior a b) (endoRectVolume a b) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have Z := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun φ hφ hφc hφs => by
      have hh := H φ hφ hφc hφs
      rw [endo_rect_pair_integral] at hh
      simpa [smul_eq_mul] using hh)
  have I : ∀ᵐ z ∂endoRectVolume a b, z ∈ endoRectInterior a b := by
    rw [endo_rect_measure_interior]
    exact ae_restrict_mem ho.measurableSet
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [Z,I] with z hz hi
  exact hz hi

theorem endo_rect_test_edges {a b : ℝ} {φ : ℝ×ℝ→ℝ}
    (hs : tsupport φ ⊆ endoRectInterior a b) :
    (∀ y, φ (0,y)=0) ∧ (∀ y, φ (a,y)=0) ∧
      (∀ x, φ (x,0)=0) ∧ (∀ x, φ (x,b)=0) := by
  constructor
  · intro y; by_contra h
    have H := hs (subset_tsupport _ h)
    exact (lt_irrefl (0:ℝ)) H.1.1
  constructor
  · intro y; by_contra h
    have H := hs (subset_tsupport _ h)
    exact (lt_irrefl a) H.1.2
  constructor
  · intro x; by_contra h
    have H := hs (subset_tsupport _ h)
    exact (lt_irrefl (0:ℝ)) H.2.1
  · intro x; by_contra h
    have H := hs (subset_tsupport _ h)
    exact (lt_irrefl b) H.2.2

theorem endo_rect_graph_mass_zero {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (u : endoRectH1 a b) (hu : endoRectMassMap a b u.val=0) : u=0 := by
  have hx : endoRectDxMap a b u.val=0 := endo_rect_mass_unique _ (fun φ hφ _ hs => by
    obtain ⟨h0,h1,_,_⟩ := endo_rect_test_edges hs
    have H := endo_rect_weak_x ha u φ (hφ.of_le (by norm_num)) h0 h1
    rw [hu] at H
    simpa [endoRectPair] using H)
  have hy : endoRectDyMap a b u.val=0 := endo_rect_mass_unique _ (fun φ hφ _ hs => by
    obtain ⟨_,_,h0,h1⟩ := endo_rect_test_edges hs
    have H := endo_rect_weak_y hb u φ (hφ.of_le (by norm_num)) h0 h1
    rw [hu] at H
    simpa [endoRectPair] using H)
  have ht := endo_rect_H1_trace_estimate ha hb (ε:=1) zero_lt_one u
  rw [hu,hx,hy] at ht
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] at ht
  have hz : endoRectTraceMap a b u.val=0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (endoRectTraceMap a b u.val)]
  have H := endo_rect_graph_norm_identity a b u.val
  rw [hu,hx,hy,hz] at H
  simp at H
  exact H

#print axioms endo_rect_measure_interior
#print axioms endo_rect_mass_unique
#print axioms endo_rect_graph_mass_zero
end EndoConnected
