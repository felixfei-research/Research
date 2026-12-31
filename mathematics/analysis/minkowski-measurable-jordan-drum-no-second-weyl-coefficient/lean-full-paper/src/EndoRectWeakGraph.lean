import EndoRectangleIBP
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoRectPair {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) (u : EndoRectL2 a b) : ℝ :=
    ⟪(endo_rect_cont_memLp hc).toLp φ,u⟫_ℝ

theorem endo_rect_pair_cont {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) :
    Continuous (endoRectPair (a:=a) (b:=b) φ hc) := continuous_const.inner continuous_id

theorem endo_rect_pair_integral {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ)
    (u : EndoRectL2 a b) :
    endoRectPair φ hc u = ∫ z,φ z*u z ∂endoRectVolume a b := by
  rw [endoRectPair, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(endo_rect_cont_memLp hc (a:=a) (b:=b)).coeFn_toLp] with z hz
  simp [hz, mul_comm]

theorem endo_rect_pair_actual {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ)
    {f : ℝ×ℝ→ℝ} (hf : MemLp f 2 (endoRectVolume a b)) :
    endoRectPair φ hc (hf.toLp f) = ∫ z, φ z*f z ∂endoRectVolume a b := by
  rw [endo_rect_pair_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz]

theorem endo_rect_weak_x {a b : ℝ} (ha : 0<a)
    (u : endoRectH1 a b) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ y, φ (0,y)=0) (hφa : ∀ y, φ (a,y)=0) :
    endoRectPair φ hφ.continuous (endoRectDxMap a b u.val) =
     -endoRectPair (fun z => fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
       (endoRectMassMap a b u.val) := by
  let S : Set (EndoRectGraph a b) := {v | endoRectPair φ hφ.continuous (endoRectDxMap a b v) =
     -endoRectPair (fun z => fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
       (endoRectMassMap a b v)}
  have hs : IsClosed S := isClosed_eq
    ((endo_rect_pair_cont _ _).comp (endoRectDxMap a b).continuous)
    (((endo_rect_pair_cont _ _).comp (endoRectMassMap a b).continuous).neg)
  apply closure_minimal (s:=((endoRectCore a b):Set _)) _ hs u.property
  rintro v ⟨f,hf,rfl⟩
  change endoRectPair φ hφ.continuous ((endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (1,0))).toLp
          (fun z => fderiv ℝ f z (1,0))) =
      -endoRectPair (fun z => fderiv ℝ φ z (1,0)) (endo_rect_actual_partial_cont hφ _)
          ((endo_rect_cont_memLp hf.continuous).toLp f)
  rw [endo_rect_pair_actual, endo_rect_pair_actual]
  exact endo_rect_ibp_x ha hf hφ hφ0 hφa

theorem endo_rect_weak_y {a b : ℝ} (hb : 0<b)
    (u : endoRectH1 a b) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ x, φ (x,0)=0) (hφb : ∀ x, φ (x,b)=0) :
    endoRectPair φ hφ.continuous (endoRectDyMap a b u.val) =
     -endoRectPair (fun z => fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
       (endoRectMassMap a b u.val) := by
  let S : Set (EndoRectGraph a b) := {v | endoRectPair φ hφ.continuous (endoRectDyMap a b v) =
     -endoRectPair (fun z => fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
       (endoRectMassMap a b v)}
  have hs : IsClosed S := isClosed_eq
    ((endo_rect_pair_cont _ _).comp (endoRectDyMap a b).continuous)
    (((endo_rect_pair_cont _ _).comp (endoRectMassMap a b).continuous).neg)
  apply closure_minimal (s:=((endoRectCore a b):Set _)) _ hs u.property
  rintro v ⟨f,hf,rfl⟩
  change endoRectPair φ hφ.continuous ((endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (0,1))).toLp
          (fun z => fderiv ℝ f z (0,1))) =
      -endoRectPair (fun z => fderiv ℝ φ z (0,1)) (endo_rect_actual_partial_cont hφ _)
          ((endo_rect_cont_memLp hf.continuous).toLp f)
  rw [endo_rect_pair_actual, endo_rect_pair_actual]
  exact endo_rect_ibp_y hb hf hφ hφ0 hφb
#print axioms endo_rect_pair_integral
#print axioms endo_rect_pair_actual
#print axioms endo_rect_weak_x
#print axioms endo_rect_weak_y
end EndoConnected
