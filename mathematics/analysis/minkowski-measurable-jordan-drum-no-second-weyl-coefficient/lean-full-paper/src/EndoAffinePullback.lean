import EndoAffineMeasure
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_affine_map_le_smul {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    Measure.map (endoAffinePlacement x y r) (endoRectVolume a b) ≤
      ENNReal.ofReal (r⁻¹)^2 • (volume : Measure Plane) := by
  rw [endo_affine_rect_measure hr]
  intro S
  simp only [Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left' (Measure.restrict_le_self S) _

theorem endo_affine_quasiPreserving {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    Measure.QuasiMeasurePreserving (endoAffinePlacement x y r) (endoRectVolume a b) (volume : Measure Plane) :=
  ⟨by unfold endoAffinePlacement;fun_prop,
   Measure.absolutelyContinuous_of_le_smul (endo_affine_map_le_smul hr x y a b)⟩

theorem endo_affine_memLp {r : ℝ} (hr : 0<r) (x y a b : ℝ) {f : Plane→ℝ}
    (hf : MemLp f 2 volume) : MemLp (f ∘ endoAffinePlacement x y r) 2 (endoRectVolume a b) :=
  (((hf.smul_measure (by finiteness : ENNReal.ofReal (r⁻¹)^2 ≠ ⊤)).mono_measure
    (endo_affine_map_le_smul hr x y a b))).comp_of_map (endo_affine_quasiPreserving hr x y a b).aemeasurable

def endoAffinePullbackLinear {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    Lp ℝ 2 (volume : Measure Plane) →ₗ[ℝ] EndoRectL2 a b where
  toFun f := (endo_affine_memLp hr x y a b (Lp.memLp f)).toLp (f ∘ endoAffinePlacement x y r)
  map_add' f g := by
    rw [←MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact (endo_affine_quasiPreserving hr x y a b).ae_eq_comp (Lp.coeFn_add f g)
  map_smul' c f := by
    rw [←MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact (endo_affine_quasiPreserving hr x y a b).ae_eq_comp (Lp.coeFn_smul c f)

theorem endo_affine_pullback_norm_sq {r : ℝ} (hr : 0<r) (x y a b : ℝ) (f : Lp ℝ 2 (volume : Measure Plane)) :
    ‖endoAffinePullbackLinear hr x y a b f‖^2 =
    r⁻¹^2 * ∫ z,(f z)^2 ∂volume.restrict (rect x y (r*a) (r*b)) := by
  change ‖(endo_affine_memLp hr x y a b (Lp.memLp f)).toLp _‖^2=_
  rw [endo_memLp_norm_sq]
  have hP := endo_affine_quasiPreserving hr x y a b
  have hM : AEStronglyMeasurable (fun z : Plane =>(f z)^2)
      (Measure.map (endoAffinePlacement x y r) (endoRectVolume a b)) :=
    ((Lp.memLp f).aestronglyMeasurable.pow 2).mono_ac hP.absolutelyContinuous
  change (∫ z,(f (endoAffinePlacement x y r z))^2 ∂endoRectVolume a b)=_
  rw [←integral_map hP.aemeasurable hM,endo_affine_rect_measure hr,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hr.le),smul_eq_mul]

theorem endo_affine_pullback_bound {r : ℝ} (hr : 0<r) (x y a b : ℝ) (f : Lp ℝ 2 (volume : Measure Plane)) :
    ‖endoAffinePullbackLinear hr x y a b f‖≤r⁻¹*‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [endo_affine_pullback_norm_sq,mul_pow,endo_Lp_norm_sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun z=>sq_nonneg (f z)) (Lp.memLp f).integrable_sq

def endoAffinePullback {r : ℝ} (hr : 0<r) (x y a b : ℝ) :
    Lp ℝ 2 (volume : Measure Plane) →L[ℝ] EndoRectL2 a b :=
  (endoAffinePullbackLinear hr x y a b).mkContinuous r⁻¹ (endo_affine_pullback_bound hr x y a b)

theorem endo_affine_pullback_coe {r : ℝ} (hr : 0<r) (x y a b : ℝ) (f : Lp ℝ 2 (volume : Measure Plane)) :
    (endoAffinePullback hr x y a b f : Plane→ℝ) =ᵐ[endoRectVolume a b] f ∘ endoAffinePlacement x y r :=
  (endo_affine_memLp hr x y a b (Lp.memLp f)).coeFn_toLp

#print axioms endo_affine_pullback_norm_sq
#print axioms endo_affine_pullback_bound
#print axioms endo_affine_pullback_coe
end EndoConnected
