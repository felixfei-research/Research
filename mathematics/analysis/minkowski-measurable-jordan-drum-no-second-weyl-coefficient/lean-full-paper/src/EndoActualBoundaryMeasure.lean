import EndoTraceAllSides
open Set MeasureTheory
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1000000

def endoBoundaryVertical (b e : ℝ) : Measure (ℝ×ℝ) :=
  Measure.map (fun y : ℝ => (e,y)) (volume.restrict (Icc 0 b))
def endoBoundaryHorizontal (a e : ℝ) : Measure (ℝ×ℝ) :=
  Measure.map (fun x : ℝ => (x,e)) (volume.restrict (Icc 0 a))
def endoBoundaryVolume (a b : ℝ) : Measure (ℝ×ℝ) :=
  endoBoundaryVertical b 0 + endoBoundaryVertical b a +
    endoBoundaryHorizontal a 0 + endoBoundaryHorizontal a b

instance (b e : ℝ) : IsFiniteMeasure (endoBoundaryVertical b e) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) b)) := by infer_instance
  unfold endoBoundaryVertical
  infer_instance
instance (a e : ℝ) : IsFiniteMeasure (endoBoundaryHorizontal a e) := by
  letI : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) a)) := by infer_instance
  unfold endoBoundaryHorizontal
  infer_instance
instance (a b : ℝ) : IsFiniteMeasure (endoBoundaryVolume a b) := by
  unfold endoBoundaryVolume
  infer_instance

theorem endo_boundary_vertical_integrable {b e : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    Integrable f (endoBoundaryVertical b e) := by
  unfold endoBoundaryVertical
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (show Continuous (fun y : ℝ => f (e,y)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem endo_boundary_horizontal_integrable {a e : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    Integrable f (endoBoundaryHorizontal a e) := by
  unfold endoBoundaryHorizontal
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (show Continuous (fun x : ℝ => f (x,e)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc

theorem endo_boundary_cont_integrable {a b : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    Integrable f (endoBoundaryVolume a b) :=
  ((endo_boundary_vertical_integrable hc).add_measure (endo_boundary_vertical_integrable hc)
   |>.add_measure (endo_boundary_horizontal_integrable hc)).add_measure (endo_boundary_horizontal_integrable hc)

theorem endo_boundary_integral {a b : ℝ} {f : ℝ×ℝ→ℝ} (hc : Continuous f) :
    (∫ z, f z ∂endoBoundaryVolume a b) =
      (∫ y in Icc (0:ℝ) b,f (0,y)) + (∫ y in Icc (0:ℝ) b,f (a,y)) +
      (∫ x in Icc (0:ℝ) a,f (x,0)) + (∫ x in Icc (0:ℝ) a,f (x,b)) := by
  unfold endoBoundaryVolume
  have V (e : ℝ) : (∫ z,f z ∂endoBoundaryVertical b e) = ∫ y in Icc (0:ℝ) b,f (e,y) := by
    unfold endoBoundaryVertical
    exact integral_map (by fun_prop) hc.aestronglyMeasurable
  have H (e : ℝ) : (∫ z,f z ∂endoBoundaryHorizontal a e) = ∫ x in Icc (0:ℝ) a,f (x,e) := by
    unfold endoBoundaryHorizontal
    exact integral_map (by fun_prop) hc.aestronglyMeasurable
  rw [integral_add_measure (((endo_boundary_vertical_integrable hc).add_measure (endo_boundary_vertical_integrable hc)).add_measure (endo_boundary_horizontal_integrable hc)) (endo_boundary_horizontal_integrable hc),
      integral_add_measure ((endo_boundary_vertical_integrable hc).add_measure (endo_boundary_vertical_integrable hc)) (endo_boundary_horizontal_integrable hc),
      integral_add_measure (endo_boundary_vertical_integrable hc) (endo_boundary_vertical_integrable hc),
      V,V,H,H]
#print axioms endo_boundary_cont_integrable
#print axioms endo_boundary_integral
end EndoConnected
