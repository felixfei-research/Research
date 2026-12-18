import GranularObstruction
import GranularCollision
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise ENNReal
namespace GranularLocal

abbrev UnitSphere := Metric.sphere (0:Vel) 1

noncomputable def physicalArea : Measure UnitSphere := (volume : Measure Vel).toSphere

instance : IsFiniteMeasure physicalArea := by unfold physicalArea; infer_instance

instance : Measure.IsOpenPosMeasure physicalArea := by
  constructor
  intro U hU hne
  have hIio : IsOpen (Iio (⟨1,mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)⟩ : Ioi (0:ℝ))) := isOpen_Iio
  let V := homeomorphUnitSphereProd Vel ⁻¹' (U ×ˢ Iio (⟨1,mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)⟩ : Ioi (0:ℝ)))
  have hV : IsOpen V := (hU.prod hIio).preimage (homeomorphUnitSphereProd Vel).continuous
  have hv : V.Nonempty := by
    rcases hne with ⟨u,hu⟩
    let v : Ioi (0:ℝ) := ⟨1/2,by norm_num⟩
    refine ⟨(homeomorphUnitSphereProd Vel).symm (u,v),?_⟩
    change (homeomorphUnitSphereProd Vel) ((homeomorphUnitSphereProd Vel).symm (u,v)) ∈ U ×ˢ Iio (⟨1,mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)⟩ : Ioi (0:ℝ))
    rw [Homeomorph.apply_symm_apply]
    exact ⟨hu,by change (1/2:ℝ)<1; norm_num⟩
  have hh : IsOpen (((↑) : ({0}ᶜ : Set Vel)→Vel) '' V) :=
    isOpen_compl_singleton.isOpenMap_subtype_val V hV
  have hpos := hh.measure_pos (volume : Measure Vel) (hv.image _)
  unfold physicalArea
  rw [Measure.toSphere_apply' _ hU.measurableSet]
  rw [← Measure.toSphere_apply_aux (volume : Measure Vel) U (⟨1,mem_Ioi.mpr (show (0:ℝ)<1 by norm_num)⟩ : Ioi (0:ℝ))]
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel,EuclideanSpace]
  rw [hd]
  exact mul_ne_zero (by norm_num : (↑(3:ℕ):ℝ≥0∞)≠0) hpos.ne'

noncomputable def impactOfSphere (n : UnitSphere) : Impact :=
  ⟨n.val,mem_sphere_zero_iff_norm.mp n.property⟩

noncomputable def gainAngular (e : ℝ) (u : UnitSphere) (n : UnitSphere) : ℝ :=
  max 0 ⟪u.val,n.val⟫ *
    (‖u.val-kick e u.val 0 (impactOfSphere n)‖+‖kick e u.val 0 (impactOfSphere n)‖-1)

end GranularLocal
