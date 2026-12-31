import SteklovSquareFrame
import SteklovRadialSector

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace SharpSteklov

def steklovPhysicalSector (K : DiameterAlignedBody) (c : Plane) (i : Fin 4) : Set Plane :=
  steklovSquareFrame c i '' steklovPositiveSector (steklovRadialRadius K c i)

theorem steklov_physical_sector_measurable (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    MeasurableSet (steklovPhysicalSector K c i) :=
  ((steklovSquareFrame c i).measurableEmbedding.measurableSet_image).2
    (steklov_sector_measurable (steklov_radius_continuous K hc i).measurable)

theorem steklov_physical_sector_inside (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) :
    steklovPhysicalSector K c i ⊆ interior K.carrier := by
  rintro z ⟨⟨r,y⟩,hp,rfl⟩
  change 0<r ∧ y/r∈Icc (-1:ℝ) 1 ∧ r<steklovRadialRadius K c i (y/r) at hp
  have he : r*(y/r)=y := by field_simp [hp.1.ne']
  have h := steklov_radial_inside K hc i (y/r) r hp.1.le hp.2.2
  rw [←steklov_frame_radial,he] at h
  exact h

theorem steklov_physical_sector_cover (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) :
    interior K.carrier\{c} ⊆ ⋃ i:Fin 4,steklovPhysicalSector K c i := by
  intro z hz
  have hn : z-c≠0 := sub_ne_zero.mpr (by simpa using hz.2)
  obtain ⟨i,t,r,ht,hr,he⟩:=steklov_square_dir_cover hn
  have hG := (steklov_gauge_interior K.convex hc (z:=z-c)).2 (by simpa [add_comm] using hz.1)
  rw [he,steklovGauge,gauge_smul_of_nonneg hr.le,smul_eq_mul] at hG
  have hp := steklov_gauge_pos K.compact hc (steklov_squareDir_nonzero i t)
  have hR : r<steklovRadialRadius K c i t := by
    unfold steklovRadialRadius
    rw [←one_div]
    exact (lt_div_iff₀ hp).2 hG
  refine mem_iUnion.mpr ⟨i,⟨(r,r*t),?_,?_⟩⟩
  · change 0<r ∧ r*t/r∈Icc (-1:ℝ) 1 ∧ r<steklovRadialRadius K c i (r*t/r)
    rw [mul_comm r t,mul_div_cancel_right₀ _ hr.ne']
    exact ⟨hr,ht,hR⟩
  · rw [steklov_frame_radial,←he]
    abel

theorem steklov_physical_sector_lintegral (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) (i : Fin 4) (g : Plane→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t in Icc (-1:ℝ) 1, ∫⁻ r in Ioo (0:ℝ) (steklovRadialRadius K c i t),
      ENNReal.ofReal r*g (c+r • steklovSquareDir i t)) =
      ∫⁻ z in steklovPhysicalSector K c i,g z := by
  let e := steklovSquareFrame c i
  let S := steklovPositiveSector (steklovRadialRadius K c i)
  have hS : MeasurableSet S := steklov_sector_measurable (steklov_radius_continuous K hc i).measurable
  have H := steklov_sector_substitution (steklovRadialRadius K c i)
    (steklov_radius_continuous K hc i).measurable (fun p=>g (e p)) (hg.comp e.measurable)
  simp_rw [show ∀ r t, e (r,r*t)=c+r • steklovSquareDir i t from steklov_frame_radial c i] at H
  rw [H]
  have hP := (steklov_square_frame_preserving c i).restrict_preimage (steklov_physical_sector_measurable K hc i)
  have he : e ⁻¹' (steklovPhysicalSector K c i) = S := e.injective.preimage_image _
  rw [he] at hP
  exact hP.lintegral_comp hg

#print axioms steklov_physical_sector_inside
#print axioms steklov_physical_sector_cover
#print axioms steklov_physical_sector_lintegral
end SharpSteklov
