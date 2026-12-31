import SteklovPhysicalVariational
import SteklovSimilarityAffine
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_negative_affine_forward {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    (Ω : Set Plane) (t : ℝ) (d : ℕ)
    (h : SteklovSmoothNegativePlane (steklovAffineHomeo r hr.ne' U b '' Ω) t d) :
    SteklovSmoothNegativePlane Ω (r*t) d := by
  obtain ⟨f,hf⟩:=h
  let P:=steklovSmoothAffinePull r U b
  refine ⟨fun i=>P (f i),fun a ha=>?_⟩
  let g:=∑ i,a i • f i
  have hg:=hf a ha
  change steklovSmoothActualEnergy _ (∑ i,a i • P (f i):steklovSmoothFunctions).val<
    (r*t)*steklovSmoothActualTrace _ (∑ i,a i • P (f i):steklovSmoothFunctions).val
  rw [←show P g=∑ i,a i • P (f i) by simp [g,map_sum,map_smul]]
  have hE:=steklov_affine_physical_energy hr U b Ω (show ContDiff ℝ 1 g.val from g.property)
  have hT:=steklov_affine_physical_trace hr U b Ω g.val
  change steklovSmoothActualEnergy (steklovAffineHomeo r hr.ne' U b '' Ω) g.val=steklovSmoothActualEnergy Ω (P g).val at hE
  change steklovSmoothActualTrace (steklovAffineHomeo r hr.ne' U b '' Ω) g.val=r*steklovSmoothActualTrace Ω (P g).val at hT
  change steklovSmoothActualEnergy _ g.val<t*steklovSmoothActualTrace _ g.val at hg
  rw [hE,hT] at hg
  nlinarith only [hg]

theorem steklov_negative_affine_iff {r : ℝ} (hr : 0<r) (U : Plane≃ₗᵢ[ℝ]Plane) (b : Plane)
    (Ω : Set Plane) (t : ℝ) (d : ℕ) :
    SteklovSmoothNegativePlane (steklovAffineHomeo r hr.ne' U b '' Ω) t d ↔
    SteklovSmoothNegativePlane Ω (r*t) d := by
  refine ⟨steklov_negative_affine_forward hr U b Ω t d,?_⟩
  intro H
  let F:=steklovAffineHomeo r hr.ne' U b
  let b':= -(r⁻¹ • U.symm b)
  have hInv : steklovAffineHomeo r⁻¹ (inv_ne_zero hr.ne') U.symm b'=F.symm := by
    apply Homeomorph.ext
    intro z
    rw [steklov_affine_homeo_apply]
    exact (steklov_affine_inverse r hr.ne' U b z).symm
  have hImg : steklovAffineHomeo r⁻¹ (inv_ne_zero hr.ne') U.symm b' '' (F '' Ω)=Ω := by
    rw [hInv,Set.image_image];simp
  have H' := steklov_negative_affine_forward (inv_pos.mpr hr) U.symm b' (F '' Ω) (r*t) d (by rw [hImg];exact H)
  rwa [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at H'

theorem steklov_negative_similarity_iff {r : ℝ} (hr : 0<r) (F : Plane≃ₜ Plane)
    (hF : ∀ x y,dist (F x) (F y)=r*dist x y) (Ω : Set Plane) (t : ℝ) (d : ℕ) :
    SteklovSmoothNegativePlane (F '' Ω) t d ↔ SteklovSmoothNegativePlane Ω (r*t) d := by
  obtain ⟨U,b,rfl⟩:=steklov_similarity_affine hr F hF
  exact steklov_negative_affine_iff hr U b Ω t d
#print axioms steklov_negative_similarity_iff
end SharpSteklov
