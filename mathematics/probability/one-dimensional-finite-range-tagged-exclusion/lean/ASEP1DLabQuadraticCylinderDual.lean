import ASEP1DLabLocalPairPermutation
import ASEP1DLinePermutationDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labQuadraticCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (i j:ℤ):LineCylinderSpace:=
  ⟨fun η=>labCenteredOcc ρ η i*labCenteredOcc ρ η j,by
    refine ⟨(labCenteredOcc_measurable ρ i).mul (labCenteredOcc_measurable ρ j),⟨1,?_⟩,?_⟩
    · intro η
      rw [abs_mul]
      nlinarith [labCenteredOcc_bound ρ hρ hρ1 η i,labCenteredOcc_bound ρ hρ hρ1 η j,abs_nonneg (labCenteredOcc ρ η i),abs_nonneg (labCenteredOcc ρ η j)]
    · apply finiteCylinder_physicalSupport ({i,j}:Finset ℤ)
      intro η ξ h
      change labCenteredOcc ρ η i*labCenteredOcc ρ η j=labCenteredOcc ρ ξ i*labCenteredOcc ρ ξ j
      unfold labCenteredOcc labOccReal
      rw [h i (by simp),h j (by simp)]⟩
theorem labQuadraticCylinder_norm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (i j:ℤ) (hij:i≠j):
    ‖lineCylinderToLp ρ hρ hρ1 (labQuadraticCylinder ρ hρ hρ1 i j)‖=ρ*(1-ρ):=by
  have H:=lineCylinderLp_normSq ρ hρ hρ1 (labQuadraticCylinder ρ hρ hρ1 i j)
  change ‖lineCylinderToLp ρ hρ hρ1 (labQuadraticCylinder ρ hρ hρ1 i j)‖^2=∫η,(labCenteredOcc ρ η i*labCenteredOcc ρ η j)^2 ∂palmMeasure ρ hρ hρ1 at H
  simp_rw [mul_pow] at H
  rw [labCenteredOcc_pair_sq_mean ρ hρ hρ1 i j hij] at H
  have hp:0≤ρ*(1-ρ):=mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)
  nlinarith [norm_nonneg (lineCylinderToLp ρ hρ hρ1 (labQuadraticCylinder ρ hρ hρ1 i j))]
theorem labQuadraticCylinder_perm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (i j:ℤ) (e:ℤ≃ℤ):
    lineCylinderPerm (labQuadraticCylinder ρ hρ hρ1 i j) e=labQuadraticCylinder ρ hρ hρ1 (e i) (e j):=by
  apply Subtype.ext
  funext η
  rfl
theorem labQuadraticPair_localDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (a b i j x y:ℤ) (hi:i∈Finset.Icc a b) (hj:j∈Finset.Icc a b) (hx:x∈Finset.Icc a b) (hy:y∈Finset.Icc a b)
    (hij:i≠j) (hxy:x≠y):
    |inner ℝ (lineCylinderToLp ρ hρ hρ1 (labQuadraticCylinder ρ hρ hρ1 i j-labQuadraticCylinder ρ hρ hρ1 x y))
      (lineCylinderToLp ρ hρ hρ1 F)|≤4*(ρ*(1-ρ))*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z:=by
  obtain ⟨e,hei,hej,he,hE⟩:=labLocalPairPermutation ρ hρ hρ1 F a b i j x y hi hj hx hy hij hxy
  have H:=lineCylinderPerm_dual ρ hρ hρ1 (labQuadraticCylinder ρ hρ hρ1 i j) F e
  rw [labQuadraticCylinder_perm,hei,hej,labQuadraticCylinder_norm ρ hρ hρ1 i j hij] at H
  apply H.trans
  calc
    _≤(ρ*(1-ρ))*(4*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z):=mul_le_mul_of_nonneg_left hE (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))
    _=_:=by ring
#print axioms labQuadraticCylinder_norm
#print axioms labQuadraticCylinder_perm
#print axioms labQuadraticPair_localDual
end
end ASEP1D
