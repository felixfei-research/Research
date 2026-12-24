import LiebActualH1FibreContractibility

/-! Exact centered Cartesian coordinates for the relative Hardy
inequality in the manuscript's symmetric branch. The relative
dimension is N*(d+1) for N+1 particles; no coordinate-change
Jacobian or relative-coordinate basis is assumed. -/
set_option maxHeartbeats 1800000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ContDiff
namespace LiebFiniteSpinSewing
variable {N d:ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualCenteredCoordinate (i:I) (x:X) : ℝ :=
  x i.1 i.2-((N+1:ℕ):ℝ)⁻¹*(∑ k,x k i.2)

theorem actual_centered_coordinate_CLM (i:I) (x:X) :
    actualCenteredCoordinate i x=actualPhysicalRelativeCLM i.1 x i.2 := by
  simp only [actual_physical_relative_CLM_apply,center,PiLp.sub_apply,PiLp.toLp_apply,PiLp.smul_apply,
    smul_eq_mul,actualCenteredCoordinate]
  congr 1
  congr 1
  exact (map_sum (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (d+1)=>ℝ) i.2) (fun k=>WithLp.toLp 2 (x k)) Finset.univ).symm

theorem actual_centered_coordinate_sum_zero (j:Fin (d+1)) (x:X) :
    (∑ k,actualCenteredCoordinate (k,j) x)=0 := by
  simp only [actualCenteredCoordinate,Prod.fst,Prod.snd]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp <;> ring

theorem actual_centered_coordinate_radius_sq (x:X) :
    (∑ i:I,(actualCenteredCoordinate i x)^2)=actualPhysicalRadiusSq x := by
  unfold actualPhysicalRadiusSq
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [actual_centered_coordinate_CLM,Real.norm_eq_abs,sq_abs]

theorem actual_centered_coordinate_direction (i j:I) :
    actualCenteredCoordinate i (actualParticleCoordinateDirection j.1 j.2)=
      (if i.2=j.2 then (if i.1=j.1 then 1 else 0)-((N+1:ℕ):ℝ)⁻¹ else 0) := by
  unfold actualCenteredCoordinate actualParticleCoordinateDirection
  rw [Finset.sum_eq_single j.1]
  · by_cases h:i.2=j.2
    · by_cases hk:i.1=j.1 <;> simp [Pi.single_apply,h,hk]
    · by_cases hk:i.1=j.1 <;> simp [Pi.single_apply,h,hk]
  · intro b hb hne
    simp [Pi.single_eq_of_ne hne]
  · simp

theorem actual_centered_coordinate_line_derivative (i j:I) (Y:Fin N→E) (z:Fin d→ℝ) (t:ℝ) :
    HasDerivAt (fun s=>actualCenteredCoordinate i (j.1.insertNth (j.2.insertNth s z) Y))
      (actualCenteredCoordinate i (actualParticleCoordinateDirection j.1 j.2)) t := by
  simp only [actual_centered_coordinate_CLM]
  exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (d+1)=>ℝ) i.2).comp (actualPhysicalRelativeCLM i.1)).hasFDerivAt.comp_hasDerivAt t
    (actual_particle_coordinate_path_derivative j.1 j.2 Y z t)

theorem actual_radius_sq_exact_centered_jet (i:I) (Y:Fin N→E) (z:Fin d→ℝ) (t:ℝ) :
    HasDerivAt (fun s=>actualPhysicalRadiusSq (i.1.insertNth (i.2.insertNth s z) Y))
      (2*actualCenteredCoordinate i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  let x:X:=i.1.insertNth (i.2.insertNth t z) Y
  have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j:I=>fun _=>(actual_centered_coordinate_line_derivative j i Y z t).pow 2)
  have hsum : (∑ j:I,(2:ℝ)*actualCenteredCoordinate j x*actualCenteredCoordinate j (actualParticleCoordinateDirection i.1 i.2))=
      2*actualCenteredCoordinate i x := by
    simp_rw [actual_centered_coordinate_direction]
    rw [Fintype.sum_prod_type]
    have he (k:Fin (N+1)) : (∑ j:Fin (d+1),2*actualCenteredCoordinate (k,j) x*
      (if j=i.2 then (if k=i.1 then 1 else 0)-((N+1:ℕ):ℝ)⁻¹ else 0))=
        2*actualCenteredCoordinate (k,i.2) x*((if k=i.1 then 1 else 0)-((N+1:ℕ):ℝ)⁻¹) := by
      rw [Finset.sum_eq_single i.2] <;> simp_all
    simp_rw [he]
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
    have hz := actual_centered_coordinate_sum_zero i.2 x
    rw [←Finset.mul_sum,hz,mul_zero,zero_mul,sub_zero]
    rw [Finset.sum_eq_single i.1] <;> simp_all
  norm_num [Pi.pow_apply] at h
  change HasDerivAt (fun s=>∑ j:I,(actualCenteredCoordinate j (i.1.insertNth (i.2.insertNth s z) Y))^2) (∑ j:I,2*actualCenteredCoordinate j x*actualCenteredCoordinate j (actualParticleCoordinateDirection i.1 i.2)) t at h
  rw [hsum] at h
  simpa only [actual_centered_coordinate_radius_sq,x] using h

#print axioms actual_centered_coordinate_CLM
#print axioms actual_centered_coordinate_sum_zero
#print axioms actual_centered_coordinate_radius_sq
#print axioms actual_centered_coordinate_direction
#print axioms actual_centered_coordinate_line_derivative
#print axioms actual_radius_sq_exact_centered_jet
end LiebFiniteSpinSewing
