import LiebActualPhysicalHarrimanOrbitalEnergy

/-! Actual physical determinant kinetic bound of Lemma 3.
Every true changed column is controlled by the exact particle
kinetic integral and the actual AC orbital derivative bound.
The sum over every particle and every Cartesian derivative
is explicit and the constant is independent of mass/root. -/
set_option maxHeartbeats 3800000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators ComplexConjugate
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Z" => (Fin d→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualHarrimanKineticConstant (N : ℕ) : ℝ :=
  1+16*(∑ k : Fin (N+1),(2*Real.pi*((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2))^2)/((N+1:ℕ):ℝ)

theorem actual_Harriman_kinetic_constant_nonnegative (N : ℕ) :
    0≤actualHarrimanKineticConstant N := by
  unfold actualHarrimanKineticConstant
  positivity

theorem actual_harriman_physical_real_direction_kinetic
    (H : ActualHarrimanPhysicalInput d)
    (hMarg : ∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2)
    (j : Fin (d+1)) :
    (∑ i : Fin (N+1),∫ x,((H.config N).jet (i,j) x)^2)≤
      (∫ x,(H.df j x)^2)+
      (16*(∑ k : Fin (N+1),(2*Real.pi*((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2))^2)/((N+1:ℕ):ℝ))*
        (if j=0 then 1 else 0:ℝ)^2*(∫ t,(H.da t)^2) := by
  let u := actualCartesianHarrimanOrbital H.a H.m (N+1) H.f
  let du (k : Fin (N+1)) := actualCartesianHarrimanOrbitalJet H.a H.m (N+1) H.f H.df k j
  let M : ℝ := ((N+1:ℕ):ℝ)
  let C (k : Fin (N+1)) := (2*Real.pi*((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2))^2
  let v : ℝ := if j=0 then 1 else 0
  let A : ℝ := ∫ x,(H.df j x)^2
  let B : ℝ := ∫ t,(H.da t)^2
  have hM : 0<M := by unfold M; positivity
  have hOrth (k l : Fin (N+1)) := actual_physical_harriman_orthonormality (N:=N) H hMarg k l
  have hU (k : Fin (N+1)) := actual_physical_harriman_orbital_measurable_memLp (N:=N) H k
  have hK (i : Fin (N+1)) := actual_physical_normalized_column_kinetic H.m H.posMass.le u du
    (fun k l=>(hOrth k l).1) (fun k l=>(hOrth k l).2)
    (fun k=>(hU k).1) (fun k=>((hU k).2.2 j).1)
    (fun k=>(hU k).2.1) (fun k=>((hU k).2.2 j).2) i
  have hC (i : Fin (N+1)) : MemLp (fun x : X=>harrimanSlaterScale H.m N*changedColumnSlater i u du x) 2 := by
    have h := (actual_configuration_slater_memLp u (fun _=>du) (fun k=>(hU k).1)
      (fun _ k=>((hU k).2.2 j).1) (fun k=>(hU k).2.1) (fun _ k=>((hU k).2.2 j).2)).2 (i,j)
    exact h.const_mul _
  have hReal (i : Fin (N+1)) : (∫ x,((H.config N).jet (i,j) x)^2)≤
      ∫ x : X,‖harrimanSlaterScale H.m N*changedColumnSlater i u du x‖^2 := by
    apply integral_mono
      ((memLp_two_iff_integrable_sq ((H.config N).jetMem (i,j)).aestronglyMeasurable).mp ((H.config N).jetMem (i,j)))
      ((memLp_two_iff_integrable_sq_norm (hC i).aestronglyMeasurable).mp (hC i))
    intro x
    change ((harrimanSlaterScale H.m N*changedColumnSlater i u du x).re)^2≤_
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
      (Complex.abs_re_le_norm (harrimanSlaterScale H.m N*changedColumnSlater i u du x))
  have hSum : (∑ i : Fin (N+1),∫ x,((H.config N).jet (i,j) x)^2)≤
      (H.m/M)*(∑ k,∫ x,‖du k x‖^2) := by
    have hEq (i : Fin (N+1)) : (∫ x : X,‖harrimanSlaterScale H.m N*changedColumnSlater i u du x‖^2)=
        ((H.m/M)*(∑ k,∫ x,‖du k x‖^2))/M := by
      apply (eq_div_iff hM.ne').mpr
      simpa only [M,mul_comm] using hK i
    calc
      _ ≤ ∑ i : Fin (N+1),∫ x : X,‖harrimanSlaterScale H.m N*changedColumnSlater i u du x‖^2 :=
        Finset.sum_le_sum fun i _=>hReal i
      _ = _ := by
        simp only [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        change M*(((H.m/M)*(∑ k,∫ x,‖du k x‖^2))/M)=_
        field_simp [hM.ne']
  have hOne (k) : H.m*(∫ x,‖du k x‖^2)≤ A+16*C k*v^2*B :=
    actual_physical_harriman_orbital_direction_energy H k j
  have hOneSum := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>hOne k)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hOneSum
  have hSumC : (∑ k : Fin (N+1),16*C k*v^2*B)=16*(∑ k,C k)*v^2*B := by
    rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum]
  rw [hSumC] at hOneSum
  have hScaled := div_le_div_of_nonneg_right hOneSum hM.le
  change _≤A+(16*(∑ k,C k)/M)*v^2*B
  apply hSum.trans
  convert hScaled using 1 <;> unfold M <;> field_simp [hM.ne'] <;> ring

theorem actual_harriman_physical_full_kinetic
    (H : ActualHarrimanPhysicalInput d)
    (hMarg : ∀ᵐ t ∂volume,(∫ y : Z,(H.f ((0:Fin (d+1)).insertNth t y))^2)=(H.a t)^2)
    (hAenergy : (∫ t,(H.da t)^2)≤∑ j,∫ x,(H.df j x)^2) :
    (∑ i : I,∫ x,((H.config N).jet i x)^2)≤
      actualHarrimanKineticConstant N*(∑ j,∫ x,(H.df j x)^2) := by
  let C : ℝ := 16*(∑ k : Fin (N+1),(2*Real.pi*((k:ℕ)-(((N+1:ℕ):ℝ)-1)/2))^2)/((N+1:ℕ):ℝ)
  have hC : 0≤C := by unfold C; positivity
  let A (j : Fin (d+1)) := ∫ x,(H.df j x)^2
  let B : ℝ := ∫ t,(H.da t)^2
  have hDir (j) := actual_harriman_physical_real_direction_kinetic (N:=N) H hMarg j
  have hEq : (∑ i : I,∫ x,((H.config N).jet i x)^2)=
      ∑ j : Fin (d+1),∑ i : Fin (N+1),∫ x,((H.config N).jet (i,j) x)^2 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  rw [hEq]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hDir j)
  change (∑ j : Fin (d+1),∑ i : Fin (N+1),∫ x,((H.config N).jet (i,j) x)^2)≤
    ∑ j,(A j+C*(if j=0 then 1 else 0:ℝ)^2*B) at h
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum] at h
  have hv : (∑ j : Fin (d+1),(if j=0 then 1 else 0:ℝ)^2)=1 := by
    simp [apply_ite]
  rw [hv,mul_one] at h
  change _≤(1+C)*(∑ j,A j)
  have he : B≤∑ j,A j := hAenergy
  nlinarith only [h,mul_le_mul_of_nonneg_left he hC]

#print axioms actual_Harriman_kinetic_constant_nonnegative
#print axioms actual_harriman_physical_real_direction_kinetic
#print axioms actual_harriman_physical_full_kinetic
end LiebFiniteSpinSewing
