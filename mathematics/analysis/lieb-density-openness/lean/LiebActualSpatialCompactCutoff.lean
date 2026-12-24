import LiebActualHilbertSaturationGraph

/-! True spatial compact cutoffs on physical Cartesian configuration
space, formed from a finite product of a concrete smooth plateau bump.
A single base derivative bound gives all scaled Cartesian derivatives
as O(1/R); (not just formal support). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualSpatialBox (R : ℝ) : Set X := {x|∀ i j, x i j∈Icc (-2*R) (2*R)}
def actualSpatialCutoff (R : ℝ) (x:X) := ∏ i : I,actualLatticeBump (R⁻¹*x i.1 i.2)
def actualSpatialCutoffJet (R : ℝ) (i:I) (x:X) :=
  R⁻¹*fderiv ℝ (actualSpatialCutoff (N:=N) (d:=d) 1) (R⁻¹ • x) (actualParticleCoordinateDirection i.1 i.2)

theorem actual_spatial_box_compact (R : ℝ) : IsCompact (actualSpatialBox (N:=N) (d:=d) R) :=
  isCompact_pi_infinite (fun _=>isCompact_pi_infinite (fun _=>isCompact_Icc))

theorem actual_spatial_cutoff_smooth (R : ℝ) : ContDiff ℝ (↑(⊤:ℕ∞)) (actualSpatialCutoff (N:=N) (d:=d) R) := by
  unfold actualSpatialCutoff
  have h (S : Finset I) : ContDiff ℝ (↑(⊤:ℕ∞)) (fun x:X=>∏ i∈S,actualLatticeBump (R⁻¹*x i.1 i.2)) := by
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (↑(⊤:ℕ∞)) (fun _ : X=>(1:ℝ)))
    | @insert i S hi ih =>
      have hC := actual_lattice_bump_properties.2.2.2.comp
        ((contDiff_const (c:=R⁻¹)).mul ((contDiff_apply ℝ ℝ i.2).comp (contDiff_apply ℝ E i.1)))
      simpa only [Finset.prod_insert hi] using hC.mul ih
  exact h Finset.univ

theorem actual_spatial_cutoff_bounds (R : ℝ) (x:X) :
    0≤actualSpatialCutoff R x ∧ actualSpatialCutoff R x≤1 :=
  ⟨Finset.prod_nonneg (fun i _=>(actual_lattice_bump_properties.1 (R⁻¹*x i.1 i.2)).1),
   Finset.prod_le_one (fun i _=>(actual_lattice_bump_properties.1 (R⁻¹*x i.1 i.2)).1)
     (fun i _=>(actual_lattice_bump_properties.1 (R⁻¹*x i.1 i.2)).2)⟩

theorem actual_spatial_cutoff_zero (R : ℝ) (hR : 0<R) (x:X) (hx : x∉actualSpatialBox R) :
    actualSpatialCutoff R x=0 := by
  simp only [actualSpatialBox,Set.mem_setOf_eq,not_forall] at hx
  obtain ⟨i,j,hij⟩ := hx
  have h : 2*R≤|x i j| := by
    rw [Set.mem_Icc,not_and_or] at hij
    rcases hij with hl|hu
    · rw [abs_of_neg (by linarith : x i j<0)]
      linarith
    · rw [abs_of_pos (by linarith [lt_of_not_ge hu] : 0<x i j)]
      exact (lt_of_not_ge hu).le
  apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
  apply actual_lattice_bump_properties.2.2.1
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hR.le),←div_eq_inv_mul]
  exact (le_div_iff₀ hR).mpr h

theorem actual_spatial_cutoff_compact (R : ℝ) (hR : 0<R) :
    HasCompactSupport (actualSpatialCutoff (N:=N) (d:=d) R) :=
  HasCompactSupport.intro (actual_spatial_box_compact R) (fun x hx=>actual_spatial_cutoff_zero R hR x hx)

theorem actual_spatial_cutoff_scaled (R : ℝ) (x:X) :
    actualSpatialCutoff R x=actualSpatialCutoff 1 (R⁻¹ • x) := by
  simp [actualSpatialCutoff,Pi.smul_apply,smul_eq_mul]

theorem actual_spatial_cutoff_jet (R : ℝ) (i:I) Y z t :
    HasDerivAt (fun s=>actualSpatialCutoff R (i.1.insertNth (i.2.insertNth s z) Y))
      (actualSpatialCutoffJet R i (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  have hD := (actual_spatial_cutoff_smooth (N:=N) (d:=d) 1).differentiable (by simp)
  have h := (hD _).hasFDerivAt.comp_hasDerivAt t
    ((actual_particle_coordinate_path_derivative i.1 i.2 Y z t).const_smul R⁻¹)
  convert h using 1
  · funext a
    exact actual_spatial_cutoff_scaled R _
  · simp only [actualSpatialCutoffJet,map_smul,smul_eq_mul,Pi.smul_apply]

theorem actual_spatial_cutoff_jet_continuous (R : ℝ) (i:I) :
    Continuous (actualSpatialCutoffJet R i) := by
  unfold actualSpatialCutoffJet
  exact continuous_const.mul ((((actual_spatial_cutoff_smooth (N:=N) (d:=d) 1).continuous_fderiv (by simp)).comp
      (continuous_const.smul continuous_id)).clm_apply continuous_const)

theorem actual_spatial_cutoff_jet_bound :
    ∃ C:ℝ,0≤C ∧ ∀ R>0,∀ (i:I) (x:X),‖actualSpatialCutoffJet R i x‖≤C/R := by
  have hC := (actual_spatial_cutoff_compact (N:=N) (d:=d) 1 (by norm_num)).fderiv ℝ
  obtain ⟨C,hC⟩ := hC.exists_bound_of_continuous ((actual_spatial_cutoff_smooth (N:=N) (d:=d) 1).continuous_fderiv (by simp))
  let M := ∑ i:I,‖actualParticleCoordinateDirection i.1 i.2‖
  have hM : 0≤M := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hCn : 0≤C := (norm_nonneg _).trans (hC 0)
  refine ⟨C*M,mul_nonneg hCn hM,?_⟩
  intro R hR i x
  have hi : ‖actualParticleCoordinateDirection i.1 i.2‖≤M :=
    Finset.single_le_sum (s:=Finset.univ) (fun j _=>norm_nonneg (actualParticleCoordinateDirection j.1 j.2)) (Finset.mem_univ i)
  have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ (actualSpatialCutoff 1) (R⁻¹ • x)) (actualParticleCoordinateDirection i.1 i.2)).trans
    (mul_le_mul (hC (R⁻¹ • x)) hi (norm_nonneg _) hCn)
  rw [actualSpatialCutoffJet,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  calc
    _ ≤ R⁻¹*(C*M) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
    _ = _ := by ring
#print axioms actual_spatial_box_compact
#print axioms actual_spatial_cutoff_smooth
#print axioms actual_spatial_cutoff_bounds
#print axioms actual_spatial_cutoff_zero
#print axioms actual_spatial_cutoff_compact
#print axioms actual_spatial_cutoff_scaled
#print axioms actual_spatial_cutoff_jet
#print axioms actual_spatial_cutoff_jet_continuous
#print axioms actual_spatial_cutoff_jet_bound
end LiebFiniteSpinSewing
