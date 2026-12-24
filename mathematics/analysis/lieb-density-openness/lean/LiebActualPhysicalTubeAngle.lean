import LiebActualDirichletAddAndSpinMain
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The cutoff angle in the paper is now a literal smooth function of
the full Cartesian configuration. Using a smooth transition of R²/ell²
avoids differentiating the square-root radius at the particle diagonal.
For nonnegative radius it is exactly gamma(R/ell). -/
noncomputable section
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal ContDiff BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))
local notation "P" => Position (d+1)

def actualPhysicalPositionCLM : E→L[ℝ] P :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1)=>ℝ)).symm.toContinuousLinearMap

def actualPhysicalParticleCLM (k : Fin (N+1)) : X→L[ℝ] P :=
  actualPhysicalPositionCLM.comp (ContinuousLinearMap.proj k)

def actualPhysicalCenterCLM : X→L[ℝ] P :=
  ((N+1:ℕ):ℝ)⁻¹ • ∑ k,actualPhysicalParticleCLM k

def actualPhysicalRelativeCLM (k : Fin (N+1)) : X→L[ℝ] P :=
  actualPhysicalParticleCLM k-actualPhysicalCenterCLM

def actualPhysicalRadiusSq (x : X) : ℝ :=
  ∑ k,‖actualPhysicalRelativeCLM k x‖^2

theorem actual_physical_relative_CLM_apply (k : Fin (N+1)) (x : X) :
    actualPhysicalRelativeCLM k x=(WithLp.toLp 2 (x k) : P)-center (fun i=>(WithLp.toLp 2 (x i) : P)) := by
  simp only [actualPhysicalRelativeCLM,actualPhysicalParticleCLM,actualPhysicalCenterCLM,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,center]
  rfl

theorem actual_physical_radius_sq_nonnegative (x : X) : 0≤actualPhysicalRadiusSq x :=
  Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem actual_physical_radius_sq_eq (x : X) : actualPhysicalRadiusSq x=(actualPhysicalConfigRadius x)^2 := by
  unfold actualPhysicalConfigRadius radius actualPhysicalRadiusSq
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  simp_rw [actual_physical_relative_CLM_apply]

theorem actual_physical_radius_nonnegative (x : X) : 0≤actualPhysicalConfigRadius x :=
  Real.sqrt_nonneg _

theorem actual_physical_radius_sq_smooth : ContDiff ℝ ∞ (actualPhysicalRadiusSq : X→ℝ) := by
  unfold actualPhysicalRadiusSq
  exact ContDiff.sum (𝕜:=ℝ) (s:=Finset.univ) (fun k _=>(actualPhysicalRelativeCLM k).contDiff.norm_sq (𝕜:=ℝ))

def actualTubeGamma (t : ℝ) : ℝ :=
  Real.pi/2*Real.smoothTransition ((t^2-1)/3)

def actualPhysicalTubeAngle (ell : ℝ) (x : X) : ℝ :=
  Real.pi/2*Real.smoothTransition ((actualPhysicalRadiusSq x/ell^2-1)/3)

theorem actual_physical_tube_angle_gamma (ell : ℝ) (x : X) :
    actualPhysicalTubeAngle ell x=actualTubeGamma (actualPhysicalConfigRadius x/ell) := by
  simp [actualPhysicalTubeAngle,actualTubeGamma,actual_physical_radius_sq_eq,div_pow]

theorem actual_physical_tube_angle_smooth (ell : ℝ) :
    ContDiff ℝ ∞ (actualPhysicalTubeAngle ell : X→ℝ) := by
  unfold actualPhysicalTubeAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((actual_physical_radius_sq_smooth.div_const _).sub contDiff_const).div_const _))

theorem actual_physical_tube_angle_range (ell : ℝ) (x : X) :
    0≤actualPhysicalTubeAngle ell x ∧ actualPhysicalTubeAngle ell x≤Real.pi/2 := by
  unfold actualPhysicalTubeAngle
  exact ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

theorem actual_physical_tube_angle_zero (ell : ℝ) (hℓ : 0<ell) (x : X)
    (h : actualPhysicalConfigRadius x≤ell) : actualPhysicalTubeAngle ell x=0 := by
  have hsq := (sq_le_sq₀ (actual_physical_radius_nonnegative x) hℓ.le).mpr h
  have hb : actualPhysicalRadiusSq x/ell^2≤1 := by
    rw [actual_physical_radius_sq_eq]
    exact (div_le_iff₀ (sq_pos_of_pos hℓ)).mpr (by simpa using hsq)
  unfold actualPhysicalTubeAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

theorem actual_physical_tube_angle_full (ell : ℝ) (hℓ : 0<ell) (x : X)
    (h : 2*ell≤actualPhysicalConfigRadius x) : actualPhysicalTubeAngle ell x=Real.pi/2 := by
  have hsq := (sq_le_sq₀ (by positivity : 0≤2*ell) (actual_physical_radius_nonnegative x)).mpr h
  have hb : 4≤actualPhysicalRadiusSq x/ell^2 := by
    rw [actual_physical_radius_sq_eq]
    exact (le_div_iff₀ (sq_pos_of_pos hℓ)).mpr (by nlinarith only [hsq])
  unfold actualPhysicalTubeAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem actual_physical_tube_angle_perm (ell : ℝ) (σ : Equiv.Perm (Fin (N+1))) (x : X) :
    actualPhysicalTubeAngle ell (fun k=>x (σ k))=actualPhysicalTubeAngle ell x := by
  simp only [actualPhysicalTubeAngle,actual_physical_radius_sq_eq,actualPhysicalConfigRadius]
  have he := radius_perm σ (fun i=>(WithLp.toLp 2 (x i) : P))
  rw [show radius (fun i : Fin (N+1)=>WithLp.toLp 2 (x (σ i)))=radius (fun i=>WithLp.toLp 2 (x i)) from he]

#print axioms actual_physical_relative_CLM_apply
#print axioms actual_physical_radius_sq_nonnegative
#print axioms actual_physical_radius_sq_eq
#print axioms actual_physical_radius_nonnegative
#print axioms actual_physical_radius_sq_smooth
#print axioms actual_physical_tube_angle_gamma
#print axioms actual_physical_tube_angle_smooth
#print axioms actual_physical_tube_angle_range
#print axioms actual_physical_tube_angle_zero
#print axioms actual_physical_tube_angle_full
#print axioms actual_physical_tube_angle_perm
end LiebFiniteSpinSewing
