import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic

/-! Actual L² radius ball and distributional gauge projection of section 2.
The test vectors are supplied as exact pairs: the smooth test value and
its negative formal-adjoint derivative in the appropriate L² spaces.
This cut proves dΠ=d for every such weak pairing, without a Fourier
synthesis premise. The later identification with the physical coclosed
range is separate. -/
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin

local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

variable {Q U E T : Type*} [MeasurableSpace Q]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (μ : Measure Q)
abbrev H2 (V : Type*) [NormedAddCommGroup V] := Lp V 2 μ

def pointRadius (R : ℝ) : Set (H2 μ E) :=
  {z | ∀ᵐ x ∂μ, ‖z x‖≤R}

theorem pointRadius_convex (R : ℝ) : Convex ℝ (pointRadius (E:=E) μ R) := by
  rw [convex_iff_add_mem]
  intro z hz w hw s t hs ht hst
  change ∀ᵐ x ∂μ, ‖(s • z+t • w) x‖ ≤ R
  filter_upwards [hz,hw,Lp.coeFn_add (s • z) (t • w),Lp.coeFn_smul s z,Lp.coeFn_smul t w] with x hzx hwx hadd hsx htx
  change (s • z+t • w) x=(s • z) x+(t • w) x at hadd
  change (s • z) x=s • z x at hsx
  change (t • w) x=t • w x at htx
  rw [hadd,hsx,htx]
  calc
    _ ≤ ‖s • z x‖+‖t • w x‖ := norm_add_le _ _
    _ = s*‖z x‖+t*‖w x‖ := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,abs_of_nonneg ht]
    _ ≤ s*R+t*R := add_le_add (mul_le_mul_of_nonneg_left hzx hs) (mul_le_mul_of_nonneg_left hwx ht)
    _ = R := by rw [←add_mul,hst,one_mul]

theorem pointRadius_closed (R : ℝ) : IsClosed (pointRadius (E:=E) μ R) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z w hz hw
  obtain ⟨j, -, hj⟩ := (tendstoInMeasure_of_tendsto_Lp hw).exists_seq_tendsto_ae
  have hbounds : ∀ᵐ x ∂μ,∀ n : ℕ,‖z n x‖≤R := ae_all_iff.mpr hz
  change ∀ᵐ x ∂μ,‖w x‖≤R
  filter_upwards [hj,hbounds] with x hlim hx
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall (fun n=>hx (j n)))

theorem pointRadius_norm_bound [IsProbabilityMeasure μ] (R : ℝ) (hR : 0≤R)
    (z : H2 μ E) (hz : z∈pointRadius μ R) : ‖z‖≤R := by
  have h1 : measureUnivNNReal μ=1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal]
    simp
  simpa [h1] using Lp.norm_le_of_ae_bound hR hz

def weakExteriorTestMap (W : T→H2 μ U) : H2 μ U→ₗ[ℝ] (T→ℝ) where
  toFun v φ := ⟪W φ,v⟫
  map_add' v w := by funext φ; exact inner_add_right _ _ _
  map_smul' s v := by funext φ; exact real_inner_smul_right _ _ _

def weakExteriorKernel (W : T→H2 μ U) : Submodule ℝ (H2 μ U) :=
  LinearMap.ker (weakExteriorTestMap μ W)

theorem weakExteriorKernel_closed (W : T→H2 μ U) :
    IsClosed (weakExteriorKernel μ W : Set (H2 μ U)) := by
  have h : (weakExteriorKernel μ W : Set (H2 μ U)) =
    ⋂ φ : T, {v : H2 μ U | ⟪W φ,v⟫=0} := by
      ext v
      simp only [weakExteriorKernel,LinearMap.mem_ker,Set.mem_iInter,mem_setOf_eq]
      constructor
      · intro h φ; exact congrFun h φ
      · intro h; funext φ; exact h φ
  rw [h]
  exact isClosed_iInter (fun φ=>isClosed_eq ((innerSL ℝ (W φ)).continuous) continuous_const)

def weakGaugePi (W : T→H2 μ U) : H2 μ U→L[ℝ] H2 μ U :=
  (weakExteriorKernel μ W)ᗮ.starProjection

theorem weakGaugePi_mem (W : T→H2 μ U) (v : H2 μ U) :
    weakGaugePi μ W v ∈ (weakExteriorKernel μ W)ᗮ :=
  (weakExteriorKernel μ W)ᗮ.starProjection_apply_mem v

theorem weakGaugePi_idem (W : T→H2 μ U) (v : H2 μ U) :
    weakGaugePi μ W (weakGaugePi μ W v)=weakGaugePi μ W v :=
  (Submodule.starProjection_eq_self_iff (K := (weakExteriorKernel μ W)ᗮ)).mpr (weakGaugePi_mem μ W v)

theorem weakGaugePi_selfadjoint (W : T→H2 μ U) (v w : H2 μ U) :
    ⟪weakGaugePi μ W v,w⟫=⟪v,weakGaugePi μ W w⟫ :=
  Submodule.inner_starProjection_left_eq_right (weakExteriorKernel μ W)ᗮ v w

theorem weakGaugePi_remainder (W : T→H2 μ U) (v : H2 μ U) :
    v-weakGaugePi μ W v ∈ weakExteriorKernel μ W := by
  let K := weakExteriorKernel μ W
  letI : CompleteSpace K := (weakExteriorKernel_closed μ W).isComplete.completeSpace_coe
  have h : v-Kᗮ.starProjection v∈Kᗮᗮ := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) v
  rw [Submodule.orthogonal_orthogonal (K:=K)] at h
  exact h

theorem literal_dPi_equals_d (W : T→H2 μ U) (v : H2 μ U) :
    weakExteriorTestMap μ W (weakGaugePi μ W v)=weakExteriorTestMap μ W v := by
  have h : weakExteriorTestMap μ W (v-weakGaugePi μ W v)=0 := weakGaugePi_remainder μ W v
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

#print axioms IwaniecMartin.pointRadius_convex
#print axioms IwaniecMartin.pointRadius_closed
#print axioms IwaniecMartin.pointRadius_norm_bound
#print axioms IwaniecMartin.weakExteriorKernel_closed
#print axioms IwaniecMartin.literal_dPi_equals_d
end IwaniecMartin
