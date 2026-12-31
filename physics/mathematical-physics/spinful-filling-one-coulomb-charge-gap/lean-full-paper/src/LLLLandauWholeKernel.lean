import LLLLandauKernelDimension
import LLLThetaUnfold
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped InnerProductSpace Topology BigOperators
set_option maxHeartbeats 800000

def landauFirstLinear (L : ℝ) : LandauAmbient L →ₗ[ℂ] LandauL2 L where
  toFun := landauGraphFirst
  map_add' := by intro x y; simp [landauGraphFirst,smul_add]; abel
  map_smul' := by
    intro c x
    simp only [landauGraphFirst,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_sub,smul_smul]
    rw [mul_comm I c]

def landauGroundSubmodule (L : ℝ) : Submodule ℂ (LandauAmbient L) :=
  landauH1Submodule L ⊓ LinearMap.ker (landauFirstLinear L)

theorem landau_ground_mem {L : ℝ} {z : LandauAmbient L} :
    z∈landauGroundSubmodule L ↔ z∈landauH1 L ∧ landauGraphFirst z=0 := Iff.rfl

def landauGroundValue (L : ℝ) : landauGroundSubmodule L →ₗ[ℂ] LandauL2 L where
  toFun z := z.1.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def landauAmplitude (L a : ℝ) (M : ℕ) : landauGroundSubmodule L →ₗ[ℂ] (Fin M→ℂ) where
  toFun z i := landauWeightedMean a (i.val:ℤ) z.1.1
  map_add' := by
    intro x y; funext i
    simp [landauWeightedMean,landauPair,inner_add_right,mul_add]
  map_smul' := by
    intro c x; funext i
    simp [landauWeightedMean,landauPair,inner_smul_right,smul_eq_mul]
    ring

theorem landau_amplitude_injective {a L : ℝ} {M : ℕ} (hM : 0<M)
    (hL : 0<L) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L) :
    Function.Injective (landauAmplitude L a M) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro z h
  have hz := landau_ground_mem.mp z.2
  have H := landau_kernel_zero_means hM hL hd hgrid hz.1 hz.2
    (fun i => congrFun h i)
  exact Subtype.ext H

def landauThetaLp {M : ℕ} [NeZero M] (a L : ℝ) (u : ZMod M) : LandauL2 L :=
  landauToLp L (landauTheta a L (centeredResidue u))

theorem landau_thetaLp_orthonormal {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) :
    Orthonormal ℂ (landauThetaLp (M:=M) a L) := by
  rw [orthonormal_iff_ite]
  intro u v
  have hu : Continuous (landauTheta a L (centeredResidue u)) := (landau_theta_smooth hL _).continuous
  have hv : Continuous (landauTheta a L (centeredResidue v)) := (landau_theta_smooth hL _).continuous
  have hU := landau_ToLp_ae (landau_square_memLp hu L)
  have hV := landau_ToLp_ae (landau_square_memLp hv L)
  rw [MeasureTheory.L2.inner_def]
  have E : (∫ p, ⟪landauThetaLp a L u p,landauThetaLp a L v p⟫_ℂ ∂landauSquareMeasure L) =
      ∫ p, star (landauTheta a L (centeredResidue u) p)*landauTheta a L (centeredResidue v) p ∂landauSquareMeasure L := by
    apply integral_congr_ae
    filter_upwards [hU,hV] with p hp hq
    change landauThetaLp a L u p = _ at hp
    change landauThetaLp a L v p = _ at hq
    rw [hp,hq,RCLike.inner_apply,starRingEnd_apply,mul_comm]
  rw [E]
  have I := landau_square_integrable (hu.star.mul hv) L
  unfold landauSquareMeasure at I ⊢
  rw [integral_prod _ I]
  exact actual_torus_theta_orthonormal hL ha hd hgrid harea u v

def landauThetaGround {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L) (u : ZMod M) :
    landauGroundSubmodule L :=
  ⟨landauGraph L (landauTheta a L (centeredResidue u)),
    landau_ground_mem.mpr (landau_theta_graph_kernel hL hd hgrid _)⟩

theorem landau_theta_ground_span {M : ℕ} [NeZero M] {a L : ℝ}
    (hL : 1≤L) (ha : 0<a) (hd : a*L=2*Real.pi) (hgrid : (M:ℝ)*a=L)
    (harea : (M:ℝ)*a^2=2*Real.pi) :
    Submodule.span ℂ (range (landauThetaGround hL hd hgrid)) = ⊤ := by
  have hM : 0<M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hA := landau_amplitude_injective hM (by linarith : 0<L) hd hgrid
  letI : FiniteDimensional ℂ (landauGroundSubmodule L) := FiniteDimensional.of_injective _ hA
  have B := LinearMap.finrank_le_finrank_of_injective hA
  have C : Module.finrank ℂ (landauGroundSubmodule L) ≤ M := by simpa using B
  have hOr := landau_thetaLp_orthonormal hL ha hd hgrid harea
  have I : LinearIndependent ℂ (landauThetaGround hL hd hgrid) :=
    LinearIndependent.of_comp (landauGroundValue L) hOr.linearIndependent
  have H := I.fintype_card_le_finrank
  have H' : M≤Module.finrank ℂ (landauGroundSubmodule L) := by simpa using H
  exact I.span_eq_top_of_card_eq_finrank' (by simp; omega)

#print axioms landau_amplitude_injective
#print axioms landau_thetaLp_orthonormal
#print axioms landau_theta_ground_span
end
end LLLCharge
