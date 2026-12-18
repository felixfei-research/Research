import CircleKinematics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Real Set Function Filter
open scoped ContDiff Topology Manifold
noncomputable section
namespace VirasoroCircleLift

abbrev P := ℝ × ℝ

def triangular (A : P → ℝ) (p : P) : P := (p.1,A p)

theorem triangular_inv_deriv {A : P → ℝ} (hA : ContDiff ℝ ∞ A) (p : P)
    (hp : spacePartial A p ≠ 0) :
    ∃ E : P ≃L[ℝ] P, HasFDerivAt (triangular A) (E : P →L[ℝ] P) p := by
  let T : P →L[ℝ] P := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ A p)
  have hinj : Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    have hf : x.1 = 0 := congrArg Prod.fst hx
    have hs : fderiv ℝ A p x = 0 := congrArg Prod.snd hx
    have he : x = x.2 • ((0,1):P) := by
      apply Prod.ext
      · simpa using hf
      · simp
    rw [he,map_smul] at hs
    change x.2 * spacePartial A p = 0 at hs
    exact Prod.ext hf ((mul_eq_zero.mp hs).resolve_right hp)
  let E : P ≃L[ℝ] P :=
    (LinearEquiv.ofBijective T.toLinearMap ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  refine ⟨E,?_⟩
  exact (hasFDerivAt_fst (p := p)).prodMk (hA.differentiable (by simp) p).hasFDerivAt

theorem local_triangular_inverse {A : P → ℝ} (hA : ContDiff ℝ ∞ A) (p : P)
    (hp : spacePartial A p ≠ 0) :
    ∃ U : Set P, IsOpen U ∧ triangular A p ∈ U ∧
      ∃ B : P → P, ContDiffOn ℝ ∞ B U ∧ ∀ q ∈ U, triangular A (B q) = q := by
  obtain ⟨E,dE⟩ := triangular_inv_deriv hA p hp
  have hF : ContDiff ℝ ∞ (triangular A) := contDiff_fst.prodMk hA
  let e := hF.contDiffAt.toOpenPartialHomeomorph (triangular A) dE (by simp)
  let S : Set P := {r | spacePartial A r ≠ 0}
  have hS : IsOpen S := isClosed_singleton.isOpen_compl.preimage (spacePartial_smooth hA).continuous
  let U : Set P := e.target ∩ e.symm ⁻¹' S
  have hU : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target hS
  have hmem := ContDiffAt.image_mem_toOpenPartialHomeomorph_target hF.contDiffAt dE (by simp)
  have hm : triangular A p ∈ U := by
    refine ⟨hmem,?_⟩
    have HS : p ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hF.contDiffAt dE (by simp)
    change spacePartial A (e.symm (e p)) ≠ 0
    rw [e.left_inv HS]
    exact hp
  refine ⟨U,hU,hm,e.symm,?_,fun q hq => e.right_inv hq.1⟩
  intro q hq
  obtain ⟨E',dE'⟩ := triangular_inv_deriv hA (e.symm q) hq.2
  exact (e.contDiffAt_symm hq.1 dE' hF.contDiffAt).contDiffWithinAt

#print axioms local_triangular_inverse
end VirasoroCircleLift
