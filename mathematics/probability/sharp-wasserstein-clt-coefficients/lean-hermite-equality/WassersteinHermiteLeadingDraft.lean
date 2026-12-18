import WassersteinHermiteHomogeneousRankDraft
import WassersteinHermiteVariationDraft

noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def CubicTensor.leftMap (K : CubicTensor E) : E →L[ℝ] (E →L[ℝ] E) where
  toLinearMap := {
    toFun := fun x => (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (K.form x)
    map_add' := by intro x y; ext v; simp
    map_smul' := by intro t x; ext v; simp }
  cont := by
    change Continuous (fun x : E => _)
    exact continuous_const.clm_comp K.form.continuous

@[simp] theorem CubicTensor.leftMap_apply (K : CubicTensor E) (x y : E) :
    K.leftMap x y = K.bilin x y := rfl

def CubicTensor.hermiteField (K : CubicTensor E) (tr : E) (x : E) : E :=
  (1/6:ℝ) • (K.bilin x x-tr)

theorem CubicTensor.hermiteField_deriv (K : CubicTensor E) (tr x : E) :
    HasFDerivAt (K.hermiteField tr) ((1/3:ℝ) • K.leftMap x) x := by
  have h := (K.leftMap.hasFDerivAt (x:=x)).clm_apply (hasFDerivAt_id x)
  convert ((h.sub_const tr).const_smul (1/6:ℝ)) using 1
  · ext u
    simp [ContinuousLinearMap.flip_apply,K.bilin_comm u x]
    module

set_option maxHeartbeats 1000000 in
theorem CubicTensor.eikonal_from_centered_field (K : CubicTensor E) (tr : E)
    (h : ∀ x u v,
      inner ℝ (K.hermiteField tr x) (K.bilin x u) * inner ℝ (K.hermiteField tr x) v =
      inner ℝ (K.hermiteField tr x) (K.bilin x v) * inner ℝ (K.hermiteField tr x) u) :
    ∀ x e, K.cubic x * inner ℝ (K.bilin x x) (K.bilin x e) =
      inner ℝ (K.bilin x x) (K.bilin x x) * K.form x x e := by
  intro x e
  have hh (s : ℝ) (hs : s≠0) :
      inner ℝ (s^2 • K.bilin x x-tr) (K.bilin x e) *
        inner ℝ (s^2 • K.bilin x x-tr) x =
      inner ℝ (s^2 • K.bilin x x-tr) (K.bilin x x) *
        inner ℝ (s^2 • K.bilin x x-tr) e := by
    have h0 := h (s • x) e x
    simp only [CubicTensor.hermiteField,K.bilin_smul_left,K.bilin_smul_right,smul_smul,
      real_inner_smul_left,real_inner_smul_right] at h0
    have h1 : s*(inner ℝ ((s*s) • K.bilin x x-tr) (K.bilin x e) *
        inner ℝ ((s*s) • K.bilin x x-tr) x -
        inner ℝ ((s*s) • K.bilin x x-tr) (K.bilin x x) *
        inner ℝ ((s*s) • K.bilin x x-tr) e)=0 := by linear_combination 36 * h0
    simpa only [pow_two] using sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hs)
  have h1 := hh 1 (by norm_num)
  have h2 := hh 2 (by norm_num)
  have h3 := hh 3 (by norm_num)
  simp only [inner_sub_left,real_inner_smul_left] at h1 h2 h3
  rw [CubicTensor.cubic,← K.inner_bilin x x x,← K.inner_bilin x x e]
  linear_combination h1/24 - h2/15 + h3/40
#print axioms CubicTensor.eikonal_from_centered_field
end WassersteinHermite
