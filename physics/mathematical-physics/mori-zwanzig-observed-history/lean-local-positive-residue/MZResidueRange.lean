import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix Filter Set
open scoped Topology BigOperators
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The image/kernel identity obtained directly from the actual two inverse
identities and the componentwise derivative of the analytic pencil. -/
theorem inverse_residue_range {G R : ℂ → Matrix I I ℂ}
    (hG : ∀ i j, DifferentiableAt ℂ (fun z => G z i j) 0)
    (hR : ∀ i j, ContinuousAt (fun z => R z i j) 0)
    (hLR : ∀ᶠ z : ℂ in 𝓝[≠] 0, G z * R z = z • 1)
    (hRL : ∀ᶠ z : ℂ in 𝓝[≠] 0, R z * G z = z • 1) :
    Set.range (R 0).mulVec = {a | (G 0) *ᵥ a=0} := by
  have hGR : G 0 * R 0 = 0 := by
    ext i j
    have hcont : ContinuousAt (fun z => (G z * R z) i j) 0 := by
      simp only [Matrix.mul_apply]
      exact (tendsto_finset_sum _ (fun k _ => (hG i k).continuousAt.tendsto.mul (hR k j).tendsto))
    have ht := hcont.continuousWithinAt (s := ({0}ᶜ : Set ℂ))
    have hx : Tendsto (fun z : ℂ => (z • (1 : Matrix I I ℂ)) i j) (𝓝[≠] 0) (𝓝 0) := by
      have hcont := ((continuous_id.mul (continuous_const : Continuous (fun _ : ℂ =>
        (1 : Matrix I I ℂ) i j))).continuousAt (x := 0)).continuousWithinAt (s := ({0}ᶜ : Set ℂ))
      simpa using hcont.tendsto
    exact tendsto_nhds_unique_of_eventuallyEq ht hx
      (hLR.mono (fun z hz => congrArg (fun A : Matrix I I ℂ => A i j) hz))
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    simp only [mem_setOf_eq,Matrix.mulVec_mulVec,hGR,zero_mulVec]
  · intro ha
    change G 0 *ᵥ a=0 at ha
    let V (z : ℂ) : I → ℂ := G z *ᵥ a
    let v (i : I) : ℂ := ∑ j, deriv (fun z => G z i j) 0 * a j
    have hV (i : I) : HasDerivAt (fun z => V z i) (v i) 0 := by
      unfold V v
      simpa only [Matrix.mulVec,dotProduct] using
        (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hG i j).hasDerivAt.mul_const (a j)))
    have hlim (i : I) : Tendsto (fun z : ℂ => z⁻¹*V z i) (𝓝[≠] 0) (𝓝 (v i)) := by
      have hi := (hasDerivAt_iff_tendsto_slope.mp (hV i))
      simpa only [slope_fun_def_field,sub_zero,div_eq_inv_mul,mul_comm,
        show V 0 i=0 from congrFun ha i] using hi
    refine ⟨v,?_⟩
    funext i
    have H : Tendsto (fun z : ℂ => (R z *ᵥ (fun j => z⁻¹*V z j)) i)
        (𝓝[≠] 0) (𝓝 ((R 0 *ᵥ v) i)) := by
      simp only [Matrix.mulVec,dotProduct]
      exact tendsto_finset_sum _ (fun j _ => ((hR i j).continuousWithinAt (s := ({0}ᶜ : Set ℂ))).tendsto.mul (hlim j))
    have he : (fun z : ℂ => (R z *ᵥ (fun j => z⁻¹*V z j)) i) =ᶠ[𝓝[≠] 0]
        (fun _ => a i) := by
      filter_upwards [hRL,self_mem_nhdsWithin] with z hz hne
      change z≠0 at hne
      have hv : R z *ᵥ (fun j => z⁻¹*V z j) = a := by
        change R z *ᵥ (z⁻¹ • (G z *ᵥ a)) = a
        rw [mulVec_smul,Matrix.mulVec_mulVec,hz,smul_mulVec,one_mulVec,smul_smul,inv_mul_cancel₀ hne,one_smul]
      exact congrFun hv i
    exact tendsto_nhds_unique_of_eventuallyEq H tendsto_const_nhds he

end MZResidue
