import MuellerPhysicalIsometry
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open InnerProductSpace
open scoped Topology InnerProductSpace
namespace MuellerMartingale
noncomputable section
open MuellerPair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_line_second (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) :
    iteratedDeriv 2 (fun t : ℝ => f (x+t • v)) 0 =
      iteratedFDeriv ℝ 2 f x ![v,v] := by
  let b := ContinuousLinearMap.toSpanSingleton ℝ v
  let g : E → ℝ := fun y => f (x + y)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv 2 (g ∘ b) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, b.iteratedFDeriv_comp_right hg 0 (by norm_num)]
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have ht := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) 2 x (0 : E)
  have hg₂ : iteratedFDeriv ℝ 2 g 0 = iteratedFDeriv ℝ 2 f x := by simpa [g] using ht
  rw [hg₂]
  congr 1
  funext i
  fin_cases i <;> simp [b]

variable {d : ℕ}

theorem physical_tensor_laplacian (f g : Euc d → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : WithLp 2 (Euc d × Euc d)) :
    laplacian (fun w : WithLp 2 (Euc d × Euc d) => tensorTest f g w.ofLp) z =
      laplacian f z.ofLp.1 * g z.ofLp.2 + f z.ofLp.1 * laplacian g z.ofLp.2 := by
  let b := stdOrthonormalBasis ℝ (Euc d)
  let p := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc d) (Euc d)
  let F : WithLp 2 (Euc d × Euc d) → ℝ := fun w => tensorTest f g w.ofLp
  have hF : ContDiff ℝ 2 F :=
    (hf.comp (contDiff_fst.comp p.contDiff)).mul (hg.comp (contDiff_snd.comp p.contDiff))
  change laplacian F z = _
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.prod b),
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [Fintype.sum_sum_type]
  rw [Finset.sum_mul,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← along_line_second F hF, ← along_line_second f hf]
    have he : (fun t : ℝ => F (z + t • b.prod b (Sum.inl i))) =
      (fun t : ℝ => g z.ofLp.2 * f (z.ofLp.1+t • b i)) := by
      funext t
      simp [F,tensorTest,OrthonormalBasis.prod_apply,mul_comm]
    have hc : ContDiffAt ℝ 2 (fun t : ℝ => f (z.ofLp.1+t • b i)) 0 :=
      (hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
    rw [he]
    exact (iteratedDeriv_const_mul hc (g z.ofLp.2)).trans (mul_comm _ _)
  · apply Finset.sum_congr rfl
    intro i _
    rw [← along_line_second F hF, ← along_line_second g hg]
    have he : (fun t : ℝ => F (z + t • b.prod b (Sum.inr i))) =
      (fun t : ℝ => f z.ofLp.1 * g (z.ofLp.2+t • b i)) := by
      funext t
      simp [F,tensorTest,OrthonormalBasis.prod_apply]
    have hc : ContDiffAt ℝ 2 (fun t : ℝ => g (z.ofLp.2+t • b i)) 0 :=
      (hg.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
    rw [he]
    exact iteratedDeriv_const_mul hc _

#print axioms physical_tensor_laplacian
end
end MuellerMartingale
