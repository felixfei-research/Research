import NeutralFrohlichActualRadialDivergence

/-! Actual regularized short-vector weak divergence identity
against any C¹ scalar test on physical space. Compact support is
provided by the cutoff; no distributional identity is assumed. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

theorem actual_regularized_radial_weak_zero (ε:ℝ) (hε:0<ε)
    (χ:ℝ→ℝ) (hχ:ContDiff ℝ 1 χ) (hcut:∀ t>(1/4:ℝ),χ t=0)
    (φ:PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ) :
    (∫ x,φ x*regularizedRadialDiv ε χ x+
      ∑ l,regularizedRadialH ε χ l x*fderiv ℝ φ x (physBasis l))=0 := by
  let F (l:Fin 3) (x:PhysSpace) := regularizedRadialH ε χ l x*φ x
  have hF (l:Fin 3) : ContDiff ℝ 1 (F l):=(regularized_radial_H_contDiff ε hε χ hχ l).mul hφ
  have hFs (l:Fin 3) : HasCompactSupport (F l):=(regularized_radial_H_compact ε χ hcut l).mul_right
  have hFi (l:Fin 3) : Integrable (fun x=>fderiv ℝ (F l) x (physBasis l)) volume :=
    (((contDiff_one_iff_fderiv.mp (hF l)).2).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hFs l).fderiv_apply ℝ (physBasis l))
  have he (x:PhysSpace) : φ x*regularizedRadialDiv ε χ x+
      ∑ l,regularizedRadialH ε χ l x*fderiv ℝ φ x (physBasis l)=
      ∑ l,fderiv ℝ (F l) x (physBasis l) := by
    rw [←regularized_radial_divergence_formula ε hε χ hχ,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    change _ = fderiv ℝ (regularizedRadialH ε χ l * φ) x (physBasis l)
    rw [fderiv_mul ((regularized_radial_H_contDiff ε hε χ hχ l).differentiable le_rfl x)
      (hφ.differentiable le_rfl x)]
    simp
    <;> ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun l _=>hFi l)]
  calc
    _ = ∑ l:Fin 3,(0:ℝ) := Finset.sum_congr rfl fun l _ => actual_directional_integral_zero _ (hF l) (hFs l) _
    _ = 0 := by simp

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_regularized_radial_weak_zero
