import GinibreEdgeCriticalCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open MeasureTheory Filter Set
open scoped Topology Real SchwartzMap ContDiff
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

def edgeModeReal (n j : ℕ) : 𝓢(ℝ,ℝ) :=
  bulkPhysicalSchwartzReal (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) j

lemma edgeModeReal_coe (n j : ℕ) (v : ℝ) : (edgeModeReal n j v : ℂ) = edgeHermiteMode n j v := by
  rw [← bulkSchwartzCastReal_apply,show bulkSchwartzCastReal (edgeModeReal n j) =
    bulkPhysicalSchwartz (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) j from rfl,
    bulkPhysicalSchwartz_apply]
  have h : edgeModelN n * edgeCenter n = edgeDen n * Real.sqrt 2 := by
    unfold edgeModelN edgeWeight edgeCenter edgeScale
    field_simp [(edgeDen_pos n).ne',(bulkN_pos n).ne']
  rw [bulkPhysicalValue,h]
  simp [edgeHermiteMode,edgeModelN]

lemma edgeScale_sq (n : ℕ) : edgeScale n ^2 = edgeDen n := by
  have h := edgeDen_cube n
  unfold edgeScale
  rw [div_pow,← h]
  field_simp [(edgeDen_pos n).ne']

theorem edgeCritical_mode_equation (n j : ℕ) (v : ℝ) :
    -deriv (deriv (edgeModeReal n j)) v +
      (2*Real.sqrt 2*v+(edgeDen n)⁻¹*v^2)*edgeModeReal n j v =
      edgeShiftedEigen n j*edgeModeReal n j v := by
  let f := edgeModeReal n j
  let g := bulkPhysicalSchwartz (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) j
  have hg : ⇑g = fun t => (f t:ℂ) := funext (bulkSchwartzCastReal_apply f)
  have h1 : deriv g = fun t => ((deriv (⇑f) t : ℝ):ℂ) := by
    funext t
    rw [hg]
    exact ((f.differentiable t).hasDerivAt.ofReal_comp).deriv
  have h2 : deriv (deriv g) = fun t => ((deriv (deriv (⇑f)) t : ℝ):ℂ) := by
    funext t
    rw [h1]
    have hd : Differentiable ℝ (deriv f) :=
      ((contDiff_infty_iff_deriv.mp (f.smooth ⊤)).2).differentiable (by simp)
    exact ((hd t).hasDerivAt.ofReal_comp).deriv
  have he := congrArg (fun w : 𝓢(ℝ,ℂ) => w v)
    (bulkPhysicalSchwartz_eigen (edgeModelN n) (edgeModelN_pos n) (edgeCenter n) j)
  change bulkOscillatorSchwartz (edgeModelN n) (edgeCenter n) g v =
    (((2*(j:ℝ)+1)/edgeModelN n):ℝ) • g v at he
  rw [bulkOscillatorSchwartz_apply,h2] at he
  simp only [hg] at he
  simp only [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_add] at he
  have hc := Complex.ofReal_injective he
  have hV : (bulkChart (edgeModelN n) (edgeCenter n) v)^2 =
      2*edgeDen n+2*Real.sqrt 2*v+(edgeDen n)⁻¹*v^2 := by
    have ht : bulkChart (edgeModelN n) (edgeCenter n) v = edgeScale n*edgeY n v := by
      unfold bulkChart edgeModelN edgeCenter edgeScale edgeY edgeWeight
      field_simp [(edgeDen_pos n).ne',(bulkN_pos n).ne']
    rw [ht,mul_pow,edgeScale_sq]
    unfold edgeY
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp [(edgeDen_pos n).ne']
    linear_combination (edgeDen n)^2*hsq
  have hE : (2*(j:ℝ)+1)/edgeModelN n = edgeShiftedEigen n j + 2*edgeDen n := by
    unfold edgeShiftedEigen edgeModelN edgeWeight bulkOscEigen
    rw [div_inv_eq_mul]
    have h := edgeDen_cube n
    field_simp [(edgeDen_pos n).ne',(bulkN_pos n).ne']
    linear_combination -(2*(j:ℝ)+1)*h
  rw [hV,hE] at hc
  change -deriv (deriv f) v + _ * f v = _ * f v
  linarith only [hc]

#print axioms edgeCritical_mode_equation
end
end GinibreWall
