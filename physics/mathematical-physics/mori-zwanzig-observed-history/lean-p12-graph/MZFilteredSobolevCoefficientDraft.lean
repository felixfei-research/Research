import MZFilteredLineBoundDraft
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

theorem min_interpolate (x y w t : ℝ) (hx : 0≤x) (hy : 0≤y) (hw : 0≤w)
    (ht : 0≤t) (ht' : t≤1) :
    min x (y*w)≤ x^(1-t)*y^t*w^t := by
  let u := min x (y*w)
  have hu0 : 0≤u := le_min hx (mul_nonneg hy hw)
  by_cases hu : u=0
  · simpa only [← show u=min x (y*w) from rfl,hu] using
      (show 0≤x^(1-t)*y^t*w^t by positivity)
  · have hup : 0<u := lt_of_le_of_ne hu0 (Ne.symm hu)
    change u≤_
    calc
      u = u^(1-t)*u^t := by rw [← Real.rpow_add hup,sub_add_cancel,Real.rpow_one]
      _ ≤ x^(1-t)*(y*w)^t := by
        exact mul_le_mul (Real.rpow_le_rpow hu0 (min_le_left _ _) (by linarith))
          (Real.rpow_le_rpow hu0 (min_le_right _ _) ht) (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow hy hw]; ring

def p12Coefficient (a ρ ε s : ℝ) : ℝ :=
  (2/ρ)^(1-s/2)*(lineConstant a ρ*(ε/a))^(s/2)

def hzWeight (s ξ : ℝ) : ℝ := (1+(2*Real.pi*ξ)^2)^(s/2)

theorem p12_pointwise_bound (G G' : M) (a ρ ε s ξ : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hε : 0≤ε) (hs : 0≤s) (hs' : s≤2)
    (hG : G.det≠0) (hG' : G'.det≠0)
    (hh : ∀ v : E, ((a:ℂ)+(2*Real.pi*ξ:ℝ)*Complex.I).re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re)
    (hh' : ∀ v : E, ((a:ℂ)+(2*Real.pi*ξ:ℝ)*Complex.I).re*‖G'.toEuclideanLin v‖^2 ≤ (probe v G').re)
    (hd : ‖G'-G‖≤ε/a) (u : E) :
    let z : ℂ := (a:ℂ)+(2*Real.pi*ξ:ℝ)*Complex.I
    ‖(filteredMatrix G' z ρ-filteredMatrix G z ρ).toEuclideanLin u‖ ≤
      p12Coefficient a ρ ε s * ‖hzWeight s ξ • u‖ := by
  let y := 2*Real.pi*ξ
  let z : ℂ := (a:ℂ)+(y:ℂ)*Complex.I
  let B := filteredMatrix G' z ρ-filteredMatrix G z ρ
  change ‖B.toEuclideanLin u‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (by unfold hzWeight; positivity)]
  have h := filtered_pair_line_bound G G' a ρ y ε ha hρ hε hG hG' hh hh' hd
  have hl : ‖B.toEuclideanLin u‖≤‖B‖*‖u‖ := Matrix.l2_opNorm_mulVec B u
  have hm := min_interpolate (2/ρ) (lineConstant a ρ*(ε/a)) (1+y^2) (s/2)
    (by positivity) (by unfold lineConstant; positivity) (by positivity)
    (by linarith) (by linarith)
  exact (hl.trans (mul_le_mul_of_nonneg_right (h.trans hm) (norm_nonneg _))).trans_eq (by unfold p12Coefficient hzWeight; dsimp [y]; ring)

#print axioms p12_pointwise_bound
end MZResidue
