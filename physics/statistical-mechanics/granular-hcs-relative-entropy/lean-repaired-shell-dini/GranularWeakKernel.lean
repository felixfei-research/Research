import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace GranularLocal

abbrev Vel := EuclideanSpace ℝ (Fin 3)
abbrev Impact := {n : Vel // ‖n‖=1}

noncomputable def kick (e : ℝ) (v w : Vel) (n : Impact) : Vel :=
  (((1+e)/2)*⟪v-w,n.val⟫) • n.val

noncomputable def collisionKernel (e : ℝ) (φ : Vel→ℝ) (v w : Vel) (n : Impact) : ℝ :=
  max 0 ⟪v-w,n.val⟫ *
    (φ (v-kick e v w n) + φ (w+kick e v w n) - φ v - φ w)

noncomputable def collisionWeak (σ : Measure Impact) (m : Measure Vel)
    (e : ℝ) (f φ : Vel→ℝ) : ℝ :=
  (1/2) * ∫ p : Vel×Vel, ∫ n : Impact,
    f p.1*f p.2*collisionKernel e φ p.1 p.2 n ∂σ ∂m.prod m

noncomputable def weight2 (v : Vel) : ℝ := 1+‖v‖^2

theorem collision_kernel_measurable (e : ℝ) (φ : Vel→ℝ) (hφ : Measurable φ) :
    Measurable (fun p : (Vel×Vel)×Impact => collisionKernel e φ p.1.1 p.1.2 p.2) := by
  unfold collisionKernel kick
  fun_prop

theorem kick_bound {e : ℝ} (he : 0≤e) (he1 : e≤1) (v w : Vel) (n : Impact) :
    ‖kick e v w n‖ ≤ ‖v‖+‖w‖ := by
  have hC := abs_real_inner_le_norm (v-w) n.val
  rw [n.property,mul_one] at hC
  have hq : (1+e)/2≤1 := by linarith
  unfold kick
  rw [norm_smul,Real.norm_eq_abs,n.property,mul_one,abs_mul,
    abs_of_nonneg (by positivity : 0≤(1+e)/2)]
  exact (mul_le_mul hq hC (abs_nonneg _) zero_le_one).trans
    (by simpa using norm_sub_le v w)

theorem collision_kernel_envelope {e C : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C)
    (φ : Vel→ℝ) (hφ : ∀ v, |φ v| ≤ C*(1+‖v‖))
    (v w : Vel) (n : Impact) :
    |collisionKernel e φ v w n| ≤ (32*C) * weight2 v * weight2 w := by
  have hδ := kick_bound he he1 v w n
  have hv := (norm_sub_le v (kick e v w n)).trans
    (add_le_add_left hδ ‖v‖)
  have hw := (norm_add_le w (kick e v w n)).trans
    (add_le_add_left hδ ‖w‖)
  have hinner := abs_real_inner_le_norm (v-w) n.val
  rw [n.property,mul_one] at hinner
  have hω : max 0 ⟪v-w,n.val⟫ ≤ ‖v‖+‖w‖ := max_le (by positivity)
    ((le_abs_self _).trans (hinner.trans (norm_sub_le v w)))
  let k := kick e v w n
  have hb : |φ (v-k)+φ (w+k)-φ v-φ w| ≤ C*(4+4*(‖v‖+‖w‖)) := by
    have h₁ := (hφ (v-k)).trans (mul_le_mul_of_nonneg_left (add_le_add_left hv 1) hC)
    have h₂ := (hφ (w+k)).trans (mul_le_mul_of_nonneg_left (add_le_add_left hw 1) hC)
    have h₃ := hφ v
    have h₄ := hφ w
    have t₁ := abs_sub (φ (v-k)+φ (w+k)-φ v) (φ w)
    have t₂ := abs_sub (φ (v-k)+φ (w+k)) (φ v)
    have t₃ := abs_add_le (φ (v-k)) (φ (w+k))
    nlinarith only [h₁,h₂,h₃,h₄,t₁,t₂,t₃]
  unfold collisionKernel
  rw [abs_mul,abs_of_nonneg (le_max_left _ _)]
  refine (mul_le_mul hω hb (abs_nonneg _) (by positivity)).trans ?_
  unfold weight2
  have h1 : (4+4*(‖v‖+‖w‖))*(‖v‖+‖w‖) ≤ 32*(1+‖v‖^2)*(1+‖w‖^2) := by
    nlinarith only [sq_nonneg (‖v‖-‖w‖),sq_nonneg (‖v‖-1),sq_nonneg (‖w‖-1),
      norm_nonneg v,norm_nonneg w, mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)]
  have h := mul_le_mul_of_nonneg_left h1 hC
  nlinarith only [h]

end GranularLocal
