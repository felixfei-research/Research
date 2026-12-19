import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Set Filter
open scoped Topology
namespace FHActual
noncomputable section

def sq2 (z : ℂ) := z.re^2+z.im^2
def d (z : ℂ) := 1+sq2 z

def sphere (z : ℂ) : Fin 3→ℝ :=
  ![2*z.re/d z,2*z.im/d z,(sq2 z-1)/d z]

def euclidean3 (u v : Fin 3→ℝ) :=
  Real.sqrt ((u 0-v 0)^2+(u 1-v 1)^2+(u 2-v 2)^2)

lemma d_pos (z : ℂ) : 0<d z := by unfold d sq2; positivity

lemma stereographic_unit (z : ℂ) :
    (sphere z 0)^2+(sphere z 1)^2+(sphere z 2)^2=1 := by
  simp [sphere,d,sq2,Fin.isValue]
  have hp : 1+(z.re^2+z.im^2)≠0 := by positivity
  field_simp
  <;> ring

lemma stereographic_chord_square (z w : ℂ) :
    (sphere z 0-sphere w 0)^2+(sphere z 1-sphere w 1)^2+
      (sphere z 2-sphere w 2)^2=4*sq2 (z-w)/(d z*d w) := by
  have hu := stereographic_unit z
  have hv := stereographic_unit w
  have he : (sphere z 0-sphere w 0)^2+(sphere z 1-sphere w 1)^2+
      (sphere z 2-sphere w 2)^2 =
      2-2*(sphere z 0*sphere w 0+sphere z 1*sphere w 1+sphere z 2*sphere w 2) := by
    nlinarith only [hu,hv]
  rw [he]
  change 2-2*((2*z.re/d z)*(2*w.re/d w)+(2*z.im/d z)*(2*w.im/d w)+((sq2 z-1)/d z)*((sq2 w-1)/d w))= _
  have hp := (d_pos z).ne'
  have hq := (d_pos w).ne'
  field_simp
  unfold d sq2
  simp only [Complex.sub_re,Complex.sub_im]
  <;> ring

lemma sq2_eq (z : ℂ) : sq2 z=‖z‖^2 := by
  rw [Complex.sq_norm]
  simp [sq2,Complex.normSq_apply,pow_two]

lemma d_eq (z : ℂ) : d z=1+‖z‖^2 := by unfold d; rw [sq2_eq]

theorem actual_spherical_chord (z w : ℂ) :
    euclidean3 (sphere z) (sphere w)=
      2*‖z-w‖/(Real.sqrt (d z)*Real.sqrt (d w)) := by
  unfold euclidean3
  rw [stereographic_chord_square,sq2_eq,Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num : (0:ℝ)≤4),Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (d_pos z).le]
  norm_num

lemma d_smul (t : ℝ) (z : ℂ) : d (t • z) = 1+t^2*‖z‖^2 := by
  rw [d_eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

lemma actual_scaled_chord {t : ℝ} (ht : 0≤t) (z w : ℂ) :
    euclidean3 (sphere (t • z)) (sphere (t • w)) =
      2*t*‖z-w‖/(Real.sqrt (1+t^2*‖z‖^2)*Real.sqrt (1+t^2*‖w‖^2)) := by
  rw [actual_spherical_chord,d_smul,d_smul,←smul_sub,norm_smul,Real.norm_of_nonneg ht,mul_assoc]
end
end FHActual
