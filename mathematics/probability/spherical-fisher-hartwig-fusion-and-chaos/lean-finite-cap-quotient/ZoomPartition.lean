import CapIntegrability
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Matrix
open scoped BigOperators
noncomputable section
namespace SphericalFH

def zm (N : ℕ) : ℝ := (Real.sqrt N)⁻¹

theorem zm_pos {N : ℕ} (hN : 0 < N) : 0 < zm N :=
  inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hN))

theorem zm_zoom (N : ℕ) (z : ℂ) : zm N • z = zoomOut N z := by
  unfold zm zoomOut
  rw [Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem vandermonde_smul_norm_sq {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (z : Fin n → ℂ) :
    ‖(Matrix.vandermonde (r • z)).det‖^2 =
      (∏ i : Fin n, r^(2*(i:ℕ))) * ‖(Matrix.vandermonde z).det‖^2 := by
  have hm : Matrix.vandermonde (r • z) =
    Matrix.of (fun (i j : Fin n) => ((r:ℂ) ^ (j:ℕ)) * Matrix.vandermonde z i j) := by
    ext i j
    simp [Matrix.vandermonde_apply,Pi.smul_apply,Complex.real_smul,mul_pow]
  rw [hm,Matrix.det_mul_row,norm_mul,mul_pow,norm_prod,← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,← pow_mul]
  congr 1
  omega

theorem zoom_multiplicative_partition {N : ℕ} (hN : 0 < N) (f : ℂ → ℝ) :
    partition (n := N) (fun z => f (zoomOut N z)) =
      (Complex.ofReal (((zm N)^(Module.finrank ℝ (Fin N → ℂ)))⁻¹ /
        (∏ i : Fin N, zm N ^ (2*(i:ℕ))))) * partition (n := N) f := by
  let T := fun z : Fin N → ℂ => Complex.ofReal (vandermondeDensity f z)
  have hr := zm_pos hN
  let C := ∏ i : Fin N, zm N ^ (2*(i:ℕ))
  have hC : 0 < C := Finset.prod_pos fun _ _ => pow_pos hr _
  have H := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin N → ℂ))) T (zm N) (hR := hr.le)
  have hh (z : Fin N → ℂ) : T (zm N • z) =
        Complex.ofReal C * (vandermondeDensity (fun w => f (zoomOut N w)) z : ℂ) := by
    unfold T vandermondeDensity
    rw [vandermonde_smul_norm_sq _ hr.le]
    simp_rw [Pi.smul_apply,zm_zoom,Complex.ofReal_mul]
    ring
  simp_rw [hh,integral_const_mul] at H
  rw [volume_pi] at H
  unfold partition
  have hc : Complex.ofReal C ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  rw [Complex.ofReal_div,div_mul_eq_mul_div]
  apply (eq_div_iff hc).mpr
  rw [mul_comm _ (Complex.ofReal C)]
  -- Move the scalar in the Haar change of variables to the same position.
  rw [Complex.real_smul] at H
  linear_combination H

#print axioms zoom_multiplicative_partition
end SphericalFH
end

noncomputable section
namespace SphericalFH
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate

def sphericalBase (N : ℕ) (z : ℂ) := (1+radiusSq z)^(-(N:ℝ)-1)
def sphericalInserted {ι : Type*} [Fintype ι] (N : ℕ) (γ : ι → ℝ) (c : ι → ℂ) :=
  fun z => sphericalBase N z * ∏ i, insertion (γ i) z (zoomOut N (c i))
def sphericalCapped (N : ℕ) (a : ℝ) :=
  fun z => sphericalBase N z * (Real.exp (-a) * max (chordSquare z 0) ((N:ℝ)⁻¹)^(-a))
def sphericalMoment {N : ℕ} (w : ℂ → ℝ) : ℂ :=
  partition (n := N) w / partition (n := N) (sphericalBase N)

theorem zoomed_spherical_weights_eq {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) :
    (fun z => sphericalInserted N γ c (zoomOut N z)) = microscopicInserted N γ c ∧
    (fun z => sphericalCapped N (chargeSum γ) (zoomOut N z)) = microscopicCapped N (chargeSum γ) := by
  constructor <;> (funext z; simp [sphericalInserted,sphericalCapped,sphericalBase,
    microscopicBaseWeight,microscopicInserted,microscopicCapped,physicalCapFactor,base,zoom_radius N hN])

theorem zoom_partition_ratio {N : ℕ} (hN : 0 < N) (f g : ℂ → ℝ) :
    partition (n := N) (fun z => f (zoomOut N z)) /
        partition (n := N) (fun z => g (zoomOut N z)) =
      partition (n := N) f / partition (n := N) g := by
  rw [zoom_multiplicative_partition hN f,zoom_multiplicative_partition hN g]
  apply mul_div_mul_left
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  have hp := zm_pos hN
  exact div_pos (inv_pos.mpr (pow_pos hp _)) (Finset.prod_pos fun _ _ => pow_pos hp _)

theorem microscopicBase_partition_ne_zero (N : ℕ) (hN : 0 < N) :
    partition (n := N) (microscopicBaseWeight N) ≠ 0 := by
  have hB : capWeight N 0 = microscopicBaseWeight N := by
    funext z
    simp [capWeight,microscopicBaseWeight]
  rw [← hB,actual_vandermonde_gram_partition _ (fun z => (capWeight_pos N 0 z).le)
    (cap_mixed_integrable N hN 0 le_rfl),capGram_diagonal,Matrix.det_diagonal]
  apply mul_ne_zero
  · exact_mod_cast Nat.ne_of_gt (Fintype.card_pos (α := Equiv.Perm (Fin N)))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Complex.ofReal_ne_zero.mpr (capNorm_pos_of_gram_integrable 0 i
      (cap_mixed_integrable N hN 0 le_rfl i i)).ne'

theorem sphericalBase_partition_ne_zero (N : ℕ) (hN : 0 < N) :
    partition (n := N) (sphericalBase N) ≠ 0 := by
  intro h
  have H := zoom_multiplicative_partition hN (sphericalBase N)
  simp only [h,mul_zero] at H
  have H' : (fun z => sphericalBase N (zoomOut N z)) = microscopicBaseWeight N := by
    funext z; simp [sphericalBase,microscopicBaseWeight,base,zoom_radius N hN]
  rw [H'] at H
  exact microscopicBase_partition_ne_zero N hN H

theorem exact_spherical_eq5 {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ) (hγ : ∀ i, 0 ≤ γ i)
    (hq : ∀ i j : Fin N, Integrable fun z : ℂ =>
        z ^ (i:ℕ)*conj z ^ (j:ℕ)*Complex.ofReal (multiWeight N γ c z)) :
    sphericalMoment (N := N) (sphericalInserted N γ c) /
      sphericalMoment (N := N) (sphericalCapped N (chargeSum γ)) =
        Complex.ofReal ((locationPrefactor N γ c)^N) * (capNormalizedGram N γ c).det := by
  have hbase := sphericalBase_partition_ne_zero N hN
  have ha : 0 ≤ chargeSum γ := div_nonneg (Finset.sum_nonneg fun i _ => hγ i) (by norm_num)
  unfold sphericalMoment
  rw [div_div_div_cancel_right₀ hbase, ← zoom_partition_ratio hN]
  obtain ⟨h₁,h₂⟩ := zoomed_spherical_weights_eq N hN γ c
  rw [h₁,h₂]
  exact finite_microscopic_eq5_no_assumed_positivity N hN γ c hq (cap_mixed_integrable N hN _ ha)
#print axioms exact_spherical_eq5
end SphericalFH
end
