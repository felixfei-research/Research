import CaflischShells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.Ring.GeomSum
open Finset
open scoped BigOperators
namespace CaflischStokes

noncomputable def latticeAngle {d m : ℕ} (k : Fin d → ℤ) (x : Fin d → Fin m) : ℝ :=
  ∑ i, 2*Real.pi*(k i:ℝ)/(m:ℝ)*(x i:ℕ)

noncomputable def sineProbe {d m : ℕ} (φ : ℝ) (k : Fin d → ℤ) (x : Fin d → Fin m) :=
  Real.sin (φ + latticeAngle k x)

noncomputable def oneDimZ (m : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (((2*Real.pi*(k:ℝ)/(m:ℝ)):ℝ) * Complex.I)

theorem one_dim_expsum {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : ¬ (m:ℤ) ∣ k) :
    ∑ a : Fin m, Complex.exp
      (((2*Real.pi*(k:ℝ)/(m:ℝ)*(a:ℕ)):ℝ) * Complex.I) = 0 := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hz : oneDimZ m k ^ m = 1 := by
    unfold oneDimZ
    rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨k,?_⟩
    push_cast
    have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hmc] <;> ring
  have hz₁ : oneDimZ m k ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
    have hI := congrArg Complex.im hz
    push_cast at hI
    simp at hI
    have hpi : (2*Real.pi) ≠ 0 := by positivity
    have hq : (k:ℝ) = (m:ℝ)*(z:ℝ) := by
      field_simp [hm'] at hI
      nlinarith [mul_ne_zero hpi hm']
    exact hk ⟨z,by exact_mod_cast hq⟩
  have hgeom := geom_sum_mul (oneDimZ m k) m
  rw [hz,sub_self,mul_eq_zero] at hgeom
  have hsum := hgeom.resolve_right (sub_ne_zero.mpr hz₁)
  calc
    _ = ∑ a : Fin m, (oneDimZ m k)^(a:ℕ) := by
      apply sum_congr rfl
      intro a _
      rw [oneDimZ,← Complex.exp_nat_mul]
      push_cast
      ring
    _ = _ := by simpa [Fin.sum_univ_eq_sum_range] using hsum

theorem lattice_expsum_zero {d m : ℕ} (hm : 0 < m)
    (k : Fin d → ℤ) (φ : ℝ) (hk : ∃ i, ¬ (m:ℤ) ∣ k i) :
    ∑ x : Fin d → Fin m, Complex.exp (((φ + latticeAngle k x):ℝ)*Complex.I) = 0 := by
  let F (i : Fin d) (a : Fin m) := Complex.exp
    (((2*Real.pi*(k i:ℝ)/(m:ℝ)*(a:ℕ)):ℝ)*Complex.I)
  have hterm (x : Fin d → Fin m) :
      Complex.exp (((φ + latticeAngle k x):ℝ)*Complex.I) =
        Complex.exp ((φ:ℂ)*Complex.I)*(∏ i, F i (x i)) := by
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    congr 1
    unfold latticeAngle
    rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp_rw [hterm,← mul_sum,← Fintype.prod_sum]
  obtain ⟨i,hi⟩ := hk
  rw [prod_eq_zero (mem_univ i) (one_dim_expsum hm hi),mul_zero]

theorem lattice_cossum_zero {d m : ℕ} (hm : 0 < m)
    (k : Fin d → ℤ) (φ : ℝ) (hk : ∃ i, ¬ (m:ℤ) ∣ k i) :
    ∑ x : Fin d → Fin m, Real.cos (φ + latticeAngle k x) = 0 := by
  have h := congrArg (Complex.reCLM : ℂ →L[ℝ] ℝ) (lattice_expsum_zero hm k φ hk)
  simpa [map_sum,Complex.exp_re,Complex.mul_re,Complex.mul_im] using h

theorem latticeAngle_sub {d m : ℕ} (k l : Fin d → ℤ) (x : Fin d → Fin m) :
    latticeAngle k x - latticeAngle l x = latticeAngle (fun i => k i-l i) x := by
  unfold latticeAngle
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem latticeAngle_add {d m : ℕ} (k l : Fin d → ℤ) (x : Fin d → Fin m) :
    latticeAngle k x + latticeAngle l x = latticeAngle (fun i => k i+l i) x := by
  unfold latticeAngle
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem sine_mul_sine (s t : ℝ) : Real.sin s*Real.sin t =
    (Real.cos (s-t)-Real.cos (s+t))/2 := by
  rw [Real.cos_sub,Real.cos_add]
  ring

theorem sine_probe_orthogonality {d m : ℕ} (hm : 0 < m)
    (k l : Fin d → ℤ) (φ ψ : ℝ)
    (hd : ∃ i, ¬ (m:ℤ) ∣ k i - l i) (hs : ∃ i, ¬ (m:ℤ) ∣ k i + l i) :
    ∑ x : Fin d → Fin m, sineProbe φ k x * sineProbe ψ l x = 0 := by
  simp only [sineProbe,sine_mul_sine]
  simp_rw [show ∀ s t : ℝ, (φ+s)-(ψ+t)=(φ-ψ)+(s-t) by intros; ring,
    show ∀ s t : ℝ, (φ+s)+(ψ+t)=(φ+ψ)+(s+t) by intros; ring,
    latticeAngle_sub, latticeAngle_add]
  rw [← sum_div, sum_sub_distrib, lattice_cossum_zero hm _ _ hd,
    lattice_cossum_zero hm _ _ hs]
  norm_num

theorem sine_probe_normsq {d m : ℕ} (hm : 0 < m)
    (k : Fin d → ℤ) (φ : ℝ) (hs : ∃ i, ¬ (m:ℤ) ∣ k i + k i) :
    ∑ x : Fin d → Fin m, (sineProbe φ k x)^2 = (m:ℝ)^d/2 := by
  simp only [pow_two,sineProbe,sine_mul_sine,sub_self,Real.cos_zero]
  simp_rw [show ∀ s : ℝ, (φ+s)+(φ+s)=(φ+φ)+(s+s) by intros; ring, latticeAngle_add]
  rw [← sum_div, sum_sub_distrib, lattice_cossum_zero hm _ _ hs]
  simp [Fintype.card_fun, nsmul_eq_mul]

end CaflischStokes
