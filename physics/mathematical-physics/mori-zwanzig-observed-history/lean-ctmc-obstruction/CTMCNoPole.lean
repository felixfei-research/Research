import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace MZNoPole

variable {I : Type*} [Fintype I]

def mean (ν : I → ℝ) (v : I → ℂ) : ℂ := ∑ i, (ν i : ℂ) * v i
def pairing (ν : I → ℝ) (a v : I → ℂ) : ℝ := ∑ i, ν i * (star (a i) * v i).re
def dirichlet (ν : I → ℝ) (q : I → I → ℝ) (v : I → ℂ) : ℝ :=
  ∑ i, ∑ j, (ν i * q i j) * Complex.normSq (v i - v j)

def generator (q : I → I → ℝ) (v : I → ℂ) (i : I) : ℂ :=
  ∑ j, (q i j : ℂ) * (v j - v i)

def shifted (q : I → I → ℝ) (ω : ℝ) (v : I → ℂ) (i : I) : ℂ :=
  Complex.I * (ω : ℂ) * v i - generator q v i

theorem scalar_id (v w : ℂ) :
    2 * (star (v-w) * v).re =
      Complex.normSq (v-w) + Complex.normSq v - Complex.normSq w := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

theorem balanceR (ν : I → ℝ) (q : I → I → ℝ) (f : I → ℝ)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k)) :
    (∑ i, ∑ j, (ν i * q i j) * f j) = ∑ i, ∑ j, (ν i * q i j) * f i := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← Finset.sum_mul, hs, Finset.mul_sum]

theorem dirichlet_identity (ν : I → ℝ) (q : I → I → ℝ) (ω : ℝ) (v : I → ℂ)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k)) :
    2 * pairing ν (shifted q ω v) v = dirichlet ν q v := by
  have hpoint (i : I) :
      (star (shifted q ω v i) * v i).re =
        ∑ j, q i j * (star (v i - v j) * v i).re := by
    unfold shifted generator
    rw [show Complex.I * (ω : ℂ) * v i - ∑ j, (q i j : ℂ) * (v j - v i) =
        Complex.I * (ω : ℂ) * v i + ∑ j, (q i j : ℂ) * (v i - v j) by
          rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring]
    simp only [star_add, add_mul, Complex.add_re]
    have h0 : (star (Complex.I * (ω : ℂ) * v i) * v i).re = 0 := by
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h0, zero_add]
    rw [star_sum, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  unfold pairing dirichlet
  simp_rw [hpoint, Finset.mul_sum]
  simp_rw [show ∀ i j, 2 * (ν i * (q i j * (star (v i - v j) * v i).re)) =
      (ν i * q i j) * (2 * (star (v i - v j) * v i).re) from fun i j => by ring]
  simp_rw [scalar_id, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [balanceR ν q (fun i => Complex.normSq (v i)) hs]
  ring

theorem strict_dirichlet (ν : I → ℝ) (q : I → I → ℝ) (v : I → ℂ)
    (hν : ∀ i, 0 < ν i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    (hnorm : ∑ i, ν i = 1) (hm : mean ν v = 0) (hzero : v ≠ 0) :
    0 < dirichlet ν q v := by
  classical
  let F (i j : I) := ν i * q i j * Complex.normSq (v i-v j)
  have hF i j : 0 ≤ F i j := by
    by_cases he : i = j
    · subst j; simp [F]
    · exact mul_nonneg (mul_nonneg (hν i).le (hq i j he)) (Complex.normSq_nonneg _)
  by_contra! hh
  have hz i j : F i j = 0 := by
    apply le_antisymm _ (hF i j)
    calc
      F i j ≤ ∑ k, F i k :=
        Finset.single_le_sum (fun k _ => hF i k) (Finset.mem_univ j)
      _ ≤ ∑ k, ∑ b, F k b :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun b _ => hF k b)) (Finset.mem_univ i)
      _ ≤ 0 := hh
  have hedge i j (hp : 0 < q i j) : v i = v j := by
    have z := hz i j
    have hpos : 0 < ν i * q i j := mul_pos (hν i) hp
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp ((mul_eq_zero.mp z).resolve_left hpos.ne'))
  have hconst (i j : I) : v i = v j := by
    induction hconn i j with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hedge _ _ hstep)
  apply hzero
  funext i
  have hV : mean ν v = v i := by
    unfold mean
    simp_rw [hconst _ i, ← Finset.sum_mul, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one, one_mul]
  exact hV.symm.trans hm

theorem mean_generator (ν : I → ℝ) (q : I → I → ℝ) (v : I → ℂ)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k)) :
    mean ν (generator q v) = 0 := by
  have hsC (j : I) :
      (∑ i, (ν i : ℂ) * (q i j : ℂ)) = (ν j : ℂ) * (∑ k, (q j k : ℂ)) := by
    exact_mod_cast hs j
  have h (f : I → ℂ) :
      (∑ i, ∑ j, (ν i : ℂ) * ((q i j : ℂ) * f j)) =
        ∑ i, ∑ j, (ν i : ℂ) * ((q i j : ℂ) * f i) := by
    simp_rw [← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [← Finset.sum_mul, hsC, Finset.mul_sum]
  unfold mean generator
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [h v, sub_self]

def meanLinear (ν : I → ℝ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun := mean ν
  map_add' a b := by simp [mean, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [mean, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def shiftedLinear (q : I → I → ℝ) (ω : ℝ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun := shifted q ω
  map_add' a b := by
    funext i
    simp only [shifted, generator, Pi.add_apply]
    simp_rw [show ∀ x y z w : ℂ, x+y-(z+w)=(x-z)+(y-w) from fun x y z w => by ring,
      mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    funext i
    simp only [shifted, generator, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [← mul_sub]
    simp_rw [show ∀ ω v : ℂ, ω * (c*v) = c*(ω*v) from fun ω v => by ring, ← Finset.mul_sum]
    ring

theorem shifted_preserves_center (ν : I → ℝ) (q : I → I → ℝ) (ω : ℝ)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k))
    (v : I → ℂ) (hv : mean ν v = 0) :
    mean ν (shifted q ω v) = 0 := by
  unfold mean
  simp_rw [shifted, mul_sub, Finset.sum_sub_distrib]
  change (∑ i, (ν i : ℂ) * (Complex.I * (ω : ℂ) * v i)) - mean ν (generator q v) = 0
  rw [mean_generator ν q v hs, sub_zero]
  have h : (∑ i, (ν i : ℂ) * (Complex.I * (ω : ℂ) * v i)) =
      (Complex.I * (ω : ℂ)) * mean ν v := by
    unfold mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h,hv,mul_zero]

def centeredShifted (ν : I → ℝ) (q : I → I → ℝ) (ω : ℝ)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k)) :
    (LinearMap.ker (meanLinear ν)) →ₗ[ℂ] (LinearMap.ker (meanLinear ν)) :=
  ((shiftedLinear q ω).comp (LinearMap.ker (meanLinear ν)).subtype).codRestrict
    (LinearMap.ker (meanLinear ν))
    (fun v => shifted_preserves_center ν q ω hs _ v.property)

theorem centeredShifted_apply (ν : I → ℝ) (q : I → I → ℝ) (ω : ℝ)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k))
    (v : LinearMap.ker (meanLinear ν)) :
    ((centeredShifted ν q ω hs v : LinearMap.ker (meanLinear ν)) : I → ℂ) =
      shifted q ω (v : I → ℂ) := rfl

/-- The centered CTMC resolvent exists for every real frequency, and its
real quadratic form is strictly positive at every nonzero centered datum.
Restricting a datum to any resolved subspace proves that the compressed
resolvent has no nonzero kernel there, including for every deterministic
label map. No detailed balance is needed. -/
theorem no_imaginary_axis_resolvent_zero
    (ν : I → ℝ) (q : I → I → ℝ) (ω : ℝ)
    (hν : ∀ i, 0 < ν i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    (hnorm : ∑ i, ν i = 1)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k)) :
    Function.Bijective (centeredShifted ν q ω hs) ∧
      ∀ v : LinearMap.ker (meanLinear ν), v ≠ 0 →
        0 < pairing ν (centeredShifted ν q ω hs v : I → ℂ) (v : I → ℂ) := by
  classical
  have hp (v : LinearMap.ker (meanLinear ν)) (hv : v ≠ 0) :
      0 < pairing ν (centeredShifted ν q ω hs v : I → ℂ) (v : I → ℂ) := by
    have hνz : (v : I → ℂ) ≠ 0 := fun hc => hv (Subtype.ext hc)
    have hpos := strict_dirichlet ν q (v : I → ℂ) hν hq hconn hnorm v.property hνz
    have hD := dirichlet_identity ν q ω (v : I → ℂ) hs
    rw [← centeredShifted_apply ν q ω hs v] at hD
    linarith
  have hi : Function.Injective (centeredShifted ν q ω hs) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hz
    by_contra! hv
    have hh := hp v hv
    rw [hz] at hh
    simp [pairing] at hh
  exact ⟨⟨hi, LinearMap.injective_iff_surjective.mp hi⟩,hp⟩

theorem no_observed_resolvent_kernel
    (ν : I → ℝ) (q : I → I → ℝ) (ω : ℝ)
    (hν : ∀ i, 0 < ν i) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j => 0 < q i j) i j)
    (hnorm : ∑ i, ν i = 1)
    (hs : ∀ j, (∑ i, ν i * q i j) = ν j * (∑ k, q j k))
    (E : Submodule ℂ (LinearMap.ker (meanLinear ν)))
    {a v : LinearMap.ker (meanLinear ν)} (ha : a ∈ E) (ha0 : a ≠ 0)
    (hv : centeredShifted ν q ω hs v = a) :
    ∃ b : LinearMap.ker (meanLinear ν), b ∈ E ∧ 0 < pairing ν (b : I → ℂ) (v : I → ℂ) := by
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hv
    exact ha0 hv.symm
  have p := (no_imaginary_axis_resolvent_zero ν q ω hν hq hconn hnorm hs).2 v hv0
  rw [hv] at p
  exact ⟨a,ha,p⟩

end MZNoPole
end
#print axioms MZNoPole.no_imaginary_axis_resolvent_zero
#print axioms MZNoPole.no_observed_resolvent_kernel
