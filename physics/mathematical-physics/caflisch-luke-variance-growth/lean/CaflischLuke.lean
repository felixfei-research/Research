import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open scoped BigOperators
namespace CaflischLuke
noncomputable def nsq {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := ∑ i, f i^2
noncomputable def probe {ι : Type*} [Fintype ι] (f : ι → ℝ) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun (p : ι × ι) => f p.1*f p.2/nsq f)
theorem probe_gram {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    inner ℝ (probe f) (probe g) = (∑ i, f i*g i)^2/(nsq f*nsq g) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ p : ι × ι, (g p.1*g p.2/nsq g)*(f p.1*f p.2/nsq f)) = _
  calc
    _ = ∑ p : ι × ι, ((f p.1*g p.1)*(f p.2*g p.2))/(nsq f*nsq g) := by
      apply Finset.sum_congr rfl
      intro p _
      simp [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← Finset.sum_div,Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [pow_two]
theorem probes_orthonormal {ι κ : Type*} [Fintype ι] (f : κ → ι → ℝ)
    (hn : ∀ k, 0 < nsq (f k))
    (ho : Pairwise (fun k l => ∑ i, f k i*f l i = 0)) :
    Orthonormal ℝ (fun k => probe (f k)) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  rw [probe_gram]
  by_cases h : k=l
  · subst l
    simp only [if_true]
    rw [show (∑ i, f k i*f k i) = nsq (f k) by simp [nsq,pow_two],pow_two,
      div_self (mul_ne_zero (hn k).ne' (hn k).ne')]
  · rw [if_neg h,ho h]
    simp
theorem probe_bessel {ι κ : Type*} [Fintype ι] [Fintype κ] (f : κ → ι → ℝ)
    (hn : ∀ k, 0 < nsq (f k))
    (ho : Pairwise (fun k l => ∑ i, f k i*f l i = 0))
    (D : ι → ι → ℝ) (_hdiag : ∀ i, D i i = 0) :
    (∑ k, (∑ i, ∑ j, f k i*D i j*f k j)^2 / (nsq (f k))^2)
      ≤ ∑ i, ∑ j, (D i j)^2 := by
  classical
  let x : EuclideanSpace ℝ (ι × ι) := WithLp.toLp 2 (fun p : ι × ι => D p.1 p.2)
  have hi k : inner ℝ (probe (f k)) x = (∑ i, ∑ j, f k i*D i j*f k j)/nsq (f k) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ p : ι × ι, D p.1 p.2*(f k p.1*f k p.2/nsq (f k))) = _
    calc
      _ = ∑ p : ι × ι, (f k p.1*D p.1 p.2*f k p.2)/nsq (f k) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ = _ := by rw [← Finset.sum_div,Fintype.sum_prod_type]
  have h := (probes_orthonormal f hn ho).sum_inner_products_le (s := Finset.univ) x
  simp_rw [hi, Real.norm_eq_abs, sq_abs, div_pow] at h
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h
  simpa [x,Real.norm_eq_abs,sq_abs] using h
end CaflischLuke
#print axioms CaflischLuke.probes_orthonormal
#print axioms CaflischLuke.probe_bessel
