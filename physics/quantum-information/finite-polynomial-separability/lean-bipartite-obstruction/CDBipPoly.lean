import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace CDBipartite

theorem Polynomial.trailing_factor {R : Type*} [CommSemiring R] (p : Polynomial R) :
    ∃ q : Polynomial R, p=X^p.natTrailingDegree*q ∧ q.coeff 0=p.trailingCoeff := by
  let q : Polynomial R := ∑ i ∈ Finset.range (p.natDegree+1), monomial i (p.coeff (i+p.natTrailingDegree))
  have hq (i : ℕ) : q.coeff i=p.coeff (i+p.natTrailingDegree) := by
    by_cases hi : i < p.natDegree+1
    · simp [q, coeff_monomial, Finset.mem_range.mpr hi]
    · have hi' : i ∉ Finset.range (p.natDegree+1) := by simpa using hi
      have hz := coeff_eq_zero_of_natDegree_lt (p := p) (n := i+p.natTrailingDegree) (by omega)
      simp [q,coeff_monomial,hi',hz]
  refine ⟨q,?_,by simp [hq,trailingCoeff]⟩
  rw [mul_comm]
  ext i
  by_cases hi : i < p.natTrailingDegree
  · simp [coeff_eq_zero_of_lt_natTrailingDegree hi, coeff_mul_X_pow', Nat.not_le_of_lt hi]
  · simp [coeff_mul_X_pow', Nat.le_of_not_gt hi,hq,Nat.sub_add_cancel (Nat.le_of_not_gt hi)]

theorem eventual_poly_sign (p : Polynomial ℝ) (h : p ≠ 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), 0 < (p.eval x) * (x^p.natTrailingDegree*p.trailingCoeff) ∨ x=0 := by
  obtain ⟨q,hq,hc⟩ := Polynomial.trailing_factor p
  have hp : p.trailingCoeff ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr h
  have hzero : 0 < (q.eval 0) * p.trailingCoeff := by
    rw [←coeff_zero_eq_eval_zero,hc,←pow_two]
    exact sq_pos_of_ne_zero hp
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < (q.eval x)*p.trailingCoeff :=
    ((q.continuous.mul continuous_const).continuousAt).eventually (lt_mem_nhds hzero)
  filter_upwards [hh] with x hx
  by_cases hZ : x=0
  · exact Or.inr hZ
  · left
    rw [congrArg (Polynomial.eval x) hq]
    simp only [eval_mul,eval_pow,eval_X]
    have hP : 0 < x^p.natTrailingDegree*x^p.natTrailingDegree := by
      rw [←pow_two]
      exact sq_pos_of_ne_zero (pow_ne_zero _ hZ)
    convert mul_pos hP hx using 1 <;> ring

end CDBipartite

open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace CDBipartite

/-- Nested polynomial rings, in the order fixed by the paper, not interchangeable limits. -/
abbrev SlopePoly := Polynomial (Polynomial (Polynomial (Polynomial ℝ)))

def subSlope (p : SlopePoly) (t : ℝ) : Polynomial (Polynomial (Polynomial ℝ)) :=
  p.map (mapRingHom (mapRingHom (evalRingHom t)))

def subSecond (p : Polynomial (Polynomial (Polynomial ℝ))) (s : ℝ) : Polynomial (Polynomial ℝ) :=
  p.map (mapRingHom (evalRingHom s))

def cdEval (p : SlopePoly) (t s e y : ℝ) : ℝ :=
  ((((subSecond (subSlope p t) s).map (evalRingHom e))).eval y)

def slopeA (p : SlopePoly) : ℝ[X] := p.trailingCoeff.trailingCoeff.trailingCoeff

def slopeParity (p : SlopePoly) : ℕ := p.trailingCoeff.trailingCoeff.natTrailingDegree

theorem slopeA_ne_zero {p : SlopePoly} (h : p≠0) : slopeA p≠0 :=
  trailingCoeff_nonzero_iff_nonzero.mpr
    (trailingCoeff_nonzero_iff_nonzero.mpr (trailingCoeff_nonzero_iff_nonzero.mpr h))

theorem map_trailing_of_ne_zero {A B : Type*} [Semiring A] [Semiring B]
    (f : A→+*B) (p : A[X]) (h : f p.trailingCoeff ≠0) :
    (p.map f).natTrailingDegree=p.natTrailingDegree ∧
      (p.map f).trailingCoeff=f p.trailingCoeff := by
  have hq : (p.map f).coeff p.natTrailingDegree ≠0 := by simpa [trailingCoeff] using h
  have hle := natTrailingDegree_le_of_ne_zero hq
  have hge : p.natTrailingDegree≤(p.map f).natTrailingDegree := by
    by_contra! hh
    have H := coeff_eq_zero_of_lt_natTrailingDegree hh
    have hQ : p.map f ≠ 0 := by
      intro h0
      rw [h0,coeff_zero] at hq
      exact hq rfl
    have Hz := trailingCoeff_nonzero_iff_nonzero.mpr hQ
    exact Hz (by rw [trailingCoeff,coeff_map,H,map_zero])
  have he := le_antisymm hle hge
  exact ⟨he,by rw [trailingCoeff,he,coeff_map]; rfl⟩

#print axioms map_trailing_of_ne_zero
end CDBipartite

open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace CDBipartite

theorem cd_nested_sign (p : SlopePoly) (t : ℝ) (ht : (slopeA p).eval t ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), s≠0 → ∀ᶠ ε in 𝓝 (0:ℝ), 0<ε →
      ∀ᶠ η in 𝓝 (0:ℝ), 0<η → 0 < cdEval p t s ε η * (s^slopeParity p * (slopeA p).eval t) := by
  let Sa := p.trailingCoeff.trailingCoeff.map (evalRingHom t)
  have hSa := map_trailing_of_ne_zero (evalRingHom t) p.trailingCoeff.trailingCoeff ht
  have hSa0 : Sa ≠ 0 := by
    apply trailingCoeff_nonzero_iff_nonzero.mp
    exact hSa.2 ▸ ht
  filter_upwards [eventual_poly_sign Sa hSa0] with s hs
  intro hs0
  have hs' : 0 < Sa.eval s * (s^slopeParity p * (slopeA p).eval t) := by
    rcases hs with h|h
    · simpa [Sa,slopeParity,slopeA,hSa.1,hSa.2] using h
    · exact (hs0 h).elim
  have hSs : Sa.eval s≠0 := by intro hh; simp [hh] at hs'
  let f : (ℝ[X][X]) →+* ℝ := (evalRingHom s).comp (mapRingHom (evalRingHom t))
  let E := p.trailingCoeff.map f
  have hCru : f p.trailingCoeff.trailingCoeff ≠ 0 := hSs
  have hE := map_trailing_of_ne_zero f p.trailingCoeff hCru
  have hE0 : E ≠ 0 := by
    apply trailingCoeff_nonzero_iff_nonzero.mp
    exact hE.2 ▸ hCru
  filter_upwards [eventual_poly_sign E hE0] with ε he
  intro he0
  have hEps : 0<E.eval ε*(ε^E.natTrailingDegree * Sa.eval s) := by
    rcases he with h|h
    · simpa [E,hE.2,f,Sa] using h
    · exact (he0.ne' h).elim
  have hEps' : 0<E.eval ε*Sa.eval s := by
    have hPot := pow_pos he0 E.natTrailingDegree
    have hr : 0 < ε^E.natTrailingDegree * (E.eval ε * Sa.eval s) := by nlinarith only [hEps]
    exact pos_of_mul_pos_right hr hPot.le
  have hEY : E.eval ε≠0 := by intro h; simp [h] at hEps'
  let g : ℝ[X][X][X] →+* ℝ := (evalRingHom ε).comp (mapRingHom f)
  have hG : g p.trailingCoeff ≠ 0 := hEY
  let Y := p.map g
  have hY := map_trailing_of_ne_zero g p hG
  have hY0 : Y≠0 := trailingCoeff_nonzero_iff_nonzero.mp (hY.2 ▸ hG)
  filter_upwards [eventual_poly_sign Y hY0] with η hy
  intro hy0
  have hYpos : 0<Y.eval η * (η^Y.natTrailingDegree * E.eval ε) := by
    rcases hy with h|h
    · simpa [Y,hY.2,g,E] using h
    · exact (hy0.ne' h).elim
  have hYpos' : 0<Y.eval η * E.eval ε := by
    have hPot := pow_pos hy0 Y.natTrailingDegree
    have hr : 0 < η^Y.natTrailingDegree * (Y.eval η * E.eval ε) := by nlinarith only [hYpos]
    exact pos_of_mul_pos_right hr hPot.le
  have hT : 0<Y.eval η * (s^slopeParity p * (slopeA p).eval t) := by
    rcases (mul_pos_iff.mp hYpos') with ⟨hy,he⟩ | ⟨hy,he⟩
    · have hs1 := pos_of_mul_pos_right hEps' he.le
      exact mul_pos hy (pos_of_mul_pos_right hs' hs1.le)
    · have hs1 := neg_of_mul_pos_right hEps' he.le
      exact mul_pos_of_neg_of_neg hy (neg_of_mul_pos_right hs' hs1.le)
  simpa [cdEval,subSlope,subSecond,Y,g,f,Polynomial.map_map,RingHom.comp_assoc] using hT

#print axioms cd_nested_sign
end CDBipartite
