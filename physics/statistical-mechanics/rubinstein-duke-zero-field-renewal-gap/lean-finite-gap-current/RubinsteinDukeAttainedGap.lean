import RubinsteinDukeKilledPositivity
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.Preorder.Finite

open Finset
open scoped BigOperators
namespace RubinsteinDuke

section FiniteMinima
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A finite real weighted-symmetric generator with a strictly positive
quadratic energy on one test has an actual positive negative-generator
eigenvalue. This follows from the already checked spectral coercivity
theorem, rather than assuming an eigenbasis of a nonsymmetric generator. -/
theorem weighted_positive_eigenvalue_from_energy
    (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (w : X → ℝ)
    (hw : ∀ p, 0 < w p)
    (hsym : ∀ f g : X → ℝ, (∑ p, w p * f p * L g p) =
      ∑ p, w p * L f p * g p)
    (hEnergy : ∃ v : X → ℝ, v ≠ 0 ∧ 0 < ∑ p, w p * v p * (-L v p)) :
    ∃ b : ℝ, 0 < b ∧ ∃ v : X → ℝ, v ≠ 0 ∧ ∀ p, L v p = -b * v p := by
  classical
  by_contra! hn
  obtain ⟨v,hv,hE⟩ := hEnergy
  let Q := ∑ p, w p * v p * (-L v p)
  let N := ∑ p, w p * (v p)^2
  have hQ : 0 < Q := hE
  have hN : 0 < N := by
    unfold N
    apply Finset.sum_pos' (fun p _ => mul_nonneg (hw p).le (sq_nonneg _))
    have hx : ∃ p, v p ≠ 0 := by by_contra! h; exact hv (funext h)
    obtain ⟨p,hp⟩ := hx
    exact ⟨p,mem_univ _,mul_pos (hw p) (sq_pos_of_ne_zero hp)⟩
  let a := -Q/(2*N)
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hQ) (by positivity)
  have hs : ∀ f g : X → ℝ, (∑ p, w p * f p * (-L) g p) =
      ∑ p, w p * (-L) f p * g p := by
    intro f g
    simp only [LinearMap.neg_apply, Pi.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib]
    rw [hsym f g]
  have hEv (b : ℝ) (he : ∃ v : X → ℝ, v ≠ 0 ∧ ∀ p, (-L) v p = -b * v p) : a < b := by
    have hb : 0 ≤ b := by
      by_contra! hb
      obtain ⟨u,hu,hEq⟩ := he
      have hN := hn (-b) (neg_pos.mpr hb) u hu
      obtain ⟨p,hp⟩ := hN
      apply hp
      have hh := hEq p
      change -L u p = -b * u p at hh
      linarith
    exact ha.trans_le hb
  have hCo := weighted_coercivity_from_eigenvalues (-L) w a hw hs hEv v hv
  simp only [LinearMap.neg_apply,Pi.neg_apply,neg_neg] at hCo
  have hIdent : (∑ p, w p * v p * (L v p - a * v p)) = -Q - a * N := by
    unfold Q N
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hIdent] at hCo
  have hEq : a * N = -Q/2 := by
    unfold a
    field_simp [hN.ne']
  linarith

end FiniteMinima

noncomputable def emptyOccupancy (n : ℕ) : ValidMarks (Fin (n+1)) 0 :=
  ⟨(∅,∅),by simp⟩

noncomputable def leftMarked (n : ℕ) : ValidMarks (Fin (n+1)) 1 :=
  ⟨({0},{0}),by simp⟩

theorem markWeight_positive (n k : ℕ) (d : ℝ) (hd : 0 < d)
    (p : ValidMarks (Fin (n+1)) k) : 0 < markWeight d p := by
  unfold markWeight
  positivity

theorem unit_at_state_energy (n k : ℕ) (d : ℝ) (p : ValidMarks (Fin (n+1)) k)
    (hd : 0 < d)
    (hneg : validMarkedGenerator n k d (Pi.single p 1) p < 0) :
    0 < ∑ q, markWeight d q * ((Pi.single p (1 : ℝ) : ValidMarks (Fin (n+1)) k → ℝ) q) *
      (-validMarkedGenerator n k d (Pi.single p 1) q) := by
  classical
  have hp := markWeight_positive n k d hd p
  have he : (∑ q, markWeight d q * ((Pi.single p (1 : ℝ) : ValidMarks (Fin (n+1)) k → ℝ) q) *
      (-validMarkedGenerator n k d (Pi.single p 1) q)) =
      markWeight d p * (-validMarkedGenerator n k d (Pi.single p 1) p) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Pi.single_eq_of_ne hq]
    · simp
  rw [he]
  exact mul_pos hp (neg_pos.mpr hneg)

theorem actual_one_mark_has_positive_eigenvalue (n : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ c, 0 < c ∧ ValidMarkedEigenvalue n 1 d c := by
  classical
  let p := leftMarked n
  let v : ValidMarks (Fin (n+1)) 1 → ℝ := Pi.single p 1
  have hpeak : v p = 1 := by simp [v]
  have hmax (q) : v q ≤ 1 := by
    by_cases h : q=p <;> simp [v,Pi.single_eq_of_ne,h]
  have hneg : validMarkedGenerator n 1 d v p < 0 := by
    by_contra! hh
    obtain ⟨_,hk,_⟩ := actual_peak_left_moves n 1 d 1 hd.le (by norm_num) v hmax p hpeak hh
    exact hk (by simp [p,leftMarked])
  have hnv : v ≠ 0 := by
    intro he
    have hh := congrFun he p
    simp [hpeak] at hh
  exact weighted_positive_eigenvalue_from_energy (validMarkedGenerator n 1 d)
    (markWeight d) (markWeight_positive n 1 d hd)
    (actual_valid_marked_generator_weighted_selfadjoint n 1 d)
    ⟨v,hnv,unit_at_state_energy n 1 d p hd hneg⟩

theorem actual_empty_occupancy_unit_generator (n : ℕ) (d : ℝ) :
    validMarkedGenerator n 0 d (Pi.single (emptyOccupancy n) (1 : ℝ)) (emptyOccupancy n) =
      -4*d := by
  classical
  let p := emptyOccupancy n
  let v : ValidMarks (Fin (n+1)) 0 → ℝ := Pi.single p 1
  have hpeak : v p = 1 := by simp [v]
  have hEnd (i : Fin (n+1)) : markedEnd d i (extendValid v) p.val.1 p.val.2 = -2*d := by
    rw [actual_end_on_valid]
    have hq : endMarkEquiv i p ≠ p := by
      intro hn
      have hh := congrArg (fun q : ValidMarks (Fin (n+1)) 0 => q.val.1) hn
      have he : i ∈ (endMarkEquiv i p).val.1 := by simp [endMarkEquiv,endToggle,p,emptyOccupancy]
      rw [hn] at he
      simp [p,emptyOccupancy] at he
    have hzero : v (endMarkEquiv i p) = 0 := by simp [v,Pi.single_eq_of_ne hq]
    unfold jumpTerm
    rw [hzero,hpeak]
    simp [endRate,endKill,p,emptyOccupancy]
  have hEdge (i : Fin n) :
      markedEdge i.castSucc i.succ (extendValid v) p.val.1 p.val.2 = 0 := by
    simp [markedEdge,activeEdge,p,emptyOccupancy]
  change markedKilledGenerator n d (extendValid v) p.val.1 p.val.2 = _
  simp only [markedKilledGenerator,hEdge,Finset.sum_const_zero,hEnd]
  ring

theorem actual_occupancy_has_positive_eigenvalue (n : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ c, 0 < c ∧ ValidMarkedEigenvalue n 0 d c := by
  classical
  let p := emptyOccupancy n
  let v : ValidMarks (Fin (n+1)) 0 → ℝ := Pi.single p 1
  have hpeak : v p = 1 := by simp [v]
  have hnv : v ≠ 0 := by
    intro he
    have hh := congrFun he p
    simp [hpeak] at hh
  have hneg : validMarkedGenerator n 0 d v p < 0 := by
    change validMarkedGenerator n 0 d (Pi.single (emptyOccupancy n) 1) (emptyOccupancy n) < 0
    rw [actual_empty_occupancy_unit_generator]
    linarith
  exact weighted_positive_eigenvalue_from_energy (validMarkedGenerator n 0 d)
    (markWeight d) (markWeight_positive n 0 d hd)
    (actual_valid_marked_generator_weighted_selfadjoint n 0 d)
    ⟨v,hnv,unit_at_state_energy n 0 d p hd hneg⟩

theorem validMarkedEigenvalue_iff_end_eigenvalue (n k : ℕ) (d c : ℝ) :
    ValidMarkedEigenvalue n k d c ↔
      Module.End.HasEigenvalue (-(validMarkedGenerator n k d)) c := by
  constructor
  · rintro ⟨v,hv,hEig⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,hv⟩
    funext p
    change -validMarkedGenerator n k d v p = c * v p
    rw [hEig p]
    ring
  · intro he
    obtain ⟨v,hv⟩ := he.exists_hasEigenvector
    refine ⟨v,(Module.End.hasEigenvector_iff.mp hv).2,?_⟩
    intro p
    have h := congrFun hv.apply_eq_smul p
    change -validMarkedGenerator n k d v p = c * v p at h
    linarith

theorem actual_exists_least_positive_marked_eigenvalue (n k : ℕ) (d : ℝ)
    (hn : ∃ c, 0 < c ∧ ValidMarkedEigenvalue n k d c) :
    ∃ c, 0 < c ∧ ValidMarkedEigenvalue n k d c ∧
      ∀ b, 0 < b → ValidMarkedEigenvalue n k d b → c ≤ b := by
  classical
  let S : Set ℝ := {c | 0 < c ∧ ValidMarkedEigenvalue n k d c}
  have hFin : S.Finite := (Module.End.finite_hasEigenvalue (-(validMarkedGenerator n k d))).subset
    (fun c hc => (validMarkedEigenvalue_iff_end_eigenvalue n k d c).mp hc.2)
  have hNon : hFin.toFinset.Nonempty := by
    obtain ⟨c,hc,he⟩ := hn
    exact ⟨c,hFin.mem_toFinset.mpr ⟨hc,he⟩⟩
  let c := hFin.toFinset.min' hNon
  have hc : c ∈ S := hFin.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨c,hc.1,hc.2,?_⟩
  intro b hb he
  exact Finset.min'_le _ _ (hFin.mem_toFinset.mpr ⟨hb,he⟩)

theorem actual_finite_signed_gap_unconditional (n : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ occ one : ℝ, 0 < occ ∧ 0 < one ∧
      ValidMarkedEigenvalue n 0 d occ ∧ ValidMarkedEigenvalue n 1 d one ∧
      (∀ c, 0 < c → ValidMarkedEigenvalue n 0 d c → occ ≤ c) ∧
      (∀ c, ValidMarkedEigenvalue n 1 d c → one ≤ c) ∧
      0 < min occ one ∧
      (∃ F : SignedState (Fin (n+1)) → ℝ, (∃ x,F x ≠ 0) ∧
        ∀ x, signedGenerator n d F x = -(min occ one) * F x) ∧
      (∀ b : ℝ, 0 < b → (∃ F : SignedState (Fin (n+1)) → ℝ, (∃ x,F x ≠ 0) ∧
        ∀ x, signedGenerator n d F x = -b * F x) → min occ one ≤ b) := by
  obtain ⟨occ,ho,hOcc,hOccMin⟩ := actual_exists_least_positive_marked_eigenvalue n 0 d
    (actual_occupancy_has_positive_eigenvalue n d hd)
  obtain ⟨one,h1,hOne,h1Min⟩ := actual_exists_least_positive_marked_eigenvalue n 1 d
    (actual_one_mark_has_positive_eigenvalue n d hd)
  have hOneMin (c) (hc : ValidMarkedEigenvalue n 1 d c) : one ≤ c :=
    h1Min c (actual_positive_mark_degree_eigenvalues_strictly_positive n 1 (by norm_num) d c hd.le hc) hc
  exact ⟨occ,one,ho,h1,hOcc,hOne,hOccMin,hOneMin,
    actual_finite_signed_gap_minimum n d occ one hd ho h1 hOcc hOccMin hOne hOneMin⟩

end RubinsteinDuke

#print axioms RubinsteinDuke.weighted_positive_eigenvalue_from_energy
#print axioms RubinsteinDuke.actual_one_mark_has_positive_eigenvalue
#print axioms RubinsteinDuke.actual_empty_occupancy_unit_generator
#print axioms RubinsteinDuke.actual_exists_least_positive_marked_eigenvalue
#print axioms RubinsteinDuke.actual_finite_signed_gap_unconditional
