import RubinsteinDukeDetailedBalance
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Finset Matrix
open scoped BigOperators
namespace RubinsteinDuke

section WeightedSpectrum
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For an actual real finite weighted-symmetric generator, a strict bound
on every eigenvalue of its negative gives the strict weighted coercivity
needed in the positive resolvent argument. -/
theorem weighted_coercivity_from_eigenvalues
    (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (w : X → ℝ) (a : ℝ)
    (hw : ∀ p, 0 < w p)
    (hsym : ∀ f g : X → ℝ, (∑ p, w p * f p * L g p) =
      ∑ p, w p * L f p * g p)
    (hE : ∀ b : ℝ, (∃ v : X → ℝ, v ≠ 0 ∧ ∀ p, L v p = -b * v p) → a < b) :
    ∀ v : X → ℝ, v ≠ 0 → 0 < ∑ p, w p * v p * (-L v p - a * v p) := by
  classical
  let K : (X → ℝ) →ₗ[ℝ] (X → ℝ) := -L - a • LinearMap.id
  have hK (v : X → ℝ) (p : X) : K v p = -L v p - a * v p := rfl
  let s : X → ℝ := fun i => Real.sqrt (w i)
  have hs (i : X) : 0 < s i := Real.sqrt_pos.2 (hw i)
  have hss (i : X) : s i * s i = w i := by
    rw [← pow_two]
    exact Real.sq_sqrt (hw i).le
  have hbal (i j : X) :
      w i * K (Pi.single j 1) i = w j * K (Pi.single i 1) j := by
    have h := hsym (Pi.single i 1) (Pi.single j 1)
    simp [Pi.single_apply, mul_ite, ite_mul] at h
    by_cases he : i = j
    · subst j
      rfl
    · simp [hK, he, Ne.symm he]
      linarith
  let A : Matrix X X ℝ := fun i j => s i * K (Pi.single j 1) i / s j
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    change s j * K (Pi.single i 1) j / s i = s i * K (Pi.single j 1) i / s j
    apply (div_eq_div_iff (hs i).ne' (hs j).ne').2
    calc
      _ = w j * K (Pi.single i 1) j := by rw [← hss j]; ring
      _ = w i * K (Pi.single j 1) i := (hbal i j).symm
      _ = _ := by rw [← hss i]; ring
  have hMul (v : X → ℝ) :
      A *ᵥ (fun i => s i * v i) = fun i => s i * K v i := by
    have hv : v = ∑ j : X, v j • (Pi.single j (1 : ℝ) : X → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hKV := congrArg K hv
    simp only [map_sum, map_smul] at hKV
    funext i
    have hKi : K v i = ∑ j, v j * K (Pi.single j 1) i := by
      have he := congrFun hKV i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he
    change (∑ j, s i * K (Pi.single j 1) i / s j * (s j * v j)) = _
    rw [hKi, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hs j).ne']
  have hEig (j : X) : 0 < hA.eigenvalues j := by
    let u := hA.eigenvectorBasis j
    let v : X → ℝ := fun i => u i / s i
    have huv : (fun i => s i * v i) = ⇑u := by
      funext i
      change s i * (u i / s i) = u i
      field_simp [(hs i).ne']
    have hnv : v ≠ 0 := by
      intro hz
      have hz' : u = 0 := by
        ext i
        have he := congrFun huv i
        simp [hz] at he
        exact he.symm
      exact hA.eigenvectorBasis.orthonormal.ne_zero j hz'
    have he := hMul v
    rw [huv, hA.mulVec_eigenvectorBasis j] at he
    have hKv (i : X) : K v i = hA.eigenvalues j * v i := by
      have he' := congrFun he i
      change hA.eigenvalues j * u i = s i * K v i at he'
      have hsvi : s i * v i = u i := congrFun huv i
      rw [← hsvi] at he'
      apply mul_left_cancel₀ (hs i).ne'
      linarith [he']
    have hLv (i : X) : L v i = -(a + hA.eigenvalues j) * v i := by
      have h := hKv i
      rw [hK] at h
      linarith
    have hh := hE (a + hA.eigenvalues j) ⟨v,hnv,hLv⟩
    linarith
  have hPD := hA.posDef_iff_eigenvalues_pos.mpr hEig
  intro v hnv
  let u : X → ℝ := fun i => s i * v i
  have hnu : u ≠ 0 := by
    intro hz
    apply hnv
    funext i
    have hh := congrFun hz i
    change s i * v i = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (hs i).ne'
  have hpos := hPD.re_dotProduct_pos hnu
  rw [hMul v] at hpos
  change 0 < ∑ i, (s i * v i) * (s i * K v i) at hpos
  have he : (∑ i, s i * v i * (s i * K v i)) =
      ∑ i, w i * v i * (-L v i - a * v i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hss i, ← hK]
    ring
  rwa [he] at hpos

end WeightedSpectrum

/-- Every lower bound on actual one-mark eigenvalues is a lower bound on
all positive-degree killed sectors of the exact finite chain. -/
theorem actual_positive_degree_eigenvalue_ge_one_mark_spectrum
    (n k : ℕ) (hk : 0 < k) (d a b : ℝ) (hd : 0 < d)
    (hOne : ∀ c : ℝ, (∃ v : ValidMarks (Fin (n+1)) 1 → ℝ, v ≠ 0 ∧
      ∀ p, validMarkedGenerator n 1 d v p = -c * v p) → a ≤ c)
    (f : MarkWeights (Fin (n+1)))
    (hf : ∀ S J, J ⊆ S → J.card = k →
      markedKilledGenerator n d f S J = -b * f S J)
    (hnz : ∃ S J, J ⊆ S ∧ J.card = k ∧ f S J ≠ 0) : a ≤ b := by
  by_contra! h
  let t := (a+b)/2
  have hta : t < a := by dsimp [t]; linarith
  have hbt : b < t := by dsimp [t]; linarith
  have hw (p : ValidMarks (Fin (n+1)) 1) : 0 < markWeight d p := by
    unfold markWeight
    positivity
  have hc := weighted_coercivity_from_eigenvalues (validMarkedGenerator n 1 d)
    (markWeight d) t hw (actual_valid_marked_generator_weighted_selfadjoint n 1 d)
    (fun c he => hta.trans_le (hOne c he))
  have he := actual_positive_degree_eigenvalue_ge_one_mark_coercivity n k hk d t b hd.le
    (markWeight d) hw hc f hf hnz
  exact (not_le_of_gt hbt) he

/-- Exact finite signed spectral reduction: all eigenvalues in the positive
mark degrees are bounded below by the actual one-mark spectral lower bound;
the only other degree is zero (plain occupancy). -/
theorem actual_signed_spectrum_lower_bound_from_occupancy_and_one_mark
    (n : ℕ) (d a b : ℝ) (hd : 0 < d) (hb : 0 < b)
    (hOne : ∀ c : ℝ, (∃ v : ValidMarks (Fin (n+1)) 1 → ℝ, v ≠ 0 ∧
      ∀ p, validMarkedGenerator n 1 d v p = -c * v p) → a ≤ c)
    (hOcc : ∀ c : ℝ, 0 < c → (∃ f : MarkWeights (Fin (n+1)),
      (∃ S J, J ⊆ S ∧ J.card = 0 ∧ f S J ≠ 0) ∧
      ∀ S J, J ⊆ S → J.card = 0 → markedKilledGenerator n d f S J = -c * f S J) → a ≤ c)
    (hF : ∃ F : SignedState (Fin (n + 1)) → ℝ, (∃ x, F x ≠ 0) ∧
      ∀ x, signedGenerator n d F x = -b * F x) : a ≤ b := by
  obtain ⟨k,_,f,hnz,hf⟩ := (exact_signed_eigenvalue_iff_occupied_mark_sector n d b).mp hF
  by_cases hk : k = 0
  · subst k
    exact hOcc b hb ⟨f,hnz,hf⟩
  · exact actual_positive_degree_eigenvalue_ge_one_mark_spectrum n k (Nat.pos_of_ne_zero hk)
      d a b hd hOne f hf hnz

def ValidMarkedEigenvalue (n k : ℕ) (d c : ℝ) : Prop :=
  ∃ v : ValidMarks (Fin (n+1)) k → ℝ, v ≠ 0 ∧
    ∀ p, validMarkedGenerator n k d v p = -c * v p

theorem actual_valid_marked_eigenvalue_iff_coefficients (n k : ℕ) (d c : ℝ) (hd : 0 ≤ d) :
    ValidMarkedEigenvalue n k d c ↔ (∃ f : MarkWeights (Fin (n+1)),
      (∃ S J, J ⊆ S ∧ J.card = k ∧ f S J ≠ 0) ∧
      ∀ S J, J ⊆ S → J.card = k → markedKilledGenerator n d f S J = -c * f S J) := by
  constructor
  · rintro ⟨v,hv,hEig⟩
    refine ⟨extendValid v, ?_, ?_⟩
    · have hn : ∃ p, v p ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      obtain ⟨p,hp⟩ := hn
      refine ⟨p.val.1,p.val.2,p.property.1,p.property.2,?_⟩
      rw [extendValid_on_valid v _ _ p.property]
      exact hp
    · intro S J hJ hc
      let p : ValidMarks (Fin (n+1)) k := ⟨(S,J),hJ,hc⟩
      rw [extendValid_on_valid v S J p.property]
      exact hEig p
  · rintro ⟨f,⟨S,J,hJ,hc,hn⟩,hEig⟩
    let v : ValidMarks (Fin (n+1)) k → ℝ := fun p => f p.val.1 p.val.2
    have hExt (S J : Finset (Fin (n+1))) (hJ : J ⊆ S) (hc : J.card = k) :
        extendValid v S J = f S J := extendValid_on_valid v S J ⟨hJ,hc⟩
    refine ⟨v, ?_, ?_⟩
    · intro he
      exact hn (congrFun he ⟨(S,J),hJ,hc⟩)
    · intro p
      have hle (S J : Finset (Fin (n+1))) (hJ : J ⊆ S) (hc : J.card = p.val.2.card) :
          extendValid v S J = f S J := hExt S J hJ (hc.trans p.property.2)
      have hEq : markedKilledGenerator n d (extendValid v) p.val.1 p.val.2 =
          markedKilledGenerator n d f p.val.1 p.val.2 :=
        le_antisymm
          (actual_marked_generator_monotone_at_contact n d hd (extendValid v) f _ _ p.property.1
            (fun S J hJ hc => (hle S J hJ hc).le) (hle _ _ p.property.1 rfl))
          (actual_marked_generator_monotone_at_contact n d hd f (extendValid v) _ _ p.property.1
            (fun S J hJ hc => (hle S J hJ hc).ge) (hle _ _ p.property.1 rfl).symm)
      change markedKilledGenerator n d (extendValid v) p.val.1 p.val.2 = _
      rw [hEq]
      exact hEig _ _ p.property.1 p.property.2

theorem actual_valid_marked_eigenvalue_occurs_in_signed (n k : ℕ) (d c : ℝ)
    (hd : 0 ≤ d) (hk : k ≤ n+1)
    (he : ValidMarkedEigenvalue n k d c) :
    ∃ F : SignedState (Fin (n + 1)) → ℝ, (∃ x, F x ≠ 0) ∧
      ∀ x, signedGenerator n d F x = -c * F x := by
  exact (exact_signed_eigenvalue_iff_occupied_mark_sector n d c).mpr
    ⟨k,hk,(actual_valid_marked_eigenvalue_iff_coefficients n k d c hd).mp he⟩

/-- Exact finite gap identification once the smallest positive occupancy
and the positive least one-mark eigenvalues are identified. Their
appearance in the full signed spectrum and the exclusion of all smaller
positive signed eigenvalues are both proved for the actual generators. -/
theorem actual_finite_signed_gap_minimum (n : ℕ) (d occ one : ℝ)
    (hd : 0 < d) (ho : 0 < occ) (h1 : 0 < one)
    (hOcc : ValidMarkedEigenvalue n 0 d occ)
    (hOccMin : ∀ c, 0 < c → ValidMarkedEigenvalue n 0 d c → occ ≤ c)
    (hOne : ValidMarkedEigenvalue n 1 d one)
    (hOneMin : ∀ c, ValidMarkedEigenvalue n 1 d c → one ≤ c) :
    0 < min occ one ∧
    (∃ F : SignedState (Fin (n+1)) → ℝ, (∃ x,F x ≠ 0) ∧
      ∀ x, signedGenerator n d F x = -(min occ one) * F x) ∧
    (∀ b : ℝ, 0 < b → (∃ F : SignedState (Fin (n+1)) → ℝ, (∃ x,F x ≠ 0) ∧
      ∀ x, signedGenerator n d F x = -b * F x) → min occ one ≤ b) := by
  refine ⟨lt_min ho h1, ?_, ?_⟩
  · by_cases h : occ ≤ one
    · rw [min_eq_left h]
      exact actual_valid_marked_eigenvalue_occurs_in_signed n 0 d occ hd.le (by omega) hOcc
    · rw [min_eq_right (le_of_not_ge h)]
      exact actual_valid_marked_eigenvalue_occurs_in_signed n 1 d one hd.le (by omega) hOne
  · intro b hb hF
    exact actual_signed_spectrum_lower_bound_from_occupancy_and_one_mark n d (min occ one) b hd hb
      (fun c he => (min_le_right _ _).trans (hOneMin c he))
      (fun c hc he => (min_le_left _ _).trans (hOccMin c hc
        ((actual_valid_marked_eigenvalue_iff_coefficients n 0 d c hd.le).mpr he))) hF

end RubinsteinDuke

#print axioms RubinsteinDuke.weighted_coercivity_from_eigenvalues
#print axioms RubinsteinDuke.actual_positive_degree_eigenvalue_ge_one_mark_spectrum
#print axioms RubinsteinDuke.actual_signed_spectrum_lower_bound_from_occupancy_and_one_mark

#print axioms RubinsteinDuke.actual_valid_marked_eigenvalue_iff_coefficients
#print axioms RubinsteinDuke.actual_finite_signed_gap_minimum
