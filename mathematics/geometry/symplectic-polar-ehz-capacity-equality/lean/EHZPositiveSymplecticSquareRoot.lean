import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
The actual positive square root in the geometric end of the EHZ equality
argument. The square root is constructed on the spectral basis. The effect
of J on every S-eigenvector is controlled at the inverse eigenvalue, so no
uniqueness of a positive root and no a priori symplectic square root is taken
as a premise.
-/

noncomputable section
open Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace EHZQuarterTurn
section SymplecticSquareRoot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An explicit positive symmetric square root of S still satisfies TJT=J.
The eigenvalue pairing uses SJS=J and acts on each actual eigenvector,
including any multiplicities. -/
theorem positive_symplectic_square_root (S J : E →ₗ[ℝ] E)
    (hSym : ∀ x y, ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ)
    (hPos : ∀ x, x ≠ 0 → 0 < ⟪S x, x⟫_ℝ)
    (hSymp : ∀ x, S (J (S x)) = J x) :
    ∃ T : E →ₗ[ℝ] E,
      (∀ x, T (T x) = S x) ∧
      (∀ x y, ⟪T x, y⟫_ℝ = ⟪T y, x⟫_ℝ) ∧
      (∀ x, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ) ∧
      (∀ x, T (J (T x)) = J x) := by
  classical
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  have hs : S.IsSymmetric :=
    fun x y => (hSym x y).trans (real_inner_comm x (S y))
  let b : OrthonormalBasis (Fin n) ℝ E := hs.eigenvectorBasis hn
  let l : Fin n → ℝ := hs.eigenvalues hn
  have hSb (i : Fin n) : S (b i) = l i • b i := hs.apply_eigenvectorBasis hn i
  have hL (i : Fin n) : 0 < l i := by
    have hp := hPos (b i) (b.orthonormal.ne_zero i)
    rw [hSb, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow,
      mul_one] at hp
    exact hp
  let T : E →ₗ[ℝ] E := b.toBasis.constr ℝ fun i => Real.sqrt (l i) • b i
  have hTb (i : Fin n) : T (b i) = Real.sqrt (l i) • b i := by
    change b.toBasis.constr ℝ (fun j => Real.sqrt (l j) • b j) (b.toBasis i) =
      Real.sqrt (l i) • b i
    exact b.toBasis.constr_basis ℝ _ i
  have hTsum (v : E) : T v = ∑ i, (b.repr v i * Real.sqrt (l i)) • b i := by
    calc
      _ = T (∑ i, b.repr v i • b i) := congrArg T (b.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul, hTb, smul_smul]
  have hTinner (x y : E) :
      ⟪T x, y⟫_ℝ = ∑ i, b.repr x i * Real.sqrt (l i) * b.repr y i := by
    rw [hTsum, sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_left, ← b.repr_apply_apply y i]
  have hRoot : T.comp T = S := by
    refine b.toBasis.ext fun i => ?_
    change T (T (b i)) = S (b i)
    rw [hTb, map_smul, hTb, smul_smul, ← pow_two, Real.sq_sqrt (hL i).le, hSb]
  have hAny (μ : ℝ) (v : E) (hv : S v = μ • v) : T v = Real.sqrt μ • v := by
    have hCoeff (i : Fin n) : (l i - μ) * b.repr v i = 0 := by
      have ha := hs.eigenvectorBasis_apply_self_apply hn v i
      change b.repr (S v) i = l i * b.repr v i at ha
      have hm : b.repr (S v) i = μ * b.repr v i := by
        rw [hv, map_smul] <;> rfl
      rw [hm] at ha
      rw [sub_mul, ← ha, sub_self]
    calc
      T v = ∑ i, (b.repr v i * Real.sqrt (l i)) • b i := hTsum v
      _ = ∑ i, Real.sqrt μ • (b.repr v i • b i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [smul_smul]
        by_cases he : l i = μ
        · rw [he, mul_comm]
        · have hzero : b.repr v i = 0 :=
            (mul_eq_zero.mp (hCoeff i)).resolve_left (sub_ne_zero.mpr he)
          simp [hzero]
      _ = _ := by rw [← Finset.smul_sum, b.sum_repr]
  have hTJ : T.comp (J.comp T) = J := by
    refine b.toBasis.ext fun i => ?_
    change T (J (T (b i))) = J (b i)
    have hInvEig : S (J (b i)) = (l i)⁻¹ • J (b i) := by
      have hh := hSymp (b i)
      rw [hSb, J.map_smul, S.map_smul] at hh
      calc
        _ = (l i)⁻¹ • (l i • S (J (b i))) := by
          rw [smul_smul, inv_mul_cancel₀ (hL i).ne', one_smul]
        _ = _ := congrArg (fun w : E => (l i)⁻¹ • w) hh
    have hroot : 0 < Real.sqrt (l i) := Real.sqrt_pos.2 (hL i)
    rw [hTb, J.map_smul, T.map_smul, hAny _ _ hInvEig, smul_smul, Real.sqrt_inv,
      mul_inv_cancel₀ hroot.ne', one_smul]
  refine ⟨T, fun u => DFunLike.congr_fun hRoot u, ?_, ?_, fun u => DFunLike.congr_fun hTJ u⟩
  · intro x y
    rw [hTinner x y, hTinner y x]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro x hx
    have hSome : ∃ i, b.repr x i ≠ 0 := by
      by_contra hd
      have hZero (i : Fin n) : b.repr x i = 0 := by
        by_contra hi
        exact hd ⟨i, hi⟩
      apply hx
      calc
        x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
        _ = 0 := by simp [hZero]
    obtain ⟨i, hi⟩ := hSome
    have hTerm (j : Fin n) : b.repr x j * Real.sqrt (l j) * b.repr x j =
        Real.sqrt (l j) * (b.repr x j) ^ 2 := by ring
    have hNN (j : Fin n) : 0 ≤ b.repr x j * Real.sqrt (l j) * b.repr x j := by
      rw [hTerm]
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hPP : 0 < b.repr x i * Real.sqrt (l i) * b.repr x i := by
      rw [hTerm]
      exact mul_pos (Real.sqrt_pos.2 (hL i)) (sq_pos_of_ne_zero hi)
    rw [hTinner]
    exact Finset.sum_pos' (fun j _ => hNN j) ⟨i, Finset.mem_univ i, hPP⟩

/-- A nonnegative gauge represented by an actual positive symmetric
symplectic quadratic form has a unit body which is literally the image
of the closed Euclidean ball under a linear symplectic equivalence. -/
theorem symplectic_unit_ball_image_of_quadratic_gauge
    (g : E → ℝ) (S J : E →ₗ[ℝ] E)
    (hg : ∀ u, 0 ≤ g u)
    (hGauge : ∀ u, g u ^ 2 = ⟪S u, u⟫_ℝ)
    (hSym : ∀ x y, ⟪S x, y⟫_ℝ = ⟪S y, x⟫_ℝ)
    (hPos : ∀ x, x ≠ 0 → 0 < ⟪S x, x⟫_ℝ)
    (hSymp : ∀ x, S (J (S x)) = J x) :
    ∃ U : E ≃ₗ[ℝ] E,
      (∀ x y, ⟪J (U x), U y⟫_ℝ = ⟪J x, y⟫_ℝ) ∧
      {x : E | g x ≤ 1} = U '' Metric.closedBall (0 : E) 1 := by
  obtain ⟨T, hRoot, hTSym, hTPos, hTJ⟩ := positive_symplectic_square_root S J hSym hPos hSymp
  have hOne (u : E) : g u = ‖T u‖ := by
    have he : g u ^ 2 = ‖T u‖ ^ 2 := by
      calc
        _ = ⟪S u, u⟫_ℝ := hGauge u
        _ = ⟪T (T u), u⟫_ℝ := congrArg (fun v : E => ⟪v, u⟫_ℝ) (hRoot u).symm
        _ = ⟪T u, T u⟫_ℝ := hTSym (T u) u
        _ = _ := real_inner_self_eq_norm_sq (T u)
    have hp : (g u - ‖T u‖) * (g u + ‖T u‖) = 0 := by nlinarith only [he]
    rcases mul_eq_zero.mp hp with h | h
    · exact sub_eq_zero.mp h
    · linarith only [h, hg u, norm_nonneg (T u)]
  have hKernel (v : E) (hv : T v = 0) : v = 0 := by
    by_contra hn
    have hf := hTPos v hn
    rw [hv, inner_zero_left] at hf
    exact (lt_irrefl 0) hf
  have hInjective : Function.Injective T := by
    intro x y h
    apply sub_eq_zero.mp
    exact hKernel _ (by rw [map_sub, h, sub_self])
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo T hInjective
  let U : E ≃ₗ[ℝ] E := e.symm
  have he (u : E) : e u = T u := congrFun (LinearEquiv.coe_ofInjectiveEndo T hInjective) u
  have hTU (u : E) : T (U u) = u := (he (e.symm u)).symm.trans (e.apply_symm_apply u)
  have hUT (u : E) : U (T u) = u :=
    (congrArg e.symm (he u).symm).trans (e.symm_apply_apply u)
  have hTS (u v : E) : ⟪J (T u), T v⟫_ℝ = ⟪J u, v⟫_ℝ := by
    calc
      _ = ⟪T v, J (T u)⟫_ℝ := real_inner_comm (T v) (J (T u))
      _ = ⟪T (J (T u)), v⟫_ℝ := (hTSym (J (T u)) v).symm
      _ = _ := congrArg (fun w : E => ⟪w, v⟫_ℝ) (hTJ u)
  have hBall (v : E) : v ∈ Metric.closedBall (0 : E) 1 ↔ ‖v‖ ≤ 1 := by
    simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  refine ⟨U, ?_, ?_⟩
  · intro x y
    simpa only [hTU] using (hTS (U x) (U y)).symm
  · ext u
    change g u ≤ 1 ↔ ∃ v, v ∈ Metric.closedBall (0 : E) 1 ∧ U v = u
    constructor
    · intro hu
      refine ⟨T u, (hBall (T u)).2 ?_, hUT u⟩
      rw [← hOne u]
      exact hu
    · rintro ⟨v, hv, rfl⟩
      rw [hOne, hTU]
      exact (hBall v).1 hv

end SymplecticSquareRoot
end EHZQuarterTurn

#print axioms EHZQuarterTurn.positive_symplectic_square_root
#print axioms EHZQuarterTurn.symplectic_unit_ball_image_of_quadratic_gauge
