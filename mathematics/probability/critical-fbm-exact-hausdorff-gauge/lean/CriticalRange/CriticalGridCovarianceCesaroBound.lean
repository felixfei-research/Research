import CriticalRange.LiteralCriticalUnitCubeTiling
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! Actual lattice covariance Cesàro estimate. It suffices to count
nearby pairs in any one fixed coordinate: a row has at most
(2R+1)n^m near neighbors, versus n^(m+1) total. No cancellation,
independence, or quantitative covariance rate is needed. -/

open Set Filter Bornology
open scoped BigOperators

namespace CriticalRange
noncomputable section

private def criticalGridCoordDifference {m n : ℕ}
    (p q : Fin (m+1) → Fin n) : ℤ :=
  ((q 0).val : ℤ) - ((p 0).val : ℤ)

private def criticalGridNear {m n : ℕ} (R : ℕ) (p : Fin (m+1) → Fin n) :
    Finset (Fin (m+1) → Fin n) :=
  Finset.univ.filter (fun q =>
    criticalGridCoordDifference p q ∈ Finset.Icc (-(R:ℤ)) (R:ℤ))

private theorem critical_grid_near_card {m n : ℕ} (R : ℕ) (p : Fin (m+1) → Fin n) :
    (criticalGridNear R p).card ≤ (2*R+1)*n^m := by
  classical
  let target := Finset.Icc (-(R:ℤ)) (R:ℤ) ×ˢ (Finset.univ : Finset (Fin m → Fin n))
  let proj (q : Fin (m+1) → Fin n) : ℤ × (Fin m → Fin n) :=
    (criticalGridCoordDifference p q, Fin.tail q)
  have hInj : Function.Injective proj := by
    intro q₁ q₂ h
    have h0 := congrArg Prod.fst h
    change ((q₁ 0).val:ℤ) - ((p 0).val:ℤ) = ((q₂ 0).val:ℤ) - ((p 0).val:ℤ) at h0
    have he : q₁ 0 = q₂ 0 := Fin.ext (by omega)
    have ht : Fin.tail q₁ = Fin.tail q₂ := congrArg Prod.snd h
    funext i
    exact Fin.cases he (fun j => congrFun ht j) i
  have hMaps : Set.MapsTo proj (criticalGridNear R p : Set _) (target : Set _) := by
    intro q hq
    change q ∈ criticalGridNear R p at hq
    have h : criticalGridCoordDifference p q ∈ Finset.Icc (-(R:ℤ)) (R:ℤ) :=
      (Finset.mem_filter.mp hq).2
    exact Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩
  have hc : target.card = (2*R+1)*n^m := by
    simp only [target,Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      Int.card_Icc]
    have h : ((R:ℤ)+1-(-(R:ℤ))).toNat = 2*R+1 := by omega
    rw [h]
  exact (Finset.card_le_card_of_injOn proj hMaps hInj.injOn).trans_eq hc

private theorem critical_grid_far_norm {m n : ℕ} {R : ℕ} {p q : Fin (m+1) → Fin n}
    (h : q ∉ criticalGridNear R p) :
    (R:ℝ) < ‖literalCriticalLatticeOrigin q - literalCriticalLatticeOrigin p‖ := by
  have hInt : ¬ (-(R:ℤ) ≤ criticalGridCoordDifference p q ∧
      criticalGridCoordDifference p q ≤ (R:ℤ)) := by
    simpa only [criticalGridNear,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc] using h
  have hDisj : ((q 0).val:ℤ)-((p 0).val:ℤ) < -(R:ℤ) ∨
      (R:ℤ) < ((q 0).val:ℤ)-((p 0).val:ℤ) := by
    unfold criticalGridCoordDifference at hInt
    omega
  have hProj := PiLp.norm_apply_le
    (literalCriticalLatticeOrigin q - literalCriticalLatticeOrigin p) (0 : Fin (m+1))
  change ‖((q 0).val:ℝ)-((p 0).val:ℝ)‖ ≤
      ‖literalCriticalLatticeOrigin q - literalCriticalLatticeOrigin p‖ at hProj
  apply lt_of_lt_of_le _ hProj
  rw [Real.norm_eq_abs]
  rcases hDisj with hneg|hpos
  · have hnegR : ((q 0).val:ℝ)-((p 0).val:ℝ) < -(R:ℝ) := by exact_mod_cast hneg
    rw [abs_of_neg (hnegR.trans_le (neg_nonpos.mpr (Nat.cast_nonneg R)))]
    linarith only [hnegR]
  · have hposR : (R:ℝ) < ((q 0).val:ℝ)-((p 0).val:ℝ) := by exact_mod_cast hpos
    exact hposR.trans_le (le_abs_self _)

/-- Normalized square-grid sum for a globally bounded lag kernel which
is uniformly small outside a ball, with the quantitative geometric
O(1/n) near-strip contribution. -/
theorem critical_grid_covariance_cesaro_upper (m n : ℕ) (hn : 0<n)
    (R : ℕ) (ε B : ℝ) (hε : 0≤ε) (hB : 0≤B)
    (c : ParameterEuclidean (m+1) → ℝ)
    (hAll : ∀ v, c v≤B) (hFar : ∀ v, (R:ℝ)<‖v‖ → c v≤ε) :
    (((n:ℝ)⁻¹)^(m+1))^2 *
      (∑ p : Fin (m+1) → Fin n, ∑ q : Fin (m+1) → Fin n,
        c (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p)) ≤
      ε + (2*(R:ℝ)+1)*B/(n:ℝ) := by
  classical
  let I := Fin (m+1) → Fin n
  let k := (n:ℝ)^(m+1)
  let a := ((n:ℝ)⁻¹)^(m+1)
  let L := (2*(R:ℝ)+1)*(n:ℝ)^m
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hk : (Fintype.card I:ℝ) = k := by simp [I,k,Fintype.card_fun]
  have hRow (p : I) :
      (∑ q : I, c (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p)) ≤
        k*ε+L*B := by
    let near := criticalGridNear R p
    have hRowTerm (q : I) :
        c (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p) ≤
          ε+(if q ∈ near then B else 0) := by
      by_cases h : q ∈ near
      · rw [if_pos h]
        exact (hAll _).trans (le_add_of_nonneg_left hε)
      · rw [if_neg h,add_zero]
        exact hFar _ (critical_grid_far_norm h)
    have hNear : (∑ q : I, (if q ∈ near then B else 0)) ≤ L*B := by
      have hS : (∑ q : I, (if q ∈ near then B else 0)) = ∑ _q ∈ near, B := by
        calc
          _ = ∑ _q ∈ (Finset.univ : Finset I).filter (fun q => q ∈ near), B :=
            (Finset.sum_filter (s:=Finset.univ) (fun q : I => q ∈ near) (fun _ => B)).symm
          _ = _ := by
            have he : (Finset.univ : Finset I).filter (fun q => q ∈ near) = near := by
              ext q
              simp only [Finset.mem_filter,Finset.mem_univ,true_and]
            rw [he]
      rw [hS,Finset.sum_const,nsmul_eq_mul]
      have hN : (near.card:ℝ) ≤ L := by
        dsimp only [L]
        exact_mod_cast critical_grid_near_card R p
      exact mul_le_mul_of_nonneg_right hN hB
    calc
      _ ≤ ∑ q : I, (ε+(if q ∈ near then B else 0)) :=
        Finset.sum_le_sum (fun q _ => hRowTerm q)
      _ = k*ε+(∑ q : I, (if q ∈ near then B else 0)) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hk]
      _ ≤ _ := add_le_add_left hNear _
  have hSummed : (∑ p : I, ∑ q : I,
      c (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p)) ≤ k*(k*ε+L*B) := by
    calc
      _ ≤ ∑ _p : I, (k*ε+L*B) := Finset.sum_le_sum (fun p _ => hRow p)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hk]
  have hAk : a*k=1 := by
    dsimp only [a,k]
    rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hnR.ne')]
  have hAn : a*(n:ℝ)^m = (n:ℝ)⁻¹ := by
    dsimp only [a]
    rw [pow_succ, mul_comm (((n:ℝ)⁻¹)^m), mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hnR.ne'),mul_one]
  change a^2*(∑ p : I, ∑ q : I,
      c (literalCriticalLatticeOrigin q-literalCriticalLatticeOrigin p)) ≤ _
  calc
    _ ≤ a^2*(k*(k*ε+L*B)) := mul_le_mul_of_nonneg_left hSummed (sq_nonneg _)
    _ = (a*k)*((a*k)*ε+(2*(R:ℝ)+1)*(a*(n:ℝ)^m)*B) := by dsimp only [L]; ring
    _ = _ := by rw [hAk,hAn]; ring

end
end CriticalRange
