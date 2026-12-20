import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual finite-cell approximation with a variance estimate

The approximant is the mean of the original function over each one of
finitely many disjoint measurable cells, and zero outside their union. The
square error is bounded by the true outside mass plus actual double-integral
increments inside the cells. No Poincaré, Rellich or finite-rank
approximation of the state is supplied. The Euclidean box/translation
subsequent step controls those integrals by the declared weak derivatives.
-/

open Set Filter MeasureTheory
open scoped BigOperators Function ENNReal
namespace FermionicCompactness
set_option maxHeartbeats 650000

variable {X K : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype K]

noncomputable def cellMean (Q : Set X) (u : X → ℝ) : ℝ :=
  (∫ x in Q, u x ∂μ) / (μ Q).toReal

noncomputable def finiteCellApproximation (Q : K → Set X) (u : X → ℝ) (x : X) : ℝ :=
  ∑ j, (Q j).indicator (fun _ => cellMean (μ := μ) (Q j) u) x

private theorem l2_restrict_integrable {Q : Set X} (hQfin : μ Q ≠ ∞)
    (u : X → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) (μ.restrict Q)) :
    Integrable u (μ.restrict Q) := by
  have hOne : Integrable (fun _ : X => (1 : ℝ)) (μ.restrict Q) :=
    integrableOn_const hQfin (by finiteness)
  refine ((hI.add hOne).div_const 2).mono' hu.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    change ‖u x‖ ≤ (u x^2+1)/2
    rw [Real.norm_eq_abs]
    nlinarith only [sq_nonneg (|u x|-1), sq_abs (u x)]

private theorem squared_error_integral_on_cell (Q : Set X) (hQfin : μ Q ≠ ∞)
    (u : X → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) (μ.restrict Q)) (c : ℝ) :
    Integrable (fun x => (u x-c)^2) (μ.restrict Q) ∧
    (∫ x in Q, (u x-c)^2 ∂μ) =
      (∫ x in Q, u x^2 ∂μ) - (2*c)*(∫ x in Q, u x ∂μ) + c^2*(μ Q).toReal := by
  let ν := μ.restrict Q
  have hU := l2_restrict_integrable hQfin u hu hI
  have hOne : Integrable (fun _ : X => (1 : ℝ)) ν := integrableOn_const hQfin (by finiteness)
  have hC : Integrable (fun _ : X => c^2) ν := by
    simpa only [mul_one] using hOne.const_mul (c^2)
  have hU' : Integrable (fun x => (2*c)*u x) ν := hU.const_mul _
  have hE (x : X) : (u x-c)^2 = u x^2-(2*c)*u x+c^2 := by ring
  have hInt : Integrable (fun x => (u x-c)^2) ν := by
    simp_rw [hE]
    exact (hI.sub hU').add hC
  refine ⟨hInt, ?_⟩
  simp_rw [hE]
  have hS : Integrable (fun x => u x^2-(2*c)*u x) ν := hI.sub hU'
  rw [integral_add hS hC, integral_sub hI hU', integral_const_mul, integral_const]
  simp [ν, Measure.real, mul_comm]

/-- Actual finite-cell mean minimizes squared errors; Cauchy--Schwarz
conditional Jensen is derived from scalar variance with no supplied operator. -/
theorem cell_mean_integrated_variance_le (Q : Set X) (hQ : MeasurableSet Q)
    (hQpos : 0 < (μ Q).toReal) (hQfin : μ Q ≠ ∞)
    (u : X → ℝ) (hu : Measurable u)
    (hI : Integrable (fun x => u x^2) (μ.restrict Q)) :
    (∫ x in Q, (u x-cellMean (μ := μ) Q u)^2 ∂μ) ≤
      ((μ Q).toReal)⁻¹*(∫ x in Q, ∫ y in Q, (u x-u y)^2 ∂μ ∂μ) := by
  let v := (μ Q).toReal
  let a := ∫ x in Q, u x ∂μ
  let E := ∫ x in Q, u x^2 ∂μ
  let m := cellMean (μ := μ) Q u
  let K (x : X) := ∫ y in Q, (u x-u y)^2 ∂μ
  have hm : v*m = a := by
    change v*(a/v) = a
    rw [mul_comm v (a/v)]
    exact div_mul_cancel₀ a (show v ≠ 0 from hQpos.ne')
  have hK (x : X) : K x = E-(2*u x)*a+(u x)^2*v := by
    have hi := (squared_error_integral_on_cell Q hQfin u hu hI (u x)).2
    unfold K
    calc
      _ = ∫ y in Q, (u y-u x)^2 ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun _ => by ring))
      _ = _ := hi
  have hV : 0 ≤ E-(2*m)*a+m^2*v := by
    rw [← (squared_error_integral_on_cell Q hQfin u hu hI m).2]
    exact integral_nonneg fun _ => sq_nonneg _
  have hPt (x : X) : v*(u x-m)^2 ≤ K x := by
    rw [hK]
    nlinarith only [hV, hm,
      show a*u x = v*m*u x by rw [hm],
      show a*m = v*m*m by rw [hm]]
  have hKInt : Integrable K (μ.restrict Q) := by
    have hE : Integrable (fun _ : X => E) (μ.restrict Q) := integrableOn_const hQfin (by finiteness)
    have hU := l2_restrict_integrable hQfin u hu hI
    have hR : Integrable (fun x => E-(2*a)*u x+v*(u x)^2) (μ.restrict Q) :=
      (hE.sub (hU.const_mul (2*a))).add (hI.const_mul v)
    have hEq (x : X) : E-(2*a)*u x+v*(u x)^2 = K x := by rw [hK]; ring
    exact hR.congr (Eventually.of_forall hEq)
  have hP := (squared_error_integral_on_cell Q hQfin u hu hI m).1
  have hS : (∫ x in Q, v*(u x-m)^2 ∂μ) ≤ ∫ x in Q, K x ∂μ :=
    integral_mono (hP.const_mul v) hKInt hPt
  rw [integral_const_mul] at hS
  change (∫ x in Q, (u x-m)^2 ∂μ) ≤ v⁻¹*(∫ x in Q, K x ∂μ)
  exact (le_inv_mul_iff₀ hQpos).mpr (by simpa only [mul_comm] using hS)

theorem finiteCellApproximation_hits (Q : K → Set X)
    (hD : Pairwise (Disjoint on Q)) (u : X → ℝ) (j : K) {x : X} (hx : x ∈ Q j) :
    finiteCellApproximation (μ := μ) Q u x = cellMean (μ := μ) (Q j) u := by
  classical
  unfold finiteCellApproximation
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hx _
  · intro k _ hk
    exact indicator_of_notMem (fun hxk => Set.disjoint_left.mp (hD hk) hxk hx) _
  · intro hj
    exact (hj (Finset.mem_univ _)).elim

theorem finiteCellApproximation_miss (Q : K → Set X) (u : X → ℝ) {x : X}
    (hx : x ∉ ⋃ k, Q k) :
    finiteCellApproximation (μ := μ) Q u x = 0 := by
  classical
  unfold finiteCellApproximation
  exact Finset.sum_eq_zero (fun k _ =>
    indicator_of_notMem (fun hxk => hx (mem_iUnion.mpr ⟨k,hxk⟩)) _)

theorem finiteCellApproximation_error (Q : K → Set X)
    (hQ : ∀ j, MeasurableSet (Q j)) (hD : Pairwise (Disjoint on Q))
    (hV : ∀ j, 0 < (μ (Q j)).toReal) (hF : ∀ j, μ (Q j) ≠ ∞)
    (u : X → ℝ) (hu : Measurable u) (hI : Integrable (fun x => u x^2) μ) :
    (∫ x, (u x-finiteCellApproximation (μ := μ) Q u x)^2 ∂μ) ≤
      (∫ x in (⋃ j, Q j)ᶜ, u x^2 ∂μ) +
      ∑ j, ((μ (Q j)).toReal)⁻¹ *
        (∫ x in Q j, ∫ y in Q j, (u x-u y)^2 ∂μ ∂μ) := by
  classical
  let Z := (⋃ j, Q j)ᶜ
  let T (j : K) (x : X) := (u x-cellMean (μ := μ) (Q j) u)^2
  have hZ : MeasurableSet Z := (MeasurableSet.iUnion hQ).compl
  have hPt (x : X) :
      (u x-finiteCellApproximation (μ := μ) Q u x)^2 =
        Z.indicator (fun x => u x^2) x + ∑ j, (Q j).indicator (T j) x := by
    by_cases hx : x ∈ ⋃ j, Q j
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have hz : x ∉ Z := by exact fun h => h hx
      rw [finiteCellApproximation_hits Q hD u j hj, indicator_of_notMem hz, zero_add,
        Finset.sum_eq_single j]
      · rw [indicator_of_mem hj]
      · intro k _ hk
        exact indicator_of_notMem (fun hkx => Set.disjoint_left.mp (hD hk) hkx hj) _
      · intro hj'
        exact (hj' (Finset.mem_univ _)).elim
    · have hz : x ∈ Z := hx
      rw [finiteCellApproximation_miss Q u hx, sub_zero, indicator_of_mem hz]
      have hSum : (∑ j, (Q j).indicator (T j) x) = 0 :=
        Finset.sum_eq_zero (fun j _ => indicator_of_notMem
          (fun h => hx (mem_iUnion.mpr ⟨j,h⟩)) _)
      rw [hSum, add_zero]
  have hTI (j : K) : Integrable ((Q j).indicator (T j)) μ := by
    apply (integrable_indicator_iff (hQ j)).2
    exact (squared_error_integral_on_cell (Q j) (hF j) u hu
      hI.integrableOn (cellMean (μ := μ) (Q j) u)).1
  have hSum : Integrable (fun x => ∑ j, (Q j).indicator (T j) x) μ :=
    integrable_finset_sum _ (fun j _ => hTI j)
  calc
    _ = ∫ x, Z.indicator (fun x => u x^2) x + ∑ j, (Q j).indicator (T j) x ∂μ :=
      integral_congr_ae (Eventually.of_forall hPt)
    _ = (∫ x in Z, u x^2 ∂μ) + ∑ j, ∫ x in Q j, T j x ∂μ := by
      rw [integral_add (hI.indicator hZ) hSum, integral_indicator hZ,
        integral_finset_sum _ (fun j _ => hTI j)]
      simp only [integral_indicator, hQ]
    _ ≤ _ :=
      add_le_add_left (Finset.sum_le_sum (fun j _ =>
        cell_mean_integrated_variance_le (Q j) (hQ j) (hV j) (hF j) u hu hI.integrableOn)) _

end FermionicCompactness
