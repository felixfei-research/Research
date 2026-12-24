import SKPankovActualInverseContraction

/-! The true inverse trajectory at a later terminal time restricts to the
earlier inverse trajectory with its actual intermediate endpoint.
Contraction bounds the whole common strip by the driver's increment and
integrable drift tail. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_inverse_terminal_time_comparison
    (b : ℝ → ℝ → ℝ) (γ W Y Z : ℝ → ℝ) (s t T x y : ℝ)
    (hst : s≤t) (htT : t≤T)
    (hY : ContinuousOn Y (Icc s t)) (hZ : ContinuousOn Z (Icc s T))
    (hBY : ContinuousOn (fun r => b r (Y r)) (Icc s t))
    (hBZ : ContinuousOn (fun r => b r (Z r)) (Icc s T))
    (hmY : Measurable (fun r => b r (Y r))) (hmZ : Measurable (fun r => b r (Z r)))
    (hMono : ∀ r ∈ Icc s t, Monotone (b r))
    (hγ : IntervalIntegrable γ volume t T)
    (hBound : ∀ r ∈ Icc t T, |b r (Z r)|≤γ r)
    (hEqY : ∀ r ∈ Icc s t, Y r=x-(W t-W r)-∫ v in r..t, b v (Y v))
    (hEqZ : ∀ r ∈ Icc s T, Z r=y-(W T-W r)-∫ v in r..T, b v (Z v)) :
    ∀ r ∈ Icc s t, |Y r-Z r|≤|x-y|+|W T-W t|+∫ v in t..T, γ v := by
  have hsub : Icc s t ⊆ Icc s T := Icc_subset_Icc_right htT
  have hintTT : IntervalIntegrable (fun v => b v (Z v)) volume t T :=
    (hBZ.mono (Icc_subset_Icc_left hst)).intervalIntegrable_of_Icc htT
  have hNew (r : ℝ) (hr : r∈Icc s t) :
      Z r = Z t-(W t-W r)-∫ v in r..t, b v (Z v) := by
    have hintRT : IntervalIntegrable (fun v => b v (Z v)) volume r t :=
      (hBZ.mono (Icc_subset_Icc hr.1 htT)).intervalIntegrable_of_Icc hr.2
    have he := intervalIntegral.integral_add_adjacent_intervals hintRT hintTT
    rw [hEqZ r (hsub hr),hEqZ t ⟨hst,htT⟩,← he]
    ring
  have hcontract := actual_inverse_flow_contracts b W Y Z s t x (Z t) hst
    hY (hZ.mono hsub) hBY (hBZ.mono hsub) hmY hmZ hMono hEqY hNew
  have hB : |∫ v in t..T, b v (Z v)| ≤ ∫ v in t..T, γ v := by
    calc
      _ ≤ ∫ v in t..T, |b v (Z v)| := intervalIntegral.abs_integral_le_integral_abs htT
      _ ≤ _ := intervalIntegral.integral_mono_on htT hintTT.abs hγ hBound
  have hEnd : |x-Z t|≤|x-y|+|W T-W t|+∫ v in t..T, γ v := by
    rw [hEqZ t ⟨hst,htT⟩]
    have hEq : x-(y-(W T-W t)-∫ v in t..T, b v (Z v)) =
        (x-y+(W T-W t))+(∫ v in t..T,b v (Z v)) := by ring
    rw [hEq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hB)
  exact fun r hr => (hcontract r hr).trans hEnd

#print axioms actual_inverse_terminal_time_comparison

end
end SKPankov
