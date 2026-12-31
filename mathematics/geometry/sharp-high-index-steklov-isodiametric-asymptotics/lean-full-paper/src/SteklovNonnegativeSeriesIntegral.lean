import SteklovOneDimensionalParseval
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000
theorem steklov_integral_nonneg_tsum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : ℕ→X→ℝ) (G : X→ℝ)
    (hM : ∀ n,Measurable (F n)) (hN : ∀ n x,0≤F n x)
    (hI : ∀ n,Integrable (F n) μ) (hG : Integrable G μ)
    (hS : ∀ x,Summable (fun n=>F n x)) (hEq : ∀ x,(∑' n,F n x)=G x) :
    Summable (fun n=>∫ x,F n x ∂μ) ∧ (∑' n,∫ x,F n x ∂μ)=∫ x,G x ∂μ := by
  have hG0 (x : X) : 0≤G x := by rw [←hEq]; exact tsum_nonneg (fun n=>hN n x)
  have H : (∑' n,ENNReal.ofReal (∫ x,F n x ∂μ))=ENNReal.ofReal (∫ x,G x ∂μ) := by
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hI _) (ae_of_all _ (hN _))]
    have hMeas (n : ℕ) : AEMeasurable (fun x=>ENNReal.ofReal (F n x)) μ := (ENNReal.measurable_ofReal.comp (hM n)).aemeasurable
    rw [←lintegral_tsum hMeas]
    have E (x : X) : ∑' n,ENNReal.ofReal (F n x)=ENNReal.ofReal (G x) := by
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>hN n x) (hS x),hEq]
    simp_rw [E]
    exact (ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ hG0)).symm
  have hFin : (∑' n,ENNReal.ofReal (∫ x,F n x ∂μ))≠⊤ := by rw [H];exact ENNReal.ofReal_ne_top
  have Hs:=ENNReal.summable_toReal hFin
  have Ht:=congrArg ENNReal.toReal H
  rw [ENNReal.tsum_toReal_eq (fun _=>ENNReal.ofReal_ne_top)] at Ht
  have he (n : ℕ) : (ENNReal.ofReal (∫ x,F n x ∂μ)).toReal=∫ x,F n x ∂μ :=
    ENNReal.toReal_ofReal (integral_nonneg (hN n))
  simp_rw [he] at Hs Ht
  rw [ENNReal.toReal_ofReal (integral_nonneg hG0)] at Ht
  exact ⟨Hs,Ht⟩
#print axioms steklov_integral_nonneg_tsum
end SharpSteklov
