import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
namespace GWNoAC

def chamberCoeff {α : Type*} [MeasurableSpace α] (r : ℝ) (A : Set α) (x : α) : ℝ := by
  classical
  exact if x∈A then r else r⁻¹

theorem coeff_memLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α→ℝ) (hf : MemLp f 2 μ) (r : ℝ) (hr : 1≤r) (A : Set α)
    (hA : MeasurableSet A) : Integrable (fun x => chamberCoeff r A x * f x ^ 2) μ := by
  have h0 : 0<r := by linarith
  have hInv : r⁻¹≤r := (inv_le_one₀ h0).mpr hr |>.trans hr
  have hMeas : Measurable (chamberCoeff r A) := by
    classical
    exact Measurable.ite hA measurable_const measurable_const
  have hi := hf.integrable_sq.const_mul r
  refine hi.mono' (hMeas.aestronglyMeasurable.mul hf.integrable_sq.aestronglyMeasurable) ?_
  filter_upwards with x
  have hPos : 0≤chamberCoeff r A x := by by_cases h : x∈A <;> simp [chamberCoeff,h,h0.le]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hPos (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (by by_cases h : x∈A <;> simp [chamberCoeff,h,hInv]) (sq_nonneg _)

theorem weighted_edge_estimate {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α→ℝ) (hf : MemLp f 2 μ) (r : ℝ) (hr : 1≤r)
    (T : α ≃ᵐ α) (hT : MeasurePreserving T μ μ)
    (A B : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x, T x ∈ B ↔ x∉A) :
    (∫ x, 2*f x*f (T x) ∂μ) ≤
      (∫ x, chamberCoeff r A x*f x^2 ∂μ) + (∫ x, chamberCoeff r B x*f x^2 ∂μ) := by
  have h0 : 0<r := by linarith
  have hI := coeff_memLp μ f hf r hr A hA
  have hJ := coeff_memLp μ f hf r hr B hB
  have hJ' : Integrable (fun x => chamberCoeff r B (T x)*f (T x)^2) μ := hT.integrable_comp_of_integrable hJ
  have hProd : Integrable (fun x=>2*f x*f (T x)) μ := by
    have hh : Integrable (f * (f ∘ T)) μ := hf.integrable_mul (hf.comp_measurePreserving hT)
    simpa [Function.comp_def,mul_assoc] using hh.const_mul 2
  rw [← hT.integral_comp' (fun x=>chamberCoeff r B x*f x^2), ← integral_add hI hJ']
  refine integral_mono hProd (hI.add hJ') ?_
  intro x
  change 2*f x*f (T x) ≤ _ + _
  have hh (w : ℝ) (hw : 0<w) (a b : ℝ) : 2*a*b ≤ w*a^2+w⁻¹*b^2 := by
    have hS := sq_nonneg (w*a-b)
    apply (mul_le_mul_right hw).mp
    rw [add_mul,show (w⁻¹*b^2)*w=b^2 by rw [mul_comm _ w,←mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]]
    nlinarith
  by_cases ha : x∈A
  · have hb : T x∉B := by simpa [hAB,ha]
    simpa [chamberCoeff,ha,hb] using hh r h0 (f x) (f (T x))
  · have hb : T x∈B := (hAB x).mpr ha
    simpa [chamberCoeff,ha,hb] using hh r⁻¹ (inv_pos.mpr h0) (f x) (f (T x))

theorem four_chamber_coeff {α : Type*} [MeasurableSpace α] (A B C D : Set α)
    (h : ∀ x, (x∈A → x∉B ∧ x∉C ∧ x∉D) ∧ (x∈B → x∉C ∧ x∉D) ∧ (x∈C → x∉D))
    (x : α) : chamberCoeff (Real.sqrt 3) A x + chamberCoeff (Real.sqrt 3) B x +
      (chamberCoeff (Real.sqrt 3) C x + chamberCoeff (Real.sqrt 3) D x) ≤ 2*Real.sqrt 3 := by
  let r := Real.sqrt 3
  change chamberCoeff r A x + chamberCoeff r B x + (chamberCoeff r C x + chamberCoeff r D x) ≤ 2*r
  have hr : 0<r := Real.sqrt_pos.2 (by norm_num)
  have hr2 : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : r⁻¹≤r := by
    exact ((inv_le_one₀ hr).2 (by nlinarith)).trans (by nlinarith)
  have h3 : 3*r⁻¹ = r := by
    apply (mul_right_cancel₀ hr.ne')
    rw [mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
    nlinarith
  rcases h x with ⟨hA,hB,hC⟩
  by_cases ha : x∈A
  · obtain ⟨hb,hc,hd⟩ := hA ha
    simp only [chamberCoeff,ha,hb,hc,hd,if_true,if_false]; linarith
  by_cases hb : x∈B
  · obtain ⟨hc,hd⟩ := hB hb
    simp only [chamberCoeff,ha,hb,hc,hd,if_true,if_false]; linarith
  by_cases hc : x∈C
  · have hd := hC hc
    simp only [chamberCoeff,ha,hb,hc,hd,if_true,if_false]; linarith
  by_cases hd : x∈D <;> simp only [chamberCoeff,ha,hb,hc,hd,if_true,if_false] <;> linarith

theorem chamber_exact_adjacency {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α→ℝ) (hf : MemLp f 2 μ) (U L : α ≃ᵐ α)
    (hU : MeasurePreserving U μ μ) (hL : MeasurePreserving L μ μ)
    (A B C D : Set α) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (h : ∀ x, (x∈A → x∉B ∧ x∉C ∧ x∉D) ∧ (x∈B → x∉C ∧ x∉D) ∧ (x∈C → x∉D))
    (hAB : ∀ x, U x∈B ↔ x∉A) (hCD : ∀ x, L x∈D ↔ x∉C) :
    (∫ x, 2*f x*f (U x) ∂μ)+(∫ x, 2*f x*f (L x) ∂μ) ≤
      2*Real.sqrt 3*(∫ x,f x^2 ∂μ) := by
  let r := Real.sqrt 3
  have hr : 1≤r := by
    change 1≤Real.sqrt 3
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h0 := weighted_edge_estimate μ f hf r hr U hU A B hA hB hAB
  have h1 := weighted_edge_estimate μ f hf r hr L hL C D hC hD hCD
  have i0 := coeff_memLp μ f hf r hr A hA
  have i1 := coeff_memLp μ f hf r hr B hB
  have i2 := coeff_memLp μ f hf r hr C hC
  have i3 := coeff_memLp μ f hf r hr D hD
  refine (add_le_add h0 h1).trans ?_
  rw [←integral_add i0 i1,←integral_add i2 i3]
  have hI : Integrable (fun x=>chamberCoeff r A x*f x^2+chamberCoeff r B x*f x^2) μ := i0.add i1
  have hJ : Integrable (fun x=>chamberCoeff r C x*f x^2+chamberCoeff r D x*f x^2) μ := i2.add i3
  rw [←integral_add hI hJ,←integral_const_mul]
  refine integral_mono ((i0.add i1).add (i2.add i3)) (hf.integrable_sq.const_mul _) ?_
  intro x
  have hh := mul_le_mul_of_nonneg_right (four_chamber_coeff A B C D h x) (sq_nonneg (f x))
  simpa only [add_mul] using hh

#print axioms chamber_exact_adjacency
end GWNoAC
