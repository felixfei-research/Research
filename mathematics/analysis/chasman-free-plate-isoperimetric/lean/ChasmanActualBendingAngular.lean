import ChasmanDensity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology

def actualHessSq {d : ℕ} (M : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j)^2

def actualTrace {d : ℕ} (M : Fin d → Fin d → ℝ) : ℝ := ∑ i, M i i

def actualBending {d : ℕ} (σ : ℝ) (M : Fin d → Fin d → ℝ) : ℝ :=
  (1-σ)*actualHessSq M + σ*(actualTrace M)^2

theorem actual_trace_sq_le_hess {d : ℕ} (M : Fin d → Fin d → ℝ) :
    (actualTrace M)^2 ≤ (d:ℝ)*actualHessSq M := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) (Finset.univ : Finset (Fin d))
    (fun i => M i i) (fun _ => 1)
  have hdiag : ∑ i, (M i i)^2 ≤ actualHessSq M := by
    unfold actualHessSq
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun j _ => sq_nonneg (M i j)) (Finset.mem_univ i)
  have hN : 0 ≤ (d:ℝ) := by positivity
  simpa [actualTrace, Finset.card_univ, Fintype.card_fin, mul_comm] using
    (show (∑ i, M i i)^2 ≤ (d:ℝ)*(∑ i, (M i i)^2) by simpa [mul_comm] using h).trans
      (mul_le_mul_of_nonneg_left hdiag hN)

/-- Actual finite Hessian coefficient is coercive for the full parameter range, including negative sigma. -/
theorem actual_bending_coercive {d : ℕ} {σ : ℝ}
    (hσ : σ<1) (hσ' : 0<1+((d:ℝ)-1)*σ) (M : Fin d → Fin d → ℝ) :
    0 < min (1-σ) (1+((d:ℝ)-1)*σ) ∧
    min (1-σ) (1+((d:ℝ)-1)*σ) * actualHessSq M ≤ actualBending σ M := by
  have hsq : 0 ≤ actualHessSq M := by unfold actualHessSq; positivity
  have htr := actual_trace_sq_le_hess M
  constructor
  · exact lt_min (sub_pos.mpr hσ) hσ'
  · by_cases hs : 0 ≤ σ
    · calc
        _ ≤ (1-σ)*actualHessSq M := mul_le_mul_of_nonneg_right (min_le_left ..) hsq
        _ ≤ _ := by unfold actualBending; nlinarith [mul_nonneg hs (sq_nonneg (actualTrace M))]
    · have hs' : σ ≤ 0 := (lt_of_not_ge hs).le
      have hh := mul_le_mul_of_nonpos_left htr hs'
      calc
        _ ≤ (1+((d:ℝ)-1)*σ)*actualHessSq M :=
          mul_le_mul_of_nonneg_right (min_le_right ..) hsq
        _ ≤ actualBending σ M := by unfold actualBending; nlinarith only [hh]

/-- A true strictly interior radial density gives a strictly larger angular
moment with radial inverse-square factor. The measure may already include
the positive polar Jacobian and angular coefficient norm. -/
theorem actual_angular_inverse_square_strict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {r f : X→ℝ}
    (hr : ∀ᵐ x ∂μ, 0<r x ∧ r x<1)
    (hf : ∀ᵐ x ∂μ, 0≤f x) (hfi : Integrable f μ)
    (hwi : Integrable (fun x=> f x/(r x)^2) μ)
    (hpos : 0 < ∫ x,f x ∂μ) :
    (∫ x,f x ∂μ) < ∫ x,f x/(r x)^2 ∂μ := by
  let g : X→ℝ := fun x=>f x/(r x)^2-f x
  have hgi : Integrable g μ := hwi.sub hfi
  have hgn : ∀ᵐ x ∂μ, 0≤g x := by
    filter_upwards [hr,hf] with x H F
    have hsq : 0 < (r x)^2 := sq_pos_of_pos H.1
    have hlt : (r x)^2 < 1 := by nlinarith [mul_pos H.1 (sub_pos.mpr H.2)]
    dsimp [g]
    exact sub_nonneg.mpr ((le_div_iff₀ hsq).2 (by nlinarith [mul_nonneg F (sub_nonneg.mpr hlt.le)]))
  have hsupport : ∀ᵐ x ∂μ, x ∈ Function.support f → x ∈ Function.support g := by
    filter_upwards [hr,hf] with x H F
    intro hx
    have Fp : 0<f x := lt_of_le_of_ne F (Ne.symm hx)
    have hsq : 0 < (r x)^2 := sq_pos_of_pos H.1
    have hlt : (r x)^2 < 1 := by nlinarith [mul_pos H.1 (sub_pos.mpr H.2)]
    exact ne_of_gt (sub_pos.mpr ((lt_div_iff₀ hsq).2 (by nlinarith [mul_pos Fp (sub_pos.mpr hlt)])))
  have hs : 0 < μ (Function.support f) := (integral_pos_iff_support_of_nonneg_ae hf hfi).mp hpos
  have hgpos : 0 < ∫ x,g x ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae hgn hgi).mpr (hs.trans_le (measure_mono_ae hsupport))
  rw [show (∫ x,g x ∂μ)=(∫ x,f x/(r x)^2 ∂μ)-(∫ x,f x ∂μ) by exact integral_sub hwi hfi] at hgpos
  linarith

/-- Actual affine bound plus angular lower bound exclude every degree at least two. -/
theorem actual_high_degree_excluded {d l : ℕ} (hd : 2≤d) (hl : 2≤l)
    {τ mass grad bend ω : ℝ}
    (hτ : 0<τ) (hmass : 0<mass) (hb : 0≤bend)
    (hgrad : ((l:ℝ)*((l:ℝ)+(d:ℝ)-2))*mass < grad)
    (haff : ω≤τ*((d:ℝ)+2)) :
    ω*mass < bend+τ*grad := by
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hl' : (2:ℝ)≤(l:ℝ) := by exact_mod_cast hl
  have hangular : (d:ℝ)+2≤(l:ℝ)*((l:ℝ)+(d:ℝ)-2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show 0<=(l:ℝ)+(d:ℝ)-2 by linarith)]
  have hgrad' : ((d:ℝ)+2)*mass < grad :=
    (mul_le_mul_of_nonneg_right hangular hmass.le).trans_lt hgrad
  calc
    ω*mass ≤ (τ*((d:ℝ)+2))*mass := mul_le_mul_of_nonneg_right haff hmass.le
    _ < τ*grad := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hgrad' hτ
    _ ≤ bend+τ*grad := by linarith

/-- Angular separation with a named radial Neumann lower bound:
the nonzero degree-zero component cannot minimize either. -/
theorem actual_radial_excluded {d : ℕ} {τ mass grad bend ω radialRoot : ℝ}
    (hd : 2≤d) (hτ : 0<τ) (hm : 0<mass) (hb : 0≤bend)
    (hroot : 2*((d:ℝ)+2)<radialRoot^2)
    (hgrad : radialRoot^2*mass≤grad) (haff : ω≤τ*((d:ℝ)+2)) :
    ω*mass < bend+τ*grad := by
  have hd' : (2:ℝ)≤(d:ℝ) := by exact_mod_cast hd
  have hD : 0<(d:ℝ)+2 := by linarith
  have hr : (d:ℝ)+2<radialRoot^2 := by linarith
  have h := (mul_lt_mul_of_pos_right hr hm).trans_le hgrad
  calc
    ω*mass ≤ (τ*((d:ℝ)+2))*mass := mul_le_mul_of_nonneg_right haff hm.le
    _ < τ*grad := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left h hτ
    _ ≤ bend+τ*grad := by linarith

#print axioms actual_trace_sq_le_hess
#print axioms actual_bending_coercive
#print axioms actual_angular_inverse_square_strict
#print axioms actual_high_degree_excluded
#print axioms actual_radial_excluded
end
end ChasmanFreePlate
