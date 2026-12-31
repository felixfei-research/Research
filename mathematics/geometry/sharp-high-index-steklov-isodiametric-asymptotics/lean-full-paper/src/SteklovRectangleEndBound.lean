import EndoDiagonalEnergy
import Mathlib.Analysis.Real.Pi.Bounds
import EndoRectCoreLinear
import EndoPhysicalSpectrumIndex
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000

def steklovEndLow : Finset (ℕ×ℕ) := (Finset.range 10).product (Finset.range 10)

theorem steklov_square_mass_highBound {h : ℝ} (hh : 0<h)
    (u : endoRectH1 (2*h) (2*h)) :
    ‖endoRectMassMap (2*h) (2*h) u.val‖^2 ≤
      (∑ k∈steklovEndLow,endoMassCoeff false false u k ^2)+
      h^2/100*(‖endoRectDxMap (2*h) (2*h) u.val‖^2+‖endoRectDyMap (2*h) (2*h) u.val‖^2) := by
  have h2 : 0<2*h:=by positivity
  let A (k : ℕ×ℕ):=endoMassCoeff false false u k ^2
  let E (k : ℕ×ℕ):=endoModeEigenvalue (2*h) (2*h) false false k*A k
  let L (k : ℕ×ℕ):=if k∈steklovEndLow then A k else 0
  have hA := endo_mode_coeff_summable h2 h2 false false (endoRectMassMap _ _ u.val)
  have HA := endo_mode_parseval h2 h2 false false (endoRectMassMap _ _ u.val)
  obtain ⟨hE,HE⟩:=endo_diagonal_energy h2 h2 false false u (fun h=>by cases h) (fun h=>by cases h)
  have hL : Summable L := summable_of_ne_finset_zero (s:=steklovEndLow) (fun k hk=>if_neg hk)
  have H (k : ℕ×ℕ) : A k≤L k+h^2/100*E k := by
    by_cases hk:k∈steklovEndLow
    · unfold L; rw [if_pos hk]
      apply le_add_of_nonneg_right
      unfold E endoModeEigenvalue A;positivity
    · unfold L; rw [if_neg hk,zero_add]
      have hK : 10≤k.1 ∨ 10≤k.2 := by
        by_contra! h
        apply hk
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1,Finset.mem_range.mpr h.2⟩
      have hHigh : 100≤h^2*endoModeEigenvalue (2*h) (2*h) false false k := by
        have hpi:=Real.pi_gt_three
        have Hq (j : ℕ) : h^2*(endoModeFreq (2*h) false j)^2=Real.pi^2*(j:ℝ)^2/4 := by
          rw [endo_modeFreq_formula];simp
          field_simp [hh.ne'] <;> ring
        unfold endoModeEigenvalue
        rw [mul_add,Hq,Hq]
        rcases hK with hx|hy
        · have hX:(10:ℝ)≤k.1:=by exact_mod_cast hx
          have H1 : 9≤Real.pi^2:=by nlinarith
          have H2 : (100:ℝ)≤(k.1:ℝ)^2:=by nlinarith
          nlinarith [mul_le_mul H1 H2 (by norm_num : (0:ℝ)≤100) (sq_nonneg (Real.pi)),mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (k.2:ℝ))]
        · have hY:(10:ℝ)≤k.2:=by exact_mod_cast hy
          have H1 : 9≤Real.pi^2:=by nlinarith
          have H2 : (100:ℝ)≤(k.2:ℝ)^2:=by nlinarith
          nlinarith [mul_le_mul H1 H2 (by norm_num : (0:ℝ)≤100) (sq_nonneg (Real.pi)),mul_nonneg (sq_nonneg Real.pi) (sq_nonneg (k.1:ℝ))]
      have H1 : 1≤h^2/100*endoModeEigenvalue (2*h) (2*h) false false k := by linarith only [hHigh]
      unfold E
      nlinarith only [mul_le_mul_of_nonneg_right H1 (sq_nonneg (endoMassCoeff false false u k))]
  have HS:=hA.tsum_le_tsum H (hL.add (hE.mul_left (h^2/100)))
  change (∑' k,A k)=_ at HA
  rw [hL.tsum_add (hE.mul_left _),tsum_mul_left,HA,HE] at HS
  have HL : ∑' k,L k=∑ k∈steklovEndLow,A k := by
    rw [tsum_eq_sum (s:=steklovEndLow) (fun k hk=>if_neg hk)]
    exact Finset.sum_congr rfl (fun k hk=>if_pos hk)
  rw [HL] at HS
  exact HS

theorem steklov_square_end_penalty {h t : ℝ} (hh : 0<h) (ht : 0≤t) (ht1 : t≤h⁻¹)
    (u : endoRectH1 (2*h) (2*h)) :
    t*‖endoRectTraceMap (2*h) (2*h) u.val‖^2≤
       ‖endoRectDxMap (2*h) (2*h) u.val‖^2+‖endoRectDyMap (2*h) (2*h) u.val‖^2+
       34/h^2*(∑ k∈steklovEndLow,endoMassCoeff false false u k ^2) := by
  have H := endo_rect_H1_trace_estimate (ε:=h/8) (a:=2*h) (b:=2*h) (by positivity) (by positivity) (by positivity) u
  have hh1 : 2*(2*h)⁻¹+2*(2*h)⁻¹+4*(h/8)⁻¹=34/h := by field_simp [hh.ne'];ring
  rw [hh1,show 2*(h/8)=h/4 by ring] at H
  have HM:=steklov_square_mass_highBound hh u
  let E:=‖endoRectDxMap (2*h) (2*h) u.val‖^2+‖endoRectDyMap (2*h) (2*h) u.val‖^2
  let L:=∑ k∈steklovEndLow,endoMassCoeff false false u k ^2
  have hE : 0≤E:=by unfold E;positivity
  have hL : 0≤L:=by unfold L;positivity
  change ‖endoRectMassMap (2*h) (2*h) u.val‖^2≤L+h^2/100*E at HM
  change ‖endoRectTraceMap (2*h) (2*h) u.val‖^2≤34/h*‖endoRectMassMap (2*h) (2*h) u.val‖^2+h/4*E at H
  change t*‖endoRectTraceMap (2*h) (2*h) u.val‖^2≤E+34/h^2*L
  calc
    _ ≤ h⁻¹*‖endoRectTraceMap (2*h) (2*h) u.val‖^2:=mul_le_mul_of_nonneg_right ht1 (sq_nonneg _)
    _ ≤ h⁻¹*(34/h*(L+h^2/100*E)+h/4*E) := mul_le_mul_of_nonneg_left
      (H.trans (add_le_add_right (mul_le_mul_of_nonneg_left HM (by positivity)) _)) (inv_nonneg.mpr hh.le)
    _ ≤ _ := by
      rw [show h⁻¹*(34/h*(L+h^2/100*E)+h/4*E)=34/h^2*L+(59/100)*E by field_simp [hh.ne'];ring]
      linarith
#print axioms steklov_square_mass_highBound
#print axioms steklov_square_end_penalty
end SharpSteklov
