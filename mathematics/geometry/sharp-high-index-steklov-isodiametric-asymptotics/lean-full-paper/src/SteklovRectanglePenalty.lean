import SteklovRectangleEndBound
import SteklovRectangleMiddleBound
import SteklovRectangleDecomposition
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
def steklovRectEndCoeff (h : ℝ) (f : ℝ×ℝ→ℝ) (k : ℕ×ℕ) : ℝ :=
  ∫ z,endoRectMode (2*h) (2*h) false false k z*f z ∂endoRectVolume (2*h) (2*h)

theorem steklov_smooth_square_end_penalty {h t : ℝ} (hh : 0<h) (ht : 0≤t) (ht1 : t≤h⁻¹)
    (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    t*(∫ z,f z^2 ∂endoBoundaryVolume (2*h) (2*h)) ≤
    steklovRectEnergy (2*h) (2*h) f+34/h^2*∑ k∈steklovEndLow,steklovRectEndCoeff h f k ^2 := by
  let u : endoRectH1 (2*h) (2*h) :=
    ⟨endoSmoothRectJet (2*h) (2*h) f hf,Submodule.le_topologicalClosure _ ⟨f,hf,rfl⟩⟩
  have H:=steklov_square_end_penalty hh ht ht1 u
  have HC (k : ℕ×ℕ) : endoMassCoeff false false u k=steklovRectEndCoeff h f k := by
    change ⟪endoModeLp _ _ false false k,(endo_rect_cont_memLp hf.continuous).toLp f⟫_ℝ=_
    exact endo_rect_pair_actual _ (endo_rectMode_cont _ _ false false k) (endo_rect_cont_memLp hf.continuous)
  simp_rw [HC] at H
  change t*‖(endo_boundary_cont_memLp hf.continuous).toLp f‖^2≤
    ‖(endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (1,0))).toLp
      (fun z=>fderiv ℝ f z (1,0))‖^2+
    ‖(endo_rect_cont_memLp (endo_rect_actual_partial_cont hf (0,1))).toLp
      (fun z=>fderiv ℝ f z (0,1))‖^2+_ at H
  simp only [endo_memLp_norm_sq] at H
  unfold steklovRectEnergy
  rw [integral_add (endo_rect_cont_integrable ((endo_rect_actual_partial_cont hf (1,0)).pow 2))
    (endo_rect_cont_integrable ((endo_rect_actual_partial_cont hf (0,1)).pow 2))]
  exact H

theorem steklov_full_rectangle_penalty {a h s : ℝ} (hh : 0<h) (ha : 4*h<a)
    (hs : 0<s) (hs1 : s≤1) (M : ℕ) (hBudget : a*stripRootEven s/(Real.pi*h)≤M)
    (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    (s/h)*(∫ z,f z^2 ∂endoBoundaryVolume a (2*h))≤steklovRectEnergy a (2*h) f+
      34/h^2*(∑ k∈steklovEndLow,steklovRectEndCoeff h f k ^2)+
      34/h^2*(∑ k∈steklovEndLow,steklovRectEndCoeff h (steklovRectShift (a-2*h) f) k ^2)+
      (s/h)/2*∑ n∈Finset.range M,(steklovRectCoeff (a-4*h) (steklovRectShift (2*h) f) n 0+
        steklovRectCoeff (a-4*h) (steklovRectShift (2*h) f) n (2*h))^2 := by
  have ht : 0≤s/h:=by positivity
  have ht1 : s/h≤h⁻¹:=by rw [←one_div];exact div_le_div_of_nonneg_right hs1 hh.le
  have HM : (a-4*h)*stripRootEven s/(Real.pi*h)≤M := by
    apply le_trans _ hBudget
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (stripRootEven_spec hs).1.le) (by positivity)
  have HL:=steklov_smooth_square_end_penalty hh ht ht1 f hf
  have HR:=steklov_smooth_square_end_penalty hh ht ht1 (steklovRectShift (a-2*h) f) (steklov_rect_shift_smooth _ hf)
  have HC:=steklov_rect_middle_count (show 0<a-4*h by linarith) hh hs hs1 M HM
    (steklovRectShift (2*h) f) (steklov_rect_shift_smooth _ hf)
  have HE:=steklov_rect_three_energy (b:=2*h) hh ha.le f hf
  have HT:=mul_le_mul_of_nonneg_left (steklov_rect_three_trace_le (b:=2*h) hh ha.le f hf.continuous) ht
  rw [mul_add,mul_add] at HT
  linarith only [HL,HR,HC,HE,HT]
#print axioms steklov_smooth_square_end_penalty
#print axioms steklov_full_rectangle_penalty
end SharpSteklov
