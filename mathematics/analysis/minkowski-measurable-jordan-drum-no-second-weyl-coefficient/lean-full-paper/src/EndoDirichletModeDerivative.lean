import EndoTrigModeDerivative
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_rect_mode_cos_dx_succ (a b : ℝ) (t : Bool) (i j : ℕ) :
    (fun z => fderiv ℝ (endoRectMode a b false t (i+1,j)) z (1,0)) =
       -(endoFrequency a (Int.ofNat (i+1))) • endoRectMode a b true t (i,j) := by
  funext z
  have H := (endo_cos_derivative_succ a i z.1).mul_const (endoTrig b t j z.2)
  have Hd := endo_rect_actual_dx (endo_rectMode_C1 a b false t (i+1,j)) z.1 z.2
  have H' : HasDerivAt (fun x => endoRectMode a b false t (i+1,j) (x,z.2))
      (-(endoFrequency a (Int.ofNat (i+1)))*endoRectMode a b true t (i,j) z) z.1 := by
    convert H using 1 <;> simp [endoRectMode,endoTrig] <;> ring
  exact Hd.unique H'

theorem endo_rect_mode_cos_dy_succ (a b : ℝ) (s : Bool) (i j : ℕ) :
    (fun z => fderiv ℝ (endoRectMode a b s false (i,j+1)) z (0,1)) =
       -(endoFrequency b (Int.ofNat (j+1))) • endoRectMode a b s true (i,j) := by
  funext z
  have H := (endo_cos_derivative_succ b j z.2).const_mul (endoTrig a s i z.1)
  have Hd := endo_rect_actual_dy (endo_rectMode_C1 a b s false (i,j+1)) z.1 z.2
  have H' : HasDerivAt (fun y => endoRectMode a b s false (i,j+1) (z.1,y))
      (-(endoFrequency b (Int.ofNat (j+1)))*endoRectMode a b s true (i,j) z) z.2 := by
    convert H using 1 <;> simp [endoRectMode,endoTrig] <;> ring
  exact Hd.unique H'

theorem endo_rect_mode_cos_dx_zero (a b : ℝ) (t : Bool) (j : ℕ) :
    (fun z => fderiv ℝ (endoRectMode a b false t (0,j)) z (1,0)) = 0 := by
  funext z
  have H := (endo_cos_derivative_zero a z.1).mul_const (endoTrig b t j z.2)
  have Hd := endo_rect_actual_dx (endo_rectMode_C1 a b false t (0,j)) z.1 z.2
  have H' : HasDerivAt (fun x => endoRectMode a b false t (0,j) (x,z.2)) 0 z.1 := by
    simpa [endoRectMode,endoTrig] using H
  exact Hd.unique H'

theorem endo_rect_mode_cos_dy_zero (a b : ℝ) (s : Bool) (i : ℕ) :
    (fun z => fderiv ℝ (endoRectMode a b s false (i,0)) z (0,1)) = 0 := by
  funext z
  have H := (endo_cos_derivative_zero b z.2).const_mul (endoTrig a s i z.1)
  have Hd := endo_rect_actual_dy (endo_rectMode_C1 a b s false (i,0)) z.1 z.2
  have H' : HasDerivAt (fun y => endoRectMode a b s false (i,0) (z.1,y)) 0 z.2 := by
    simpa [endoRectMode,endoTrig] using H
  exact Hd.unique H'

#print axioms endo_rect_mode_cos_dx_succ
#print axioms endo_rect_mode_cos_dy_succ
#print axioms endo_rect_mode_cos_dx_zero
#print axioms endo_rect_mode_cos_dy_zero
end EndoConnected
