import EndoPhysicalModeBasis
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_cosNorm_succ (a : ℝ) (n : ℕ) :
    endoCosNorm a (n+1)=endoSinNorm a := by simp [endoCosNorm,endoSinNorm]

theorem endo_sin_derivative (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (endoSin a n) (endoFrequency a (Int.ofNat (n+1))*endoCos a (n+1) x) x := by
  have H := ((Real.hasDerivAt_sin (endoFrequency a (Int.ofNat (n+1))*x)).comp x
      ((hasDerivAt_id x).const_mul (endoFrequency a (Int.ofNat (n+1))))).const_mul (endoSinNorm a)⁻¹
  convert H using 1
  change endoFrequency a (Int.ofNat (n+1))*((endoCosNorm a (n+1))⁻¹*Real.cos (endoFrequency a (Int.ofNat (n+1))*x)) =
    (endoSinNorm a)⁻¹*(Real.cos (endoFrequency a (Int.ofNat (n+1))*x)*(endoFrequency a (Int.ofNat (n+1))*1))
  rw [endo_cosNorm_succ]
  ring

theorem endo_cos_derivative_succ (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (endoCos a (n+1)) (-(endoFrequency a (Int.ofNat (n+1)))*endoSin a n x) x := by
  have H := ((Real.hasDerivAt_cos (endoFrequency a (Int.ofNat (n+1))*x)).comp x
      ((hasDerivAt_id x).const_mul (endoFrequency a (Int.ofNat (n+1))))).const_mul (endoSinNorm a)⁻¹
  convert H using 1
  unfold endoSin
  ring

theorem endo_cos_derivative_zero (a x : ℝ) : HasDerivAt (endoCos a 0) 0 x := by
  convert hasDerivAt_const x ((endoCosNorm a 0)⁻¹) using 1
  funext t
  simp [endoCos,endoFrequency]

theorem endo_sin_edge_zero (a : ℝ) (n : ℕ) : endoSin a n 0=0 := by simp [endoSin]
theorem endo_sin_edge_end {a : ℝ} (ha : 0<a) (n : ℕ) : endoSin a n a=0 := by
  have H : endoFrequency a (Int.ofNat (n+1))*a = ((Int.ofNat (n+1)):ℝ)*Real.pi := by unfold endoFrequency;field_simp
  unfold endoSin
  rw [H,Real.sin_int_mul_pi,mul_zero]

theorem endo_trig_C1 (a : ℝ) (s : Bool) (n : ℕ) : ContDiff ℝ 1 (endoTrig a s n) := by
  cases s
  · change ContDiff ℝ 1 (fun x => (endoCosNorm a n)⁻¹*Real.cos (endoFrequency a n*x))
    fun_prop
  · change ContDiff ℝ 1 (fun x => (endoSinNorm a)⁻¹*Real.sin (endoFrequency a (Int.ofNat (n+1))*x))
    fun_prop

theorem endo_rectMode_C1 (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) : ContDiff ℝ 1 (endoRectMode a b s t k) :=
  ((endo_trig_C1 a s k.1).comp contDiff_fst).mul ((endo_trig_C1 b t k.2).comp contDiff_snd)

theorem endo_rect_mode_sin_dx (a b : ℝ) (t : Bool) (i j : ℕ) :
    (fun z => fderiv ℝ (endoRectMode a b true t (i,j)) z (1,0)) =
       endoFrequency a (Int.ofNat (i+1)) • endoRectMode a b false t (i+1,j) := by
  funext z
  have H := (endo_sin_derivative a i z.1).mul_const (endoTrig b t j z.2)
  have Hd := endo_rect_actual_dx (endo_rectMode_C1 a b true t (i,j)) z.1 z.2
  have H' : HasDerivAt (fun x => endoRectMode a b true t (i,j) (x,z.2))
      (endoFrequency a (Int.ofNat (i+1))*endoRectMode a b false t (i+1,j) z) z.1 := by
    convert H using 1 <;> simp [endoRectMode,endoTrig] <;> ring
  exact Hd.unique H'

theorem endo_rect_mode_sin_dy (a b : ℝ) (s : Bool) (i j : ℕ) :
    (fun z => fderiv ℝ (endoRectMode a b s true (i,j)) z (0,1)) =
       endoFrequency b (Int.ofNat (j+1)) • endoRectMode a b s false (i,j+1) := by
  funext z
  have H := (endo_sin_derivative b j z.2).const_mul (endoTrig a s i z.1)
  have Hd := endo_rect_actual_dy (endo_rectMode_C1 a b s true (i,j)) z.1 z.2
  have H' : HasDerivAt (fun y => endoRectMode a b s true (i,j) (z.1,y))
      (endoFrequency b (Int.ofNat (j+1))*endoRectMode a b s false (i,j+1) z) z.2 := by
    convert H using 1 <;> simp [endoRectMode,endoTrig] <;> ring
  exact Hd.unique H'

#print axioms endo_sin_derivative
#print axioms endo_cos_derivative_succ
#print axioms endo_rect_mode_sin_dx
#print axioms endo_rect_mode_sin_dy
end EndoConnected
