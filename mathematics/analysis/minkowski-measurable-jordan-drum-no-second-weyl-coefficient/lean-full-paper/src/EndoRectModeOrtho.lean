import EndoTrigNormalized
import EndoBoundaryGraphEstimate
open Real Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

def endoTrig (a : ℝ) (s : Bool) (n : ℕ) : ℝ→ℝ := if s then endoSin a n else endoCos a n

theorem endo_trig_cont (a : ℝ) (s : Bool) (n : ℕ) : Continuous (endoTrig a s n) := by
  cases s
  · change Continuous (fun x => (endoCosNorm a n)⁻¹ * Real.cos (endoFrequency a n*x))
    fun_prop
  · change Continuous (fun x => (endoSinNorm a)⁻¹ * Real.sin (endoFrequency a (Int.ofNat (n+1))*x))
    fun_prop

theorem endo_trig_inner {a : ℝ} (ha : 0<a) (s : Bool) (m n : ℕ) :
    (∫ x in Icc (0:ℝ) a,endoTrig a s m x*endoTrig a s n x) = if m=n then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le ha.le]
  cases s
  · exact endo_cos_orthogonal ha m n
  · exact endo_sin_orthogonal ha m n

def endoRectMode (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) (z : ℝ×ℝ) : ℝ :=
    endoTrig a s k.1 z.1 * endoTrig b t k.2 z.2

theorem endo_rectMode_cont (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) :
    Continuous (endoRectMode a b s t k) :=
  ((endo_trig_cont a s k.1).comp continuous_fst).mul ((endo_trig_cont b t k.2).comp continuous_snd)

def endoModeLp (a b : ℝ) (s t : Bool) (k : ℕ×ℕ) : Lp ℝ 2 (endoRectVolume a b) :=
    (endo_rect_cont_memLp (endo_rectMode_cont a b s t k)).toLp (endoRectMode a b s t k)

theorem endo_rectMode_inner {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) (i j : ℕ×ℕ) :
    ⟪endoModeLp a b s t i,endoModeLp a b s t j⟫_ℝ = if i=j then 1 else 0 := by
  rw [MeasureTheory.L2.inner_def]
  trans ∫ z, endoRectMode a b s t i z * endoRectMode a b s t j z ∂endoRectVolume a b
  · apply integral_congr_ae
    filter_upwards [(endo_rect_cont_memLp (endo_rectMode_cont a b s t i)).coeFn_toLp,
      (endo_rect_cont_memLp (endo_rectMode_cont a b s t j)).coeFn_toLp] with z hi hj
    change ⟪(endoModeLp a b s t i) z,(endoModeLp a b s t j) z⟫_ℝ = _
    simp [endoModeLp,hi,hj,mul_comm]
  · unfold endoRectVolume
    have E : ∀ z : ℝ×ℝ, endoRectMode a b s t i z*endoRectMode a b s t j z =
        (endoTrig a s i.1 z.1*endoTrig a s j.1 z.1)*
        (endoTrig b t i.2 z.2*endoTrig b t j.2 z.2) := by intro z;unfold endoRectMode; ring
    simp_rw [E]
    rw [integral_prod_mul (fun x => endoTrig a s i.1 x*endoTrig a s j.1 x)
        (fun y => endoTrig b t i.2 y*endoTrig b t j.2 y), endo_trig_inner ha,endo_trig_inner hb]
    rcases i with ⟨i1,i2⟩
    rcases j with ⟨j1,j2⟩
    simp only [Prod.mk.injEq]
    split <;> split <;> simp_all

theorem endo_rectMode_orthonormal {a b : ℝ} (ha : 0<a) (hb : 0<b) (s t : Bool) :
    Orthonormal ℝ (endoModeLp a b s t) :=
  orthonormal_iff_ite.mpr (fun i j => endo_rectMode_inner ha hb s t i j)

#print axioms endo_rectMode_inner
#print axioms endo_rectMode_orthonormal
end EndoConnected
