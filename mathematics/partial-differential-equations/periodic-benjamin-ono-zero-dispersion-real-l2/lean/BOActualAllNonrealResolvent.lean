import BOActualSymmetricResolventStep

/-! Continue the actual symmetric domain resolvent along a finite
straight segment in either open half-plane. Uniformly positive
distance from the real axis makes each step a Neumann inverse.
Applied to the actual high imaginary positive-dispersion regulator
this constructs every nonreal resolvent, with literal full inverse
on the same Hardy domain and the exact norm bound. -/
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Complex ContinuousLinearMap MeasureTheory
open scoped ComplexConjugate ENNReal
namespace BOActual
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_resolvent_same_halfplane (D:Submodule ℂ H) (A:D→ₗ[ℂ]H)
    (hSym:∀ f g:D,inner ℂ (A f) (g:H)=inner ℂ (f:H) (A g))
    (z w:ℂ) (hSign:(0<z.im ∧ 0<w.im) ∨ (z.im<0 ∧ w.im<0))
    (R:ActualDomainResolvent D A z):Nonempty (ActualDomainResolvent D A w) := by
  let δ:=min |z.im| |w.im|
  have hδ:0<δ:=by
    rcases hSign with h|h
    · exact lt_min (abs_pos.mpr h.1.ne') (abs_pos.mpr h.2.ne')
    · exact lt_min (abs_pos.mpr h.1.ne) (abs_pos.mpr h.2.ne)
  obtain ⟨N,hN⟩:=exists_nat_gt (‖w-z‖/δ)
  have hNp:0<(N:ℝ):=(div_nonneg (norm_nonneg _) hδ.le).trans_lt hN
  have hNne:(N:ℂ)≠0:=by exact_mod_cast hNp.ne'
  have hScale:‖w-z‖/(N:ℝ)<δ:=by
    apply (div_lt_iff₀ hNp).mpr
    have h:‖w-z‖<(N:ℝ)*δ:=(div_lt_iff₀ hδ).mp hN
    simpa only [mul_comm] using h
  let p (j:ℕ):ℂ:=z+(j:ℂ)*(w-z)/(N:ℂ)
  have hp0:p 0=z:=by simp [p]
  have hpN:p N=w:=by
    unfold p
    field_simp [hNne]
    ring
  have hpStep j:‖p (j+1)-p j‖=‖w-z‖/(N:ℝ):=by
    have he:p (j+1)-p j=(w-z)/(N:ℂ):=by
      unfold p
      push_cast
      ring
    rw [he,norm_div,Complex.norm_natCast]
  have hLower (j:ℕ) (hj:j≤N):δ≤|(p j).im| := by
    let t:ℝ:=(j:ℝ)/(N:ℝ)
    have ht:0≤t:=div_nonneg (Nat.cast_nonneg _) hNp.le
    have ht':t≤1:=(div_le_one hNp).mpr (by exact_mod_cast hj)
    have hp:p j=((1-t:ℝ):ℂ)*z+(t:ℂ)*w:=by
      unfold p t
      push_cast
      ring
    have him:(p j).im=(1-t)*z.im+t*w.im:=by rw [hp];simp [Complex.mul_im]
    rcases hSign with h|h
    · have h1:δ≤z.im:=by unfold δ;rw [abs_of_pos h.1,abs_of_pos h.2];exact min_le_left _ _
      have h2:δ≤w.im:=by unfold δ;rw [abs_of_pos h.1,abs_of_pos h.2];exact min_le_right _ _
      have hq:δ≤(p j).im:=by
        rw [him]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht'),mul_nonneg (sub_nonneg.mpr h2) ht]
      exact hq.trans (le_abs_self _)
    · have h1:δ≤-z.im:=by unfold δ;rw [abs_of_neg h.1,abs_of_neg h.2];exact min_le_left _ _
      have h2:δ≤-w.im:=by unfold δ;rw [abs_of_neg h.1,abs_of_neg h.2];exact min_le_right _ _
      have hq:δ≤ -(p j).im:=by
        rw [him]
        nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht'),mul_nonneg (sub_nonneg.mpr h2) ht]
      exact hq.trans (neg_le_abs _)
  have hInd:∀ j≤N,Nonempty (ActualDomainResolvent D A (p j)):=by
    intro j
    induction j with
    | zero=>intro _; rw [hp0]; exact ⟨R⟩
    | succ j ih=>
      intro hj
      have hj':j≤N:=Nat.le_of_succ_le hj
      obtain ⟨Rj⟩:=ih hj'
      have hzn:(p j).im≠0:=by
        intro h
        have hh:=hLower j hj'
        rw [h,abs_zero] at hh
        exact hδ.not_ge hh
      apply actual_symmetric_resolvent_step D A hSym (p j) (p (j+1)) hzn Rj
      rw [hpStep]
      exact hScale.trans_le (hLower j hj')
  have h:=hInd N le_rfl
  rwa [hpN] at h

variable (T:ℝ) [Fact (0<T)]
local notation "X" => AddCircle T
local notation "μ" => (@AddCircle.haarAddCircle T _)
local notation "L" => MeasureTheory.Lp ℂ 2 μ
local notation "Hh" => actualHardySpace T
local notation "Dd" => actualHardyDerivativeDomain T
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_positive_regulator_all_nonreal_resolvent
    (d:ℝ) (hd:0<d) (φ:L) (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (w:ℂ) (hw:w.im≠0):
    Nonempty (ActualDomainResolvent Dd (actualHardyPositiveRegulator T d φ) w) := by
  obtain ⟨C,hC,hHigh⟩:=actual_Hardy_positive_regulator_high_resolvent_exists T d hd φ
  let Y:=4*C+|w.im|+1
  have hY:0<Y:=by unfold Y;positivity
  have hBig:4*C≤Y:=by unfold Y;linarith [abs_nonneg w.im]
  have hSym:=actual_Hardy_positive_regulator_symmetric T d φ hφ
  rcases lt_or_gt_of_ne hw with hwNeg|hwPos
  · obtain ⟨R,rdom,rRight,rLeft⟩:=hHigh (-Y) (neg_ne_zero.mpr hY.ne') (by rwa [abs_neg,abs_of_pos hY])
    let z:ℂ:=(-Y:ℝ)*I
    let Rz:ActualDomainResolvent Dd (actualHardyPositiveRegulator T d φ) z:=⟨R,rdom,rRight,rLeft⟩
    have hz:z.im<0:=by simp [z,hY]
    exact actual_resolvent_same_halfplane _ _ hSym z w (Or.inr ⟨hz,hwNeg⟩) Rz
  · obtain ⟨R,rdom,rRight,rLeft⟩:=hHigh Y hY.ne' (by rwa [abs_of_pos hY])
    let z:ℂ:=(Y:ℂ)*I
    let Rz:ActualDomainResolvent Dd (actualHardyPositiveRegulator T d φ) z:=⟨R,rdom,rRight,rLeft⟩
    have hz:0<z.im:=by simp [z,hY]
    exact actual_resolvent_same_halfplane _ _ hSym z w (Or.inl ⟨hz,hwPos⟩) Rz

def actualPositiveRegulatorResolvent
    (d:ℝ) (hd:0<d) (φ:L) (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (w:ℂ) (hw:w.im≠0):
    ActualDomainResolvent Dd (actualHardyPositiveRegulator T d φ) w:=
  Classical.choice (actual_positive_regulator_all_nonreal_resolvent T d hd φ hφ w hw)

theorem actual_positive_regulator_resolvent_norm
    (d:ℝ) (hd:0<d) (φ:L) (hφ:∀ᵐ x∂μ,conj (φ x)=φ x) (w:ℂ) (hw:w.im≠0):
    ‖(actualPositiveRegulatorResolvent T d hd φ hφ w hw).op‖≤1/|w.im| :=
  actual_symmetric_resolvent_opNorm _ _ (actual_Hardy_positive_regulator_symmetric T d φ hφ) w hw _

#print axioms BOActual.actual_resolvent_same_halfplane
#print axioms BOActual.actual_positive_regulator_all_nonreal_resolvent
#print axioms BOActual.actualPositiveRegulatorResolvent
#print axioms BOActual.actual_positive_regulator_resolvent_norm
end BOActual
