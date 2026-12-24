import LiebActualCompactMollifier

/-! Literal convolution commutes with each physical Cartesian derivative.
Differentiate the integral with a true integrable bound given by the
normalized compact bump times the global bound of the original continuous
compact derivative. The translated coordinate slice is identified exactly. -/
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise
namespace LiebFiniteSpinSewing
variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_config_slice_sub (i : I) (Y : Fin N→E) (z : Fin d→ℝ) (s : ℝ) (a : X) :
    i.1.insertNth (i.2.insertNth s z) Y-a =
      i.1.insertNth (i.2.insertNth (s-a i.1 i.2) (z-i.2.removeNth (a i.1))) (Y-i.1.removeNth a) := by
  conv_lhs => rw [← Fin.insertNth_self_removeNth i.1 a]
  rw [← Fin.insertNth_sub]
  congr 1
  conv_lhs => rw [← Fin.insertNth_self_removeNth i.2 (a i.1)]
  rw [← Fin.insertNth_sub]

theorem actual_mollify_cartesian_jet (g : X→H) (D : I→X→H)
    (hg : Continuous g) (hD : ∀ i, Continuous (D i)) (hcD : ∀ i,HasCompactSupport (D i))
    (hd : ∀ i Y z t,HasDerivAt (fun s=>g (i.1.insertNth (i.2.insertNth s z) Y))
      (D i (i.1.insertNth (i.2.insertNth t z) Y)) t)
    (r : ℝ) (hr : 0<r) (i : I) (Y : Fin N→E) (z : Fin d→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>actualMollify r hr g (i.1.insertNth (i.2.insertNth s z) Y))
      (actualMollify r hr (D i) (i.1.insertNth (i.2.insertNth t z) Y)) t := by
  let B : ContDiffBump (0:X) := actualSmoothBump r hr
  let k : X→ℝ := B.normed volume
  let q (s : ℝ) : X := i.1.insertNth (i.2.insertNth s z) Y
  have hk : Continuous k := B.continuous_normed
  have hck : HasCompactSupport k := B.hasCompactSupport_normed
  have hki : Integrable k := B.integrable_normed
  obtain ⟨C,hC⟩ := (hcD i).exists_bound_of_continuous (hD i)
  have hC0 : 0≤C := (norm_nonneg _).trans (hC 0)
  let F (s : ℝ) (a : X) := k a • g (q s-a)
  let Df (s : ℝ) (a : X) := k a • D i (q s-a)
  have hFCont s : Continuous (F s) := hk.smul (hg.comp (continuous_const.sub continuous_id))
  have hDCont s : Continuous (Df s) := hk.smul ((hD i).comp (continuous_const.sub continuous_id))
  have hFI s : Integrable (F s) :=
    (hFCont s).integrable_of_hasCompactSupport (hck.smul_right : HasCompactSupport (F s))
  have hder (a : X) (s : ℝ) : HasDerivAt (fun v=>F v a) (Df s a) s := by
    have h := hd i (Y-i.1.removeNth a) (z-i.2.removeNth (a i.1)) (s-a i.1 i.2)
    have h' := h.scomp s ((hasDerivAt_id s).sub_const (a i.1 i.2))
    have h'' := h'.const_smul (k a)
    simpa only [F,Df,q,actual_config_slice_sub, id_eq,one_smul,Function.comp_apply] using h''
  have hb (a : X) (s : ℝ) : ‖Df s a‖≤C*|k a| := by
    rw [show Df s a=k a • D i (q s-a) from rfl,norm_smul,Real.norm_eq_abs,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
  have hBI : Integrable (fun a=>C*|k a|) := by
    simpa only [Real.norm_eq_abs] using hki.norm.const_mul C
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=(volume:Measure X))
      (F:=F) (F':=Df) (x₀:=t) (ε:=1) (bound:=fun a=>C*|k a|)
      (by norm_num) (Eventually.of_forall fun s=>(hFCont s).aestronglyMeasurable) (hFI t)
      (hDCont t).aestronglyMeasurable
      (Eventually.of_forall fun a s _=>hb a s) hBI
      (Eventually.of_forall fun a s _=>hder a s)
  exact h.2

#print axioms actual_config_slice_sub
#print axioms actual_mollify_cartesian_jet
end LiebFiniteSpinSewing
