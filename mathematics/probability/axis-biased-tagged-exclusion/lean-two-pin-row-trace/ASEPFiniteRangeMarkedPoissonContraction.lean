import ASEPFiniteRangeMarkedBoundedSemigroup
import ASEPActualPalmFinitePoissonContraction
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem asepFiniteRangeMarkedArrowPoissonContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ) (hM:∀η,‖F η‖≤M) (t:ℝ) (ht:0≤t) (η:ASEPFiniteRangeMarkedState D):
    ‖asepFiniteRangeMarkedArrowPoisson D p S F t η‖≤M:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  let a:=fun n:ℕ=>((t^n/(n.factorial:ℝ):ℝ):ℂ)*asepFiniteRangeMarkedArrowIterate D p S F n η
  have ha:Summable a:=asepFiniteRangeMarkedArrowPoissonSummable D p hp S F M hM t ht η
  have hb:= (Real.summable_pow_div_factorial (R*t)).mul_right M
  have h1:‖∑'n,a n‖≤∑'n:ℕ,((R*t)^n/(n.factorial:ℝ))*M:=
    (norm_tsum_le_tsum_norm (summable_norm_iff.mpr ha)).trans
      (Summable.tsum_le_tsum (fun n=>by
        unfold a
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤t^n/(n.factorial:ℝ))]
        calc
          _≤(t^n/(n.factorial:ℝ))*(R^n*M):=mul_le_mul_of_nonneg_left
             (asepFiniteRangeMarkedArrowIterateBound D p hp S F M hM n η) (by positivity)
          _=_:=by rw [mul_pow];ring) (summable_norm_iff.mpr ha) hb)
  have hex : (∑'n:ℕ,(R*t)^n/(n.factorial:ℝ))=Real.exp (R*t):=by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_right,hex] at h1
  unfold asepFiniteRangeMarkedArrowPoisson
  change ‖(Real.exp (-(R*t)):ℂ)*(∑'n,a n)‖≤M
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _≤Real.exp (-(R*t))*(Real.exp (R*t)*M):=mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _=M:=by rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem asepFiniteRangeMarkedArrowPoissonSub (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F G:ASEPFiniteRangeMarkedObservable D) (M N:ℝ) (hF:∀η,‖F η‖≤M) (hG:∀η,‖G η‖≤N)
    (t:ℝ) (ht:0≤t):
    asepFiniteRangeMarkedArrowPoisson D p S (F-G) t=asepFiniteRangeMarkedArrowPoisson D p S F t-asepFiniteRangeMarkedArrowPoisson D p S G t:=by
  funext η
  unfold asepFiniteRangeMarkedArrowPoisson
  simp only [Pi.sub_apply]
  rw [←mul_sub,←Summable.tsum_sub (asepFiniteRangeMarkedArrowPoissonSummable D p hp S F M hF t ht η)
    (asepFiniteRangeMarkedArrowPoissonSummable D p hp S G N hG t ht η)]
  congr 1
  apply tsum_congr
  intro n
  rw [←asepFiniteRangeMarkedUnnormalizedArrowLinearPower,←asepFiniteRangeMarkedUnnormalizedArrowLinearPower,←asepFiniteRangeMarkedUnnormalizedArrowLinearPower,map_sub,Pi.sub_apply,mul_sub]

#print axioms asepFiniteRangeMarkedArrowPoissonContract
#print axioms asepFiniteRangeMarkedArrowPoissonSub
end
end ASEPTwoPin
