import ASEPFiniteRangeMarkedPoissonContraction
import ASEPActualPalmFinitePoissonMarkov
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeMarkedArrowIterateReNonneg (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (hF:∀η,0≤(F η).re) (k:ℕ) (η:ASEPFiniteRangeMarkedState D):
    0≤(asepFiniteRangeMarkedArrowIterate D p S F k η).re:=by
  induction k generalizing η with
  | zero=>exact hF η
  | succ k ih=>
    rw [asepFiniteRangeMarkedArrowIterate]
    unfold asepFiniteRangeMarkedArrowSum
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Complex.re_ofReal_mul,Complex.add_re,Complex.re_sum]
    exact mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun x _=>ih _) (ih _))

theorem asepFiniteRangeMarkedArrowPoissonReNonneg (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ASEPFiniteRangeMarkedBoundedObservable D) (hF:∀η,0≤(F η).re) (t:ℝ) (ht:0≤t) (η:ASEPFiniteRangeMarkedState D):
    0≤(asepFiniteRangeMarkedArrowPoisson D p S F t η).re:=by
  unfold asepFiniteRangeMarkedArrowPoisson
  rw [Complex.re_ofReal_mul,Complex.re_tsum (asepFiniteRangeMarkedArrowPoissonSummable D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F) t ht η)]
  apply mul_nonneg (Real.exp_pos _).le (tsum_nonneg _)
  intro k
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (asepFiniteRangeMarkedArrowIterateReNonneg D p hp S F hF k η)

theorem asepFiniteRangeMarkedArrowIterateConj (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (k:ℕ):
    asepFiniteRangeMarkedArrowIterate D p S (fun η=>star (F η)) k=fun η=>star (asepFiniteRangeMarkedArrowIterate D p S F k η):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    funext η
    rw [asepFiniteRangeMarkedArrowIterate,asepFiniteRangeMarkedArrowIterate,ih]
    unfold asepFiniteRangeMarkedArrowSum
    simp only [star_sum,star_mul,Complex.star_def,Complex.conj_ofReal, map_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    ring

theorem asepFiniteRangeMarkedArrowPoissonConj (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (t:ℝ) (η:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowPoisson D p S (fun ζ=>star (F ζ)) t η=star (asepFiniteRangeMarkedArrowPoisson D p S F t η):=by
  unfold asepFiniteRangeMarkedArrowPoisson
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_tsum]
  rw [mul_comm (∑'a:ℕ,(starRingEnd ℂ) (↑(t ^ a / ↑a.factorial) * asepFiniteRangeMarkedArrowIterate D p S F a η))]
  congr 1
  apply tsum_congr
  intro k
  change _ * asepFiniteRangeMarkedArrowIterate D p S (fun ζ=>star (F ζ)) k η= _
  rw [asepFiniteRangeMarkedArrowIterateConj]
  simp [Complex.star_def]

theorem asepFiniteRangeMarkedArrowIterateConstant (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (c:ℂ) (k:ℕ) (η:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowIterate D p S (fun _=>c) k η=(asepFiniteRangeFiniteArrowRate D p S:ℂ)^k*c:=by
  induction k generalizing η with
  | zero=>simp [asepFiniteRangeMarkedArrowIterate]
  | succ k ih=>
    rw [asepFiniteRangeMarkedArrowIterate]
    unfold asepFiniteRangeMarkedArrowSum
    simp_rw [ih]
    have he:(∑i∈D,(p i:ℂ)*((∑x∈S i,(asepFiniteRangeFiniteArrowRate D p S:ℂ)^k*c)+
      (asepFiniteRangeFiniteArrowRate D p S:ℂ)^k*c))=(asepFiniteRangeFiniteArrowRate D p S:ℂ)*((asepFiniteRangeFiniteArrowRate D p S:ℂ)^k*c):=by
      unfold asepFiniteRangeFiniteArrowRate
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp
      ring
    rw [he,pow_succ]
    ring

theorem asepFiniteRangeMarkedArrowPoissonConstant (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (c:ℂ) (t:ℝ) (η:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowPoisson D p S (fun _=>c) t η=c:=by
  let R:=asepFiniteRangeFiniteArrowRate D p S
  unfold asepFiniteRangeMarkedArrowPoisson
  simp_rw [asepFiniteRangeMarkedArrowIterateConstant]
  have hterm:∀k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ)*(R:ℂ)^k*c=
      (((R*t)^k/(k.factorial:ℝ):ℝ):ℂ)*c:=by
    intro k;push_cast;rw [mul_pow];ring
  change (Real.exp (-(R*t)):ℂ)*(∑'k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ)*((R:ℂ)^k*c))=c
  simp_rw [←mul_assoc,hterm]
  rw [tsum_mul_right,←Complex.ofReal_tsum,←show Real.exp (R*t)=∑'k:ℕ,(R*t)^k/(k.factorial:ℝ) by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div],←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

#print axioms asepFiniteRangeMarkedArrowPoissonReNonneg
#print axioms asepFiniteRangeMarkedArrowPoissonConj
#print axioms asepFiniteRangeMarkedArrowPoissonConstant
end
end ASEPTwoPin
