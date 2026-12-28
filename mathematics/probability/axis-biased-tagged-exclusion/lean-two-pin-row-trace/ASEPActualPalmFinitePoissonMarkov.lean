import ASEPActualPalmSupNormSquare
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmFiniteArrowIterateReNonneg (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmObservable) (hF:∀η,0≤(F η).re) (k:ℕ) (η:Site→Bool):
    0≤(actualPalmFiniteArrowIterate p S F k η).re:=by
  induction k generalizing η with
  | zero=>exact hF η
  | succ k ih=>
    rw [actualPalmFiniteArrowIterate]
    unfold actualPalmFiniteArrowSum
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Complex.re_ofReal_mul,Complex.add_re,Complex.re_sum]
    exact mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun x _=>ih _) (ih _))

theorem actualPalmFiniteArrowPoissonReNonneg (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site)
    (F:ActualPalmBoundedObservable) (hF:∀η,0≤(F η).re) (t:ℝ) (ht:0≤t) (η:Site→Bool):
    0≤(actualPalmFiniteArrowPoisson p S F t η).re:=by
  unfold actualPalmFiniteArrowPoisson
  rw [Complex.re_ofReal_mul,Complex.re_tsum (actualPalmFiniteArrowPoissonSummable p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F) t ht η)]
  apply mul_nonneg (Real.exp_pos _).le (tsum_nonneg _)
  intro k
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (actualPalmFiniteArrowIterateReNonneg p hp S F hF k η)

theorem actualPalmFiniteArrowIterateConj (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable) (k:ℕ):
    actualPalmFiniteArrowIterate p S (fun η=>star (F η)) k=fun η=>star (actualPalmFiniteArrowIterate p S F k η):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    funext η
    rw [actualPalmFiniteArrowIterate,actualPalmFiniteArrowIterate,ih]
    unfold actualPalmFiniteArrowSum
    simp only [star_sum,star_mul,Complex.star_def,Complex.conj_ofReal, map_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    ring

theorem actualPalmFiniteArrowPoissonConj (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable) (t:ℝ) (η:Site→Bool):
    actualPalmFiniteArrowPoisson p S (fun ζ=>star (F ζ)) t η=star (actualPalmFiniteArrowPoisson p S F t η):=by
  unfold actualPalmFiniteArrowPoisson
  rw [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_tsum]
  rw [mul_comm (∑'a:ℕ,(starRingEnd ℂ) (↑(t ^ a / ↑a.factorial) * actualPalmFiniteArrowIterate p S F a η))]
  congr 1
  apply tsum_congr
  intro k
  change _ * actualPalmFiniteArrowIterate p S (fun ζ=>star (F ζ)) k η= _
  rw [actualPalmFiniteArrowIterateConj]
  simp [Complex.star_def]

theorem actualPalmFiniteArrowIterateConstant (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (c:ℂ) (k:ℕ) (η:Site→Bool):
    actualPalmFiniteArrowIterate p S (fun _=>c) k η=(actualPalmFiniteArrowRate p S:ℂ)^k*c:=by
  induction k generalizing η with
  | zero=>simp [actualPalmFiniteArrowIterate]
  | succ k ih=>
    rw [actualPalmFiniteArrowIterate]
    unfold actualPalmFiniteArrowSum
    simp_rw [ih]
    have he:(∑i:Fin 4,(p i:ℂ)*((∑x∈S i,(actualPalmFiniteArrowRate p S:ℂ)^k*c)+
      (actualPalmFiniteArrowRate p S:ℂ)^k*c))=(actualPalmFiniteArrowRate p S:ℂ)*((actualPalmFiniteArrowRate p S:ℂ)^k*c):=by
      unfold actualPalmFiniteArrowRate
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp
      ring
    rw [he,pow_succ]
    ring

theorem actualPalmFiniteArrowPoissonConstant (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (c:ℂ) (t:ℝ) (η:Site→Bool):
    actualPalmFiniteArrowPoisson p S (fun _=>c) t η=c:=by
  let R:=actualPalmFiniteArrowRate p S
  unfold actualPalmFiniteArrowPoisson
  simp_rw [actualPalmFiniteArrowIterateConstant]
  have hterm:∀k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ)*(R:ℂ)^k*c=
      (((R*t)^k/(k.factorial:ℝ):ℝ):ℂ)*c:=by
    intro k;push_cast;rw [mul_pow];ring
  change (Real.exp (-(R*t)):ℂ)*(∑'k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ)*((R:ℂ)^k*c))=c
  simp_rw [←mul_assoc,hterm]
  rw [tsum_mul_right,←Complex.ofReal_tsum,←show Real.exp (R*t)=∑'k:ℕ,(R*t)^k/(k.factorial:ℝ) by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div],←mul_assoc,←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

#print axioms actualPalmFiniteArrowPoissonReNonneg
#print axioms actualPalmFiniteArrowPoissonConj
#print axioms actualPalmFiniteArrowPoissonConstant
end
end ASEPTwoPin
