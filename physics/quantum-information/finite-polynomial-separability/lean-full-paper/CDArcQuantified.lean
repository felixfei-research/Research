import CDArcExceptionCount
import ThreeQubitStrictPPT24

open Polynomial Filter
open scoped Topology BigOperators
noncomputable section
namespace ChenDokovic

def actualArcTest (p : MvPolynomial (Fin 2) ℝ) (u t : ℝ) : ℝ :=
  MvPolynomial.eval (actualArcValues u t) p

private theorem nhds_both_actual {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ x>0, p x ∧ p (-x) := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2,by linarith,hb ?_,hb ?_⟩
  · rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0<ε/2)]; linarith
  · rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by linarith : 0<ε/2)]; linarith

theorem actualArc_sign (p : MvPolynomial (Fin 2) ℝ) (u : ℝ)
    (hp : clearArc arcDen actualArcNumer p ≠ 0)
    (hu : (actualArcLeading p).eval u ≠ 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), t≠0 →
      0 < actualArcTest p u t * (t^(clearArc arcDen actualArcNumer p).natTrailingDegree *
        (actualArcLeading p).eval u) := by
  let P := clearArc arcDen actualArcNumer p
  have hD : ∀ w, 0 < (arcDen^p.totalDegree).eval w := by
    intro w; rw [eval_pow]; exact pow_pos (arcDen_positive w) _
  have he (w t : ℝ) : cdArcEval24 w t P = (arcDen^p.totalDegree).eval w * actualArcTest p w t := by
    rw [eval_pow]
    exact actualArc_clear_eval p w t
  exact cdArcPolynomial_sign24 (actualArcTest p) (arcDen^p.totalDegree) P hD he u hp hu

theorem actualArc_zero (p : MvPolynomial (Fin 2) ℝ) (hp : clearArc arcDen actualArcNumer p=0)
    (u t : ℝ) : actualArcTest p u t=0 := by
  have h := actualArc_clear_eval p u t
  rw [hp,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (arcDen_positive u).ne')

theorem actualArc_outward {I : Type*} [Fintype I]
    (p : I → MvPolynomial (Fin 2) ℝ)
    (a b : ℝ) (hab : a<b)
    (hL : ∀ u ∈ Set.Ioo a b, ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, 0≤actualArcTest (p j) u t)
    (u : ℝ) (hu : u ∉ actualArcExceptional p)
    (hR : ∀ᶠ t in 𝓝 (0:ℝ), t<0 → ∀ j, 0≤actualArcTest (p j) u t) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0<t → ∀ j, 0≤actualArcTest (p j) u t := by
  classical
  let P (j : I) := clearArc arcDen actualArcNumer (p j)
  let A (j : I) := actualArcLeading (p j)
  obtain ⟨w,hw,hwr⟩ := avoid_all_roots A (fun j=>actualArcLeading_ne (p j)) hab
  have hsign (v : ℝ) (hv : ∀ j, (A j).eval v≠0) :
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, P j≠0 → t≠0 →
        0<actualArcTest (p j) v t*(t^(P j).natTrailingDegree*(A j).eval v) := by
    rw [Filter.eventually_all]
    intro j
    by_cases hz : P j=0
    · exact Eventually.of_forall fun _ h => (h hz).elim
    · filter_upwards [actualArc_sign (p j) v hz (hv j)] with t ht _ hn using ht hn
  have hEven : ∀ j, P j≠0 → Even (P j).natTrailingDegree := by
    intro j hj
    obtain ⟨x,hx,hpos,hneg⟩ := nhds_both_actual ((hsign w hwr).and (hL w hw))
    have hp := hpos.1 j hj hx.ne'
    have hn := hneg.1 j hj (neg_ne_zero.mpr hx.ne')
    have hst1 := (mul_pos_iff.mp hp).resolve_right (fun hh=>not_lt_of_ge (hpos.2 j) hh.1) |>.2
    have hst2 := (mul_pos_iff.mp hn).resolve_right (fun hh=>not_lt_of_ge (hneg.2 j) hh.1) |>.2
    have hpow : 0<x^(P j).natTrailingDegree := pow_pos hx _
    have hA : 0<(A j).eval w := (mul_pos_iff.mp hst1).resolve_right
      (fun hh=>not_lt_of_ge hpow.le hh.1) |>.2
    rcases Nat.even_or_odd (P j).natTrailingDegree with h|h
    · exact h
    · rw [h.neg_pow] at hst2
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpow.le) hA.le) hst2).elim
  have hs := hsign u (actualArcExceptional_nonroot p u hu)
  obtain ⟨x,hx,_,hneg⟩ := nhds_both_actual (hs.and hR)
  have hLeadPos (j : I) (hj : P j≠0) : 0<(A j).eval u := by
    have hn := hneg.1 j hj (neg_ne_zero.mpr hx.ne')
    rw [(hEven j hj).neg_pow] at hn
    have hst := (mul_pos_iff.mp hn).resolve_right
      (fun hh=>not_lt_of_ge (hneg.2 (neg_lt_zero.mpr hx) j) hh.1) |>.2
    exact pos_of_mul_pos_right hst (pow_pos hx _).le
  filter_upwards [hs] with t ht htp j
  by_cases hj : P j=0
  · exact (actualArc_zero (p j) hj u t).symm ▸ le_rfl
  · exact (pos_of_mul_pos_left (ht j hj htp.ne') (mul_pos (pow_pos htp _) (hLeadPos j hj)).le).le

#print axioms actualArc_outward
end ChenDokovic
