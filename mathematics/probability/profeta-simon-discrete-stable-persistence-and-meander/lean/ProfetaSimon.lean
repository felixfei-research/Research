import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
namespace ProfetaSimon
noncomputable def a2 (T x y v w : ℝ) := 3*(y-x)/T^2-(2*v+w)/T
noncomputable def a3 (T x y v w : ℝ) := 2*(x-y)/T^3+(v+w)/T^2
noncomputable def hermite (T x y v w t : ℝ) :=
  x+v*t+a2 T x y v w*t^2+a3 T x y v w*t^3
def bump (T t : ℝ) := t^2*(T-t)^2
theorem positive_hermite_control (T x y v w : ℝ) (hT : 0 < T) (hx : 0 < x) (hy : 0 < y) :
    ∃ C : ℝ, 0 ≤ C ∧
      let P := fun t => hermite T x y v w t+C*bump T t
      P 0 = x ∧ P T = y ∧ HasDerivAt P v 0 ∧ HasDerivAt P w T ∧
        ∀ t ∈ Set.Icc 0 T, 0 < P t := by
  let h := hermite T x y v w
  have ht : h T=y := by
    simp only [h,hermite,a2,a3]
    field_simp [hT.ne']
    ring
  have hh : Continuous h := by unfold h hermite; fun_prop
  have hd (t : ℝ) : HasDerivAt h (v+a2 T x y v w*(2*t)+a3 T x y v w*(3*t^2)) t := by
    simpa [h,hermite] using
      (((hasDerivAt_const t x).add ((hasDerivAt_id t).const_mul v)).add
        ((hasDerivAt_pow 2 t).const_mul (a2 T x y v w))).add
        ((hasDerivAt_pow 3 t).const_mul (a3 T x y v w))
  have hb (t : ℝ) : HasDerivAt (bump T) (2*t*(T-t)^2 + t^2*(2*(T-t)*(-1))) t := by
    convert (hasDerivAt_pow 2 t).mul (((hasDerivAt_const t T).sub (hasDerivAt_id t)).pow 2) using 1
    norm_num
  obtain ⟨d0,g0,H0⟩ := Metric.continuousAt_iff.mp hh.continuousAt (x/2) (by positivity)
  obtain ⟨dT,gT,HT⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x := T)) (y/2) (by positivity)
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0:ℝ) T).Nonempty from ⟨0,le_rfl,hT.le⟩) hh.continuousOn
  let B := d0^2*dT^2
  let C := (max 0 (-h s)+1)/B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_,?_,?_,?_,?_⟩
  · simp [hermite,bump]
  · change h T+C*bump T T=y
    simp [ht,bump]
  · simpa [bump] using (hd 0).add ((hb 0).const_mul C)
  · have hhT : HasDerivAt h w T := by
      convert hd T using 1
      simp only [a2,a3]
      field_simp [hT.ne']
      ring
    simpa [bump] using hhT.add ((hb T).const_mul C)
  · intro t ht'
    change 0 < h t+C*bump T t
    have hbt : 0 ≤ C*bump T t := mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    by_cases hnear : t < d0
    · have hpos := H0 (x := t) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg ht'.1])
      rw [show h 0=x by simp [h,hermite],Real.dist_eq] at hpos
      linarith [(abs_lt.mp hpos).1]
    by_cases hnear' : T-t < dT
    · have hpos := HT (x := t) (by rwa [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht'.2),neg_sub])
      rw [ht,Real.dist_eq] at hpos
      linarith [(abs_lt.mp hpos).1]
    have hb' : B ≤ bump T t := by
      exact mul_le_mul (pow_le_pow_left₀ g0.le (le_of_not_gt hnear) 2)
        (pow_le_pow_left₀ gT.le (le_of_not_gt hnear') 2) (sq_nonneg _) (sq_nonneg _)
    have hcb : C*B = max 0 (-h s)+1 := by dsimp [C]; field_simp [hB.ne']
    have hcomp := mul_le_mul_of_nonneg_left hb' hC
    have hhmin : h s ≤ h t := hmin ht'
    linarith [le_max_right 0 (-h s)]
end ProfetaSimon
#print axioms ProfetaSimon.positive_hermite_control
