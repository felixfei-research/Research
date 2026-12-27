import ChasmanActualRadialLocalL2
import ChasmanActualBesselODEProvider

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 700000

/-- Bootstrapping the already verified entire series ODE, the actual
normalized Bessel mode and its first derivative are smooth on the
whole positive radial interval; no new regularity premise. -/
theorem plate_actual_bessel_mode_smooth_on_positive {β:ℝ}(hβ:0≤β)(z C:ℝ):
    ContDiffOn ℝ plateSmoothOrder (actualBesselMode β z C) (Ioi 0) ∧
    ContDiffOn ℝ plateSmoothOrder (actualBesselModeD β z C) (Ioi 0):=by
  let g:=actualBesselMode β z C
  let q:=actualBesselModeD β z C
  have hG:∀r,HasDerivAt g (q r) r:=fun r=>(actual_mode_derivatives hβ z C r).1
  have hQ:∀r,HasDerivAt q (actualBesselModeDD β z C r) r:=fun r=>(actual_mode_derivatives hβ z C r).2
  have hD:Differentiable ℝ g:=fun r=>(hG r).differentiableAt
  have hD':Differentiable ℝ q:=fun r=>(hQ r).differentiableAt
  have eG:deriv g=q:=funext (fun r=>(hG r).deriv)
  have eQ:∀r∈Ioi (0:ℝ),deriv q r=(2*β-1)*((g r/r-q r)/r)+z*g r:=by
    intro r hr
    rw [(hQ r).deriv,actual_mode_ODE hβ z C hr.ne']
    rfl
  have H:∀n:ℕ,ContDiffOn ℝ (n:WithTop ℕ∞) g (Ioi 0)∧ContDiffOn ℝ (n:WithTop ℕ∞) q (Ioi 0):=by
    intro n
    induction n with
    | zero=> exact ⟨contDiffOn_zero.mpr hD.continuous.continuousOn,
        contDiffOn_zero.mpr hD'.continuous.continuousOn⟩
    | succ n ih=>
      have Hn:(↑(n+1):WithTop ℕ∞)=(n:WithTop ℕ∞)+1:=by exact_mod_cast rfl
      rw [Hn]
      constructor
      · apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        refine ⟨hD.differentiableOn,?_,?_⟩
        · intro he;norm_cast at he
        · rw [eG];exact ih.2
      · apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        refine ⟨hD'.differentiableOn,?_,?_⟩
        · intro he;norm_cast at he
        · have hi:ContDiffOn ℝ (n:WithTop ℕ∞) (fun r:ℝ=>r) (Ioi 0):=contDiff_id.contDiffOn
          have hr:∀r∈Ioi (0:ℝ),(fun r:ℝ=>r) r≠0:=fun _ h=>h.ne'
          have hQn:ContDiffOn ℝ (n:WithTop ℕ∞) (fun r=>((g r/r-q r)/r)) (Ioi 0):=
            ((ih.1.div hi hr).sub ih.2).div hi hr
          have hR:ContDiffOn ℝ (n:WithTop ℕ∞) (fun r=>(2*β-1)*((g r/r-q r)/r)+z*g r) (Ioi 0):=
            (contDiffOn_const.mul hQn).add (contDiffOn_const.mul ih.1)
          exact hR.congr eQ
  exact ⟨contDiffOn_infty.mpr (fun n=>(H n).1),contDiffOn_infty.mpr (fun n=>(H n).2)⟩

lemma plate_actual_bessel_mode_sl_equation {d:ℕ}{z r:ℝ}(hr:0<r):
    plateAnnularOperator d (actualBesselMode ((d:ℝ)/2) z 1) r=
      z*actualBesselMode ((d:ℝ)/2) z 1 r:=by
  let β:ℝ:=(d:ℝ)/2
  let g:=actualBesselMode β z 1
  let q:=actualBesselModeD β z 1
  have hβ:0≤β:=by positivity
  have eG:deriv g=q:=funext (fun r=>(actual_mode_derivatives hβ z 1 r).1.deriv)
  have eQ:deriv q r=actualBesselModeDD β z 1 r:=(actual_mode_derivatives hβ z 1 r).2.deriv
  unfold plateAnnularOperator
  change deriv (deriv g) r+((d:ℝ)-1)*(deriv g r/r-g r/r^2)=z*g r
  rw [eG,eQ,actual_mode_ODE hβ z 1 hr.ne']
  unfold radialQ radialB β
  field_simp [hr.ne']
  <;> ring

theorem plate_actual_modified_mode_positive {d:ℕ}{z r:ℝ}(hz:0≤z)(hr:0<r):
    0<actualBesselMode ((d:ℝ)/2) z 1 r:=by
  have hβ:0≤(d:ℝ)/2:=by positivity
  rw [actual_mode_value_series]
  have S:0<∑'n:ℕ,actualBesselTerm ((d:ℝ)/2) (z*r^2) n:=by
    have hsum:=actual_bessel_term_entire_summable hβ (z*r^2)
    have hN:∀n,0≤actualBesselTerm ((d:ℝ)/2) (z*r^2) n:=
      actual_bessel_term_nonneg hβ (mul_nonneg hz (sq_nonneg _))
    have H:=hsum.sum_le_tsum ({0}:Finset ℕ) (fun j hj=>hN j)
    simp [actualBesselTerm] at H
    linarith
  positivity

theorem plate_actual_helmholtz_mode_positive {d:ℕ}{s r:ℝ}(hs:0<s)(hsD:s<(d:ℝ)+2)(hr:0<r)(hr1:r≤1):
    0<actualBesselMode ((d:ℝ)/2) (-s) 1 r:=by
  have hβ:0≤(d:ℝ)/2:=by positivity
  have hz:0<s*r^2:=mul_pos hs (sq_pos_of_pos hr)
  have hbound:s*r^2≤4*((d:ℝ)/2+1):=by
    have hrr:r^2≤1:=by nlinarith [sq_nonneg (r-1)]
    have H:=mul_le_mul_of_nonneg_left hrr hs.le
    linarith
  have HP:=actual_normalized_bessel_positive hβ hz hbound
  rw [actual_mode_value_series,show -s*r^2=-(s*r^2) by ring]
  have E:(∑'n:ℕ,actualBesselTerm ((d:ℝ)/2) (-(s*r^2)) n)=actualAlternating (actualBesselTerm ((d:ℝ)/2) (s*r^2)):=by
    unfold actualAlternating
    apply tsum_congr
    intro n
    exact actual_bessel_term_neg _ _ n
  rw [E]
  positivity

#print axioms plate_actual_bessel_mode_smooth_on_positive
#print axioms plate_actual_bessel_mode_sl_equation
#print axioms plate_actual_modified_mode_positive
#print axioms plate_actual_helmholtz_mode_positive
end
end ChasmanFreePlate
