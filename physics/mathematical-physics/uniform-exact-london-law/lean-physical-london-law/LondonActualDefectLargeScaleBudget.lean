import LondonActualUniformLogcellNeutralC6
import LondonActualNeutralDefectAbsorption
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 25000
set_option linter.unusedSectionVars false

/-- Simultaneous actual large-scale scalar budget for the neutral-defect
absorption: the Coulomb field and exterior charges are paid, the remaining
excitation loss fits inside any positive retained neutral gap fraction,
and the adaptive logarithmic radius plus smoothing radii are separated.
All thresholds are independent of the number and geometry of sites. -/
theorem actual_london_defect_large_scale_budget {I Cext M gap θ penalty:ℝ}
    (hI:0≤I)(hCext:0≤Cext)(hM:0<M)(hg:0<gap)(hθ:0<θ)(hp:0<penalty):
    ∃L:ℝ,0<L ∧
      18*Real.pi*I≤(1/2:ℝ)*M^3*Real.sqrt L ∧
      (Real.sqrt L)⁻¹/gap≤θ/2 ∧
      2*(Cext/(M*L))≤penalty ∧
      ∃R₀:ℝ,1<R₀ ∧ ∀s:ℝ,R₀≤s →
        L≤24*Real.log s ∧ (M+1)*(24*Real.log s)+M*L≤s/100:=by
  let a:=36*Real.pi*I/M^3
  let b:=2/(gap*θ)
  let c:=2*Cext/(M*penalty)
  let L:=max 1 (max (a^2) (max (b^2) c))
  have hL:0<L:=zero_lt_one.trans_le (le_max_left _ _)
  have ha:0≤a:=by unfold a;positivity
  have hb:0<b:=by unfold b;positivity
  have haL:a^2≤L:=(le_max_left _ _).trans (le_max_right _ _)
  have hbL:b^2≤L:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcL:c≤L:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hS:0<Real.sqrt L:=Real.sqrt_pos.2 hL
  have haS:a≤Real.sqrt L:=by
    rw [←Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt haL
  have hbS:b≤Real.sqrt L:=by
    rw [←Real.sqrt_sq hb.le]
    exact Real.sqrt_le_sqrt hbL
  have hPay:18*Real.pi*I≤(1/2:ℝ)*M^3*Real.sqrt L:=by
    have H:36*Real.pi*I≤Real.sqrt L*M^3:=(div_le_iff₀ (pow_pos hM _)).mp haS
    linarith only [H]
  have hRes:(Real.sqrt L)⁻¹/gap≤θ/2:=by
    apply (div_le_iff₀ hg).2
    have H:2≤Real.sqrt L*(gap*θ):=(div_le_iff₀ (mul_pos hg hθ)).mp hbS
    have HH: (Real.sqrt L)⁻¹≤b⁻¹:=(inv_le_inv₀ hS hb).2 hbS
    have hBInv:b⁻¹=θ/2*gap:=by unfold b;field_simp [hg.ne',hθ.ne']
    rwa [hBInv] at HH
  have hExt:2*(Cext/(M*L))≤penalty:=by
    have H:2*Cext≤L*(M*penalty):=(div_le_iff₀ (mul_pos hM hp)).mp hcL
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hM hL)).2
    nlinarith only [H]
  refine ⟨L,hL,hPay,hRes,hExt,?_⟩
  let q:=9600*(M+1)
  let R₀:=max 2 (max (Real.exp (L/24)) (max (q^2) (200*M*L)))
  have hR₀:1<R₀:=by linarith only [le_max_left (2:ℝ) (max (Real.exp (L/24)) (max (q^2) (200*M*L)))]
  refine ⟨R₀,hR₀,?_⟩
  intro s hs
  have hs0:0<s:=zero_lt_one.trans (hR₀.trans_le hs)
  have hExp:Real.exp (L/24)≤s:=(le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hLog:=Real.log_le_log (Real.exp_pos _) hExp
  rw [Real.log_exp] at hLog
  refine ⟨(by linarith only [hLog]),?_⟩
  have hq:0≤q:=by unfold q;positivity
  have hqs:q^2≤s:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hqS:q≤Real.sqrt s:=by rw [←Real.sqrt_sq hq];exact Real.sqrt_le_sqrt hqs
  have hMsmall:200*M*L≤s:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hL1:Real.log s≤2*Real.sqrt s:=by
    have H:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs0)
    have Hlog:Real.log s=2*Real.log (Real.sqrt s):=by
      calc
        Real.log s=Real.log ((Real.sqrt s)^2):=by rw [Real.sq_sqrt hs0.le]
        _=2*Real.log (Real.sqrt s):=by rw [Real.log_pow];norm_num
    linarith only [H,Hlog]
  have hLogM:=mul_le_mul_of_nonneg_left hL1 (show 0≤24*(M+1) by positivity)
  have hSQ:=mul_le_mul_of_nonneg_right hqS (Real.sqrt_nonneg s)
  have hS2:Real.sqrt s^2=s:=Real.sq_sqrt hs0.le
  unfold q at hSQ
  nlinarith only [hMsmall,hLogM,hSQ,hS2]

#print axioms actual_london_defect_large_scale_budget
end
end LondonLower
