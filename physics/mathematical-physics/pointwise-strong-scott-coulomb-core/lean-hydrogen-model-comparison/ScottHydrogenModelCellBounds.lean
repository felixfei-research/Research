import ScottHydrogenScaledSeries

namespace ScottKinetic
noncomputable section
open ScottFourier ScottActual MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
local notation "X" => Space 3
local notation "L" => Lp ℂ 2 (volume:Measure X)
set_option maxHeartbeats 1000000

def hydrogenCellScale (d:X→ℝ)(a:ℝ)(b:X)(x:X):ℝ:=a^3*d (a • (x+b))

/-- Explicit geometry/comparability bound for a fixed scaled B4
cell, uniform in charge fractions a >= q > 0. -/
theorem hydrogen_cell_profile (d:X→ℝ){q a c C:ℝ}
    (hq:0<q)(hqa:q≤a)(ha1:a≤1)(hc:0<c)(hC:0<C)
    (hd:∀ x,c*(1+‖x‖)^(-(3:ℝ)/2)≤d x ∧ d x≤C*(1+‖x‖)^(-(3:ℝ)/2))
    (b:X):
    let ℓ:=1+‖b‖
    c*q^3*ℓ^(-(3:ℝ)/2)≤hydrogenCellScale d a b 0 ∧
    ∀ x∈ball (0:X) 4,0≤hydrogenCellScale d a b x ∧
      hydrogenCellScale d a b x≤C*(q/5)^(-(3:ℝ)/2)*ℓ^(-(3:ℝ)/2):=by
  intro ℓ
  have ha:0<a:=hq.trans_le hqa
  have hL:0<ℓ:=by dsimp [ℓ];positivity
  have hq1:q≤1:=hqa.trans ha1
  have hpowq:q^3≤a^3:=pow_le_pow_left₀ hq.le hqa _
  have hpow1:a^3≤1:=by simpa using pow_le_pow_left₀ ha.le ha1 3
  constructor
  · unfold hydrogenCellScale
    rw [zero_add]
    have hN:1+‖a • b‖≤ℓ:=by
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      dsimp [ℓ]
      nlinarith [mul_le_of_le_one_left (norm_nonneg b) ha1]
    have hR:(ℓ)^(-(3:ℝ)/2)≤(1+‖a • b‖)^(-(3:ℝ)/2):=
      Real.rpow_le_rpow_of_exponent_nonpos (by positivity) hN (by norm_num)
    have hR0:0≤ℓ^(-(3:ℝ)/2):=Real.rpow_nonneg hL.le _
    calc
      _≤c*a^3*ℓ^(-(3:ℝ)/2):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowq hc.le) hR0
      _≤a^3*(c*(1+‖a • b‖)^(-(3:ℝ)/2)):=by
        calc
          _=a^3*(c*ℓ^(-(3:ℝ)/2)):=by ring
          _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hc.le) (by positivity)
      _≤_:=mul_le_mul_of_nonneg_left (hd _).1 (by positivity)
  · intro x hx
    let y:=a • (x+b)
    have hN:‖x‖<4:=by simpa [mem_ball,dist_zero_right] using hx
    have hT:‖b‖≤‖x+b‖+‖x‖:=by
      have H:=norm_sub_le (x+b) x
      rw [show x+b-x=b by abel] at H
      exact H
    have h1:ℓ≤5*(1+‖x+b‖):=by dsimp [ℓ];linarith [norm_nonneg (x+b)]
    have h2:q*(1+‖x+b‖)≤1+‖y‖:=by
      dsimp [y]
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      nlinarith [mul_le_mul_of_nonneg_right hqa (norm_nonneg (x+b))]
    have hP:(q/5)*ℓ≤1+‖y‖:=by nlinarith [mul_le_mul_of_nonneg_left h1 hq.le]
    have hR: (1+‖y‖)^(-(3:ℝ)/2)≤((q/5)*ℓ)^(-(3:ℝ)/2):=
      Real.rpow_le_rpow_of_exponent_nonpos (mul_pos (by positivity) hL) hP (by norm_num)
    rw [Real.mul_rpow (by positivity:0≤q/5) hL.le] at hR
    change 0≤a^3*d y ∧ a^3*d y≤_
    have hdy:0≤d y:=(mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (hd y).1
    refine ⟨mul_nonneg (by positivity) hdy,?_⟩
    calc
      _≤d y:=mul_le_of_le_one_left hdy hpow1
      _≤C*(1+‖y‖)^(-(3:ℝ)/2):=(hd y).2
      _≤C*((q/5)^(-(3:ℝ)/2)*ℓ^(-(3:ℝ)/2)):=mul_le_mul_of_nonneg_left hR hC.le
      _=_:=by ring

theorem hydrogen_cell_mass_budget (e:X→ℝ){B:ℝ}(hM:Measurable e)
    (hBound:∀ x∈ball (0:X) 4,0≤e x ∧ e x≤B):
    IntegrableOn e (ball (0:X) 4) ∧ (∫ x in ball (0:X) 4,e x)≤B*(volume (ball (0:X) 4)).toReal:=by
  have hC:IntegrableOn (fun _ :X=>B) (ball (0:X) 4):=integrableOn_const measure_ball_lt_top.ne
  have hB:0≤B:=(hBound 0 (mem_ball_self (by norm_num))).1.trans (hBound 0 (mem_ball_self (by norm_num))).2
  have hI:IntegrableOn e (ball (0:X) 4):=hC.mono' hM.aestronglyMeasurable
    (by rw [ae_restrict_iff' measurableSet_ball];exact ae_of_all _ (fun x hx=>by
      rw [Real.norm_of_nonneg (hBound x hx).1]; exact (hBound x hx).2))
  refine ⟨hI,?_⟩
  calc
    _≤∫ x in ball (0:X) 4,B:=setIntegral_mono_on hI hC measurableSet_ball (fun x hx=>(hBound x hx).2)
    _=_:=by rw [integral_const,smul_eq_mul,measureReal_def,mul_comm,Measure.restrict_apply MeasurableSet.univ,univ_inter]

end
end ScottKinetic
#print axioms ScottKinetic.hydrogen_cell_profile
#print axioms ScottKinetic.hydrogen_cell_mass_budget
