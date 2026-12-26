import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace ScottActual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal BigOperators Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)

def unitVolume : ℝ := (volume : Measure Space).real (ball 0 1)

theorem unitVolume_pos : 0<unitVolume := by
  unfold unitVolume
  rw [measureReal_def]
  exact ENNReal.toReal_pos_iff.mpr ⟨measure_ball_pos volume (0:Space) zero_lt_one,measure_ball_lt_top⟩

theorem real_ball_volume (p:Space){r:ℝ}(hr:0<r):
    (volume : Measure Space).real (ball p r)=r^3*unitVolume := by
  unfold unitVolume
  rw [measureReal_def,measureReal_def,Measure.addHaar_ball_of_pos volume p hr,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

/-- A true Euclidean ball interpolation of a genuine local Lebesgue
integral. For t=|g(p)|, bounded C^{0,1/2} norm gives a ball of radius
(t/(2C))² on which |g|≥t/2. The exact dimension-three factor
therefore gives t⁷ ≤ (128 C⁶ / volume(B₁))∫_{B₁}|g|. -/
theorem actual_pointwise_seventh_power (g:Space→ℝ)(p:Space){C:ℝ}(hC:0<C)
    (hBound:|g p|≤C)
    (hHolder:∀ y∈ball p 1,|g y-g p|≤C*Real.sqrt (dist y p))
    (hInt:IntegrableOn (fun y=>|g y|) (ball p 1)) :
    |g p|^7≤(128*C^6/unitVolume)*(∫ y in ball p 1,|g y|) := by
  let t:=|g p|
  have ht:0≤t:=abs_nonneg _
  have hI:0≤∫ y in ball p 1,|g y|:=integral_nonneg (fun _=>abs_nonneg _)
  by_cases hz:t=0
  · change t^7≤_
    rw [hz,zero_pow (by decide : (7:ℕ)≠0)]
    have hv:=unitVolume_pos
    exact mul_nonneg (by positivity) hI
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  let r:ℝ:=(t/(2*C))^2
  have htC:0<t/(2*C):=by positivity
  have hr:0<r:=by dsimp [r];positivity
  have ht1:t/(2*C)≤1:= (div_le_iff₀ (by positivity :0<2*C)).mpr (by linarith)
  have hr1:r≤1:=by dsimp [r];nlinarith [mul_nonneg htC.le (sub_nonneg.mpr ht1)]
  have hsub:ball p r⊆ball p 1:=ball_subset_ball hr1
  have hLower:∀ y∈ball p r,t/2≤|g y|:=by
    intro y hy
    have hy1:=hHolder y (hsub hy)
    have hdist:dist y p≤r:= (mem_ball.mp hy).le
    have hs:=Real.sqrt_le_sqrt hdist
    have hsEq:Real.sqrt r=t/(2*C):=by
      dsimp [r];rw [Real.sqrt_sq_eq_abs,abs_of_pos htC]
    have hDiff:|g y-g p|≤t/2:=by
      have hh:=mul_le_mul_of_nonneg_left hs hC.le
      rw [hsEq] at hh
      have eq:C*(t/(2*C))=t/2:=by field_simp [ne_of_gt hC] <;> ring
      rw [eq] at hh
      exact hy1.trans hh
    have tri:|g p|≤|g y|+|g y-g p|:=by
      calc
        |g p|=|g y+(g p-g y)|:=by congr 1;ring
        _≤|g y|+|g p-g y|:=abs_add_le _ _
        _=_:=by rw [abs_sub_comm (g p) (g y)]
    change t≤_ at tri
    linarith
  have hsmallInt:=hInt.mono_set hsub
  have hconst:IntegrableOn (fun _:Space=>t/2) (ball p r):=integrableOn_const measure_ball_lt_top.ne
  have hlocal:=setIntegral_mono_on hconst hsmallInt measurableSet_ball hLower
  have hmon: (∫y in ball p r,|g y|)≤∫y in ball p 1,|g y|:=
    setIntegral_mono_set hInt (ae_of_all _ (fun y=>abs_nonneg (g y))) (Eventually.of_forall hsub)
  rw [setIntegral_const,smul_eq_mul,real_ball_volume p hr] at hlocal
  have hcalc:(r^3*unitVolume)*(t/2)=unitVolume*t^7/(128*C^6):=by
    dsimp [r];field_simp [ne_of_gt hC] <;> ring
  rw [hcalc] at hlocal
  have hpos:0<128*C^6:=by positivity
  have H:unitVolume*t^7≤(∫ y in ball p 1,|g y|)*(128*C^6):=
    (div_le_iff₀ hpos).mp (hlocal.trans hmon)
  change t^7≤_
  have H':t^7≤((∫ y in ball p 1,|g y|)*(128*C^6))/unitVolume:=
    (le_div_iff₀ unitVolume_pos).mpr (by rw [mul_comm];exact H)
  convert H' using 1
  ring

theorem actual_pointwise_seventh_root (g:Space→ℝ)(p:Space){C E:ℝ}(hC:0<C)(_hE:0≤E)
    (hBound:|g p|≤C)
    (hHolder:∀ y∈ball p 1,|g y-g p|≤C*Real.sqrt (dist y p))
    (hInt:IntegrableOn (fun y=>|g y|) (ball p 1))
    (hError:(∫ y in ball p 1,|g y|)≤E) :
    |g p|≤(128*C^6/unitVolume*E)^((1:ℝ)/7) := by
  have hv:=unitVolume_pos
  have hK:0≤128*C^6/unitVolume:=by positivity
  have H:|g p|^7≤128*C^6/unitVolume*E:=
    (actual_pointwise_seventh_power g p hC hBound hHolder hInt).trans
      (mul_le_mul_of_nonneg_left hError hK)
  have T:=Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) 7) H (by norm_num :0≤(1:ℝ)/7)
  rw [←Real.rpow_natCast (|g p|) 7,←Real.rpow_mul (abs_nonneg _)] at T
  norm_num at T
  exact T

end
end ScottActual
#print axioms ScottActual.unitVolume_pos
#print axioms ScottActual.real_ball_volume
#print axioms ScottActual.actual_pointwise_seventh_power
#print axioms ScottActual.actual_pointwise_seventh_root
