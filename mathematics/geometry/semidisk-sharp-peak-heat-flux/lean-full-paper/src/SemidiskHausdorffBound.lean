import SemidiskBoundaryMeasureBound
import SteklovRadialChartLip
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace SemidiskPhysical

theorem small_ball_hausdorff_dom (μ : Measure Point) {B : ℝ} (hB : 0<B)
    (h : ∀ p:Point,∀ r:ℝ,0<r → r≤1 → μ (closedBall p r)≤ENNReal.ofReal (B*r)) :
    μ ≤ ENNReal.ofReal B • Measure.hausdorffMeasure 1 := by
  let b:=ENNReal.ofReal B
  have hb0:b≠0:=ENNReal.ofReal_ne_zero_iff.mpr hB
  have hbt:b≠⊤:=ENNReal.ofReal_ne_top
  have H:b⁻¹ • μ ≤ Measure.hausdorffMeasure 1 := by
    apply Measure.le_hausdorffMeasure 1 _ (ENNReal.ofReal (1/2)) (by positivity)
    intro S hS
    rw [ENNReal.rpow_one,Measure.smul_apply,smul_eq_mul]
    by_cases he:S.Nonempty
    · obtain ⟨p,hp⟩:=he
      have hst:EMetric.diam S≠⊤:=ne_of_lt (hS.trans_lt ENNReal.ofReal_lt_top)
      let d:ℝ:=(EMetric.diam S).toReal
      have hd:0≤d:=ENNReal.toReal_nonneg
      have hd1:d≤1/2:=by
        dsimp [d]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq (ENNReal.toReal_ofReal (by norm_num))
      have hsball (r:ℝ) (hr:d≤r) : S⊆closedBall p r := by
        intro q hq
        rw [mem_closedBall]
        have hh:=EMetric.edist_le_diam_of_mem hq hp
        exact (show dist q p≤d from by rw [dist_edist];exact ENNReal.toReal_mono hst hh).trans hr
      apply ENNReal.le_of_forall_pos_le_add
      intro δ hδ _
      let a:ℝ:=min (δ:ℝ) (1/2)
      have ha:0<a:=lt_min (by exact_mod_cast hδ) (by norm_num)
      have ha1:a≤1/2:=min_le_right _ _
      have had:a≤(δ:ℝ):=min_le_left _ _
      have hdr:0<d+a:=by linarith
      have hdr1:d+a≤1:=by linarith
      calc
        b⁻¹*μ S ≤ b⁻¹*μ (closedBall p (d+a)) := mul_le_mul_left' (measure_mono (hsball _ (by linarith))) _
        _ ≤ b⁻¹*ENNReal.ofReal (B*(d+a)) := mul_le_mul_left' (h p _ hdr hdr1) _
        _ = ENNReal.ofReal (d+a) := by
          rw [ENNReal.ofReal_mul hB.le,←mul_assoc]
          change b⁻¹*b*_=_
          rw [ENNReal.inv_mul_cancel hb0 hbt,one_mul]
        _ ≤ EMetric.diam S+δ := by
          rw [ENNReal.ofReal_add hd ha.le,ENNReal.ofReal_toReal hst]
          gcongr
          rw [←ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal had
    · rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty,mul_zero]
      exact bot_le
  have HX:b • (b⁻¹ • μ) ≤ b • Measure.hausdorffMeasure 1 := by
    apply Measure.le_iff.2
    intro S hS
    simp only [Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left' (Measure.le_iff.mp H S hS) b
  rwa [smul_smul,ENNReal.mul_inv_cancel hb0 hbt,one_smul] at HX

#print axioms small_ball_hausdorff_dom
end SemidiskPhysical
