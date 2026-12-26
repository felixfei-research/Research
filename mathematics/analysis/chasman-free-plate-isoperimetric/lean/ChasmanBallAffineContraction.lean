import ChasmanActualBallRadialMeasure

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2400000

def actualRadiusBall (d:ℕ) (R:ℝ):Set (Fin d→ℝ):={x|actualRadius x<R}

lemma actual_radius_scalar {d:ℕ} (a:ℝ) (x:Fin d→ℝ):
    actualRadius (a • x)=|a| * actualRadius x:=by
  apply (sq_eq_sq₀ (actual_radius_nonneg _) (mul_nonneg (abs_nonneg _) (actual_radius_nonneg _))).mp
  rw [actual_radius_sq,mul_pow,sq_abs,actual_radius_sq]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]

lemma actual_radiusBall_isOpen (d:ℕ) (R:ℝ):IsOpen (actualRadiusBall d R):=
  isOpen_lt actual_radius_continuous continuous_const
lemma actual_radiusBall_measurable (d:ℕ) (R:ℝ):MeasurableSet (actualRadiusBall d R):=
  (actual_radiusBall_isOpen d R).measurableSet
lemma actual_radiusBall_bounded (d:ℕ) (R:ℝ):Bornology.IsBounded (actualRadiusBall d R):=by
  apply Metric.isBounded_ball.subset (s:=actualRadiusBall d R)
  intro x hx
  change actualRadius x<R at hx
  rw [Metric.mem_ball,dist_eq_norm,sub_zero]
  exact (actual_radius_dominates_norm _).trans_lt hx
lemma actual_radiusBall_measure_finite (d:ℕ) (R:ℝ):
    volume (actualRadiusBall d R)≠⊤:=(actual_radiusBall_bounded d R).measure_lt_top.ne
lemma actual_radiusBall_measure_pos (d:ℕ) {R:ℝ} (hR:0<R):
    0<volume (actualRadiusBall d R):=by
  apply (actual_radiusBall_isOpen d R).measure_pos (volume:Measure (Fin d→ℝ))
  exact ⟨0,by simpa [actualRadiusBall,actual_radius_zero] using hR⟩
lemma actual_radiusBall_volume_pos (d:ℕ) {R:ℝ} (hR:0<R):
    0<(volume (actualRadiusBall d R)).toReal:=
  ENNReal.toReal_pos (actual_radiusBall_measure_pos d hR).ne' (actual_radiusBall_measure_finite d R)

def plateSegment {d:ℕ} (x y:Fin d→ℝ) (t:ℝ):Fin d→ℝ:=(1-t) • x+t • y
lemma plate_segment_in_ball {d:ℕ} {R t:ℝ} (ht:0≤t) (ht1:t≤1)
    {x y:Fin d→ℝ} (hx:x∈actualRadiusBall d R) (hy:y∈actualRadiusBall d R):
    plateSegment x y t∈actualRadiusBall d R:=by
  have hx':actualRadius x<R:=hx
  have hy':actualRadius y<R:=hy
  change actualRadius ((1-t) • x+t • y)<R
  apply (actual_radius_triangle _ _).trans_lt
  rw [actual_radius_scalar,actual_radius_scalar,abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht]
  by_cases he:t=1
  · subst t;simpa using hy'
  · have H:=mul_lt_mul_of_pos_left hx' (sub_pos.mpr (lt_of_le_of_ne ht1 he))
    have K:=mul_le_mul_of_nonneg_left hy'.le ht
    linarith only [H,K]

private lemma affine_map_measure {d:ℕ} {a:ℝ} (ha:0<a) (b:Fin d→ℝ):
    Measure.map (fun x:Fin d→ℝ=>a•x+b) volume=
      ENNReal.ofReal ((a^d)⁻¹) • (volume:Measure (Fin d→ℝ)):=by
  have h1:Measurable (fun x:Fin d→ℝ=>a•x):=measurable_const_smul a
  have h2:Measurable (fun x:Fin d→ℝ=>x+b):=measurable_id.add measurable_const
  have E:(fun x:Fin d→ℝ=>a•x+b)=(fun x=>x+b)∘(fun x=>a•x):=rfl
  rw [E,← Measure.map_map h2 h1,Measure.map_addHaar_smul _ ha.ne',Measure.map_smul,
    map_add_right_eq_self]
  have hd:Module.finrank ℝ (Fin d→ℝ)=d:=by rw [Module.finrank_pi];simp
  rw [hd,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _))]

/-- Affine averaging over the actual ball is no larger than the
Jacobian-scaled full-ball mass for nonnegative continuous g, because
the segment stays in the ball. -/
theorem actual_ball_contraction_integral {d:ℕ} {R t:ℝ} {y:Fin d→ℝ}
    (hR:0<R) (ht:0≤t) (ht1:t≤1/2) (hy:y∈actualRadiusBall d R)
    (g:(Fin d→ℝ)→ℝ) (hg:Continuous g) (hgn:∀ x,0≤g x):
    (∫ x in actualRadiusBall d R,g (plateSegment x y t))≤
      (2:ℝ)^d*(∫ x in actualRadiusBall d R,g x):=by
  let a:=1-t
  let b:=t•y
  have ha:0<a:=by dsimp [a];linarith
  let e:Homeomorph (Fin d→ℝ) (Fin d→ℝ):=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr ha.ne').unit).trans (Homeomorph.addRight b)
  have heq:⇑e=(fun x=>plateSegment x y t):=by
    funext x
    rfl
  have hm:Measure.map e volume=ENNReal.ofReal ((a^d)⁻¹) • (volume:Measure (Fin d→ℝ)):=by
    convert affine_map_measure ha b using 1
  have hsub:e '' actualRadiusBall d R⊆actualRadiusBall d R:=by
    rintro z ⟨x,hx,rfl⟩
    rw [heq]
    exact plate_segment_in_ball ht (by linarith) hx hy
  have H:=e.toMeasurableEquiv.measurableEmbedding.setIntegral_map (μ:=volume) g
    (e '' actualRadiusBall d R)
  change (∫ z in e '' actualRadiusBall d R,g z ∂Measure.map e volume)=
      ∫ x in e ⁻¹' (e '' actualRadiusBall d R),g (e x) ∂volume at H
  rw [preimage_image_eq _ e.injective,hm,Measure.restrict_smul,integral_smul_measure] at H
  rw [heq] at H
  rw [← H,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le _)),smul_eq_mul]
  have hgi:IntegrableOn g (actualRadiusBall d R) volume:=
    (hg.continuousOn.integrableOn_compact (actual_radiusBall_bounded d R).isCompact_closure).mono_set subset_closure
  have hsm:(∫ x in e '' actualRadiusBall d R,g x)≤∫ x in actualRadiusBall d R,g x :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl) (Eventually.of_forall hgn) hgi
  have hC:0≤(2:ℝ)^d:=by positivity
  have haHalf:(1:ℝ)/2≤a:=by dsimp [a];linarith
  have hInv:a⁻¹≤2:=by
    exact (inv_le_iff_one_le_mul₀ ha).2 (by linarith)
  have hPow:(a^d)⁻¹≤(2:ℝ)^d:=by
    rw [←inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hInv _
  exact (mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr (pow_nonneg ha.le _))).trans
    (mul_le_mul_of_nonneg_right hPow (integral_nonneg hgn))

#print axioms actual_ball_contraction_integral
end
end ChasmanFreePlate
