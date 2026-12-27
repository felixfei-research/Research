import ChasmanWeakBallVariance

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 3000000

private lemma convex_affine_map_measure {d:ℕ} {a:ℝ} (ha:0<a) (b:Fin d→ℝ):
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
theorem actual_convex_contraction_integral {d:ℕ} {S:Set (Fin d→ℝ)} {t:ℝ} {y:Fin d→ℝ}
    (hS:Convex ℝ S) (hb:Bornology.IsBounded S) (ht:0≤t) (ht1:t≤1/2) (hy:y∈S)
    (g:(Fin d→ℝ)→ℝ) (hg:Continuous g) (hgn:∀ x,0≤g x):
    (∫ x in S,g (plateSegment x y t))≤
      (2:ℝ)^d*(∫ x in S,g x):=by
  let a:=1-t
  let b:=t•y
  have ha:0<a:=by dsimp [a];linarith
  let e:Homeomorph (Fin d→ℝ) (Fin d→ℝ):=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr ha.ne').unit).trans (Homeomorph.addRight b)
  have heq:⇑e=(fun x=>plateSegment x y t):=by
    funext x
    rfl
  have hm:Measure.map e volume=ENNReal.ofReal ((a^d)⁻¹) • (volume:Measure (Fin d→ℝ)):=by
    convert convex_affine_map_measure ha b using 1
  have hsub:e '' S⊆S:=by
    rintro z ⟨x,hx,rfl⟩
    rw [heq]
    exact hS hx hy (sub_nonneg.mpr (by linarith)) ht (by ring)
  have H:=e.toMeasurableEquiv.measurableEmbedding.setIntegral_map (μ:=volume) g
    (e '' S)
  change (∫ z in e '' S,g z ∂Measure.map e volume)=
      ∫ x in e ⁻¹' (e '' S),g (e x) ∂volume at H
  rw [preimage_image_eq _ e.injective,hm,Measure.restrict_smul,integral_smul_measure] at H
  rw [heq] at H
  rw [← H,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le _)),smul_eq_mul]
  have hgi:IntegrableOn g (S) volume:=
    (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hsm:(∫ x in e '' S,g x)≤∫ x in S,g x :=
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

#print axioms actual_convex_contraction_integral
end
end ChasmanFreePlate
