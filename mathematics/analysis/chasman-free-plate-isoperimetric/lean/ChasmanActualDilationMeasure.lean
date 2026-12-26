import ChasmanActualCoreSingleSpectralInput

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2400000

def plateDilationHomeomorph (d:ℕ) {a:ℝ}(ha:0<a): (Fin d→ℝ) ≃ₜ (Fin d→ℝ):=
  Homeomorph.smul (isUnit_iff_ne_zero.mpr ha.ne').unit

lemma plate_dilation_apply {d:ℕ}{a:ℝ}(ha:0<a)(x:Fin d→ℝ):
    plateDilationHomeomorph d ha x=a•x:=rfl

lemma plate_dilation_symm_apply {d:ℕ}{a:ℝ}(ha:0<a)(x:Fin d→ℝ):
    (plateDilationHomeomorph d ha).symm x=a⁻¹•x:=by
  apply (plateDilationHomeomorph d ha).injective
  rw [Homeomorph.apply_symm_apply,plate_dilation_apply,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

def plateScaledDomain {d:ℕ}(a:ℝ)(Ω:Set (Fin d→ℝ)):Set (Fin d→ℝ):=
  (fun x=>a•x) ⁻¹' Ω

lemma plate_scaledDomain_measurable {d:ℕ}{a:ℝ}{Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω):MeasurableSet (plateScaledDomain a Ω):=
  hΩ.preimage (measurable_const_smul a)

lemma plate_scaledDomain_regular {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:Ω=interior (closure Ω)):
    plateScaledDomain a Ω=interior (closure (plateScaledDomain a Ω)):=by
  let e:=plateDilationHomeomorph d ha
  change e ⁻¹' Ω=interior (closure (e ⁻¹' Ω))
  rw [←e.preimage_closure,←e.preimage_interior,←hΩ]

lemma plate_scaledDomain_nonempty {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:Ω.Nonempty):(plateScaledDomain a Ω).Nonempty:=by
  obtain ⟨x,hx⟩:=hΩ
  refine ⟨a⁻¹•x,?_⟩
  change a•(a⁻¹•x)∈Ω
  rwa [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]

lemma plate_scaledDomain_bounded {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:Bornology.IsBounded Ω):Bornology.IsBounded (plateScaledDomain a Ω):=by
  obtain ⟨R,hR⟩:=hΩ.subset_closedBall (0:Fin d→ℝ)
  have hB:Bornology.IsBounded (closedBall (0:Fin d→ℝ) (R/a)):=Metric.isBounded_closedBall
  apply hB.subset
  intro x hx
  have H:=hR hx
  change a•x∈closedBall (0:Fin d→ℝ) R at H
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at H
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ ha]
  simpa only [mul_comm] using H

lemma plate_scaled_ball {d:ℕ}{a:ℝ}(ha:0<a):
    plateScaledDomain a (actualRadiusBall d a)=actualOriginBall d:=by
  rw [actual_originBall_eq_radiusBall]
  ext x
  change actualRadius (a•x)<a ↔ actualRadius x<1
  rw [actual_radius_scalar,abs_of_pos ha]
  constructor
  · intro h;exact (mul_lt_mul_left ha).1 (by simpa using h)
  · intro h;simpa using (mul_lt_mul_left ha).2 h

lemma plate_dilation_map_volume {d:ℕ}{a:ℝ}(ha:0<a):
    Measure.map (plateDilationHomeomorph d ha) volume=
      ENNReal.ofReal ((a^d)⁻¹) • (volume:Measure (Fin d→ℝ)):=by
  change Measure.map (fun x:Fin d→ℝ=>a•x) volume=_
  rw [Measure.map_addHaar_smul _ ha.ne']
  have hd:Module.finrank ℝ (Fin d→ℝ)=d:=by rw [Module.finrank_pi];simp
  rw [hd,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _))]

/-- Exact restricted Lebesgue pushforward, not a formal rescaling of
an abstract quotient. -/
theorem plate_dilation_map_restrict {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω):
    Measure.map (plateDilationHomeomorph d ha) (volume.restrict (plateScaledDomain a Ω))=
      ENNReal.ofReal ((a^d)⁻¹) • volume.restrict Ω:=by
  let e:=plateDilationHomeomorph d ha
  change Measure.map e (volume.restrict (e ⁻¹' Ω))=_
  rw [←Measure.restrict_map e.continuous.measurable hΩ,plate_dilation_map_volume ha,Measure.restrict_smul]

/-- Exact setIntegral rescaling for every literal field (including
the usual Bochner convention outside integrability). -/
theorem plate_dilation_integral {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω)(f:(Fin d→ℝ)→ℝ):
    (∫x in plateScaledDomain a Ω,f (a•x))=(a^d)⁻¹*(∫y in Ω,f y):=by
  let e:=plateDilationHomeomorph d ha
  have H:=e.toMeasurableEquiv.measurableEmbedding.integral_map
    (μ:=volume.restrict (plateScaledDomain a Ω)) f
  change (∫y,f y ∂Measure.map e (volume.restrict (plateScaledDomain a Ω)))=_
    at H
  rw [plate_dilation_map_restrict ha hΩ,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ha.le _)),smul_eq_mul] at H
  exact H.symm

theorem plate_dilation_volume {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω):
    volume (plateScaledDomain a Ω)=ENNReal.ofReal ((a^d)⁻¹)*volume Ω:=by
  let e:=plateDilationHomeomorph d ha
  have H:=congrArg (fun μ:Measure (Fin d→ℝ)=>μ univ) (plate_dilation_map_restrict ha hΩ)
  change Measure.map e (volume.restrict (plateScaledDomain a Ω)) univ=
    (ENNReal.ofReal ((a^d)⁻¹) • volume.restrict Ω) univ at H
  rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at H
  exact H

theorem plate_dilation_memLp {d:ℕ}{a:ℝ}(ha:0<a){Ω:Set (Fin d→ℝ)}
    (hΩ:MeasurableSet Ω){f:(Fin d→ℝ)→ℝ}
    (hf:MemLp f 2 (volume.restrict Ω)):
    MemLp (fun x=>f (a•x)) 2 (volume.restrict (plateScaledDomain a Ω)):=by
  let e:=plateDilationHomeomorph d ha
  have h:MemLp f 2 (Measure.map e (volume.restrict (plateScaledDomain a Ω))):=by
    rw [plate_dilation_map_restrict ha hΩ]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map e.continuous.measurable.aemeasurable

#print axioms plate_dilation_map_restrict
#print axioms plate_dilation_integral
#print axioms plate_dilation_memLp
end
end ChasmanFreePlate
