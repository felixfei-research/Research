import GarriguePhysicalParticleChart

noncomputable section
open scoped ENNReal NNReal BigOperators
open MeasureTheory Measure Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d : ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)

def physicalSlotSquaredJet (u:X→H) (i:Fin (N+1)) (z:X) : ℝ≥0∞ :=
  ∑ j:Fin (d+1), ‖fderiv ℝ u z (actualParticleCoordinateDirection i j)‖ₑ ^ (2:ℝ)

theorem physicalSlotSquaredJet_measurable (u:X→H) (hu:ContDiff ℝ 1 u) (i:Fin (N+1)) :
    Measurable (physicalSlotSquaredJet u i) := by
  unfold physicalSlotSquaredJet
  exact Finset.measurable_sum _ fun j _ =>
    (((ContinuousLinearMap.apply ℝ H (actualParticleCoordinateDirection i j)).continuous.comp
      (hu.continuous_fderiv (by norm_num))).enorm.measurable.pow_const _)

theorem physical_pairForm_smooth {w:E→ℝ≥0∞} (hw:Measurable w) {C:ℝ≥0∞}
    (h:SmoothPotentialBound (H:=H) volume w C)
    (u:X→H) (hu:ContDiff ℝ 1 u) (hc:HasCompactSupport u)
    (i j:Fin (N+1)) (hij:i≠j) :
    (∫⁻ z,w (z i-z j)*‖u z‖ₑ^(2:ℝ)) ≤
      C*((∫⁻ z,‖u z‖ₑ^(2:ℝ))+((d+1:ℕ):ℝ≥0∞)^2*(∫⁻ z,physicalSlotSquaredJet u i z)) := by
  let T := physicalParticleCLE (d:=d) i
  let v : Y×E→H := u ∘ T
  have hv : ContDiff ℝ 1 v := hu.comp T.contDiff
  have hvc : HasCompactSupport v := hc.comp_isClosedEmbedding T.toHomeomorph.isClosedEmbedding
  obtain ⟨k,hk⟩ := physicalParticleCLE_spectator (d:=d) i j hij.symm
  let a : Y→E := fun y=>y k
  have ha : Measurable a := measurable_pi_apply k
  have hP := smooth_potential_product_slice (volume:Measure E) (volume:Measure Y) hw h a ha v hv hvc
  let D : Y×E → E→L[ℝ] H := fun p=>(fderiv ℝ v p).comp (ContinuousLinearMap.inr ℝ Y E)
  have hD p : D p = ((fderiv ℝ u (T p)).comp T.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ Y E) := by
    unfold D v
    rw [fderiv_comp p (hu.differentiable le_rfl).differentiableAt T.differentiableAt,T.fderiv]
  have hs p l : D p (Pi.single l (1:ℝ)) =
      fderiv ℝ u (T p) (actualParticleCoordinateDirection i l) := by
    rw [hD p,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply]
    change fderiv ℝ u (T p) (T (0,Pi.single l 1))=_
    rw [physicalParticleCLE_insert_direction]
  have hDle p : ‖D p‖ₑ ^ (2:ℝ) ≤
      ((d+1:ℕ):ℝ≥0∞)^2*physicalSlotSquaredJet u i (T p) := by
    have h := cartesian_opnorm_sq_le_sum_sq (D p)
    simp_rw [hs] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at he
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] at he
    simpa only [physicalSlotSquaredJet,ENNReal.rpow_ofNat] using he
  have hT : MeasurePreserving T (volume.prod volume) volume := physicalParticleCLE_preserving i
  have hA : (∫⁻ p,w (p.2-a p.1)*‖v p‖ₑ^(2:ℝ) ∂(volume:Measure Y).prod (volume:Measure E)) =
      ∫⁻ z,w (z i-z j)*‖u z‖ₑ^(2:ℝ) := by
    rw [← hT.lintegral_comp_emb T.toHomeomorph.measurableEmbedding]
    congr 1; funext p
    have hTi : T p i=p.2 := by rw [physicalParticleCLE_apply,Fin.insertNth_apply_same]
    have hTj : T p j=p.1 k := hk p
    simp only [v,Function.comp_apply,hTi,hTj,a]
  have hU : (∫⁻ p,‖v p‖ₑ^(2:ℝ) ∂(volume:Measure Y).prod (volume:Measure E)) =
    ∫⁻ z,‖u z‖ₑ^(2:ℝ) := hT.lintegral_comp_emb T.toHomeomorph.measurableEmbedding (fun z:X=>‖u z‖ₑ^(2:ℝ))
  have hDG : (∫⁻ p,‖D p‖ₑ^(2:ℝ) ∂(volume:Measure Y).prod (volume:Measure E)) ≤
      ((d+1:ℕ):ℝ≥0∞)^2*(∫⁻ z,physicalSlotSquaredJet u i z) := by
    refine (lintegral_mono hDle).trans_eq ?_
    rw [← hT.lintegral_comp_emb T.toHomeomorph.measurableEmbedding (physicalSlotSquaredJet u i)]
    exact lintegral_const_mul'' _ ((physicalSlotSquaredJet_measurable u hu i).comp T.continuous.measurable).aemeasurable
  change _ ≤ _ at hP
  rw [hA,hU] at hP
  exact hP.trans (mul_le_mul_left' (add_le_add_left hDG _) _)

#print axioms physicalSlotSquaredJet_measurable
#print axioms physical_pairForm_smooth
end GarrigueFull
