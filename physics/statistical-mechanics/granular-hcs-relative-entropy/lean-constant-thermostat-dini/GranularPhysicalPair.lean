import GranularSymmetry

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal

theorem impactOfSphere_measurable : Measurable impactOfSphere := measurable_subtype_coe.subtype_mk

noncomputable def physicalImpact : Measure Impact := Measure.map impactOfSphere physicalArea

instance : IsFiniteMeasure physicalImpact := by
  unfold physicalImpact
  exact Measure.isFiniteMeasure_map _ _

theorem physicalImpact_real : physicalImpact.real univ=physicalArea.real univ := by
  unfold physicalImpact Measure.real
  rw [Measure.map_apply impactOfSphere_measurable MeasurableSet.univ,preimage_univ]

noncomputable def physicalPair (e : ℝ) (f g φ : Vel→ℝ) :=
  fullPairing physicalImpact volume e f g φ

section
variable {e C : ℝ} (he : 0≤e) (he1 : e≤1) (hC : 0≤C) {φ : Vel→ℝ}
    (hφ : Measurable φ) (hφ₁ : ∀ v, |φ v|≤C*(1+‖v‖))
include he he1 hC hφ hφ₁

theorem physicalPair_tensor {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    Integrable (fun p : Vel×Vel => f p.1*g p.2*physicalAngularPair e φ p.1 p.2) (volume.prod volume) ∧
      physicalPair e f g φ =
        ∫ p : Vel×Vel, f p.1*g p.2*physicalAngularPair e φ p.1 p.2 ∂volume.prod volume := by
  have H := fullPairing_integrable (σ:=physicalImpact) (m:=volume) he he1 hC
    hf.1 hg.1 hφ hf.second hg.second hφ₁
  have heq (p : Vel×Vel) : (∫ n : Impact, f p.1*g p.2*collisionKernel e φ p.1 p.2 n ∂physicalImpact) =
      f p.1*g p.2*physicalAngularPair e φ p.1 p.2 := by
    unfold physicalImpact physicalAngularPair
    rw [integral_const_mul]
    congr 1
    apply integral_map impactOfSphere_measurable.aemeasurable
    unfold collisionKernel kick
    exact (show Measurable (fun n : Impact => _ ) by fun_prop).aestronglyMeasurable
  exact ⟨by simpa only [heq] using H.integral_prod_left,
    by unfold physicalPair fullPairing; rw [integral_prod _ H]; simp only [heq]⟩

theorem physicalPair_symm {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    physicalPair e f g φ=physicalPair e g f φ := by
  rw [(physicalPair_tensor he he1 hC hφ hφ₁ hf hg).2,
      (physicalPair_tensor he he1 hC hφ hφ₁ hg hf).2, ← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with v
  simp only [Prod.swap]
  rw [physical_angular_pair_symm e φ v.2 v.1,mul_comm (f v.2)]

theorem physicalPair_add {f g k : Vel→ℝ} (hf : ThirdMomentProfile f)
    (hg : ThirdMomentProfile g) (hk : ThirdMomentProfile k) :
    physicalPair e (f+g) k φ = physicalPair e f k φ+physicalPair e g k φ := by
  rw [(physicalPair_tensor he he1 hC hφ hφ₁ (hf.add hg) hk).2,
    (physicalPair_tensor he he1 hC hφ hφ₁ hf hk).2,
    (physicalPair_tensor he he1 hC hφ hφ₁ hg hk).2,
    ← integral_add (physicalPair_tensor he he1 hC hφ hφ₁ hf hk).1
      (physicalPair_tensor he he1 hC hφ hφ₁ hg hk).1]
  apply integral_congr_ae
  filter_upwards with p
  simp [Pi.add_apply,add_mul]

theorem physicalPair_bound {f g : Vel→ℝ} (hf : ThirdMomentProfile f) (hg : ThirdMomentProfile g) :
    |physicalPair e f g φ|≤(32*C)*physicalArea.real univ * weightedNorm volume f * weightedNorm volume g := by
  simpa only [physicalPair,physicalImpact_real] using
    (fullPairing_bound (σ:=physicalImpact) he he1 hC hf.1 hg.1 hφ hf.second hg.second hφ₁)

theorem physicalCollision_diagonal {f : Vel→ℝ} (hf : ThirdMomentProfile f) :
    collisionWeak physicalImpact volume e f φ = (1/2)*physicalPair e f f φ := by
  unfold physicalPair fullPairing collisionWeak
  rw [integral_prod _ (fullPairing_integrable he he1 hC hf.1 hf.1 hφ hf.second hf.second hφ₁)]

end
end GranularLocal
