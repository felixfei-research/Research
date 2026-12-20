import FermionicCompactness.PureConstrainedLiminf

/-!
# Exact disjoint recombination produces a single complex pure state
The repaired density is not realized by a mixture. Disjointness makes
the exact complex probability add almost everywhere; Fubini sends this
identity to the true marginal. An exact target of mass N automatically
normalizes this state. No extra phase or positive-amplitude assumption.
-/
open MeasureTheory Filter Set Function
namespace FermionicRecovery
open FermionicCompactness
set_option maxHeartbeats 850000
variable {d n : ℕ}

private noncomputable def loadFirstParticleChart (d n : ℕ) :
    (PhysicalPoint d × (Fin n → PhysicalPoint d)) ≃ᵐ PhysicalConfig d n :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d) 0).symm

private theorem loadFirstParticleChart_preserving (d n : ℕ) :
    MeasurePreserving (loadFirstParticleChart d n)
      ((volume : Measure (PhysicalPoint d)).prod (remainingMeasure volume n)) volume := by
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => PhysicalPoint d)
    (0 : Fin (n+1))).symm _

private theorem loadFirstParticleChart_apply (z : PhysicalPoint d × (Fin n → PhysicalPoint d)) :
    loadFirstParticleChart d n z = Fin.cons z.1 z.2 := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [loadFirstParticleChart,MeasurableEquiv.piFinSuccAbove]

private theorem exact_density_mass_from_first_chart
    (u : PhysicalConfig d n → ℂ)
    (hI : Integrable (complexConfigurationProbability u) volume) :
    (∫ x, actualComplexPhysicalDensity u x) =
      ((n+1:ℕ):ℝ) * ∫ X, complexConfigurationProbability u X := by
  let L := loadFirstParticleChart d n
  let D := complexConfigurationProbability u
  have hMP := loadFirstParticleChart_preserving d n
  have hI' : Integrable (D ∘ L) ((volume : Measure (PhysicalPoint d)).prod (remainingMeasure volume n)) :=
    hMP.integrable_comp_of_integrable hI
  change (∫ x, ((n+1:ℕ):ℝ) * firstMarginalIntensity volume D x) = _
  rw [integral_const_mul]
  congr 1
  calc
    _ = ∫ z, (D ∘ L) z ∂((volume : Measure (PhysicalPoint d)).prod (remainingMeasure volume n)) := by
      simpa only [Function.comp_apply,L,loadFirstParticleChart_apply,firstMarginalIntensity] using
        (integral_prod _ hI').symm
    _ = _ := hMP.integral_comp' D

theorem literal_disjoint_probability_add
    (u v : PhysicalConfig d n → ℂ) (hDis : ∀ᵐ X ∂volume, u X = 0 ∨ v X = 0) :
    complexConfigurationProbability (u+v) =ᵐ[volume]
      (fun X => complexConfigurationProbability u X+complexConfigurationProbability v X) := by
  filter_upwards [hDis] with X hx
  change Complex.normSq (u X+v X) = Complex.normSq (u X)+Complex.normSq (v X)
  rcases hx with h | h <;> simp [h]

theorem literal_disjoint_one_body_marginal_add
    (u v : PhysicalConfig d n → ℂ)
    (hU : Integrable (complexConfigurationProbability u) volume)
    (hV : Integrable (complexConfigurationProbability v) volume)
    (hDis : ∀ᵐ X ∂volume, u X = 0 ∨ v X = 0) :
    actualComplexPhysicalDensity (u+v) =ᵐ[volume]
      (fun x => actualComplexPhysicalDensity u x+actualComplexPhysicalDensity v x) := by
  let L := loadFirstParticleChart d n
  let D : (PhysicalConfig d n → ℂ) → PhysicalConfig d n → ℝ := complexConfigurationProbability
  have hMP := loadFirstParticleChart_preserving d n
  have hFull := hMP.quasiMeasurePreserving.ae_eq (literal_disjoint_probability_add u v hDis)
  have hUV := Measure.ae_ae_of_ae_prod hFull
  have hFIU := (hMP.integrable_comp_of_integrable hU).prod_right_ae
  have hFIV := (hMP.integrable_comp_of_integrable hV).prod_right_ae
  filter_upwards [hUV,hFIU,hFIV] with x hx hU' hV'
  change ((n+1:ℕ):ℝ)*(∫ y : Fin n → PhysicalPoint d, D (u+v) (Fin.cons x y)
      ∂remainingMeasure volume n) =
    ((n+1:ℕ):ℝ)*(∫ y : Fin n → PhysicalPoint d, D u (Fin.cons x y)
      ∂remainingMeasure volume n) + ((n+1:ℕ):ℝ)*(∫ y : Fin n → PhysicalPoint d, D v (Fin.cons x y)
      ∂remainingMeasure volume n)
  have hDiff : (fun y : Fin n → PhysicalPoint d => D (u+v) (Fin.cons x y)) =ᵐ[remainingMeasure volume n]
      (fun y => D u (Fin.cons x y)+D v (Fin.cons x y)) := by
    simpa only [Function.comp_apply, loadFirstParticleChart_apply,D] using hx
  have huI : Integrable (fun y : Fin n → PhysicalPoint d => D u (Fin.cons x y))
      (remainingMeasure volume n) := by
    simpa only [Function.comp_apply,loadFirstParticleChart_apply,D] using hU'
  have hvI : Integrable (fun y : Fin n → PhysicalPoint d => D v (Fin.cons x y))
      (remainingMeasure volume n) := by
    simpa only [Function.comp_apply,loadFirstParticleChart_apply,D] using hV'
  rw [integral_congr_ae hDiff,integral_add huI hvI,mul_add]

theorem actual_spinless_antisymmetric_add
    (u v : PhysicalConfig d n → ℂ)
    (hu : complexSpinlessAntisymmetric u) (hv : complexSpinlessAntisymmetric v) :
    complexSpinlessAntisymmetric (u+v) := by
  intro σ
  filter_upwards [hu σ,hv σ] with X hU hV
  change u (X ∘ σ)+v (X ∘ σ) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ)*(u X+v X)
  rw [hU,hV,mul_add]

theorem pure_repair_is_one_normalized_exact_state
    (u v : PhysicalConfig d n → ℂ) (a : PhysicalPoint d → ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (hU : Integrable (complexConfigurationProbability u) volume)
    (hV : Integrable (complexConfigurationProbability v) volume)
    (hSu : complexSpinlessAntisymmetric u) (hSv : complexSpinlessAntisymmetric v)
    (hDis : ∀ᵐ X ∂volume, u X = 0 ∨ v X = 0)
    (hTarget : (fun x => actualComplexPhysicalDensity u x+actualComplexPhysicalDensity v x)
      =ᵐ[volume] fun x => a x^2)
    (hMass : (∫ x, a x^2) = ((n+1:ℕ):ℝ)) :
    Measurable (u+v) ∧ Integrable (complexConfigurationProbability (u+v)) volume ∧
    (∫ X, complexConfigurationProbability (u+v) X) = 1 ∧
    complexSpinlessAntisymmetric (u+v) ∧
    (actualComplexPhysicalDensity (u+v) =ᵐ[volume] fun x => a x^2) := by
  have hI : Integrable (complexConfigurationProbability (u+v)) volume :=
    (hU.add hV).congr (literal_disjoint_probability_add u v hDis).symm
  have hD := (literal_disjoint_one_body_marginal_add u v hU hV hDis).trans hTarget
  have hEq := exact_density_mass_from_first_chart (u+v) hI
  rw [integral_congr_ae hD,hMass] at hEq
  have hN : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hUnit : (∫ X, complexConfigurationProbability (u+v) X) = 1 := by
    apply mul_left_cancel₀ hN.ne'
    simpa only [mul_one] using hEq.symm
  exact ⟨hu.add hv,hI,hUnit,actual_spinless_antisymmetric_add u v hSu hSv,hD⟩

end FermionicRecovery
