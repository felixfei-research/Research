import NeutralFrohlichActualParticleProductChart
import NeutralFrohlichActualDisjointGram
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual square-integrable bosonic coordinates and one-slot smearing.
The sector measures are genuine finite Lebesgue products. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace NeutralFrohlichFock
open NeutralFrohlichGram
open NeutralFrohlichSplit

abbrev Sector (n : ℕ) := Fin n → PhysSpace
abbrev ν (n : ℕ) : Measure (Sector n) := particleVolume (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def slot {n : ℕ} (i : Fin (n+1)) :
    Sector (n+1) ≃ᵐ (PhysSpace × Sector n) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => PhysSpace) i

theorem slot_mp {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (slot i) (ν (n+1)) ((volume : Measure PhysSpace).prod (ν n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure PhysSpace)) i

theorem slot_fst {n : ℕ} (i : Fin (n+1)) (z : Sector (n+1)) :
    (slot i z).1 = z i := rfl
theorem slot_snd {n : ℕ} (i : Fin (n+1)) (z : Sector (n+1)) :
    (slot i z).2 = i.removeNth z := rfl

def placement {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector n → E)
    (i : Fin (n+1)) (z : Sector (n+1)) : E :=
  f (z i) • ψ (i.removeNth z)

def contraction {n : ℕ} (f : PhysSpace → ℝ) (ψ : Sector (n+1) → E)
    (z : Sector n) : E :=
  ∫ x, f x • ψ (Fin.cons x z)

/-- A placement in any actual phonon coordinate lies in L². -/
theorem placement_memLp_norm {n : ℕ} (i : Fin (n+1)) (f : PhysSpace → ℝ)
    (ψ : Sector n → E) (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 (ν n)) :
    MemLp (placement f ψ i) 2 (ν (n+1)) ∧
    (∫ z, ‖placement f ψ i z‖ ^ 2 ∂ν (n+1)) =
      (∫ x, ‖f x‖ ^ 2) * (∫ z, ‖ψ z‖ ^ 2 ∂ν n) := by
  let μ : Measure PhysSpace := volume
  let g : PhysSpace × Sector n → E := fun z => f z.1 • ψ z.2
  have ha : AEStronglyMeasurable g (μ.prod (ν n)) :=
    (hf.1.comp_fst).smul (hψ.1.comp_snd)
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.1).1 hf
  have hψ2 := (memLp_two_iff_integrable_sq_norm hψ.1).1 hψ
  have hprod : Integrable (fun z : PhysSpace × Sector n => ‖g z‖ ^ 2) (μ.prod (ν n)) := by
    simpa only [g, norm_smul, mul_pow] using hf2.mul_prod hψ2
  have hg := (memLp_two_iff_integrable_sq_norm ha).2 hprod
  constructor
  · exact hg.comp_measurePreserving (slot_mp i)
  · change (∫ z, ‖g (slot i z)‖ ^ 2 ∂ν (n+1)) = _
    rw [(slot_mp i).integral_comp (slot i).measurableEmbedding (fun z => ‖g z‖ ^ 2)]
    simp only [g, norm_smul, mul_pow]
    exact integral_prod_mul (fun x : PhysSpace => ‖f x‖ ^ 2) (fun z : Sector n => ‖ψ z‖ ^ 2)

/-- One-coordinate contraction is square-integrable and has the sharp
Cauchy bound in the true product measure, including the vacuum sector. -/
theorem contraction_memLp_norm {n : ℕ} (f : PhysSpace → ℝ)
    (ψ : Sector (n+1) → E) (hf : MemLp f 2 volume)
    (hψ : MemLp ψ 2 (ν (n+1))) :
    MemLp (contraction f ψ) 2 (ν n) ∧
    (∫ z, ‖contraction f ψ z‖ ^ 2 ∂ν n) ≤
      (∫ x, ‖f x‖ ^ 2) * (∫ z, ‖ψ z‖ ^ 2 ∂ν (n+1)) := by
  let μ : Measure PhysSpace := volume
  let p : Sector n × PhysSpace → E := fun z => ψ (Fin.cons z.2 z.1)
  let e := (MeasurableEquiv.prodComm : Sector n × PhysSpace ≃ᵐ PhysSpace × Sector n).trans (slot (0 : Fin (n+1))).symm
  have hemp : MeasurePreserving e ((ν n).prod μ) (ν (n+1)) :=
    ((slot_mp (0 : Fin (n+1))).symm _).comp (Measure.measurePreserving_swap)
  have hpe : p = ψ ∘ e := by
    funext z
    change ψ (Fin.cons z.2 z.1) = ψ (Fin.insertNth (0 : Fin (n+1)) z.2 z.1)
    rw [Fin.insertNth_zero]
    rfl
  have hp : MemLp p 2 ((ν n).prod μ) := by rw [hpe]; exact hψ.comp_measurePreserving hemp
  have hp2 := (memLp_two_iff_integrable_sq_norm hp.1).1 hp
  have has : AEStronglyMeasurable (contraction f ψ) (ν n) :=
    ((hf.1.comp_snd).smul hp.1).integral_prod_right'
  have ha : ∀ᵐ z ∂ν n, MemLp (fun x => p (z,x)) 2 μ := by
    filter_upwards [hp2.prod_right_ae, hp.1.prodMk_left] with z hz hmeas
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 hz
  let F := ∫ x, ‖f x‖ ^ 2 ∂μ
  let k : Sector n → ℝ := fun z => F * ∫ x, ‖p (z,x)‖ ^ 2 ∂μ
  have hk : Integrable k (ν n) := hp2.integral_prod_left.const_mul F
  have hb : ∀ᵐ z ∂ν n, ‖contraction f ψ z‖ ^ 2 ≤ k z := by
    filter_upwards [ha] with z hz
    exact real_smul_integral_sq_le μ f (fun x => p (z,x)) hf hz
  have hc : Integrable (fun z => ‖contraction f ψ z‖ ^ 2) (ν n) :=
    hk.mono' (has.norm.pow 2) (by filter_upwards [hb] with z hz; simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖contraction f ψ z‖)] using hz)
  constructor
  · exact (memLp_two_iff_integrable_sq_norm has).2 hc
  · calc
      _ ≤ ∫ z, k z ∂ν n := integral_mono_ae hc hk hb
      _ = F * ∫ z, ‖p z‖ ^ 2 ∂(ν n).prod μ := by
        rw [integral_const_mul, integral_prod _ hp2]
      _ = _ := by
        rw [hpe]
        rw [← hemp.integral_comp e.measurableEmbedding (fun z => ‖ψ z‖ ^ 2)]
        rfl

end NeutralFrohlichFock
