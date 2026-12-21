import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Certificate for the measurable slack-set locality step at the end of
Iwaniec–Martin Section 2. Uses literal differences of representatives
and the translated measurable-set indicator, not an assumed locality or
chain rule. The actual torus Fourier arguments discharge separately
the two square-integral limits appearing at the precise interface. -/
noncomputable section
namespace HodgeContactLocality
open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

def chi (S : Set X) : X → ℝ := S.indicator (fun _ => (1:ℝ))

def actualDQ (T : ℕ → X → X) (step : ℕ → ℝ) (h : X → E)
    (n : ℕ) (x : X) : E :=
  (step n)⁻¹ • (h (T n x)-h x)

def indicatorDelta (T : ℕ → X → X) (S : Set X) (n : ℕ) (x : X) : ℝ :=
  chi S (T n x)-chi S x

private theorem along_preserving {F : Type*} [NormedAddCommGroup F]
    {μ : Measure X} {u : X→F} (hu : MemLp u 2 μ) {T : X→X}
    (hT : MeasurePreserving T μ μ) : MemLp (u ∘ T) 2 μ := by
  first
  | exact hu.comp_measurePreserving hT
  | have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    exact (memLp_two_iff_integrable_sq_norm
      (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
        hT.quasiMeasurePreserving)).mpr (hT.integrable_comp_of_integrable hi)

private theorem chi_memLp {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) : MemLp (chi S) 2 μ := by
  have hc : MemLp (fun _ : X => (1:ℝ)) 2 μ := memLp_const _
  exact hc.indicator hS

private theorem restricted_norm_pointwise {S : Set X} {T : ℕ → X → X}
    {step : ℕ → ℝ} {h g : X → E} {x : X} {n : ℕ}
    (hhere : x ∈ S → h x=0) (hthere : T n x ∈ S → h (T n x)=0) :
    S.indicator (fun x => ‖g x‖) x ≤
      ‖actualDQ T step h n x-g x‖+‖g x‖*|indicatorDelta T S n x| := by
  classical
  by_cases hx : x ∈ S
  · by_cases ht : T n x ∈ S
    · simp [chi,indicatorDelta,actualDQ,hx,ht,hhere hx,hthere ht]
    · simp [chi,indicatorDelta,hx,ht] <;> positivity
  · simpa [hx] using
      (show 0≤‖actualDQ T step h n x-g x‖+‖g x‖*|indicatorDelta T S n x| by positivity)

/-- Actual finite-difference locality on any measurable set. -/
theorem weak_locality_of_actual_DQ {μ : Measure X} [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S)
    (T : ℕ → X → X) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (step : ℕ → ℝ) (h g : X → E)
    (hL2 : MemLp h 2 μ) (gL2 : MemLp g 2 μ)
    (hz : ∀ᵐ x ∂μ, x ∈ S → h x=0)
    (hDQ : Tendsto (fun n => ∫ x, ‖actualDQ T step h n x-g x‖^2 ∂μ)
      atTop (𝓝 (0:ℝ)))
    (hχ : Tendsto (fun n => ∫ x, (indicatorDelta T S n x)^2 ∂μ)
      atTop (𝓝 (0:ℝ))) :
    ∀ᵐ x ∂μ, x ∈ S → g x=0 := by
  classical
  let a : X→ℝ := S.indicator (fun x => ‖g x‖)
  let I : ℝ := ∫ x, a x ∂μ
  let J : ℝ := ∫ x, ‖g x‖^2 ∂μ
  have a_nonneg (x : X) : 0≤a x := by
    by_cases hx : x∈S
    · simpa [a,hx] using norm_nonneg (g x)
    · simp [a,hx]
  have a_int : Integrable a μ :=
    ((memLp_one_iff_integrable).mp (gL2.norm.mono_exponent (by norm_num))).indicator hS
  have J_int : Integrable (fun x => ‖g x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm gL2.aestronglyMeasurable).mp gL2
  have J_nonneg : 0≤J := integral_nonneg (fun _ => sq_nonneg _)
  have I_nonneg : 0≤I := integral_nonneg a_nonneg
  have e_int (n : ℕ) : Integrable (fun x => ‖actualDQ T step h n x-g x‖^2) μ := by
    have hp : MemLp (actualDQ T step h n) 2 μ :=
      ((along_preserving hL2 (hT n)).sub hL2).const_smul _
    have hE := hp.sub gL2
    exact (memLp_two_iff_integrable_sq_norm hE.aestronglyMeasurable).mp hE
  have d_int (n : ℕ) : Integrable (fun x => (indicatorDelta T S n x)^2) μ := by
    have hc := chi_memLp (μ := μ) hS
    exact ((along_preserving hc (hT n)).sub hc).integrable_sq
  have main (ε : ℝ) (hε : 0<ε) : (2*ε)*I≤ε^2+ε^2*J := by
    have hn (n : ℕ) :
        (2*ε)*I ≤ ε^2+ε^2*J +(∫ x, ‖actualDQ T step h n x-g x‖^2 ∂μ) +
          ∫ x, (indicatorDelta T S n x)^2 ∂μ := by
      have hpoint : ∀ᵐ x ∂μ, (2*ε)*a x ≤
          ε^2+ε^2*‖g x‖^2+‖actualDQ T step h n x-g x‖^2+(indicatorDelta T S n x)^2 := by
        have hzT : ∀ᵐ x ∂μ, T n x∈S → h (T n x)=0 :=
          (hT n).quasiMeasurePreserving.ae hz
        filter_upwards [hz,hzT] with x hx hy
        have hraw : a x ≤ ‖actualDQ T step h n x-g x‖+‖g x‖*|indicatorDelta T S n x| :=
          restricted_norm_pointwise (T := T) (step := step) (n := n) (g := g) hx hy
        have hscaled := mul_le_mul_of_nonneg_left hraw (by positivity : 0≤2*ε)
        have hsq : |indicatorDelta T S n x|^2=(indicatorDelta T S n x)^2 := sq_abs _
        nlinarith only [hscaled,hsq,sq_nonneg (‖actualDQ T step h n x-g x‖-ε),
          sq_nonneg (ε*‖g x‖-|indicatorDelta T S n x|)]
      have hConst : Integrable (fun _ : X => ε^2) μ := integrable_const _
      have hJmul := J_int.const_mul (ε^2)
      have hJplus : Integrable (fun x : X => ε^2+ε^2*‖g x‖^2) μ := hConst.add hJmul
      have hEp : Integrable (fun x : X =>
          ε^2+ε^2*‖g x‖^2+‖actualDQ T step h n x-g x‖^2) μ := hJplus.add (e_int n)
      have hbounded := integral_mono_ae (a_int.const_mul (2*ε)) (hEp.add (d_int n)) hpoint
      simp only [Pi.add_apply] at hbounded
      rw [integral_const_mul,integral_add hEp (d_int n),integral_add hJplus (e_int n),
        integral_add hConst hJmul,integral_const_mul] at hbounded
      simpa [I,J,integral_const] using hbounded
    have hl : Tendsto
        (fun n => ε^2+ε^2*J+(∫ x, ‖actualDQ T step h n x-g x‖^2 ∂μ)+
          ∫ x, (indicatorDelta T S n x)^2 ∂μ) atTop (𝓝 (ε^2+ε^2*J)) := by
      simpa only [add_zero] using ((tendsto_const_nhds.add hDQ).add hχ)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hl (Eventually.of_forall hn)
  have hzero : I=0 := by
    by_contra hI
    have hI' : 0<I := lt_of_le_of_ne I_nonneg (fun he => hI he.symm)
    have hJ' : 0<1+J := by linarith only [J_nonneg]
    let ε := I/(1+J)
    have hε : 0<ε := div_pos hI' hJ'
    have hεJ : ε*(1+J)=I := div_mul_cancel₀ _ hJ'.ne'
    have hr : ε^2+ε^2*J=ε*I := by
      calc
        _ = ε*(ε*(1+J)) := by ring
        _ = _ := by rw [hεJ]
    have hk := main ε hε
    rw [hr] at hk
    nlinarith only [hk, mul_pos hε hI']
  have ha0 : a =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall a_nonneg) a_int).mp hzero
  filter_upwards [ha0] with x hx hxs
  apply norm_eq_zero.mp
  simpa [a,hxs] using hx

/-- Literal normalized Haar translations for the paper; translation
invariance is provided by the actual group measure, not an input.
The caller supplies the two square-integral limits. -/
theorem literal_periodic_weak_locality {d : Type*} [Fintype d]
    {S : Set (UnitAddTorus d)} (hS : MeasurableSet S)
    (y : ℕ → UnitAddTorus d) (step : ℕ→ℝ) (h g : UnitAddTorus d→E)
    (hL2 : MemLp h 2 (volume : Measure (UnitAddTorus d)))
    (gL2 : MemLp g 2 (volume : Measure (UnitAddTorus d)))
    (hz : ∀ᵐ x ∂volume, x∈S → h x=0)
    (hDQ : Tendsto (fun n => ∫ x, ‖(step n)⁻¹ • (h (x+y n)-h x)-g x‖^2
      ∂(volume : Measure (UnitAddTorus d))) atTop (𝓝 (0:ℝ)))
    (hχ : Tendsto (fun n => ∫ x, (chi S (x+y n)-chi S x)^2
      ∂(volume : Measure (UnitAddTorus d))) atTop (𝓝 (0:ℝ))) :
    ∀ᵐ x ∂volume, x∈S → g x=0 := by
  letI : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)),ENNReal.ofReal_one,one_smul]
    infer_instance
  letI : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := by
    rw [volume_pi]
    infer_instance
  exact weak_locality_of_actual_DQ hS (fun n x=>x+y n)
    (fun n=>measurePreserving_add_right volume (y n)) step h g hL2 gL2 hz hDQ hχ

#print axioms HodgeContactLocality.weak_locality_of_actual_DQ
#print axioms HodgeContactLocality.literal_periodic_weak_locality
end HodgeContactLocality
