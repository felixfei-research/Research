import BornInfeldCapClosure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set Filter
noncomputable section
namespace BornInfeldAtomicCaps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual Born--Infeld kinetic density and its displacement vector. -/
def kinetic (p : E) : ℝ := 1-Real.sqrt (1-‖p‖^2)
def displacement (p : E) : E := (Real.sqrt (1-‖p‖^2))⁻¹ • p

/-- Exact positive supporting-plane defect, including the boundary |q|=1.
It is the chord-distance identity on the upper Euclidean unit hemisphere. -/
theorem supporting_plane_exact (p q : E) (hp : ‖p‖ < 1) (hq : ‖q‖ ≤ 1) :
    kinetic q-kinetic p-inner ℝ (displacement p) (q-p) =
      (‖q-p‖^2+(Real.sqrt (1-‖q‖^2)-Real.sqrt (1-‖p‖^2))^2)/
       (2*Real.sqrt (1-‖p‖^2)) := by
  have hp0 := norm_nonneg p
  have hq0 := norm_nonneg q
  have hps : 0 < 1-‖p‖^2 := by nlinarith
  have hqs : 0 ≤ 1-‖q‖^2 := by nlinarith
  have a := Real.sq_sqrt hps.le
  have b := Real.sq_sqrt hqs
  have hs : 0 < Real.sqrt (1-‖p‖^2) := Real.sqrt_pos.2 hps
  unfold kinetic displacement
  rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_comm q p]
  field_simp [hs.ne']
  nlinarith

/-- Pointwise strong support bound. The same defect gives the paper's
strict uniqueness and quadratic-gradient convergence mechanism. -/
theorem supporting_plane_strong (p q : E) (hp : ‖p‖ < 1) (hq : ‖q‖ ≤ 1) :
    ‖q-p‖^2/2 ≤ kinetic q-kinetic p-inner ℝ (displacement p) (q-p) := by
  rw [supporting_plane_exact p q hp hq]
  have hps : 0 < 1-‖p‖^2 := by nlinarith [norm_nonneg p]
  have hs : 0 < Real.sqrt (1-‖p‖^2) := Real.sqrt_pos.2 hps
  have hs1 : Real.sqrt (1-‖p‖^2) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith
  apply (le_div_iff₀ (by linarith : 0 < 2*Real.sqrt (1-‖p‖^2))).mpr
  nlinarith [mul_le_mul_of_nonneg_left hs1 (sq_nonneg ‖q-p‖)]

/-- The supporting-plane inequality integrated with the exact weak-source
pairing. Integrability of the physical displacement against the test
gradient is stated, rather than hidden by an integral convention. -/
theorem weak_source_energy_lower {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : X → E) (ρU ρV : ℝ)
    (hp : ∀ᵐ x ∂μ, ‖p x‖ < 1) (hq : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1)
    (hKp : Integrable (fun x => kinetic (p x)) μ)
    (hKq : Integrable (fun x => kinetic (q x)) μ)
    (hD : Integrable (fun x => inner ℝ (displacement (p x)) (q x-p x)) μ)
    (hG : Integrable (fun x => ‖q x-p x‖^2) μ)
    (hweak : (∫ x, inner ℝ (displacement (p x)) (q x-p x) ∂μ) = ρV-ρU) :
    (1/2:ℝ)*(∫ x, ‖q x-p x‖^2 ∂μ) ≤
      ((∫ x, kinetic (q x) ∂μ)-ρV)-((∫ x, kinetic (p x) ∂μ)-ρU) := by
  have h := integral_mono_ae (hG.const_mul (1/2)) ((hKq.sub hKp).sub hD) (by
    filter_upwards [hp,hq] with x a b
    have hh := supporting_plane_strong (p x) (q x) a b
    change (1/2:ℝ)*‖q x-p x‖^2 ≤ kinetic (q x)-kinetic (p x)-inner ℝ (displacement (p x)) (q x-p x)
    linarith)
  change (∫ x, (1/2:ℝ)*‖q x-p x‖^2 ∂μ) ≤ (∫ x, kinetic (q x)-kinetic (p x)-inner ℝ (displacement (p x)) (q x-p x) ∂μ) at h
  have hsub := integral_sub (hKq.sub hKp) hD
  change (∫ x, kinetic (q x)-kinetic (p x)-inner ℝ (displacement (p x)) (q x-p x) ∂μ) = (∫ x, kinetic (q x)-kinetic (p x) ∂μ) - (∫ x, inner ℝ (displacement (p x)) (q x-p x) ∂μ) at hsub
  rw [integral_const_mul,hsub,integral_sub hKq hKp,hweak] at h
  linarith

/-- With baseline weak source and the geometric Lipschitz voltage bound,
the positive overload preserves the baseline minimizer and the same
quantitative gradient lower bound. -/
theorem positive_dipole_overload (Iu Iv Vu Vv ell G : ℝ)
    (hell : 0 ≤ ell) (hVu : Vu=2) (hVv : Vv≤2)
    (hbase : G/2≤Iv-Iu) :
    G/2≤(Iv-ell*Vv)-(Iu-ell*Vu) := by
  rw [hVu]
  nlinarith [mul_le_mul_of_nonneg_left hVv hell]

/-- Strict baseline minimizer is still the unique minimizing state after
positive overload on the voltage face. -/
theorem overload_unique {V : Type*} (I voltage : V → ℝ) (U : V) (ell : ℝ)
    (hvol : ∀ v, voltage v≤2) (hU : voltage U=2)
    (hstrict : ∀ v, v ≠ U → I U<I v) (hell : 0 ≤ ell) :
    ∀ v, v≠U → I U-ell*voltage U<I v-ell*voltage v := by
  intro v hv
  have h := hstrict v hv
  have huv := mul_le_mul_of_nonneg_left (hvol v) hell
  rw [hU]
  linarith

/-- Sharp onset of positive voltage saturation below baseline Q:
the energy on the saturation face differs from the baseline by a
constant, while the scaling variation gives a strictly lower competitor. -/
theorem below_threshold_unsaturated {V : Type*} (I voltage : V → ℝ)
    (U v w : V) (δ : ℝ) (hU : voltage U=2)
    (hbase : ∀ z, z≠U → I U<I z)
    (hvol : voltage v≤2)
    (hscale : I w+δ*voltage w<I U+δ*voltage U)
    (hmin : ∀ z, I v+δ*voltage v≤I z+δ*voltage z) :
    voltage v<2 := by
  by_contra! ht
  have hv : voltage v=2 := le_antisymm hvol ht
  have hlow := hmin w
  have hne : v≠U := by
    intro he
    rw [he] at hlow
    linarith
  have hs := hbase v hne
  rw [hv] at hlow
  rw [hU] at hscale
  linarith

/-- Baseline source and overloaded source give different weak equations
for the unchanged minimizer, via the same test separating the endpoints. -/
theorem weak_equation_overload_impossible {V T : Type*}
    (I voltage : V → ℝ) (Dtest : V → T → ℝ) (ρ dipole : T → ℝ)
    (U v : V) (η : T) (ell : ℝ)
    (hell : 0 < ell) (hV : ∀ z, voltage z≤2) (hU : voltage U=2)
    (hstrict : ∀ z, z≠U → I U<I z)
    (hbase : Dtest U η=ρ η) (hη : dipole η≠0)
    (hmin : ∀ z, I v-ell*voltage v≤I z-ell*voltage z)
    (hweak : Dtest v η=ρ η+ell*dipole η) : False := by
  have hv : v=U := by
    by_contra hn
    exact (not_lt_of_ge (hmin U)) (overload_unique I voltage U ell hV hU hstrict hell.le v hn)
  rw [hv,hbase] at hweak
  have hzero : ell*dipole η=0 := by linarith
  exact (mul_ne_zero hell.ne' hη) hzero

/-- Stability estimate of Eq. (gradient) once strong support/convexity
provides the half-squared norm gap and the actual mollifier comparison
gives the two-sided energy bound. -/
theorem mollifier_gradient_bound (G Ij I0 eps M : ℝ)
    (hstrong : G/2≤Ij-I0) (hcompare : Ij-I0≤2*eps*M) :
    G≤4*eps*M := by linarith

#print axioms supporting_plane_exact
#print axioms supporting_plane_strong
#print axioms weak_source_energy_lower
#print axioms positive_dipole_overload
#print axioms overload_unique
#print axioms below_threshold_unsaturated
#print axioms weak_equation_overload_impossible
#print axioms mollifier_gradient_bound
end BornInfeldAtomicCaps

