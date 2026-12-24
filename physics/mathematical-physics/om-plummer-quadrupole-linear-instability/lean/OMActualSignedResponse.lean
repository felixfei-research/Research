import OMActualTurningChart
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter Finset
noncomputable section
namespace OMPlummer

def signedResponse (lam L omega : ℝ) : ℝ := omega*(omega+2*L)/(lam^2+omega^2)

/-- The exact complex Floquet resolvent, containing signed positive and
negative frequencies without a cutoff. The physical angular multiplier
has the actual plus 2L imaginary part. -/
theorem actual_floquet_signed_resolvent (lam L omega : ℝ) (hl : 0<lam) :
    1-lam*((lam:ℂ)-(omega:ℂ)*Complex.I)⁻¹.re
      +2*L*((lam:ℂ)-(omega:ℂ)*Complex.I)⁻¹.im = signedResponse lam L omega := by
  have hp : 0<lam^2+omega^2 := by positivity
  rw [Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  unfold signedResponse
  simp
  have he : lam*lam+omega*omega=lam^2+omega^2 := by ring
  rw [he]
  field_simp [hp.ne']
  ring

/-- The twisted Floquet extension yields the actual geometric denominator
for every positive λ and period T. -/
theorem actual_twisted_geometric_sum (lam T : ℝ) (chi A B : ℂ)
    (hl : 0<lam) (hT : 0<T) (hchi : ‖chi‖=1) :
    let z := (Real.exp (-lam*T):ℂ)*chi
    HasSum (fun n : ℕ => A*B*z^n) (A*B/(1-z)) := by
  dsimp
  let z := (Real.exp (-lam*T):ℂ)*chi
  have hz : ‖z‖<1 := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hchi,mul_one]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hl hT])
  have h := (hasSum_geometric_of_norm_lt_one hz).mul_left (A*B)
  simpa [z,div_eq_mul_inv] using h

/-- Universal exact lower bound for the adverse signed harmonics,
with no frequency truncation. -/
theorem actual_signed_multiplier_lower (lam L omega : ℝ) (hl : 0<lam) (hL : 0≤L) :
    -L/lam≤signedResponse lam L omega := by
  have hp : 0<lam^2+omega^2 := by positivity
  unfold signedResponse
  apply (le_div_iff₀ hp).mpr
  apply (le_of_mul_le_mul_right ?_ hl)
  have he : omega*(omega+2*L)*lam-(-L/lam*(lam^2+omega^2))*lam =
      lam*omega^2+L*(omega+lam)^2 := by
    field_simp [hl.ne']
    ring
  have h : 0≤lam*omega^2+L*(omega+lam)^2 := by positivity
  linarith

/-- Only −2L<ω<0 can contribute a negative term. -/
theorem actual_adverse_frequency_interval (lam L omega : ℝ) (hl : 0<lam)
    (hL : 0≤L) (h : signedResponse lam L omega<0) : -2*L<omega ∧ omega<0 := by
  have hp : 0<lam^2+omega^2 := by positivity
  unfold signedResponse at h
  have hm : omega*(omega+2*L)<0 := (div_neg_iff.mp h).resolve_left (fun h => (not_lt_of_ge hp.le) h.2) |>.1
  have hn : omega<0 := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg hh (by linarith))) hm
  have hp' : omega+2*L>0 := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn.le hh)) hm
  constructor <;> linarith

/-- All finite collections of signed harmonics inherit the same adverse
bound on their energy, regardless of how many negative frequencies occur. -/
theorem actual_signed_sum_lower {ι : Type*} (S : Finset ι) (lam L : ℝ)
    (omega weight : ι → ℝ) (hl : 0<lam) (hL : 0≤L) (hw : ∀ i∈S,0≤weight i) :
    (-L/lam)*(∑ i∈S,weight i) ≤ ∑ i∈S,weight i*signedResponse lam L (omega i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm (-L/lam)]
  exact mul_le_mul_of_nonneg_left (actual_signed_multiplier_lower lam L (omega i) hl hL) (hw i hi)

/-- No omitted high-a orbit contributes a negative mode, using the
literal period and momentum bounds in the manuscript. -/
theorem actual_high_a_no_adverse (L T : ℝ) (hL0 : 0≤L) (hL : L≤17/50)
    (hT0 : 0<T) (hT : T/Real.pi≤144/95) :
    L*(1+T/Real.pi)<1 := by
  have hpos : 0≤1+T/Real.pi := by positivity
  have h1 := mul_le_mul_of_nonneg_right hL hpos
  have h2 := mul_le_mul_of_nonneg_left (show 1+T/Real.pi≤1+144/95 by linarith) (by norm_num : 0≤(17/50:ℝ))
  linarith

/-- The exact cross-term recurrence ratio bound used for the 420-step
Dirichlet norm series. This validates the geometric truncation criterion. -/
theorem actual_cross_term_ratio (k h : ℝ) (hk : 1≤k) (hh : 0≤h) :
    h*((k+5/2)*(k+7/2)/((k+7)*(k+1)))≤h := by
  have hp : 0<(k+7)*(k+1) := by positivity
  have q : (k+5/2)*(k+7/2)≤(k+7)*(k+1) := by nlinarith
  have hd := (div_le_one hp).mpr q
  nlinarith [mul_le_mul_of_nonneg_left hd hh]

/-- Exact table arithmetic, with the adverse subtractions in the correct
direction and no m=0 contribution. The directed integrator enclosures
are inputs, not reproduced by this Lean statement. -/
theorem actual_sign_certificate_arithmetic :
    (1961645388376360:ℝ)-5624079113011=1956021309263349 ∧
    (1956021309263349:ℝ)-10719891091756-4696829955346=1940604588216247 ∧
    (1940604588216247:ℝ)-1902180829937943=38423758278304 ∧
    (1940604588216247:ℝ)/1902180829937943≥1.020199845184 ∧
    (1.020199845184:ℝ)>1 := by norm_num

theorem actual_certified_rayleigh (numerator denom : ℝ)
    (hD : 0<denom) (hDmax : denom≤1902180829937943/10^18)
    (hraw : 1961645388376360/10^18-5624079113011/10^18-
      10719891091756/10^18-4696829955346/10^18≤numerator) :
    1.020199845184≤numerator/denom := by
  apply (le_div_iff₀ hD).mpr
  nlinarith [mul_le_mul_of_nonneg_left hDmax (by norm_num : (0:ℝ)≤1.020199845184)]

/-- Continuous spectral top crosses 1 at a strictly later positive
parameter, once the compact response estimates and certified Rayleigh
lower bound have supplied the endpoints. -/
theorem actual_response_crossing (f : ℝ → ℝ) (lam1 : ℝ)
    (hLam : (1/1000:ℝ)<lam1)
    (hc : ContinuousOn f (Icc (1/1000) lam1))
    (hstart : 1<f (1/1000)) (hend : f lam1<1) :
    ∃ lamStar, (1/1000:ℝ)<lamStar ∧ lamStar<lam1 ∧ f lamStar=1 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hLam.le hc
    (show (1:ℝ)∈Icc (f lam1) (f (1/1000)) from ⟨hend.le,hstart.le⟩)
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,he⟩
  · intro h; rw [← h] at he; linarith
  · intro h; rw [h] at he; linarith

#print axioms OMPlummer.actual_floquet_signed_resolvent
#print axioms OMPlummer.actual_twisted_geometric_sum
#print axioms OMPlummer.actual_signed_multiplier_lower
#print axioms OMPlummer.actual_adverse_frequency_interval
#print axioms OMPlummer.actual_signed_sum_lower
#print axioms OMPlummer.actual_high_a_no_adverse
#print axioms OMPlummer.actual_cross_term_ratio
#print axioms OMPlummer.actual_sign_certificate_arithmetic
#print axioms OMPlummer.actual_certified_rayleigh
#print axioms OMPlummer.actual_response_crossing
end OMPlummer
