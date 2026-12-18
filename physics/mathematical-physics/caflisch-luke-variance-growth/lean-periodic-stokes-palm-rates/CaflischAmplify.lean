import CaflischEligible
import CaflischEnergy
import CaflischLuke
open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace
namespace CaflischStokes

noncomputable def frob {ι : Type*} [Fintype ι] (D : ι → ι → ℝ) : ℝ := ∑ i,∑ j,(D i j)^2
noncomputable def quadratic {ι : Type*} [Fintype ι] (D : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ i,∑ j,f i*D i j*f j

theorem actual_sine_frobenius_bound {d m : ℕ} {K : Type*} [Fintype K]
    (hm : 0 < m) (k : K → Fin d → ℤ) (φ : K → ℝ)
    (hI : Function.Injective k)
    (hopp : ∀ i j, k i ≠ fun l => -k j l)
    (hn : ∀ i, 0 < length (k i))
    (hs : ∀ i, 2*length (k i) < m)
    (D : (Fin d → Fin m) → (Fin d → Fin m) → ℝ) (hD : ∀ i, D i i = 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ j, B/(length (k j))^2 ≤ quadratic D (sineProbe (φ j) (k j))) :
    (B/((m:ℝ)^d/2))^2*(∑ j, ((length (k j))^4)⁻¹) ≤ frob D := by
  let f (i : K) : (Fin d → Fin m) → ℝ := sineProbe (φ i) (k i)
  have hn0 (i : K) : ∃ j, k i j ≠ 0 := by
    by_contra! hz
    have hh : length (k i) = 0 := by simp [length,sqNorm,hz]
    exact (hn i).ne' hh
  have hnorm (i : K) : CaflischLuke.nsq (f i) = (m:ℝ)^d/2 :=
    normsq_no_alias hm (k i) (φ i) (hs i) (hn0 i)
  have hmP : 0 < (m:ℝ)^d/2 := by positivity
  have ho : Pairwise (fun i j => ∑ x, f i x*f j x = 0) := by
    intro i j hij
    obtain ⟨hd,hh⟩ := small_frequency_separation hm (k i) (k j)
      (by linarith [hs i, hs j]) (fun hd => hij (hI hd)) (hopp i j)
    exact sine_probe_orthogonality hm _ _ _ _ hd hh
  have hbs := CaflischLuke.probe_bessel f (fun i => hnorm i ▸ hmP) ho D hD
  refine le_trans ?_ hbs
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [hnorm i]
  have hq : (B/(length (k i))^2)^2 ≤ (quadratic D (f i))^2 :=
    pow_le_pow_left₀ (by positivity) (hQ i) 2
  calc
    _ = (B/(length (k i))^2)^2/(((m:ℝ)^d/2)^2) := by
      field_simp [(hn i).ne',hmP.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hq (by positivity)

theorem response_to_spectral_quadratic {ι : Type*} [Fintype ι] (D : ι → ι → ℝ) (f : ι → ℝ)
    {d : ℕ} {L p b B A E : ℝ} (hL : 0 < L) (hp : 0 < p) (hb : 0 < b)
    (hB : 0 < B) (hA : 0 ≤ A) (hE : B^2*L^(d+2)/E ≤ A)
    (hInf : b*A - (b*B^2/2)*L^(d+1) ≤ p^2*quadratic D f)
    {z : ℝ} (hz : 0 < z) (hEz : E = z^2) (hsmall : z^2 ≤ L) :
    (b*B^2/(2*p^2))*L^(d+2)/z^2 ≤ quadratic D f := by
  subst E
  have hk : L^(d+1) ≤ (L^(d+2))/z^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hz)).2
    rw [show d+2=(d+1)+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_left hsmall (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hE hb.le
  have h₂ := mul_le_mul_of_nonneg_left hk (show 0 ≤ b*B^2/2 by positivity)
  have hEqL : b*(B^2*L^(d+2)/z^2) = 2*((b*B^2/2)*(L^(d+2)/z^2)) := by ring
  rw [hEqL] at h₁
  have hh : (b*B^2/2)*(L^(d+2)/z^2) ≤ p^2*quadratic D f := by
    linarith only [h₁,h₂,hInf]
  have hp₀ : 0 < p^2 := sq_pos_of_pos hp
  have hEq : (b*B^2/(2*p^2))*L^(d+2)/z^2*p^2 = (b*B^2/2)*(L^(d+2)/z^2) := by
    field_simp [hp.ne',hz.ne']
  refine le_of_mul_le_mul_right ?_ hp₀
  rw [hEq]
  simpa only [mul_comm (quadratic D f)] using hh

end CaflischStokes
