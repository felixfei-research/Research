import LondonMarginalMoments
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter Finset
open scoped BigOperators
namespace LondonUniform
noncomputable section

def volumePair : Measure (E3×E3) := (volume : Measure E3).prod volume

/-- Taylor subtraction keeps all terms constant or linear in at least one
variable. The remainder bound is a pointwise fourth-derivative input, not
a presumed estimate of the integrated interaction. -/
theorem actual_cross_coulomb_cancellation_and_weighted_bound
    (τ σ : E3→ℝ) (r : ℝ) (e : E3)
    (A B : E3→ℝ) (C D : Fin 3→E3→ℝ) (Remainder : E3×E3→ℝ)
    (K : ℝ) (hK : 0≤K) (hr : 0<r)
    (hτ0 : ∫ x,τ x=0) (hσ0 : ∫ z,σ z=0)
    (hτEven : ∀ x,τ (-x)=τ x) (hσEven : ∀ x,σ (-x)=σ x)
    (hτ : Integrable τ volume) (hσ : Integrable σ volume)
    (hτw : Integrable (fun x=>‖x‖^2*|τ x|) volume)
    (hσw : Integrable (fun x=>‖x‖^2*|σ x|) volume)
    (hAi : Integrable (fun z=>A z*σ z) volume)
    (hBi : Integrable (fun x=>B x*τ x) volume)
    (hCi : ∀ j,Integrable (fun z=>C j z*σ z) volume)
    (hDi : ∀ j,Integrable (fun x=>D j x*τ x) volume)
    (hτj : ∀ j : Fin 3,Integrable (fun x=>x j*τ x) volume)
    (hσj : ∀ j : Fin 3,Integrable (fun z=>z j*σ z) volume)
    (hDecomp : ∀ᵐ p ∂volumePair, τ p.1 ≠ 0 → σ p.2 ≠ 0 →
       ‖r • e+p.2-p.1‖⁻¹ = A p.2+B p.1+
         (∑ j,p.1 j*C j p.2)+(∑ j,D j p.1*p.2 j)+Remainder p)
    (hRem : ∀ᵐ p ∂volumePair, τ p.1 ≠ 0 → σ p.2 ≠ 0 →
      |Remainder p| ≤ K/r^5*‖p.1‖^2*‖p.2‖^2)
    (hRI : Integrable (fun p=> Remainder p*τ p.1*σ p.2) volumePair) :
    |∫ p,‖r • e+p.2-p.1‖⁻¹*τ p.1*σ p.2 ∂volumePair| ≤
      K/r^5*(∫ x,‖x‖^2*|τ x|)*(∫ z,‖z‖^2*|σ z|) := by
  let F (p : E3×E3) := τ p.1*(A p.2*σ p.2)
  let G (p : E3×E3) := (B p.1*τ p.1)*σ p.2
  let U (j : Fin 3) (p : E3×E3) := (p.1 j*τ p.1)*(C j p.2*σ p.2)
  let V (j : Fin 3) (p : E3×E3) := (D j p.1*τ p.1)*(p.2 j*σ p.2)
  let f (p : E3×E3) := ‖r • e+p.2-p.1‖⁻¹*τ p.1*σ p.2
  let g (p : E3×E3) := Remainder p*τ p.1*σ p.2
  have hD : f =ᵐ[volumePair] fun p => F p+G p+(∑ j,U j p)+(∑ j,V j p)+g p := by
    filter_upwards [hDecomp] with p hp
    unfold f F G U V g
    by_cases ht : τ p.1=0
    · simp [ht]
    by_cases hs : σ p.2=0
    · simp [hs]
    rw [hp ht hs]
    simp only [add_mul,Finset.sum_mul]
    have hU' : (∑ j : Fin 3,p.1 j * C j p.2 * τ p.1 * σ p.2) =
        ∑ j : Fin 3,p.1 j * τ p.1 * (C j p.2 * σ p.2) :=
      sum_congr rfl (fun j _ => by ring)
    have hV' : (∑ j : Fin 3,D j p.1 * p.2 j * τ p.1 * σ p.2) =
        ∑ j : Fin 3,D j p.1 * τ p.1 * (p.2 j * σ p.2) :=
      sum_congr rfl (fun j _ => by ring)
    rw [hU',hV']
    ring
  have hiF : Integrable F volumePair := hτ.mul_prod hAi
  have hiG : Integrable G volumePair := hBi.mul_prod hσ
  have hiU j : Integrable (U j) volumePair := (hτj j).mul_prod (hCi j)
  have hiV j : Integrable (V j) volumePair := (hDi j).mul_prod (hσj j)
  have iU := integrable_finset_sum Finset.univ (fun j _=>hiU j)
  have iV := integrable_finset_sum Finset.univ (fun j _=>hiV j)
  have hF : ∫ p,F p ∂volumePair=0 := by
    change (∫ p,τ p.1*(A p.2*σ p.2) ∂volumePair)=0
    unfold volumePair
    rw [show _ = _ from integral_prod_mul τ (fun z=>A z*σ z), hτ0,zero_mul]
  have hG : ∫ p,G p ∂volumePair=0 := by
    change (∫ p,(B p.1*τ p.1)*σ p.2 ∂volumePair)=0
    unfold volumePair
    rw [show _ = _ from integral_prod_mul (fun x=>B x*τ x) σ,hσ0,mul_zero]
  have hU j : ∫ p,U j p ∂volumePair=0 := by
    change (∫ p,(p.1 j*τ p.1)*(C j p.2*σ p.2) ∂volumePair)=0
    unfold volumePair
    rw [show _ = _ from integral_prod_mul (fun x=>x j*τ x) (fun z=>C j z*σ z),
      even_density_coordinate_moment_zero τ hτEven j,zero_mul]
  have hV j : ∫ p,V j p ∂volumePair=0 := by
    change (∫ p,(D j p.1*τ p.1)*(p.2 j*σ p.2) ∂volumePair)=0
    unfold volumePair
    rw [show _ = _ from integral_prod_mul (fun x=>D j x*τ x) (fun z=>z j*σ z),
      even_density_coordinate_moment_zero σ hσEven j,mul_zero]
  have hInt : (∫ p,f p ∂volumePair)=∫ p,g p ∂volumePair := by
    rw [integral_congr_ae hD]
    let su : E3×E3 → ℝ := fun p => ∑ j, U j p
    let sv : E3×E3 → ℝ := fun p => ∑ j, V j p
    change integral volumePair (F+G+su+sv+g) = integral volumePair g
    have x1 : integral volumePair (F+G+su+sv+g) =
        integral volumePair (F+G+su+sv)+integral volumePair g :=
      integral_add (((hiF.add hiG).add iU).add iV) hRI
    have x2 : integral volumePair (F+G+su+sv) =
        integral volumePair (F+G+su)+integral volumePair sv :=
      integral_add ((hiF.add hiG).add iU) iV
    have x3 : integral volumePair (F+G+su) =
        integral volumePair (F+G)+integral volumePair su := integral_add (hiF.add hiG) iU
    have x4 : integral volumePair (F+G) = integral volumePair F + integral volumePair G :=
      integral_add hiF hiG
    rw [x1,x2,x3,x4,hF,hG]
    have zU : integral volumePair su=0 := by
      unfold su
      rw [integral_finset_sum _ (fun j _ => hiU j)]
      simp [hU]
    have zV : integral volumePair sv=0 := by
      unfold sv
      rw [integral_finset_sum _ (fun j _ => hiV j)]
      simp [hV]
    simp [zU,zV]
  change |∫ p, f p ∂volumePair| ≤ _
  rw [hInt]
  let w (p : E3×E3) := (‖p.1‖^2*|τ p.1|)*(‖p.2‖^2*|σ p.2|)
  have hIw : Integrable w volumePair := hτw.mul_prod hσw
  have hB : ∫ p,|g p| ∂volumePair ≤ ∫ p,(K/r^5)*w p ∂volumePair := by
    apply integral_mono_ae (by simpa only [Real.norm_eq_abs] using hRI.norm)
      (hIw.const_mul _)
    filter_upwards [hRem] with p hp
    unfold g w
    rw [abs_mul,abs_mul]
    by_cases ht : τ p.1=0
    · simp [ht]
    by_cases hs : σ p.2=0
    · simp [hs]
    calc
      _ ≤ (K/r^5*‖p.1‖^2*‖p.2‖^2) * |τ p.1| * |σ p.2| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp ht hs) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ p,|g p| ∂volumePair := abs_integral_le_integral_abs
    _ ≤ _ := hB
    _ = _ := by
      rw [integral_const_mul]
      unfold w
      unfold volumePair
      rw [show _ = _ from integral_prod_mul (fun x=>‖x‖^2*|τ x|) (fun z=>‖z‖^2*|σ z|)]
      ring

#print axioms actual_cross_coulomb_cancellation_and_weighted_bound
end
end LondonUniform
