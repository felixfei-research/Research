import LondonActualCoulombMultiplier

namespace LondonLower
noncomputable section
open MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {S K:Type*} [Fintype S] [Fintype K]

def londonLongitudinalPair (ξ:K→ℝ)(v w:K→ℂ):ℝ:=
  ((∑k,ξ k*(v k).re)*(∑k,ξ k*(w k).re)+
   (∑k,ξ k*(v k).im)*(∑k,ξ k*(w k).im))/(∑k,(ξ k)^2)

lemma actual_london_longitudinal_pair_self (ξ:K→ℝ)(v:K→ℂ):
    londonLongitudinalPair ξ v v=londonLongitudinalSq ξ v:=by
  unfold londonLongitudinalPair londonLongitudinalSq
  ring

theorem actual_london_longitudinal_expand (ξ:K→ℝ)(v:S→K→ℂ):
    londonLongitudinalSq ξ (fun k=>∑i,v i k)=
      ∑i,∑j,londonLongitudinalPair ξ (v i) (v j):=by
  have hA:(∑ k,ξ k*(∑ i,v i k).re)=∑i,∑k,ξ k*(v i k).re:=by
    simp only [Complex.re_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
  have hB:(∑ k,ξ k*(∑ i,v i k).im)=∑i,∑k,ξ k*(v i k).im:=by
    simp only [Complex.im_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
  unfold londonLongitudinalSq londonLongitudinalPair
  rw [hA,hB]
  let A:=fun i=>∑k,ξ k*(v i k).re
  let B:=fun i=>∑k,ξ k*(v i k).im
  change ((∑i,A i)^2+(∑i,B i)^2)/(∑k,(ξ k)^2)=
    ∑i,∑j,(A i*A j+B i*B j)/(∑k,(ξ k)^2)
  simp only [pow_two,Finset.sum_mul_sum,←Finset.sum_div,Finset.sum_add_distrib]

variable {E:Type*} [MeasurableSpace E] (μ:Measure E)

theorem actual_london_fourier_component_sum (coord:E→Fin 3→ℝ)(F:S→E→Fin 3→ℝ)(ξ:E)(k:Fin 3)
    (hInt:∀i,Integrable (fun x=>(F i x k:ℂ)*
      Complex.exp (-Complex.I*((∑ j,coord x j*coord ξ j):ℝ))) μ):
    londonFourierComponent μ coord (fun x k=>∑i,F i x k) ξ k=
      ∑i,londonFourierComponent μ coord (F i) ξ k:=by
  unfold londonFourierComponent
  simp only [Complex.ofReal_sum] at hInt
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _=>hInt i),Finset.smul_sum]

/-- Literal ordered-pair expansion of the Fourier Coulomb functional.
No assumed quadratic-form splitting of full and self fields. -/
theorem actual_london_fourier_energy_expand (coord:E→Fin 3→ℝ)(F:S→E→Fin 3→ℝ)
    (hInt:∀ξ k i,Integrable (fun x=>(F i x k:ℂ)*
      Complex.exp (-Complex.I*((∑ j,coord x j*coord ξ j):ℝ))) μ)
    (hPair:∀i j,Integrable (fun ξ=>londonLongitudinalPair (coord ξ)
      (londonFourierComponent μ coord (F i) ξ) (londonFourierComponent μ coord (F j) ξ)) μ):
    londonFourierCoulomb μ coord (fun x k=>∑i,F i x k)=
      ∑i,∑j,(2*Real.pi)*(∫ ξ,londonLongitudinalPair (coord ξ)
        (londonFourierComponent μ coord (F i) ξ) (londonFourierComponent μ coord (F j) ξ) ∂μ):=by
  unfold londonFourierCoulomb
  have H(ξ:E):londonFourierComponent μ coord (fun x k=>∑i,F i x k) ξ=
    (fun k=>∑i,londonFourierComponent μ coord (F i) ξ k):=by
    funext k
    exact actual_london_fourier_component_sum μ coord F ξ k (hInt ξ k)
  simp_rw [H,actual_london_longitudinal_expand]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hPair i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hPair _ j),Finset.mul_sum]

#print axioms actual_london_longitudinal_pair_self
#print axioms actual_london_longitudinal_expand
#print axioms actual_london_fourier_component_sum
#print axioms actual_london_fourier_energy_expand
end
end LondonLower
