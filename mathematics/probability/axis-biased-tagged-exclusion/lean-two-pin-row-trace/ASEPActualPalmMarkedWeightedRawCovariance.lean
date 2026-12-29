import ASEPActualPalmMarkedRawMartingaleCovarianceExact
import ASEPActualPalmWeightedRawTagArrowField
import ASEPActualPalmMarkedWeightedCorrectedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedWeightedRawCovarianceExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k l:Fin 4→ℝ) (T:NNReal):
    (∫a,actualPalmMarkedWeightedRawMartingale p k T a*actualPalmMarkedWeightedRawMartingale p l T a
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      (T:ℝ)*(inner ℂ (actualPalmWeightedRawTagArrowField ρ p k) (actualPalmWeightedRawTagArrowField ρ p l)).re:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let c:=fun (k:Fin 4→ℝ) i=>k i
  let M:=fun i=>actualPalmMarkedCompensatedCount p i T
  let f:=fun i j=>fun a:ActualPalmMarkedRealTimePath=>c k i*c l j*(M i a*M j a)
  have hI:∀i j,Integrable (f i j) μ:=fun i j=>((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i T).integrable_mul
    (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j T)).const_mul _
  have hS:∀i,Integrable (fun a=>∑j:Fin 4,f i j a) μ:=fun i=>integrable_finset_sum _ (fun j _=>hI i j)
  have he:∀a,actualPalmMarkedWeightedRawMartingale p k T a*actualPalmMarkedWeightedRawMartingale p l T a=∑i:Fin 4,∑j:Fin 4,f i j a:=by
    intro a
    unfold actualPalmMarkedWeightedRawMartingale
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    unfold f c M
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _=>hS i),actualPalmWeightedRawTagArrowCovariance ρ hρ.le hρ1.le p hp k l]
  simp_rw [integral_finset_sum _ (fun j _=>hI _ j)]
  have hE:∀i j,(∫a,f i j a ∂μ)=c k i*c l j*(if i=j then (T:ℝ)*p i*(1-ρ) else 0):=by
    intro i j;unfold f M
    rw [integral_const_mul,actualPalmMarkedRawMartingaleCovarianceExact ρ hρ hρ1 p hp hpos i j T]
  simp_rw [hE]
  have hD:∀i:Fin 4,(∑j:Fin 4,c k i*c l j*(if i=j then (T:ℝ)*p i*(1-ρ) else 0))=
      c k i*c l i*((T:ℝ)*p i*(1-ρ)):=by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [hD]
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  unfold c
  ring


#print axioms actualPalmMarkedWeightedRawCovarianceExact
end
end ASEPTwoPin
