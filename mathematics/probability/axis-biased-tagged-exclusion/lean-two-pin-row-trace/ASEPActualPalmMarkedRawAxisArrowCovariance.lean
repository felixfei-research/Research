import ASEPActualPalmMarkedRawMartingaleCovarianceExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedRawAxisCovarianceExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k l:Fin 2) (T:NNReal):
    (∫a,actualPalmMarkedAxisRawMartingale p k T a*actualPalmMarkedAxisRawMartingale p l T a
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) (actualPalmRawTagArrowField ρ p l)).re:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let c:=fun k i=>(actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℝ)
  let M:=fun i=>actualPalmMarkedCompensatedCount p i T
  let f:=fun i j=>fun a:ActualPalmMarkedRealTimePath=>c k i*c l j*(M i a*M j a)
  have hI:∀i j,Integrable (f i j) μ:=fun i j=>((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i T).integrable_mul
    (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j T)).const_mul _
  have hS:∀i,Integrable (fun a=>∑j:Fin 4,f i j a) μ:=fun i=>integrable_finset_sum _ (fun j _=>hI i j)
  have he:∀a,actualPalmMarkedAxisRawMartingale p k T a*actualPalmMarkedAxisRawMartingale p l T a=∑i:Fin 4,∑j:Fin 4,f i j a:=by
    intro a
    unfold actualPalmMarkedAxisRawMartingale
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    unfold f c M
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _=>hS i),actualPalmRawTagArrowCovariance ρ hρ.le hρ1.le p hp k l]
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

theorem actualPalmMarkedRawAxisL2ArrowCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k l:Fin 2) (T:NNReal):
    inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T)
      (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos l T)=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) (actualPalmRawTagArrowField ρ p l)).re:=by
  unfold actualPalmMarkedAxisRawMartingaleL2Vector
  rw [L2.inner_def]
  have hE:(fun a=>inner ℝ ((actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k T).toLp _ a)
      ((actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos l T).toLp _ a))=ᶠ[ae (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)]
      (fun a=>actualPalmMarkedAxisRawMartingale p k T a*actualPalmMarkedAxisRawMartingale p l T a):=by
    filter_upwards [(actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k T).coeFn_toLp,
      (actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos l T).coeFn_toLp] with a h1 h2
    rw [h1,h2]
    simp [RCLike.inner_apply,mul_comm]
  rw [integral_congr_ae hE]
  exact actualPalmMarkedRawAxisCovarianceExact ρ hρ hρ1 p hp hpos k l T

#print axioms actualPalmMarkedRawAxisCovarianceExact
#print axioms actualPalmMarkedRawAxisL2ArrowCovariance
end
end ASEPTwoPin
