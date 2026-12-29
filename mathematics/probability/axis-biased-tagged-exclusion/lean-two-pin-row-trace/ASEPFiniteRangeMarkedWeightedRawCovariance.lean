import ASEPFiniteRangeMarkedWeightedMixedArrowEnergy
import ASEPFiniteRangeMarkedRawCovarianceExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000
theorem asepFiniteRangeWeightedRawTagArrowCovariance (D:Finset Site) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (k l:{z:Site // z∈D}→ℝ):
    (inner ℂ (asepFiniteRangeWeightedRawTagArrowField ρ D p k) (asepFiniteRangeWeightedRawTagArrowField ρ D p l)).re=
      (1-ρ)*∑i:{z:Site // z∈D},p i*(k i:ℝ)*
        (l i:ℝ):=by
  rw [lp.inner_eq_tsum]
  change (∑' e:(ASEPFiniteRangeArrowIndex D),inner ℂ (asepFiniteRangeWeightedRawTagArrowCoeff ρ D p k e) (asepFiniteRangeWeightedRawTagArrowCoeff ρ D p l e)).re=_
  rw [tsum_eq_sum (s:=asepFiniteRangeWeightedRawTagArrowSupport D) (fun e he=>by rw [asepFiniteRangeWeightedRawTagArrowSupportExact ρ D p k e he];simp)]
  unfold asepFiniteRangeWeightedRawTagArrowSupport
  rw [Finset.sum_biUnion]
  · rw [Complex.re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_insert (by intro h;exact (Finset.singleton_ne_empty _) (congrArg (fun e:(ASEPFiniteRangeArrowIndex D)=>e.2.2) (Finset.mem_singleton.mp h)).symm),Finset.sum_singleton]
    simp [asepFiniteRangeWeightedRawTagArrowCoeff,RCLike.inner_apply,Complex.mul_re]
    calc
      _=(Real.sqrt (p i))^2*(k i:ℝ)*
        (l i:ℝ)*
          ((1-ρ)^2+(Real.sqrt (ρ*(1-ρ)))^2):=by ring
      _=_:=by rw [Real.sq_sqrt (hp i),Real.sq_sqrt (mul_nonneg hρ (sub_nonneg.mpr hρ1))];ring

  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    have h1:e.1=i:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl <;> rfl
    have h2:e.1=j:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl <;> rfl
    exact hij (h1.symm.trans h2)

theorem asepFiniteRangeMarkedWeightedRawCovarianceExact (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (k l:{z:Site // z∈D}→ℝ) (T:NNReal):
    (∫a,asepFiniteRangeMarkedWeightedRawMartingale D p k T a*asepFiniteRangeMarkedWeightedRawMartingale D p l T a
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeWeightedRawTagArrowField ρ D p k) (asepFiniteRangeWeightedRawTagArrowField ρ D p l)).re:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let c:=fun (k:{z:Site // z∈D}→ℝ) (i:{z:Site // z∈D})=>(k i:ℝ)
  let M:=fun i=>asepFiniteRangeMarkedCompensatedCount D p i T
  let f:=fun i j=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>c k i*c l j*(M i a*M j a)
  have hI:∀i j,Integrable (f i j) μ:=fun i j=>((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i T).integrable_mul
    (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j T)).const_mul _
  have hS:∀i,Integrable (fun a=>∑j:{z:Site // z∈D},f i j a) μ:=fun i=>integrable_finset_sum _ (fun j _=>hI i j)
  have he:∀a,asepFiniteRangeMarkedWeightedRawMartingale D p k T a*asepFiniteRangeMarkedWeightedRawMartingale D p l T a=∑i:{z:Site // z∈D},∑j:{z:Site // z∈D},f i j a:=by
    intro a
    unfold asepFiniteRangeMarkedWeightedRawMartingale
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _
    unfold f c M
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _=>hS i),asepFiniteRangeWeightedRawTagArrowCovariance D ρ hρ.le hρ1.le p hp k l]
  simp_rw [integral_finset_sum _ (fun j _=>hI _ j)]
  have hE:∀i j,(∫a,f i j a ∂μ)=c k i*c l j*(if i=j then (T:ℝ)*(p i*(1-ρ)) else 0):=by
    intro i j;unfold f M
    rw [integral_const_mul,asepFiniteRangeMarkedRawMartingaleCovarianceExact D hD ρ hρ hρ1 p hp i j T]
  simp_rw [hE]
  have hdiag:∀i:{z:Site // z∈D},(∑j:{z:Site // z∈D},c k i*c l j*(if i=j then (T:ℝ)*(p i*(1-ρ)) else 0))=
      c k i*c l i*((T:ℝ)*(p i*(1-ρ))):=by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [hdiag]
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  unfold c
  ring

#print axioms asepFiniteRangeWeightedRawTagArrowCovariance
#print axioms asepFiniteRangeMarkedWeightedRawCovarianceExact
end
end ASEPTwoPin
