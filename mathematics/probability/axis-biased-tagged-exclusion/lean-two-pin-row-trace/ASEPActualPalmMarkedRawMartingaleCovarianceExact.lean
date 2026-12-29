import ASEPActualPalmMarkedRawMartingaleCovarianceMesh
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def actualPalmMarkedRawMeshMajorant (p:Fin 4→ℝ) (T:NNReal) (i j:Fin 4) (a:ActualPalmMarkedRealTimePath):ℝ:=
  ((actualPalmMarkedCountRegularization a T i:ℝ)+(T:ℝ)*p i)*
  ((actualPalmMarkedCountRegularization a T j:ℝ)+(T:ℝ)*p j)

theorem actualPalmMarkedCompensatedMeshCovariationBound (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (a:ActualPalmMarkedRealTimePath) (T:NNReal) (N n:ℕ) (i j:Fin 4) (hN:T≤N) (hn:0<n)
    (h0:actualPalmMarkedCountRegularization a 0=0)
    (ha:∀l:Fin 4,∀s:NNReal,actualPalmMarkedAdaptedCumulativeRate p l s a=actualPalmMarkedIntegratedRate p l 0 s a):
    |actualPalmMarkedCompensatedMeshCovariation p a T N n i j|≤actualPalmMarkedRawMeshMajorant p T i j a:=by
  rw [actualPalmMarkedCompensatedMeshCovariationExact p a T N n i j ha]
  let x:=fun k=>actualPalmMarkedMeshCountInc a T n k i
  let y:=fun k=>actualPalmMarkedMeshCountInc a T n k j
  let u:=fun k=>actualPalmMarkedMeshRateInc p a T n k i
  let v:=fun k=>actualPalmMarkedMeshRateInc p a T n k j
  let S:=range (N*n)
  have hx:∀k,0≤x k:=fun k=>actualPalmMarkedMeshCountIncNonneg a T n k i
  have hy:∀k,0≤y k:=fun k=>actualPalmMarkedMeshCountIncNonneg a T n k j
  have hu:∀k,0≤u k:=fun k=>(actualPalmMarkedMeshRateIncBounds p hp a T n k hn i).1
  have hv:∀k,0≤v k:=fun k=>(actualPalmMarkedMeshRateIncBounds p hp a T n k hn j).1
  change |∑k∈S,(x k-u k)*(y k-v k)|≤_
  calc
    _≤∑k∈S,|(x k-u k)*(y k-v k)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑k∈S,(x k+u k)*(y k+v k):=by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have h1:|x k-u k|≤x k+u k:=by
        simpa [abs_of_nonneg (hx k),abs_of_nonneg (hu k),abs_neg,sub_eq_add_neg] using abs_add_le (x k) (-u k)
      have h2:|y k-v k|≤y k+v k:=by
        simpa [abs_of_nonneg (hy k),abs_of_nonneg (hv k),abs_neg,sub_eq_add_neg] using abs_add_le (y k) (-v k)
      exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (hx k) (hu k))
    _≤(∑k∈S,(x k+u k))*(∑k∈S,(y k+v k)):=by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _=>add_nonneg (hy l) (hv l)) hk) (add_nonneg (hx k) (hu k))
    _≤_:=by
      simp only [Finset.sum_add_distrib]
      rw [show ∑k∈S,x k=(actualPalmMarkedCountRegularization a T i:ℝ) from actualPalmMarkedMeshCountIncSum a T N n hN hn h0 i,
        show ∑k∈S,y k=(actualPalmMarkedCountRegularization a T j:ℝ) from actualPalmMarkedMeshCountIncSum a T N n hN hn h0 j,
        show ∑k∈S,u k=actualPalmMarkedIntegratedRate p i 0 T a from actualPalmMarkedMeshRateIncSum p a T N n hN hn i,
        show ∑k∈S,v k=actualPalmMarkedIntegratedRate p j 0 T a from actualPalmMarkedMeshRateIncSum p a T N n hN hn j]
      unfold actualPalmMarkedRawMeshMajorant
      exact mul_le_mul (add_le_add_left (actualPalmMarkedIntegratedRateBounds p hp i 0 T a).2 _)
        (add_le_add_left (actualPalmMarkedIntegratedRateBounds p hp j 0 T a).2 _)
        (add_nonneg (by positivity) (actualPalmMarkedIntegratedRateBounds p hp j 0 T a).1) (add_nonneg (by positivity) (mul_nonneg T.2 (hp i)))

theorem actualPalmMarkedRawMeshMajorantIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (T:NNReal) (i j:Fin 4):
    Integrable (actualPalmMarkedRawMeshMajorant p T i j) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have hL (l:Fin 4):MemLp (fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a T l:ℝ)) 2 μ:=
    (memLp_two_iff_integrable_sq (actualPalmMarkedCountIntegrable ρ hρ hρ1 p hp hpos l T).aestronglyMeasurable).mpr
      (actualPalmMarkedCountSquareIntegrable ρ hρ hρ1 p hp hpos l T)
  exact ((hL i).add (memLp_const ((T:ℝ)*p i))).integrable_mul ((hL j).add (memLp_const ((T:ℝ)*p j)))

theorem actualPalmMarkedRawMartingaleCovarianceExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (T:NNReal):
    (∫a,actualPalmMarkedCompensatedCount p i T a*actualPalmMarkedCompensatedCount p j T a
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=if i=j then (T:ℝ)*p i*(1-ρ) else 0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  obtain ⟨M,hM,H⟩:=actualPalmMarkedCountQuadraticCovariationAE ρ hρ hρ1 p hp hpos
  obtain ⟨N,hN⟩:=exists_nat_ge T
  let F:=fun n a=>actualPalmMarkedCompensatedMeshCovariation p a T N (M*2^n) i j
  have hI:∀n,AEStronglyMeasurable (F n) μ:=by
    intro n
    let t:=actualPalmMarkedClippedMeshTime T (M*2^n)
    let f:=fun k:ℕ=>fun a:ActualPalmMarkedRealTimePath=>
      (actualPalmMarkedCompensatedCount p i (t (k+1)) a-actualPalmMarkedCompensatedCount p i (t k) a)*
      (actualPalmMarkedCompensatedCount p j (t (k+1)) a-actualPalmMarkedCompensatedCount p j (t k) a)
    have hF:∀k,AEStronglyMeasurable (f k) μ:=by
      intro k
      exact (((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i _).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i _)).aestronglyMeasurable.mul
        ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j _).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j _)).aestronglyMeasurable)
    have hS:∀S:Finset ℕ,AEStronglyMeasurable (fun a=>∑k∈S,f k a) μ:=by
      intro S
      induction S using Finset.induction_on with
      | empty=>simpa using (aestronglyMeasurable_const: AEStronglyMeasurable (fun _:ActualPalmMarkedRealTimePath=>(0:ℝ)) μ)
      | insert k S hk ih=>simp_rw [Finset.sum_insert hk];exact (hF k).add ih
    exact hS (range (N*(M*2^n)))

  have hb:∀n,∀ᵐa∂μ,‖F n a‖≤actualPalmMarkedRawMeshMajorant p T i j a:=by
    intro n
    have HA:∀ᵐa∂μ,∀l:Fin 4,∀s:NNReal,actualPalmMarkedAdaptedCumulativeRate p l s a=actualPalmMarkedIntegratedRate p l 0 s a:=by
      rw [ae_all_iff];intro l;exact actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos l
    filter_upwards [actualPalmMarkedCountInitialZeroAE ρ hρ hρ1 p hp,HA] with a h0 ha
    rw [Real.norm_eq_abs]
    exact actualPalmMarkedCompensatedMeshCovariationBound p hp a T N (M*2^n) i j hN (by positivity) h0 ha
  have hLim:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (if i=j then (actualPalmMarkedCountRegularization a T i:ℝ) else 0)):=by
    filter_upwards [H] with a ha
    exact ha N T hN i j
  have hD:=tendsto_integral_of_dominated_convergence (actualPalmMarkedRawMeshMajorant p T i j) hI
    (actualPalmMarkedRawMeshMajorantIntegrable ρ hρ hρ1 p hp hpos T i j) hb hLim
  have hConst:Tendsto (fun n=>∫a,F n a ∂μ) atTop (𝓝 (∫a,actualPalmMarkedCompensatedCount p i T a*actualPalmMarkedCompensatedCount p j T a ∂μ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    exact (actualPalmMarkedRawMartingaleCovarianceMesh ρ hρ hρ1 p hp hpos i j T N (M*2^n) hN (by positivity)).symm
  rw [tendsto_nhds_unique hConst hD]
  by_cases hi:i=j
  · simp only [if_pos hi]
    have hC:=actualPalmMarkedCountIncrementMean ρ hρ hρ1 p hp hpos i 0 T
    simp only [zero_add] at hC
    have he:(fun a:ActualPalmMarkedRealTimePath=>(actualPalmMarkedCountRegularization a T i:ℝ)-(actualPalmMarkedCountRegularization a 0 i:ℝ))=ᶠ[ae μ]
      (fun a=>(actualPalmMarkedCountRegularization a T i:ℝ)):=by
      filter_upwards [actualPalmMarkedCountInitialZeroAE ρ hρ hρ1 p hp] with a ha
      simp [ha]
    rw [integral_congr_ae he] at hC
    linarith
  · simp [hi]

#print axioms actualPalmMarkedCompensatedMeshCovariationBound
#print axioms actualPalmMarkedRawMeshMajorantIntegrable
#print axioms actualPalmMarkedRawMartingaleCovarianceExact
end
end ASEPTwoPin
