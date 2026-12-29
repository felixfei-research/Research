import ASEPFiniteRangeMarkedMartingaleGridEnergy
import ASEPActualPalmMarkedMartingaleGridEnergyLiminf
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

def asepFiniteRangeMartingaleGridSquareLiminf (D:Finset Site) (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (T:NNReal) (N:ℕ) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ≥0∞:=
  liminf (fun m:ℕ=>ENNReal.ofReal (∑i∈Finset.range (N*(m+1)),
    (M (actualPalmMarkedClippedMeshTime T (m+1) (i+1)) a-M (actualPalmMarkedClippedMeshTime T (m+1) i) a)^2)) atTop

theorem asepFiniteRangeMarkedMartingaleGridEnergyLiminf (D:Finset Site) (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D μ M)
    (hL:∀t,MemLp (M t) 2 μ) (T:NNReal) (N:ℕ) (hN:T≤N):
    (∫⁻a,asepFiniteRangeMartingaleGridSquareLiminf D M T N a ∂μ)≤ENNReal.ofReal (∫a,(M T a)^2 ∂μ):=by
  let q:=fun m=>actualPalmMarkedClippedMeshTime T (m+1)
  let F:=fun (m:ℕ) a=>∑i∈Finset.range (N*(m+1)),(M (q m (i+1)) a-M (q m i) a)^2
  have hI (m:ℕ) (i:ℕ):Integrable (fun a=>(M (q m (i+1)) a-M (q m i) a)^2) μ:=
    (memLp_two_iff_integrable_sq ((hL _).sub (hL _)).aestronglyMeasurable).mp ((hL _).sub (hL _))
  have hF (m:ℕ):Integrable (F m) μ:=integrable_finset_sum _ (fun i _=>hI m i)
  have hFn (m:ℕ) (a:(ASEPFiniteRangeMarkedRealTimePath D)):0≤F m a:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hE (m:ℕ):(∫a,F m a ∂μ)=(∫a,(M T a)^2 ∂μ)-(∫a,(M 0 a)^2 ∂μ):=by
    have H:=asepFiniteRangeMarkedMartingaleGridEnergy D μ M hM hL (q m) (actualPalmMarkedClippedMeshTimeMono T (m+1)) (N*(m+1))
    unfold q at H
    rw [actualPalmMarkedClippedMeshTimeEnd T N (m+1) hN (by omega),actualPalmMarkedClippedMeshTimeZero] at H
    exact H
  unfold asepFiniteRangeMartingaleGridSquareLiminf
  change ∫⁻a,liminf (fun m=>ENNReal.ofReal (F m a)) atTop ∂μ≤_
  apply (lintegral_liminf_le' (fun m=>(hF m).aemeasurable.ennreal_ofReal)).trans
  simp_rw [←ofReal_integral_eq_lintegral_ofReal (hF _) (Eventually.of_forall (hFn _)),hE]
  rw [liminf_const]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (integral_nonneg fun _=>sq_nonneg _))
#print axioms asepFiniteRangeMarkedMartingaleGridEnergyLiminf
end
end ASEPTwoPin
