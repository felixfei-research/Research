import ASEPActualPalmBallisticZWeakLower
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualBallisticWeakFiniteCutoffBound (I:Finset ℕ) (μ T q α ρ:ℝ)
    (hμ:0<μ) (hT:1≤T) (hα:0≤α) (v:Fin 2→ℝ)
    (lam:ℕ→ℝ) (hlam:∀i,0<lam i) (hl:∀ᶠi:ℕ in atTop,lam i≤μ)
    (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (f:ℕ→ℕ→GlobalCloudL2) (u:ℕ→GlobalCloudL2)
    (hlim:∀k∈I,∀w:GlobalCloudL2,Tendsto (fun i=>inner ℂ w (actualFixedCutoffLp (k+1) (by omega) (p (k+1)) (hp _) (hb _) (f i (k+1)))) atTop (𝓝 (inner ℂ w (u k))))
    (C:ℝ) (hC:0≤C)
    (hZ:∀i,let t:=fun n:ℕ=>T*((n:ℝ)+1)
       let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
       let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
       (∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) (lam i) (t (k+1)) (w (k+1)) α ρ 8 (hlam i) (ht (k+1)) v (f i (k+1)))≤ENNReal.ofReal C):
    let t:=fun n:ℕ=>T*((n:ℝ)+1)
    let w:=fun n:ℕ=>((n:ℝ)+1)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [t];linarith [show 0≤(n:ℝ) by positivity]
    ∑k∈I,(actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) v (u k)).toReal≤C:=by
  intro t w ht
  let A:=fun k=>actualBallisticTestCloudCLM (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ hμ (ht (k+1)) hα v
  let B:=fun _:ℕ=> -(actualPalmMergedDriftCLM ρ v)
  let g:=fun i k=>actualFixedCutoffLp (k+1) (by omega) (p (k+1)) (hp _) (hb _) (f i (k+1))
  let Z:=fun k x=>actualDegreeBallisticZ (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ 8 hμ (ht (k+1)) v x
  have he (k:ℕ) (x:GlobalCloudL2):(inner ℂ (A k x) (B k x)).re=(Z k x).toReal:=by
    unfold A B Z
    rw [actualBallisticTestCloudCLM_apply,ContinuousLinearMap.neg_apply,actualPalmMergedDriftCLM_apply]
    exact actualBallisticTestDegreeZRealExact (k+1) (by omega) μ (t (k+1)) (w (k+1)) α ρ hμ (ht (k+1)) hα v x
  have hQ:∀ᶠi:ℕ in atTop,∑k∈I,(inner ℂ (A k (g i k)) (B k (g i k))).re≤C:=by
    filter_upwards [hl] with i hi
    simp_rw [he]
    have hZb:=hZ i
    let Z':ℕ→ℝ≥0∞:=fun k=>actualDegreeBallisticZ (k+1) (by omega) (lam i) (t (k+1)) (w (k+1)) α ρ 8 (hlam i) (ht (k+1)) v (f i (k+1))
    have hZf:∀k,Z' k≠⊤:=fun k=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum k).trans hZb)
    have hB:∀k,Z k (g i k)≤Z' k:=fun k=>actualBallisticZCutoffMassMonotone (k+1) (by omega) (lam i) μ (t (k+1)) (w (k+1)) α ρ (hlam i) hμ (ht (k+1)) hα hi v (p (k+1)) (hp _) (hb _) (f i (k+1))
    have hs:(∑k∈I,Z' k)≤ENNReal.ofReal C:=(ENNReal.sum_le_tsum _).trans hZb
    have hf:∑k∈I,(Z k (g i k)).toReal≤∑k∈I,(Z' k).toReal:=Finset.sum_le_sum (fun k _=>ENNReal.toReal_mono (hZf k) (hB k))
    apply hf.trans
    rw [←ENNReal.toReal_sum (fun k _=>hZf k)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hC)
  simpa only [he] using actualWeakPositiveQuadraticBound I A B (fun k _ x=>by rw [he];exact ENNReal.toReal_nonneg) g u hlim C hQ

#print axioms actualBallisticWeakFiniteCutoffBound
end
end ASEPTwoPin
