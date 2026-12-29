import ASEPActualPalmBallisticZCutoffMassMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualBallisticTestCloudCLM (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ):GlobalCloudL2→L[ℂ] GlobalCloudL2:=
  let p:=actualBallisticTestSymbol ρ α v
  let hp:=actualBallisticTestSymbol_measurable ρ α v
  let hb:=actualBallisticTestSymbol_bound ρ α hα v
  let F:GlobalCloudL2→L[ℂ] GlobalCloudL2:=(actualFixedCutoffLpLinear n hn p hp hb).mkContinuous 1
    (fun f=>by simpa using actualFixedCutoffLpNorm n hn p hp hb f)
  ((-(w^2*(actualBallisticDriftBound ρ v)^(2*α)):ℝ):ℂ) •
    ((actualPalmMergedDriftCLM ρ v).comp (F.comp (actualReferenceResolventInverse n lam (t/2) hlam (by positivity))))

theorem actualBallisticTestCloudCLM_apply (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    actualBallisticTestCloudCLM n hn lam t w α ρ hlam ht hα v u=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u:=by
  unfold actualBallisticTestCloudCLM actualBallisticTestCloud
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,actualPalmMergedDriftCLM_apply]
  rfl

theorem actualWeakPositiveQuadraticBound {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I:Finset ℕ) (A B:ℕ→H→L[ℂ] H) (hP:∀j∈I,∀x,(inner ℂ (A j x) (B j x)).re≥0)
    (f:ℕ→ℕ→H) (u:ℕ→H) (hu:∀j∈I,∀w:H,Tendsto (fun i=>inner ℂ w (f i j)) atTop (𝓝 (inner ℂ w (u j))))
    (C:ℝ) (hC:∀ᶠ i:ℕ in atTop,∑j∈I,(inner ℂ (A j (f i j)) (B j (f i j))).re≤C):
    ∑j∈I,(inner ℂ (A j (u j)) (B j (u j))).re≤C:=by
  let V:=fun i j=>(inner ℂ (A j (f i j)) (B j (u j))).re+
    (inner ℂ (A j (u j)) (B j (f i j))).re-(inner ℂ (A j (u j)) (B j (u j))).re
  have hV:∀j∈I,Tendsto (fun i=>V i j) atTop (𝓝 ((inner ℂ (A j (u j)) (B j (u j))).re)):=by
    intro j hj
    have h1:=hu j hj ((A j).adjoint (B j (u j)))
    have h2:=hu j hj ((B j).adjoint (A j (u j)))
    simp_rw [ContinuousLinearMap.adjoint_inner_left] at h1 h2
    have h1':Tendsto (fun i=>(inner ℂ (A j (f i j)) (B j (u j))).re) atTop
        (𝓝 ((inner ℂ (A j (u j)) (B j (u j))).re)):=by
      have h:=Complex.continuous_re.continuousAt.tendsto.comp h1
      change Tendsto (fun i=>(inner ℂ (B j (u j)) (A j (f i j))).re) atTop
        (𝓝 ((inner ℂ (B j (u j)) (A j (u j))).re)) at h
      simp_rw [←inner_conj_symm (B j (u j)),Complex.conj_re] at h
      exact h
    have h2':Tendsto (fun i=>(inner ℂ (A j (u j)) (B j (f i j))).re) atTop
        (𝓝 ((inner ℂ (A j (u j)) (B j (u j))).re)):=Complex.continuous_re.continuousAt.tendsto.comp h2
    unfold V
    simpa only [add_sub_cancel_right] using (h1'.add h2').sub (tendsto_const_nhds (x:=(inner ℂ (A j (u j)) (B j (u j))).re))
  have hsum:=tendsto_finset_sum I hV
  apply le_of_tendsto hsum
  filter_upwards [hC] with i hi
  apply le_trans _ hi
  apply Finset.sum_le_sum
  intro j hj
  have hp:=hP j hj (f i j-u j)
  simp only [map_sub,inner_sub_left,inner_sub_right,Complex.sub_re] at hp
  unfold V
  linarith

#print axioms actualBallisticTestCloudCLM_apply
#print axioms actualWeakPositiveQuadraticBound
end
end ASEPTwoPin
