import ASEPActualVacancyDegreeLimitIdentification
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualDegreeBallLp (n:ℕ) (hn:0<n) (δ:ℝ) (u:GlobalCloudL2):GlobalCloudL2:=
  ⟨actualPhysicalBallProjection n hn δ u (by simpa using (lp.memℓp u).summable (by norm_num)),
    memℓp_gen (by
      have hu:Summable fun B=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
      simpa using actualPhysicalBallL2 n hn δ u hu)⟩

theorem actualDegreeBallLpNorm (n:ℕ) (hn:0<n) (δ:ℝ) (u:GlobalCloudL2):
    ‖actualDegreeBallLp n hn δ u‖≤‖u‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [actualGlobalCloudL2_mass,actualGlobalCloudL2_mass]
  let hu:Summable fun B=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  let f:=actualPhysicalBallProjection n hn δ u hu
  change (∑' B,ENNReal.ofReal (‖f B‖^2))≤_
  have he:(∑' B,ENNReal.ofReal (‖f B‖^2))=homogeneousSqMass n f:=by
    unfold homogeneousSqMass
    apply tsum_congr
    intro B
    split_ifs with h
    · rfl
    · unfold f
      rw [actualPhysicalBallProjection_homogeneous n hn δ u hu B h]
      simp
  rw [he]
  apply (actualPhysicalBallMassContraction n hn δ u hu).trans
  unfold homogeneousSqMass
  apply ENNReal.tsum_le_tsum
  intro B
  split_ifs <;> simp

theorem actualDegreeBallLp_sub (n:ℕ) (hn:0<n) (δ:ℝ) (f g:GlobalCloudL2):
    actualDegreeBallLp n hn δ (f-g)=actualDegreeBallLp n hn δ f-actualDegreeBallLp n hn δ g:=by
  apply lp.ext
  funext B
  rw [lp.coeFn_sub,Pi.sub_apply]
  have hf:Summable fun B=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num)
  have hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  change actualPhysicalBallProjection n hn δ (f-g) _ B=
    actualPhysicalBallProjection n hn δ f hf B-actualPhysicalBallProjection n hn δ g hg B
  have he:((f-g:GlobalCloudL2):Finset Site→ℂ)=(fun B=>f B-g B):=by rw [lp.coeFn_sub];rfl
  generalize_proofs hp
  have hproj:∀(u v:Finset Site→ℂ) (hu:Summable fun X=>‖u X‖^2) (hv:Summable fun X=>‖v X‖^2),u=v→actualPhysicalBallProjection n hn δ u hu B=actualPhysicalBallProjection n hn δ v hv B:=by
    intro u v hu hv huv;subst v;rfl
  rw [hproj _ _ hp (actualL2_sub _ _ hf hg) he,actualPhysicalBallProjection_sub n hn δ _ _ hf hg]

theorem actualDegreeBallLpContinuous (n:ℕ) (hn:0<n) (δ:ℝ):Continuous (actualDegreeBallLp n hn δ):=by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,←actualDegreeBallLp_sub]
  exact actualDegreeBallLpNorm n hn δ (f-g)

theorem actualVacancyLowLimitComponentExact (j:TaggedShiftKind) (r:ℕ→ℝ)
    (u:ℕ→ℕ→Finset Site→ℂ) (hu:∀ k n,Summable fun B=>‖u k n B‖^2)
    (hL:∀ k,Summable fun B=>‖actualGlobalLowTaggedOutput r j (u k) (hu k) B‖^2)
    (V:ℕ→GlobalCloudL2) (hV:∀n,Tendsto (fun k=>actualTaggedDegreeLp j (u k n) (hu k n)) atTop (𝓝 (V n)))
    (L:GlobalCloudL2) (hLlim:Tendsto (fun k=>actualGlobalLowTaggedLp r j (u k) (hu k) (hL k)) atTop (𝓝 L)):
    ∀ B:Finset Site,L B=if h:0<B.card then actualDegreeBallLp B.card h (r B.card) (V B.card) B else 0:=by
  intro B
  have h1:=actualCloudLpPointwiseLimit _ L hLlim B
  apply tendsto_nhds_unique h1
  by_cases h:0<B.card
  · rw [dif_pos h]
    have h2:=((actualDegreeBallLpContinuous B.card h (r B.card)).continuousAt.tendsto.comp (hV B.card))
    have h3:=actualCloudLpPointwiseLimit _ _ h2 B
    apply h3.congr'
    exact Eventually.of_forall (fun k=>by
      change actualPhysicalBallProjection B.card h (r B.card) (actualTaggedDifference j (u k B.card)) _ B=
        actualGlobalLowTaggedOutput r j (u k) (hu k) B
      unfold actualGlobalLowTaggedOutput
      rw [dif_pos h])
  · rw [dif_neg h]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun k=>by
      change 0=actualGlobalLowTaggedOutput r j (u k) (hu k) B
      unfold actualGlobalLowTaggedOutput
      rw [dif_neg h])

#print axioms actualDegreeBallLpNorm
#print axioms actualDegreeBallLpContinuous
#print axioms actualVacancyLowLimitComponentExact
end
end ASEPTwoPin
