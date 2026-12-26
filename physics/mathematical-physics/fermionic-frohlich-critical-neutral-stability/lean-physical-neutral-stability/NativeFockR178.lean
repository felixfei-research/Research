import NativeFockR177
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X][MeasurableSpace X][BorelSpace X]
variable (μ:Measure X)[μ.IsAddHaarMeasure]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]

theorem physical_translation_adjoint (v:X)(a b:Lp E 2 μ):
    inner ℝ (physicalTranslateLp μ v a) b=inner ℝ a (physicalTranslateLp μ (-v) b):=by
  let T:=physicalTranslateLp (E:=E) μ v
  let S:=physicalTranslateLp (E:=E) μ (-v)
  have h1:(∫x,inner ℝ (T a x) (b x) ∂μ)=(∫x,inner ℝ (a (x+v)) (b x) ∂μ):=by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving a (measurePreserving_add_right μ v)] with x hx
    change T a x=a (x+v) at hx
    rw [hx]
  have h2:(∫x,inner ℝ (a x) (S b x) ∂μ)=(∫x,inner ℝ (a x) (b (x-v)) ∂μ):=by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving b (measurePreserving_add_right μ (-v))] with x hx
    change S b x=b (x+(-v)) at hx
    rw [hx,←sub_eq_add_neg]
  rw [L2.inner_def,L2.inner_def,h1,h2]
  let F:=fun x:X=>inner ℝ (a x) (b (x-v))
  have H:=integral_add_right_eq_self (μ:=μ) F v
  change (∫x,inner ℝ (a (x+v)) (b (x+v-v)) ∂μ)=(∫x,inner ℝ (a x) (b (x-v)) ∂μ) at H
  simpa only [add_sub_cancel_right] using H

theorem physical_diffQ_adjoint (v:X)(n:ℕ)(a b:Lp E 2 μ):
    inner ℝ (physicalDiffQ μ v n a) b=inner ℝ a (physicalDiffQ μ (-v) n b):=by
  unfold physicalDiffQ
  rw [inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,physical_translation_adjoint,smul_neg]
  simp

theorem physical_scalar_jet_neg_dir (f:X→ℝ)(hf:ContDiff ℝ 1 f)(hc:HasCompactSupport f)(v:X):
    physicalScalarJetLp μ f hf hc (-v)= -physicalScalarJetLp μ f hf hc v:=by
  apply Lp.ext
  filter_upwards [(((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (-v))).coeFn_toLp,
    (((hf.continuous_fderiv le_rfl).clm_apply continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ v)).coeFn_toLp,
    Lp.coeFn_neg (physicalScalarJetLp μ f hf hc v)] with x h1 h2 h3
  change physicalScalarJetLp μ f hf hc (-v) x=fderiv ℝ f x (-v) at h1
  change physicalScalarJetLp μ f hf hc v x=fderiv ℝ f x v at h2
  rw [h1,h3]
  change fderiv ℝ f x (-v)= -(physicalScalarJetLp μ f hf hc v x)
  rw [h2,map_neg]

/-- A strong directional difference-quotient limit is the actual weak
distributional derivative of the L² function, with no pointwise
differentiability assumption on that function. -/
theorem physical_diffQ_weak_scalar (v:X)(a b:Lp ℝ 2 μ)
    (h:Tendsto (fun n=>physicalDiffQ μ v n a) atTop (𝓝 b)):
    physicalWeakScalarGraph μ v a b:=by
  intro f hf hc
  let F:=physicalScalarTestLp μ f hf hc
  let D:=physicalScalarJetLp μ f hf hc (-v)
  have hD:Tendsto (fun n=>physicalDiffQ μ (-v) n F) atTop (𝓝 D):=
    physical_directional_DQ_strong μ f hf hc (-v)
  have hLeft:Tendsto (fun n=>inner ℝ (physicalDiffQ μ v n a) F) atTop (𝓝 (inner ℝ b F)):=
    h.inner tendsto_const_nhds
  have hRight:Tendsto (fun n=>inner ℝ a (physicalDiffQ μ (-v) n F)) atTop (𝓝 (inner ℝ a D)):=
    tendsto_const_nhds.inner hD
  have H:inner ℝ b F=inner ℝ a D:=tendsto_nhds_unique hLeft
    (hRight.congr (fun n=>(physical_diffQ_adjoint μ v n a F).symm))
  change inner ℝ b F+inner ℝ a (physicalScalarJetLp μ f hf hc v)=0
  rw [H]
  change inner ℝ a (physicalScalarJetLp μ f hf hc (-v))+inner ℝ a (physicalScalarJetLp μ f hf hc v)=0
  rw [physical_scalar_jet_neg_dir,inner_neg_right,neg_add_cancel]

theorem physical_translate_readout (L:E→L[ℝ]ℝ)(v:X)(a:Lp E 2 μ):
    (L.compLpL 2 μ) (physicalTranslateLp μ v a)=physicalTranslateLp μ v ((L.compLpL 2 μ) a):=by
  let T:=physicalTranslateLp (E:=E) μ v
  let S:=physicalTranslateLp (E:=ℝ) μ v
  let A:=L.compLpL 2 μ
  have h0:∀ᵐ x ∂μ,A a x=L (a x):=ContinuousLinearMap.coeFn_compLpL L a
  have h0':∀ᵐ x ∂μ,A a (x+v)=L (a (x+v)):=
    (measurePreserving_add_right μ v).quasiMeasurePreserving.ae_eq_comp h0
  apply Lp.ext
  filter_upwards [h0',ContinuousLinearMap.coeFn_compLpL L (T a),Lp.coeFn_compMeasurePreserving a (measurePreserving_add_right μ v),
    Lp.coeFn_compMeasurePreserving (A a) (measurePreserving_add_right μ v)] with x h0x h1 h2 h3
  change A (T a) x=L (T a x) at h1
  change T a x=a (x+v) at h2
  change S (A a) x=A a (x+v) at h3
  rw [h1,h2,h3,h0x]

theorem physical_diffQ_readout (L:E→L[ℝ]ℝ)(v:X)(n:ℕ)(a:Lp E 2 μ):
    (L.compLpL 2 μ) (physicalDiffQ μ v n a)=physicalDiffQ μ v n ((L.compLpL 2 μ) a):=by
  unfold physicalDiffQ
  rw [map_smul,map_sub,physical_translate_readout]

theorem physical_diffQ_vector_weak_readout (v:X)(a b:Lp E 2 μ)
    (h:Tendsto (fun n=>physicalDiffQ μ v n a) atTop (𝓝 b))(L:E→L[ℝ]ℝ):
    londonWeakDirectional μ v (fun x=>L (a x)) (fun x=>L (b x)):=by
  let A:=L.compLpL 2 μ
  have H:Tendsto (fun n=>physicalDiffQ μ v n (A a)) atTop (𝓝 (A b)):=by
    have hA:=(A.continuous.continuousAt (x:=b)).tendsto.comp h
    exact hA.congr (fun n=>physical_diffQ_readout μ L v n a)
  have hW:physicalWeakScalarGraph μ v (A a) (A b):=physical_diffQ_weak_scalar μ v (A a) (A b) H
  have hR:= (actual_weak_scalar_graph_distributional μ v (A a) (A b)).mp hW
  intro f hf hc
  have hEq1:(∫x,A b x*f x ∂μ)=(∫x,L (b x)*f x ∂μ):=by
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L b] with x hx
    change A b x=L (b x) at hx
    rw [hx]
  have hEq2:(∫x,A a x*deriv (fun t:ℝ=>f (x+t•v)) 0 ∂μ)=(∫x,L (a x)*deriv (fun t:ℝ=>f (x+t•v)) 0 ∂μ):=by
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L a] with x hx
    change A a x=L (a x) at hx
    rw [hx]
  rw [←hEq1,←hEq2]
  exact hR f hf hc

end NeutralFrohlichFock
