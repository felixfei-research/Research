import RobinEndpointWeightLp
import RobinLocalizedEndpointL2
import RobinWeakStrongInner
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2300000
theorem localized_endpoint_pair_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (u:∀ n,H1 (alignedRobinRegion (K n)))
    (J:Set ℝ) (hJ:IsOpen J) (a b:ℝ) {l t G:ℝ} (hG:0≤G) (hlt:l≤t)
    {g:ℝ→ℝ} (hg:Continuous g) (hSupp:Function.support g⊆Icc l t) (hIJ:Icc l t⊆J) (hGb:∀ x,|g x|≤G)
    (hS:∀ x∈J,∀ᶠ n in atTop,localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hR:∀ x∈J,Tendsto (fun n=>localizedRoof (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b+1)))
    (hF:∀ x∈J,Tendsto (fun n=>localizedFloor (K n) (β n) (hβ n) x) atTop (𝓝 (a*x+b)))
    (hS':∀ n x,x∈Icc l t→localizedAxial (K n) (β n) (hβ n) x∈Ioo (0:ℝ) 1)
    (hW:∀ n x,x∈Icc l t→1/2≤localizedWidth (K n) (β n) (hβ n) x)
    (V Y:Lp ℝ 2 (volume:Measure (Point 2))) {C:ℝ} (hC:0≤C)
    (hB:∀ n,‖localizedLift (K n) (β n) (hβ n) (u n)‖≤C)
    (hV:Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n))) atTop (𝓝 V))
    (hY:∀ L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ,
      Tendsto (fun n=>L (globalPartial (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n)) 1)) atTop (𝓝 (L Y))) :
    Tendsto (fun n=>(∫ s,g s*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 0 s)+
      (∫ s,g s*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 1 s)) atTop
      (𝓝 ((∫ z,stripEndpointBulkWeight J a b g z*V z)+(∫ z,stripEndpointDerivWeight J a b g z*Y z))) := by
  let D (n:ℕ):=localizedRegion (K n) (β n) (hβ n)
  let U (n:ℕ):=localizedLift (K n) (β n) (hβ n) (u n)
  let S:=stripSlab l t
  have hSc:=strip_slab_compact l t
  have hs:∀ x∉Icc l t,g x=0:=fun x hx=>Function.notMem_support.mp (fun h=>hx (hSupp h))
  let f (n:ℕ):Point 2→ℝ:=(D n).carrier.indicator (localizedEndpointBulkWeight (K n) (β n) (hβ n) g)
  let q (n:ℕ):Point 2→ℝ:=(D n).carrier.indicator (localizedEndpointDerivWeight (K n) (β n) (hβ n) g)
  have hM (n:ℕ):Measurable (f n) ∧ Measurable (q n):=localized_endpoint_weights_measurable (K n) (hβ n) hg.measurable
  have hBounds (n:ℕ) (z:Point 2):|f n z|≤4*G ∧ |q n z|≤G ∧ (z∉S→f n z=0 ∧ q n z=0):=
    localized_endpoint_weight_bounds (K n) (hβ n) hG hGb hs (hW n) z
  have hFL (n:ℕ):MemLp (f n) 2 volume:=finite_support_weight_memLp volume hSc.measurableSet hSc.measure_lt_top (hM n).1.aestronglyMeasurable
    (ae_of_all _ fun z=>(hBounds n z).1) (ae_of_all _ fun z hz=>((hBounds n z).2.2 hz).1)
  have hQL (n:ℕ):MemLp (q n) 2 volume:=finite_support_weight_memLp volume hSc.measurableSet hSc.measure_lt_top (hM n).2.aestronglyMeasurable
    (ae_of_all _ fun z=>(hBounds n z).2.1) (ae_of_all _ fun z hz=>((hBounds n z).2.2 hz).2)
  let F (n:ℕ):= (hFL n).toLp (f n)
  let Q (n:ℕ):= (hQL n).toLp (q n)
  have hPoint:=strip_endpoint_weight_pointwise K β hβ J a b (hSupp.trans hIJ) hS hR hF
  have hAE:∀ᵐ z ∂(volume:Measure (Point 2)),Tendsto (fun n=>F n z) atTop (𝓝 (stripEndpointBulkWeight J a b g z)) ∧
    Tendsto (fun n=>Q n z) atTop (𝓝 (stripEndpointDerivWeight J a b g z)):=by
    filter_upwards [hPoint,ae_all_iff.mpr (fun n=>(hFL n).coeFn_toLp),ae_all_iff.mpr (fun n=>(hQL n).coeFn_toLp)] with z hz hF hQ
    exact ⟨hz.1.congr (fun n=>(hF n).symm),hz.2.congr (fun n=>(hQ n).symm)⟩
  have hE1:Measurable (stripEndpointBulkWeight J a b g):=
    (measurable_const.mul (hg.measurable.comp euclideanX_lipschitz.continuous.measurable)).indicator (limit_strip_open hJ a b).measurableSet
  have hE2:Measurable (stripEndpointDerivWeight J a b g):=
    ((hg.measurable.comp euclideanX_lipschitz.continuous.measurable).mul
      ((measurable_const.mul (euclideanY_lipschitz.continuous.measurable.sub (measurable_const.mul euclideanX_lipschitz.continuous.measurable |>.add measurable_const))).sub measurable_const)).indicator
      (limit_strip_open hJ a b).measurableSet
  have hBF (n:ℕ):∀ᵐ z ∂(volume:Measure (Point 2)),|F n z|≤4*G ∧ (z∉S→F n z=0):=by
    filter_upwards [(hFL n).coeFn_toLp] with z hz
    change F n z=f n z at hz
    rw [hz]
    exact ⟨(hBounds n z).1,fun h=>((hBounds n z).2.2 h).1⟩
  have hBQ (n:ℕ):∀ᵐ z ∂(volume:Measure (Point 2)),|Q n z|≤G ∧ (z∉S→Q n z=0):=by
    filter_upwards [(hQL n).coeFn_toLp] with z hz
    change Q n z=q n z at hz
    rw [hz]
    exact ⟨(hBounds n z).2.1,fun h=>((hBounds n z).2.2 h).2⟩
  obtain ⟨F0,hF0,hFT⟩:=bounded_limit_L2 volume hSc.measurableSet hSc.measure_lt_top F hE1.aestronglyMeasurable
    (show 0≤4*G by positivity) hBF (hAE.mono fun _ hz=>hz.1)
  obtain ⟨Q0,hQ0,hQT⟩:=bounded_limit_L2 volume hSc.measurableSet hSc.measure_lt_top Q hE2.aestronglyMeasurable
    hG hBQ (hAE.mono fun _ hz=>hz.2)
  have h1:=real_weak_strong_inner F (fun n=>globalH1Mass (D n) (U n)) F0 V C hC hFT
    (fun L=>L.continuous.continuousAt.tendsto.comp hV) (fun n=>((zero_extend_norm (D n) _).trans_le (graph_mass_le (D n) (U n))).trans (hB n))
  have h2:=real_weak_strong_inner Q (fun n=>globalPartial (D n) (U n) 1) Q0 Y C hC hQT hY
    (fun n=>(global_partial_norm _ _ _).trans (hB n))
  have hRead (n:ℕ):(∫ s,g s*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 0 s)+(∫ s,g s*localizedEndpointTrace (K n) (β n) (hβ n) (u n) 1 s)=
    ⟪F n,globalH1Mass (D n) (U n)⟫_ℝ+⟪Q n,globalPartial (D n) (U n) 1⟫_ℝ:=by
    let r:=alignedLocalizationRadius (K n) (β n)
    let c:=localizedCenter (K n) (β n) (hβ n)
    let L:=localizedAxial (K n) (β n) (hβ n) l
    let R:=localizedAxial (K n) (β n) (hβ n) t
    let δ:=min L (1-R)
    have hr:0<r:=aligned_localization_radius_pos (K n) (hβ n)
    have hδ:0<δ:=lt_min ((hS' n l ⟨le_rfl,hlt⟩).1) (sub_pos.mpr ((hS' n t ⟨hlt,le_rfl⟩).2))
    have hSupp':∀ x∉Icc δ (1-δ),g ((x-c)/r)=0:=by
      intro x hx
      apply hs
      intro H
      apply hx
      have hAx:L≤x ∧ x≤R:=by
        change c+r*l≤x ∧ x≤c+r*t
        exact ⟨by have H':= (le_div_iff₀ hr).mp H.1;linarith,by have H':=(div_le_iff₀ hr).mp H.2;linarith⟩
      exact ⟨(min_le_left _ _).trans hAx.1,by have H:=min_le_right L (1-R);dsimp [δ];linarith [hAx.2]⟩
    rw [localized_endpoint_identity (K n) (hβ n) (u n) hg.measurable hδ hG hGb hSupp']
    congr 1
    · rw [L2.inner_def,←integral_indicator (D n).open_carrier.measurableSet]
      apply integral_congr_ae
      filter_upwards [(hFL n).coeFn_toLp,zero_extend_ae (D n) (H1Mass (D n) (U n))] with z hz hu
      change F n z=f n z at hz
      change globalH1Mass (D n) (U n) z=(D n).carrier.indicator (H1Mass (D n) (U n)) z at hu
      rw [hz,hu]
      by_cases hZ:z∈(D n).carrier <;> simp [f,hZ,RCLike.inner_apply,mul_comm] <;> tauto
    · rw [L2.inner_def,←integral_indicator (D n).open_carrier.measurableSet]
      apply integral_congr_ae
      filter_upwards [(hQL n).coeFn_toLp,zero_extend_ae (D n) (partialMap (D n).carrier 1 (U n).val)] with z hz hu
      change Q n z=q n z at hz
      change globalPartial (D n) (U n) 1 z=(D n).carrier.indicator (partialMap (D n).carrier 1 (U n).val) z at hu
      rw [hz,hu]
      by_cases hZ:z∈(D n).carrier <;> simp [q,hZ,RCLike.inner_apply,mul_comm] <;> tauto
  have hL1:⟪F0,V⟫_ℝ=∫ z,stripEndpointBulkWeight J a b g z*V z:=by
    rw [L2.inner_def];apply integral_congr_ae;filter_upwards [hF0] with z hz;rw [hz];simp [RCLike.inner_apply,mul_comm]
  have hL2:⟪Q0,Y⟫_ℝ=∫ z,stripEndpointDerivWeight J a b g z*Y z:=by
    rw [L2.inner_def];apply integral_congr_ae;filter_upwards [hQ0] with z hz;rw [hz];simp [RCLike.inner_apply,mul_comm]
  rw [←hL1,←hL2]
  exact (h1.add h2).congr fun n=>(hRead n).symm
#print axioms localized_endpoint_pair_limit
end RobinFull
