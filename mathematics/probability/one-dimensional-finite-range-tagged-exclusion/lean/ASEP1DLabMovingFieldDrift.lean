import ASEP1DLabMovingFieldApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labFieldRate_diffBound (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q r:ℤ→ℤ→ℝ) (K:ℝ) (hK:0≤K) (hB:∀u z,|q u z-r u z|≤K) (η:ℤ→Bool):
    |labFieldRate S D p q η-labFieldRate S D p r η|≤labFieldRateBound S D p K:=by
  unfold labFieldRate labFieldRateBound
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i:{z:Site//z∈embeddedSupport S},p i.val.1*(D.card:ℝ)*K:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _≤∑u∈D,p i.val.1*K:=by
          apply Finset.sum_le_sum
          intro u hu
          rw [show p i.val.1*q u i.val.1*labArrowGateReal η u i.val.1-p i.val.1*r u i.val.1*labArrowGateReal η u i.val.1=
              p i.val.1*(q u i.val.1-r u i.val.1)*labArrowGateReal η u i.val.1 by ring,abs_mul,abs_mul,abs_of_nonneg (hp _)]
          exact (mul_le_of_le_one_right (mul_nonneg (hp _) (abs_nonneg _)) (labArrowGateReal_bound η u i.val.1)).trans (mul_le_mul_of_nonneg_left (hB _ _) (hp _))
        _=_:=by simp [nsmul_eq_mul];ring
    _=_:=by rw [Finset.sum_mul,Finset.sum_mul]
theorem labMovingFieldRate_measurable (S D:Finset ℤ) (p:ℤ→ℝ) (q:NNReal→ℤ→ℤ→ℝ) (hq:∀u z,Measurable (fun v:NNReal=>q v u z)):
    Measurable (fun v:ℝ×(ℤ→Bool)=>labFieldRate S D p (q v.1.toNNReal) v.2):=by
  unfold labFieldRate
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro u hu
  have hG:Measurable (fun η=>labArrowGateReal η u i.val.1):=(labOccReal_measurable u).mul (measurable_const.sub (labOccReal_measurable (u+i.val.1)))
  exact (measurable_const.mul ((hq u i.val.1).comp ((show Measurable Real.toNNReal by fun_prop).comp measurable_fst))).mul (hG.comp measurable_snd)
theorem labMovingFieldRate_meshError (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:NNReal→ℤ→ℤ→ℝ) (K:ℝ) (hK:0≤K) (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (T:NNReal) (n:ℕ) (v:ℝ) (hv:v∈Ioc (0:ℝ) (T:ℝ)) (η:ℤ→Bool):
    let d:=rankMeshWidth 0 T n
    let τ:=rankMeshTime 0 d
    |labFieldRate S D p (q v.toNNReal) η-labPieceStepState τ (n+1) (fun i=>labFieldRate S D p (q (τ i))) v η|≤labFieldRateBound S D p (K*(d:ℝ)):=by
  dsimp only
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have ht:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have hv':v∈Ioc (τ 0:ℝ) (τ (n+1):ℝ):=by simpa only [h0,ht,NNReal.coe_zero] using hv
  obtain ⟨i,hi,hvi⟩:=orderedPartition_cover τ (n+1) v hv'
  rw [labPieceStepState_value τ hτ (n+1) _ v η i hi hvi]
  have hd:((τ (i+1):NNReal):ℝ)-(τ i:ℝ)=(d:ℝ):=by unfold τ;rw [rankMeshTime_succ];push_cast;ring
  apply labFieldRate_diffBound S D p hp _ _ _ (by positivity)
  intro u z
  have H:=hLip v.toNNReal (τ i) u z
  rw [Real.coe_toNNReal v hv.1.le,abs_of_nonneg (sub_nonneg.mpr hvi.1.le)] at H
  exact H.trans (mul_le_mul_of_nonneg_left (by linarith [hvi.2,hd]) hK)
theorem labMovingStepIntegral_bound (S:Finset ℤ) (G:NNReal→(ℤ→Bool)→ℝ) (hG:Measurable (fun v:ℝ×(ℤ→Bool)=>G v.1.toNNReal v.2))
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ) (hF:∀i,Measurable (F i))
    (A:ℝ) (hA:0≤A) (hGbound:∀v η,|G v η|≤A) (hFbound:∀i η,|F i η|≤A)
    (E:ℝ) (hE:0≤E) (T:NNReal) (hErr:∀v∈Ioc (0:ℝ) (T:ℝ),∀η,|G v.toNNReal η-labPieceStepState τ n F v η|≤E)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal) (ht:t≤T):
    |(∫v in (0:ℝ)..(t:ℝ),G v.toNNReal (actualLabOccupation S a v.toNNReal))-labPieceActual S F τ n t a|≤E*(T:ℝ):=by
  rw [labPieceActual_stepIntegral S F hF (fun _=>A) hFbound τ hτ n t a]
  let f:=fun v:ℝ=>G v.toNNReal (actualLabOccupation S a v.toNNReal)
  let g:=fun v:ℝ=>labPieceStepState τ n F v (actualLabOccupation S a v.toNNReal)
  have hMap:Measurable (fun v:ℝ=>((a,v.toNNReal):PathTime S)):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
  have hState:=(actualLabOccupation_jointMeasurable S).comp hMap
  change Measurable (fun v:ℝ=>actualLabOccupation S a v.toNNReal) at hState
  have hfM:Measurable f:=hG.comp (measurable_id.prodMk hState)
  have hgM:Measurable g:=(labPieceStepState_measurable τ n F hF).comp (measurable_id.prodMk hState)
  have hfI:IntervalIntegrable f volume 0 (t:ℝ):=by
    rw [intervalIntegrable_iff,uIoc_of_le (NNReal.coe_nonneg t)]
    apply Integrable.of_bound hfM.stronglyMeasurable.aestronglyMeasurable A
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact hGbound _ _
  have hgI:IntervalIntegrable g volume 0 (t:ℝ):=by
    rw [intervalIntegrable_iff,uIoc_of_le (NNReal.coe_nonneg t)]
    apply Integrable.of_bound hgM.stronglyMeasurable.aestronglyMeasurable A
    exact Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact labPieceStepState_bound τ hτ n F A hA (fun i hi=>hFbound i) _ _
  change |(∫v in (0:ℝ)..(t:ℝ),f v)-(∫v in (0:ℝ)..(t:ℝ),g v)|≤_
  rw [←intervalIntegral.integral_sub hfI hgI,←Real.norm_eq_abs]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(t:ℝ)) (C:=E) (f:=fun v=>f v-g v) (fun v hv=>by
    rw [uIoc_of_le (NNReal.coe_nonneg t)] at hv
    rw [Real.norm_eq_abs]
    exact hErr v ⟨hv.1,hv.2.trans (NNReal.coe_le_coe.mpr ht)⟩ _)
  rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg t)] at H
  exact H.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hE)
theorem labMovingFieldDrift_meshError (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0)
    (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J) (hQ:∀u z,Measurable (fun v:NNReal=>q v u z))
    (K:ℝ) (hK:0≤K) (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (T t:NNReal) (ht:t≤T) (n:ℕ):
    let d:=rankMeshWidth 0 T n
    let τ:=rankMeshTime 0 d
    |(∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p (q v.toNNReal) (actualLabOccupation S a v.toNNReal))-
      ∑i∈Finset.range (n+1),∫v in (τ i:ℝ)..(labTimeClip (τ i) (τ (i+1)) t:ℝ),
        labFieldRate S D p (q (τ i)) (actualLabOccupation S a v.toNNReal)|≤labFieldRateBound S D p (K*(d:ℝ))*(T:ℝ):=by
  dsimp only
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  let F:=fun i=>labFieldRate S D p (q (τ i))
  let G:=fun s=>labFieldRate S D p (q s)
  let A:=labFieldRateBound S D p J
  let E:=labFieldRateBound S D p (K*(d:ℝ))
  have hA:0≤A:=labFieldRateBound_nonneg S D p hp J hJ
  have hE:0≤E:=labFieldRateBound_nonneg S D p hp _ (by positivity)
  have hB':∀s η,|G s η|≤A:=fun s η=>labFieldRate_bound S D D p hp _ (hq s) J hJ (hB s) _
  have hErr:∀v∈Ioc (0:ℝ) (T:ℝ),∀η,|G v.toNNReal η-labPieceStepState τ (n+1) F v η|≤E:=fun v hv η=>labMovingFieldRate_meshError S D p hp q K hK hLip T n v hv η
  exact labMovingStepIntegral_bound S G (labMovingFieldRate_measurable S D p q hQ) τ hτ (n+1) F (fun i=>labFieldRate_measurable S D p (q (τ i))) A hA hB' (fun i=>hB' (τ i)) E hE T hErr a t ht
#print axioms labMovingStepIntegral_bound
#print axioms labFieldRate_diffBound
#print axioms labMovingFieldRate_measurable
#print axioms labMovingFieldRate_meshError
#print axioms labMovingFieldDrift_meshError
end
end ASEP1D
