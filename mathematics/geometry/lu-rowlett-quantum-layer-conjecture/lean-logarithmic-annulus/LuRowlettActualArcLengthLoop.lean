import LuRowlettActualArcLengthReparameterization
open Set Filter Metric Real MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace LuRowlettLogPotential
noncomputable section

theorem actualCurveArcDifference {P E:Type*} [MetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (emb:P→E) (old:ℝ→P) (D:ℝ→E)
    (hD:∀ u∈Icc (0:ℝ) 1,HasDerivAt (emb ∘ old) (D u) u)
    (hDc:ContinuousOn D (Icc 0 1)) (s t:ℝ) (hs:s∈Icc 0 1) (ht:t∈Icc 0 1) (hst:s≤t):
    dist (emb (old t)) (emb (old s))≤arcLength (fun u=>‖D u‖) t-arcLength (fun u=>‖D u‖) s:=by
  have hc:ContinuousOn D (uIcc s t):=hDc.mono (by rw [uIcc_of_le hst];exact Icc_subset_Icc hs.1 ht.2)
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu=>hD u (by rw [uIcc_of_le hst] at hu;exact ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩)) (hc.intervalIntegrable (μ:=volume))
  have hn:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=D) hst
  rw [he] at hn
  have ha:=intervalIntegral.integral_add_adjacent_intervals
    ((hDc.norm.mono (show uIcc 0 s⊆Icc 0 1 by rw [uIcc_of_le hs.1];exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable (μ:=volume))
    hc.norm.intervalIntegrable
  change ‖emb (old t)-emb (old s)‖≤_ at hn
  rw [dist_eq_norm]
  unfold arcLength
  linarith

/-- The constant-speed intrinsic parameterization is constructed from the
actual positive continuous ambient speed via normalized accumulated length.
Its inverse angular parameter is also constructed. -/
theorem actualArcLengthLoop {P E:Type*} [MetricSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (emb:P→E) (hlen:IntrinsicLengthControlled emb) (old:ℝ→P) (b:P)
    (hOld:ContinuousOn old (Icc 0 1)) (h0:old 0=b) (h1:old 1=b)
    (D:ℝ→E) (hD:∀ t∈Icc (0:ℝ) 1,HasDerivAt (emb ∘ old) (D t) t)
    (hDc:ContinuousOn D (Icc 0 1)) (hDp:∀ t∈Icc (0:ℝ) 1,0<‖D t‖):
    ∃ (loop:ℝ→P) (param:ℝ→ℝ),
      ContinuousOn loop (Icc 0 1) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ u∈Icc (0:ℝ) 1,dist (loop t) (loop u)≤
        arcLength (fun x=>‖D x‖) 1*|t-u|) ∧ loop 0=b ∧ loop 1=b ∧
      ContinuousOn param (Icc 0 1) ∧ MapsTo param (Icc 0 1) (Icc 0 1) ∧
      param 0=0 ∧ param 1=1 ∧ (∀ t∈Icc (0:ℝ) 1,loop (param t)=old t) := by
  let v:=fun t=>‖D t‖
  let L:=arcLength v 1
  let A:=fun t=>arcLength v t/L
  obtain ⟨hc,hm,hz,hp⟩:=actualArcLengthRegular v hDc.norm hDp
  have hL:0<L:=hp
  have hA:ContinuousOn A (Icc 0 1):=hc.div_const _
  have hA0:A 0=0:=by simp [A,hz]
  have hA1:A 1=1:=by unfold A L;exact div_self hp.ne'
  have hAm:StrictMonoOn A (Icc 0 1):=fun s hs t ht hst=>(div_lt_div_iff_of_pos_right hL).2 (hm hs ht hst)
  have hMap:MapsTo A (Icc 0 1) (Icc 0 1):=by
    intro t ht
    exact ⟨hA0 ▸ hAm.monotoneOn (by norm_num) ht ht.1,hA1 ▸ hAm.monotoneOn ht (by norm_num) ht.2⟩
  obtain ⟨e,he⟩:=arcLengthHomeomorph v hDc.norm hDp
  let p:=fun t:ℝ=>if ht:t∈Icc (0:ℝ) 1 then (e.symm ⟨t,ht⟩:ℝ) else 0
  have hpU:MapsTo p (Icc 0 1) (Icc 0 1):=by
    intro t ht;unfold p;rw [dif_pos ht];exact (e.symm ⟨t,ht⟩).property
  have hpC:ContinuousOn p (Icc 0 1):=by
    rw [continuousOn_iff_continuous_restrict]
    have hec:Continuous (fun t:Icc (0:ℝ) 1=>(e.symm t:ℝ)):=continuous_subtype_val.comp e.symm.continuous
    apply hec.congr
    intro t
    change (e.symm t:ℝ)=p t.val
    unfold p
    rw [dif_pos t.property]
  have hAp:∀ t∈Icc (0:ℝ) 1,A (p t)=t:=by
    intro t ht
    unfold p
    rw [dif_pos ht]
    unfold A L
    rw [←he (e.symm ⟨t,ht⟩),e.apply_symm_apply]
  have hpA:∀ t∈Icc (0:ℝ) 1,p (A t)=t:=by
    intro t ht
    unfold p
    rw [dif_pos (hMap ht)]
    have heq:(⟨A t,hMap ht⟩:Icc (0:ℝ) 1)=e ⟨t,ht⟩:=Subtype.ext (he ⟨t,ht⟩).symm
    rw [heq,e.symm_apply_apply]
  let loop:=old ∘ p
  have hlc:ContinuousOn loop (Icc 0 1):=hOld.comp hpC hpU
  have hLip:∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,dist (emb (loop t)) (emb (loop s))≤L*|t-s|:=by
    intro s hs t ht
    wlog hst:s≤t generalizing s t
    · rw [dist_comm,abs_sub_comm]
      exact this t ht s hs (le_of_not_ge hst)
    have hps:p s≤p t:=by
      by_contra! hn
      have heq:=hAm (hpU ht) (hpU hs) hn
      rw [hAp t ht,hAp s hs] at heq
      linarith
    have hb:=actualCurveArcDifference emb old D hD hDc (p s) (p t) (hpU hs) (hpU ht) hps
    have htA:=hAp t ht
    have hsA:=hAp s hs
    change arcLength v (p t)/L=t at htA
    change arcLength v (p s)/L=s at hsA
    have htA':arcLength v (p t)=t*L:=(div_eq_iff hL.ne').mp htA
    have hsA':arcLength v (p s)=s*L:=(div_eq_iff hL.ne').mp hsA
    change dist (emb (old (p t))) (emb (old (p s)))≤L*|t-s|
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    change _≤arcLength v (p t)-arcLength v (p s) at hb
    rw [htA',hsA'] at hb
    linarith only [hb]
  have hloop0:loop 0=b:=by
    change old (p 0)=b
    have heq:=hpA 0 (by norm_num)
    rw [hA0] at heq
    rw [heq,h0]
  have hloop1:loop 1=b:=by
    change old (p 1)=b
    have heq:=hpA 1 (by norm_num)
    rw [hA1] at heq
    rw [heq,h1]
  refine ⟨loop,A,hlc,?_,hloop0,hloop1,hA,hMap,hA0,hA1,?_⟩
  · intro t ht u hu
    exact intrinsicPathLipschitzFromAmbient emb hlen loop L hlc hLip u hu t ht
  · intro t ht
    change old (p (A t))=old t
    rw [hpA t ht]

#print axioms actualCurveArcDifference
#print axioms actualArcLengthLoop
end
end LuRowlettLogPotential
