import LuRowlettActualEssentialLoopFromCoordinate
open Set Filter Metric Real MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace LuRowlettLogPotential
noncomputable section

theorem intrinsicPathLipschitzFromAmbient {P E:Type*} [MetricSpace P] [MetricSpace E]
    (emb:P→E) (hlen:IntrinsicLengthControlled emb) (loop:ℝ→P) (L:ℝ)
    (hc:ContinuousOn loop (Icc 0 1))
    (hLip:∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,dist (emb (loop t)) (emb (loop s))≤L*|t-s|):
    ∀ s∈Icc (0:ℝ) 1,∀ t∈Icc (0:ℝ) 1,dist (loop t) (loop s)≤L*|t-s| := by
  intro s hs t ht
  let G:=loop ∘ AffineMap.lineMap (k:=ℝ) s t
  have hG:ContinuousOn G (Icc 0 1):=hc.comp AffineMap.lineMap_continuous.continuousOn
    (fun u hu=>(convex_Icc (0:ℝ) 1).lineMap_mem hs ht hu)
  have hb:=hlen G (L*|t-s|) hG
  have hp:∀ (n:ℕ) (τ:ℕ→ℝ),τ 0=0→τ n=1→Monotone τ→
      (∑ j∈Finset.range n,dist (emb (G (τ (j+1)))) (emb (G (τ j))))≤L*|t-s|:=by
    intro n τ h0 h1 hm
    have hτ:∀ j≤n,τ j∈Icc 0 1:=fun j hj=>⟨h0 ▸ hm (Nat.zero_le j),h1 ▸ hm hj⟩
    have hb':∀ j∈Finset.range n,dist (emb (G (τ (j+1)))) (emb (G (τ j)))≤
      L*|t-s| *(τ (j+1)-τ j):=by
      intro j hj
      have hjn:=Finset.mem_range.mp hj
      have ha:AffineMap.lineMap s t (τ j)∈Icc 0 1:=(convex_Icc (0:ℝ) 1).lineMap_mem hs ht (hτ j hjn.le)
      have hb'':AffineMap.lineMap s t (τ (j+1))∈Icc 0 1:=(convex_Icc (0:ℝ) 1).lineMap_mem hs ht (hτ _ hjn)
      have hh:=hLip _ ha _ hb''
      rw [←Real.dist_eq,lineMapDist,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (hm (Nat.le_succ j)))] at hh
      simp only [G,Function.comp_apply]
      simpa only [mul_left_comm,mul_assoc,mul_comm] using hh
    calc
      _≤∑ j∈Finset.range n,L*|t-s| *(τ (j+1)-τ j):=Finset.sum_le_sum hb'
      _=L*|t-s|:=by rw [←Finset.mul_sum,Finset.sum_range_sub,h0,h1,sub_zero,mul_one]
  simpa [G,Function.comp_apply] using hb hp

def arcLength (v:ℝ→ℝ) (t:ℝ):ℝ:=∫ s in 0..t,v s

theorem actualArcLengthRegular (v:ℝ→ℝ) (hvc:ContinuousOn v (Icc 0 1))
    (hv:∀ t∈Icc (0:ℝ) 1,0<v t):
    ContinuousOn (arcLength v) (Icc 0 1) ∧ StrictMonoOn (arcLength v) (Icc 0 1) ∧
    arcLength v 0=0 ∧ 0<arcLength v 1:=by
  have hc:ContinuousOn (arcLength v) (Icc 0 1):=by
    apply (intervalIntegral.continuousOn_primitive (μ:=volume) (hvc.integrableOn_compact isCompact_Icc)).congr
    intro x hx
    exact (intervalIntegral.integral_of_le (f:=v) (μ:=volume) hx.1)
  have hmono:StrictMonoOn (arcLength v) (Icc 0 1):=by
    intro s hs t ht hst
    have hsI:IntervalIntegrable v volume 0 s:=hvc.mono (by rw [uIcc_of_le hs.1];exact Icc_subset_Icc le_rfl hs.2) |>.intervalIntegrable
    have htI:IntervalIntegrable v volume s t:=hvc.mono (by rw [uIcc_of_le hst.le];exact Icc_subset_Icc hs.1 ht.2) |>.intervalIntegrable
    have hadd:=intervalIntegral.integral_add_adjacent_intervals hsI htI
    have hp:=intervalIntegral.integral_pos hst (hvc.mono (Icc_subset_Icc hs.1 ht.2)) (fun u hu=>(hv u ⟨hs.1.trans hu.1.le,hu.2.trans ht.2⟩).le)
      ⟨s,⟨le_rfl,hst.le⟩,hv s hs⟩
    unfold arcLength
    linarith
  have hz:arcLength v 0=0:=by simp [arcLength]
  exact ⟨hc,hmono,hz,by simpa only [hz] using hmono (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_lt_one⟩

theorem arcLengthHomeomorph (v:ℝ→ℝ) (hvc:ContinuousOn v (Icc 0 1))
    (hv:∀ t∈Icc (0:ℝ) 1,0<v t):
    ∃ e:Icc (0:ℝ) 1 ≃ₜ Icc (0:ℝ) 1,∀ t:Icc (0:ℝ) 1,(e t:ℝ)=arcLength v t/arcLength v 1:=by
  obtain ⟨hc,hm,hz,hp⟩:=actualArcLengthRegular v hvc hv
  let A:=fun t=>arcLength v t/arcLength v 1
  have hA:ContinuousOn A (Icc 0 1):=hc.div_const _
  have hAm:StrictMonoOn A (Icc 0 1):=fun s hs t ht hst=>(div_lt_div_iff_of_pos_right hp).2 (hm hs ht hst)
  have hA0:A 0=0:=by simp [A,hz]
  have hA1:A 1=1:=by simp [A,hp.ne']
  have hMap:MapsTo A (Icc 0 1) (Icc 0 1):=by
    intro t ht
    exact ⟨hA0 ▸ hAm.monotoneOn (by norm_num) ht ht.1,hA1 ▸ hAm.monotoneOn ht (by norm_num) ht.2⟩
  let a:=fun t:Icc (0:ℝ) 1=>(⟨A t,hMap t.property⟩:Icc (0:ℝ) 1)
  have hai:Function.Injective a:=by
    intro s t he
    apply Subtype.ext
    exact hAm.injOn s.property t.property (congrArg Subtype.val he)
  have has:Function.Surjective a:=by
    intro t
    have ht:t.val∈Icc (A 0) (A 1):=by rw [hA0,hA1];exact t.property
    obtain ⟨s,hs,he⟩:=intermediate_value_Icc zero_le_one hA ht
    exact ⟨⟨s,hs⟩,Subtype.ext he⟩
  have hac:Continuous a:=((continuousOn_iff_continuous_restrict.mp hA)).subtype_mk _
  letI:CompactSpace (Icc (0:ℝ) 1):=isCompact_iff_compactSpace.mp isCompact_Icc
  let e:=(Equiv.ofBijective a ⟨hai,has⟩).toHomeomorphOfContinuousClosed hac hac.isClosedMap
  exact ⟨e,fun _=>rfl⟩

#print axioms intrinsicPathLipschitzFromAmbient
#print axioms actualArcLengthRegular
#print axioms arcLengthHomeomorph
end
end LuRowlettLogPotential
