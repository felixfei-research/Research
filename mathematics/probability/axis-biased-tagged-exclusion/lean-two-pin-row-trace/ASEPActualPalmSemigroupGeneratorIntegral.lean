import ASEPActualPalmGraphCoreClosure
open Filter Topology Set MeasureTheory intervalIntegral
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSemigroupGeneratorIntegral (P:ℝ→GlobalCloudL2→L[ℝ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u))
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0))
    (u v:GlobalCloudL2) (h0:HasDerivWithinAt (fun x=>P x u) v (Ici 0) 0)
    (t:ℝ) (ht:0≤t):
    P t u-u=∫x in 0..t,P x v:=by
  have hc:∀w:GlobalCloudL2,ContinuousOn (fun x=>P x w) (Icc 0 t):=fun w=>(hCont w).mono (fun x hx=>hx.1)
  have hi:IntervalIntegrable (fun x=>P x v) volume 0 t:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact hc v
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hc u)
    (fun x hx=>(actualPalmContractionDerivativePropagation P hP hP0 hSem hCont u v h0 t x (Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)) hi
  simpa [hP0] using H.symm

theorem actualPalmSemigroupIntegralGenerator (P:ℝ→GlobalCloudL2→L[ℝ] GlobalCloudL2)
    (hP0:∀u,P 0 u=u)
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0))
    (u v:GlobalCloudL2) (hI:∀t≥0,P t u-u=∫x in 0..t,P x v):
    HasDerivWithinAt (fun x=>P x u) v (Ici 0) 0:=by
  rw [hasDerivWithinAt_iff_tendsto]
  have hcv:ContinuousWithinAt (fun x=>P x v) (Ici 0) 0:=hCont v 0 (by simp)
  have hsmall:∀ε>0,∃δ>0,∀x∈Ici (0:ℝ),|x|<δ→‖P x v-v‖≤ε:=by
    intro e he
    have H:=Metric.continuousWithinAt_iff.mp hcv e he
    obtain ⟨d,hd,H⟩:=H
    exact ⟨d,hd,fun x hx hxδ=>(by simpa [dist_eq_norm,Real.norm_eq_abs,hP0] using (H hx (by simpa [Real.dist_eq] using hxδ)).le)⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε he
  obtain ⟨d,hd,H⟩:=hsmall (ε/2) (by linarith)
  refine ⟨d,hd,?_⟩
  intro x hx hxd
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),sub_zero,hP0,hI x hx]
  by_cases hxzero:x=0
  · subst x;simp [he]
  have hxpos:0<x:=lt_of_le_of_ne hx (Ne.symm hxzero)
  have hi:IntervalIntegrable (fun y=>P y v) volume 0 x:=by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx]; exact (hCont v).mono (fun y hy=>hy.1)
  have hc:IntervalIntegrable (fun _ :ℝ=>v) volume 0 x:=intervalIntegrable_const
  have heq:(∫y in 0..x,P y v)-x • v=∫y in 0..x,(P y v-v):=by
    rw [intervalIntegral.integral_sub hi hc,intervalIntegral.integral_const,sub_zero]
  rw [heq,Real.norm_eq_abs,abs_of_pos hxpos]
  have hn:‖∫y in 0..x,P y v-v‖≤(ε/2)*x:=by
    have hb:∀y∈uIoc (0:ℝ) x,‖P y v-v‖≤ε/2:=by
      intro y hy
      rw [uIoc_of_le hx] at hy
      apply H y hy.1.le
      rw [abs_of_pos hy.1]
      exact hy.2.trans_lt (by simpa [Real.dist_eq,abs_of_pos hxpos] using hxd)
    simpa [abs_of_pos hxpos] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc
    _≤x⁻¹*((ε/2)*x):=mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hx)
    _=ε/2:=by field_simp
    _<ε:=by linarith

#print axioms actualPalmSemigroupGeneratorIntegral
#print axioms actualPalmSemigroupIntegralGenerator
end
end ASEPTwoPin
