import ASEPActualPalmCylinderResolventDenseFirstDerivative
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmContractionDerivativePropagation (P:ℝ→GlobalCloudL2→L[ℝ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u))
    (hCont:∀u:GlobalCloudL2,ContinuousOn (fun x=>P x u) (Ici 0))
    (u v:GlobalCloudL2) (h0:HasDerivWithinAt (fun x=>P x u) v (Ici 0) 0)
    (t x:ℝ) (hx:x∈Icc 0 t):
    HasDerivWithinAt (fun y=>P y u) (P x v) (Icc 0 t) x:=by
  let s:=Icc (0:ℝ) t\{x}
  let l:=𝓝[s] x
  let q:=fun d:ℝ=>slope (fun y=>P y u) 0 d
  have hq:Tendsto q (𝓝[Ici (0:ℝ)\{0}] 0) (𝓝 v):=
    hasDerivWithinAt_iff_tendsto_slope.mp h0
  have hdist:Tendsto (fun y:ℝ=>|y-x|) l (𝓝[Ici (0:ℝ)\{0}] 0):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h:(ContinuousAt (fun y:ℝ=>|y-x|) x):=continuousAt_id.sub continuousAt_const |>.abs
      have hh:=h.continuousWithinAt (s:=s)
      unfold ContinuousWithinAt at hh
      simpa [l] using hh
    · filter_upwards [self_mem_nhdsWithin (s:=s) (a:=x)] with y hy
      refine ⟨?_ ,?_⟩
      · change 0≤|y-x|;exact abs_nonneg _
      · change |y-x|≠0;simpa [abs_eq_zero,sub_eq_zero] using hy.2
  have htq:Tendsto (fun y=>‖q (|y-x|)-v‖) l (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.mp (hq.comp hdist)
  have htc:Tendsto (fun y=>‖P y v-P x v‖) l (𝓝 0):=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hCont v x hx.1).mono (fun y hy=>hy.1.1))
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  change Tendsto (slope (fun y=>P y u) x) l (𝓝 (P x v))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun y=>norm_nonneg _) ?_ (by simpa using htq.add htc)
  filter_upwards [self_mem_nhdsWithin (s:=s) (a:=x)] with y hy
  have hy0:0≤y:=hy.1.1
  by_cases hxy:x≤y
  · have hcalc:slope (fun y=>P y u) x y=P x (q (|y-x|)):=by
      unfold q
      rw [abs_of_nonneg (sub_nonneg.mpr hxy),slope_def_module,slope_def_module,sub_zero,hP0]
      rw [show y=x+(y-x) by ring,hSem x (y-x) hx.1 (sub_nonneg.mpr hxy)]
      simp only [map_smul,map_sub]
      ring_nf
    rw [hcalc,←map_sub]
    exact (hP x hx.1 _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hyx:y≤x:=le_of_not_ge hxy
    have hcalc:slope (fun y=>P y u) x y=P y (q (|y-x|)):=by
      unfold q
      rw [abs_of_nonpos (sub_nonpos.mpr hyx),neg_sub,slope_def_module,slope_def_module,sub_zero,hP0]
      have he:P x u=P y (P (x-y) u):=by rw [←hSem y (x-y) hy0 (sub_nonneg.mpr hyx),show y+(x-y)=x by ring]
      rw [he,map_smul,map_sub,show y-x= -(x-y) by ring,inv_neg,neg_smul,smul_sub]
      module
    rw [hcalc]
    calc
      _=‖P y (q (|y-x|)-v)+(P y v-P x v)‖:=by rw [map_sub];congr 1;abel
      _≤‖P y (q (|y-x|)-v)‖+‖P y v-P x v‖:=norm_add_le _ _
      _≤_:=add_le_add_right (hP y hy0 _) _

#print axioms actualPalmContractionDerivativePropagation
end
end ASEPTwoPin
