import LondonActualGlobalCoulombCoreBound
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]
variable {I:Type*}[Fintype I]

lemma london_weighted_square_memLp (W f:X→ℝ)(hW:Measurable W)(h0:∀x,0≤W x)
    (hf:MemLp f 2 ν)(hI:Integrable (fun x=>W x*(f x)^2) ν):
    MemLp (fun x=>Real.sqrt (W x)*f x) 2 ν:=by
  apply (memLp_two_iff_integrable_sq
    ((Real.continuous_sqrt.measurable.comp hW).aestronglyMeasurable.mul hf.1)).2
  convert hI using 1
  funext x;change (Real.sqrt (W x)*f x)^2=W x*(f x)^2;rw [mul_pow,Real.sq_sqrt (h0 x)]

lemma london_weighted_L2_norm (W f:X→ℝ)(h0:∀x,0≤W x)
    (h:MemLp (fun x=>Real.sqrt (W x)*f x) 2 ν):
    ‖h.toLp _‖^2=∫x,W x*(f x)^2 ∂ν:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (h0 x)]

/-- The physical weighted square expectation has a genuine H¹-continuous
extension from compact C¹, whenever the actual core weighted square
bound holds. The extension is the literal singular multiplier on the
measurable wave, identified by two successive a.e. subsequences; there
is no appeal to an opaque form completion or assumed weighting. -/
theorem actual_london_weighted_H1_limit (W:X→ℝ)(hW:Measurable W)(h0:∀x,0≤W x)
    (v:I→X)(hCore:∀g:X→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      Integrable (fun x=>W x*(g x)^2) ν∧
      (∫x,W x*(g x)^2 ∂ν)≤(∑i:I,∫x,(fderiv ℝ g x (v i))^2 ∂ν)+(∫x,(g x)^2 ∂ν))
    (f:X→ℝ)(hf:MemLp f 2 ν)(D:I→X→ℝ)(hD:∀i,MemLp (D i) 2 ν)
    (g:ℕ→X→ℝ)(hg:∀n,ContDiff ℝ 1 (g n))(hgS:∀n,HasCompactSupport (g n))
    (hF:Tendsto (fun n:ℕ=>∫x,(g n x-f x)^2 ∂ν) atTop (𝓝 0))
    (hG:∀i:I,Tendsto (fun n:ℕ=>∫x,(fderiv ℝ (g n) x (v i)-D i x)^2 ∂ν) atTop (𝓝 0)):
    Integrable (fun x=>W x*(f x)^2) ν ∧
      Tendsto (fun n:ℕ=>∫x,W x*(g n x)^2 ∂ν) atTop (𝓝 (∫x,W x*(f x)^2 ∂ν)):=by
  have hg2(n:ℕ):MemLp (g n) 2 ν:=(hg n).continuous.memLp_of_hasCompactSupport (hgS n)
  have hgD(n:ℕ)(i:I):MemLp (fun x=>fderiv ℝ (g n) x (v i)) 2 ν:=by
    have H:=london_directional_fderiv_compact (g n) (hg n) (hgS n) (v i)
    exact H.1.memLp_of_hasCompactSupport H.2
  let F:=fun n=> (hg2 n).toLp _
  let F0:=hf.toLp _
  let G:=fun n i=>(hgD n i).toLp _
  let G0:=fun i=>(hD i).toLp _
  have hfLp:Tendsto F atTop (𝓝 F0):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hEq:∀n:ℕ,‖F n-F0‖=Real.sqrt (∫x,(g n x-f x)^2 ∂ν):=by
      intro n
      rw [←london_l2_sub_readout_toLp ν (g n) f (hg2 n) hf,Real.sqrt_sq (norm_nonneg _)]
    simpa only [hEq,Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hF)
  have hgLp(i:I):Tendsto (fun n=>G n i) atTop (𝓝 (G0 i)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hEq:∀n:ℕ,‖G n i-G0 i‖=Real.sqrt (∫x,(fderiv ℝ (g n) x (v i)-D i x)^2 ∂ν):=by
      intro n
      rw [←london_l2_sub_readout_toLp ν _ _ (hgD n i) (hD i),Real.sqrt_sq (norm_nonneg _)]
    simpa only [hEq,Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp (hG i))
  let P:=fun n:ℕ=>(F n,G n)
  let P0:=(F0,G0)
  have hp:Tendsto P atTop (𝓝 P0):=hfLp.prodMk_nhds (tendsto_pi_nhds.mpr hgLp)
  have hqMem(n:ℕ):MemLp (fun x=>Real.sqrt (W x)*g n x) 2 ν:=
    london_weighted_square_memLp ν W (g n) hW h0 (hg2 n) (hCore (g n) (hg n) (hgS n)).1
  let Q:=fun n=>(hqMem n).toLp _
  have hQdiff(n m:ℕ):‖Q n-Q m‖≤((Fintype.card I:ℝ)+1)*‖P n-P m‖:=by
    let w:=g n-g m
    have hw:ContDiff ℝ 1 w:=(hg n).sub (hg m)
    have hwS:HasCompactSupport w:=(hgS n).sub (hgS m)
    have hwL:MemLp w 2 ν:=(hg2 n).sub (hg2 m)
    have hWM:=london_weighted_square_memLp ν W w hW h0 hwL (hCore w hw hwS).1
    have hQeq:Q n-Q m=hWM.toLp _:=by
      unfold Q
      rw [←MemLp.toLp_sub]
      apply MemLp.toLp_congr
      exact Eventually.of_forall (fun x=>by change Real.sqrt (W x)*g n x-Real.sqrt (W x)*g m x=Real.sqrt (W x)*(g n x-g m x);ring)
    have H:‖Q n-Q m‖^2≤(∑i:I,‖G n i-G m i‖^2)+‖F n-F m‖^2:=by
      rw [hQeq,london_weighted_L2_norm ν W w h0 hWM]
      have H:= (hCore w hw hwS).2
      have hDer(x:X)(i:I):fderiv ℝ w x (v i)=fderiv ℝ (g n) x (v i)-fderiv ℝ (g m) x (v i):=by
        unfold w
        rw [fderiv_sub ((hg n).differentiable le_rfl x) ((hg m).differentiable le_rfl x),ContinuousLinearMap.sub_apply]
      have hE(i:I):‖G n i-G m i‖^2=∫x,(fderiv ℝ w x (v i))^2 ∂ν:=by
        rw [london_l2_sub_readout_toLp ν _ _ (hgD n i) (hgD m i)]
        simp_rw [hDer]
      simp_rw [hE]
      rw [london_l2_sub_readout_toLp ν (g n) (g m) (hg2 n) (hg2 m)]
      exact H
    have h1:‖F n-F m‖≤‖P n-P m‖:=norm_fst_le (P n-P m)
    have h2(i:I):‖G n i-G m i‖≤‖P n-P m‖:=(norm_le_pi_norm (G n-G m) i).trans (norm_snd_le (P n-P m))
    have h3: (∑i:I,‖G n i-G m i‖^2)≤(Fintype.card I:ℝ)*‖P n-P m‖^2:=by
      have HH:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (h2 i) 2)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at HH
      exact HH
    have h4:=pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hc:0≤(Fintype.card I:ℝ):=Nat.cast_nonneg _
    have hPP:0≤‖P n-P m‖:=norm_nonneg _
    have hQQ:0≤‖Q n-Q m‖:=norm_nonneg _
    have hC: ((Fintype.card I:ℝ)+1)*‖P n-P m‖^2≤(((Fintype.card I:ℝ)+1)*‖P n-P m‖)^2:=by
      nlinarith only [mul_nonneg (mul_nonneg hc (by linarith only [hc]:0≤(Fintype.card I:ℝ)+1)) (sq_nonneg ‖P n-P m‖)]
    have HH:‖Q n-Q m‖^2≤(((Fintype.card I:ℝ)+1)*‖P n-P m‖)^2:=H.trans ((by linarith only [h3,h4] : _≤((Fintype.card I:ℝ)+1)*‖P n-P m‖^2).trans hC)
    nlinarith only [HH,hQQ,mul_nonneg (show 0≤(Fintype.card I:ℝ)+1 by linarith only [hc]) hPP]
  have hPC:=hp.cauchySeq
  have hQC:CauchySeq Q:=by
    rw [Metric.cauchySeq_iff] at hPC ⊢
    intro ε hε
    let C:ℝ:=(Fintype.card I:ℝ)+1
    have hC:0<C:=by unfold C;positivity
    obtain ⟨N,hN⟩:=hPC (ε/C) (by positivity)
    refine ⟨N,fun m hm n hn=>?_⟩
    have hh:‖P m-P n‖<ε/C:=by simpa only [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]
    exact (hQdiff m n).trans_lt (by unfold C at *;exact (lt_div_iff₀ hC).mp hh |> (by simpa [mul_comm] : _→_))
  obtain ⟨q,hq⟩:=cauchySeq_tendsto_of_complete hQC
  obtain ⟨s,hs,hFa⟩:=(tendstoInMeasure_of_tendsto_Lp hfLp).exists_seq_tendsto_ae
  obtain ⟨t,ht,hQa⟩:=(tendstoInMeasure_of_tendsto_Lp (hq.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have hFns:∀ᵐx:X ∂ν,∀n:ℕ,F n x=g n x:=by rw [ae_all_iff];exact fun n=>(hg2 n).coeFn_toLp
  have hQns:∀ᵐx:X ∂ν,∀n:ℕ,Q n x=Real.sqrt (W x)*g n x:=by rw [ae_all_iff];exact fun n=>(hqMem n).coeFn_toLp
  have hEq:∀ᵐx:X ∂ν,q x=Real.sqrt (W x)*f x:=by
    filter_upwards [hFa,hQa,hFns,hQns,hf.coeFn_toLp] with x hx hy hxf hxq hx0
    have H:=hx.comp ht.tendsto_atTop
    change Tendsto (fun n:ℕ=>F (s (t n)) x) atTop (𝓝 (F0 x)) at H
    simp_rw [hxf] at H
    change Tendsto (fun n:ℕ=>Q (s (t n)) x) atTop (𝓝 (q x)) at hy
    simp_rw [hxq] at hy
    have H2:=H.const_mul (Real.sqrt (W x))
    rw [hx0] at H2
    exact tendsto_nhds_unique hy H2
  have hMem:MemLp (fun x=>Real.sqrt (W x)*f x) 2 ν:=MemLp.ae_eq hEq (Lp.memLp q)
  have hIq:Integrable (fun x=>W x*(f x)^2) ν:=by
    convert hMem.integrable_sq using 1
    funext x;rw [mul_pow,Real.sq_sqrt (h0 x)]
  have hqVal:q=hMem.toLp _:=by
    apply Lp.ext
    filter_upwards [hEq,hMem.coeFn_toLp] with x hx hy
    exact hx.trans hy.symm
  refine ⟨hIq,?_⟩
  have hqE:∀n:ℕ,‖Q n‖^2=∫x,W x*(g n x)^2 ∂ν:=fun n=>london_weighted_L2_norm ν W (g n) h0 (hqMem n)
  have H:=hq.norm.pow 2
  rw [hqVal,london_weighted_L2_norm ν W f h0 hMem] at H
  simpa only [hqE] using H

#print axioms actual_london_weighted_H1_limit
end
end LondonLower
