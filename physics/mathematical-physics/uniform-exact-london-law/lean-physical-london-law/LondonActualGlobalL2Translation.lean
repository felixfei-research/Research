import LondonActualGlobalUniformC6Lower
import LondonActualSmoothCompactL2Density
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace Convolution
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {X:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][MeasurableSpace X][BorelSpace X][FiniteDimensional ℝ X]
variable (ν:Measure X)[IsAddHaarMeasure ν]

lemma london_l2_translate_mem {f:X→ℝ}(hf:MemLp f 2 ν)(a:X):
    MemLp (fun x=>f (x-a)) 2 ν:=
  hf.comp_measurePreserving (measurePreserving_sub_right ν a)

/-- Strong continuity of literal translations in L², on the full
Haar space, including arbitrary measurable square-integrable inputs. -/
theorem actual_london_L2_translation_small [ν.Regular](f:X→ℝ)(hf:MemLp f 2 ν)
    {ε:ℝ}(he:0<ε):
    ∃δ:ℝ,0<δ ∧ ∀a:X,‖a‖<δ→(∫x,(f (x-a)-f x)^2 ∂ν)≤ε:=by
  have hF:MemLp f (ENNReal.ofReal (2:ℝ)) ν:=by simpa using hf
  obtain ⟨g,hgS,hErr,hg,hgL⟩:=hF.exists_hasCompactSupport_integral_rpow_sub_le
    (by norm_num:0<(2:ℝ)) (show 0<ε/12 by positivity)
  have hg2:MemLp g 2 ν:=by simpa using hgL
  have hErr':(∫x,(f x-g x)^2 ∂ν)≤ε/12:=by
    simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hErr
  obtain ⟨R,hR⟩:=hgS.isCompact.isBounded.subset_closedBall (0:X)
  let B:=max 1 R+2
  let K:=closedBall (0:X) B
  let C:=ν.real K
  have hC:0≤C:=measureReal_nonneg
  let η:=Real.sqrt (ε/(12*(C+1)))
  have hη:0<η:=Real.sqrt_pos.2 (by positivity)
  obtain ⟨d,hd,hNear⟩:=Metric.uniformContinuous_iff.mp (hgS.uniformContinuous_of_continuous hg) η hη
  let δ:=min d 1
  refine ⟨δ,lt_min hd zero_lt_one,?_⟩
  intro a ha
  have hD:∀x:X,|g (x-a)-g x|≤η:=by
    intro x
    have h:dist (x-a) x<d:=by simpa [dist_eq_norm] using ha.trans_le (min_le_left d 1)
    simpa [Real.dist_eq] using (hNear h).le
  have hOut:∀x:X,x∉K→g (x-a)=0∧g x=0:=by
    intro x hx
    have hN:B<‖x‖:=by simpa [K,mem_closedBall,dist_zero_right] using hx
    have ha1:‖a‖<1:=ha.trans_le (min_le_right d 1)
    have hT:=norm_sub_le x a
    have hT':‖x‖≤‖x-a‖+‖a‖:=by simpa only [sub_add_cancel] using norm_add_le (x-a) a
    have hG:∀z:X,R<‖z‖→g z=0:=by
      intro z hz
      by_contra h
      have H:=hR (subset_tsupport g (Function.mem_support.mpr h))
      rw [mem_closedBall,dist_zero_right] at H
      linarith only [hz,H]
    have hBR:R+2≤B:=by unfold B;linarith [le_max_right (1:ℝ) R]
    exact ⟨hG _ (by linarith only [hN,ha1,hT',hBR]),hG _ (by linarith only [hN,hBR])⟩
  have hI:Integrable (fun x:X=>(g (x-a)-g x)^2) ν:=((london_l2_translate_mem ν hg2 a).sub hg2).integrable_sq
  have hBd:Integrable (K.indicator (fun _ :X=>η^2)) ν:=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hGerr:(∫x,(g (x-a)-g x)^2 ∂ν)≤ε/12:=by
    calc
      _≤∫x,K.indicator (fun _ :X=>η^2) x ∂ν:=by
        apply integral_mono hI hBd
        intro x
        change (g (x-a)-g x)^2≤K.indicator (fun _ :X=>η^2) x
        by_cases hx:x∈K
        · rw [indicator_of_mem hx]
          exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hD x) 2)
        · rw [indicator_of_notMem hx,(hOut x hx).1,(hOut x hx).2];norm_num
      _=C*η^2:=by rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
      _≤ε/12:=by
        rw [Real.sq_sqrt (by positivity:0≤ε/(12*(C+1)))]
        rw [←mul_div_assoc,div_le_iff₀ (by positivity:0<12*(C+1))]
        nlinarith only [he]
  let A:=fun x:X=>(f (x-a)-g (x-a))^2
  let D:=fun x:X=>(g (x-a)-g x)^2
  let F:=fun x:X=>(f x-g x)^2
  have hA:Integrable A ν:=((london_l2_translate_mem ν hf a).sub (london_l2_translate_mem ν hg2 a)).integrable_sq
  have hBint:Integrable (fun x:X=>3*(A x+D x+F x)) ν:=((hA.add hI).add (hf.sub hg2).integrable_sq).const_mul 3
  have H:(∫x,(f (x-a)-f x)^2 ∂ν)≤∫x,3*(A x+D x+F x) ∂ν:=by
    apply integral_mono ((london_l2_translate_mem ν hf a).sub hf).integrable_sq hBint
    intro x
    change (f (x-a)-f x)^2≤3*(A x+D x+F x)
    unfold A D F
    nlinarith [sq_nonneg ((f (x-a)-g (x-a))-(g (x-a)-g x)),
      sq_nonneg ((f (x-a)-g (x-a))+(f x-g x)),sq_nonneg ((g (x-a)-g x)+(f x-g x))]
  have hDint:Integrable D ν:=hI
  have hFint:Integrable F ν:=(hf.sub hg2).integrable_sq
  have hAD : Integrable (fun x=>A x+D x) ν:=hA.add hDint
  rw [integral_const_mul,integral_add hAD hFint,integral_add hA hDint] at H
  have hAeq:(∫x,A x ∂ν)=∫x,F x ∂ν:=integral_sub_right_eq_self F a
  rw [hAeq] at H
  exact H.trans (by linarith only [hErr',hGerr,he])

#print axioms actual_london_L2_translation_small
end
end LondonLower
