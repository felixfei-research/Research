import ASEP1DWeakEndpointEvent
import ASEP1DOrderRerootHilbertGroup
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2600000
theorem ambientWeakShiftTelescope (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (T:NNReal) (U:ℕ→LineL2 ρ hρ hρ1) (d:Lp ℝ 1 (palmMeasure ρ hρ hρ1))
    (χ:ℤ→LinePathL2 S ρ hρ hρ1 p hp)
    (hD:∀f:(ℤ→Bool)→ℝ,Measurable f→∀C:ℝ,(∀η,|f η|≤C)→
        Tendsto (fun n=>∫η,f η*(orderRerootHilbert ρ hρ hρ1 1 (U n)-U n) η∂palmMeasure ρ hρ hρ1) atTop (𝓝 (∫η,f η*d η∂palmMeasure ρ hρ hρ1)))
    (hχ:∀j w,Tendsto (fun n=>inner ℝ w (lineObservedPullback false S hS ρ hρ hρ1 p hp hpos T (orderRerootHilbert ρ hρ hρ1 j (U n))-
         lineObservedPullback false S hS ρ hρ hρ1 p hp hpos 0 (orderRerootHilbert ρ hρ hρ1 j (U n)))) atTop (𝓝 (inner ℝ w (χ j)))):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀j:ℤ,χ j a-χ 0 a=
      orientedGradientSum (fun i=>d (orderReroot (lineObserved false S a T) i)) j-
      orientedGradientSum (fun i=>d (orderReroot (lineObserved false S a 0) i)) j:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun t a=>lineObserved false S a t
  let P:=lineObservedPullback false S hS ρ hρ hρ1 p hp hpos
  let R:=orderRerootHilbert ρ hρ hρ1
  let D:=fun n=>R 1 (U n)-U n
  apply ae_all_iff.mpr
  intro j
  let V:=fun n=>P T (R j (U n))-P 0 (R j (U n))-(P T (R 0 (U n))-P 0 (R 0 (U n)))
  have hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w (χ j-χ 0))) :=by
    intro w; unfold V P R
    simp only [inner_sub_right] at hχ ⊢
    exact (hχ j w).sub (hχ 0 w)
  have hMP(t:NNReal):MeasurePreserving (g t) μ (palmMeasure ρ hρ hρ1):=lineObservedMP false S hS ρ hρ hρ1 p hp hpos t
  have hI:Integrable (fun a=>χ j a-χ 0 a) μ:=((Lp.memLp (χ j)).integrable (by norm_num)).sub ((Lp.memLp (χ 0)).integrable (by norm_num))
  have hJ(t:NNReal):Integrable (fun a=>orientedGradientSum (fun i=>d (orderReroot (g t a) i)) j) μ:=orientedGradientSum_pullback_integrable μ ρ hρ hρ1 (g t) (hMP t) d j
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hI ((hJ T).sub (hJ 0))
  intro B hB hBt
  have hL:=weakL2_eventLimit μ V (χ j-χ 0) hV B hB
  have hRhs(t:NNReal):=orientedGradientSum_weakPullback μ ρ hρ hρ1 (g t) (hMP t) D d hD B j
  have E(n:ℕ)(t:NNReal):∀ᵐa∂μ,(P t (R j (U n))) a-(P t (R 0 (U n))) a=
      orientedGradientSum (fun i=>D n (orderReroot (g t a) i)) j:=by
    have hTel:=(hMP t).quasiMeasurePreserving.tendsto_ae.eventually (orderRerootHilbert_telescopeAE ρ hρ hρ1 (U n) j)
    have hRj:=(hMP t).quasiMeasurePreserving.tendsto_ae.eventually (orderRerootHilbert_ae ρ hρ hρ1 j (U n))
    filter_upwards [lineObservedPullback_ae false S hS ρ hρ hρ1 p hp hpos t (R j (U n)),lineObservedPullback_ae false S hS ρ hρ hρ1 p hp hpos t (R 0 (U n)),hRj,hTel] with a h1 h2 h3 h4
    change P t (R j (U n)) a=_ at h1
    change P t (R 0 (U n)) a=_ at h2
    change R j (U n) (g t a)=_ at h3
    rw [h1,h2,h3,orderRerootHilbert_zero ρ hρ hρ1 (U n)]
    exact h4
  have he(n:ℕ):(∫a in B,V n a∂μ)=
      (∫a in B,orientedGradientSum (fun i=>D n (orderReroot (g T a) i)) j∂μ)-
      (∫a in B,orientedGradientSum (fun i=>D n (orderReroot (g 0 a) i)) j∂μ):=by
    have e:∀ᵐa∂μ,V n a=orientedGradientSum (fun i=>D n (orderReroot (g T a) i)) j-orientedGradientSum (fun i=>D n (orderReroot (g 0 a) i)) j:=by
      filter_upwards [Lp.coeFn_sub (P T (R j (U n))-P 0 (R j (U n))) (P T (R 0 (U n))-P 0 (R 0 (U n))),
         Lp.coeFn_sub (P T (R j (U n))) (P 0 (R j (U n))),Lp.coeFn_sub (P T (R 0 (U n))) (P 0 (R 0 (U n))),E n T,E n 0] with a e0 e1 e2 e3 e4
      change V n a=_
      rw [e0,Pi.sub_apply,e1,e2,Pi.sub_apply,Pi.sub_apply,←e3,←e4]
      ring
    rw [integral_congr_ae (e.filter_mono (ae_mono Measure.restrict_le_self))]
    have hK(t:NNReal):Integrable (fun a=>orientedGradientSum (fun i=>D n (orderReroot (g t a) i)) j) (μ.restrict B):=by
      have H(i:ℤ):Integrable (fun a=>D n (orderReroot (g t a) i)) (μ.restrict B):=(((Lp.memLp (D n)).comp_measurePreserving ((orderRerootMP ρ hρ hρ1 i).comp (hMP t))).integrable (by norm_num)).integrableOn
      unfold orientedGradientSum
      split_ifs
      · exact integrable_finset_sum _ (fun i hi=>H i)
      · exact (integrable_finset_sum (Finset.range (-j).toNat) (fun i hi=>H _)).neg
    exact integral_sub (hK T) (hK 0)
  simp_rw [he] at hL
  have H:=tendsto_nhds_unique hL ((hRhs T).sub (hRhs 0))
  have e:((χ j-χ 0):_→ℝ)=ᵐ[μ.restrict B](fun a=>χ j a-χ 0 a):=(Lp.coeFn_sub (χ j) (χ 0)).filter_mono (ae_mono Measure.restrict_le_self)
  rw [←integral_congr_ae e]
  simp only [Pi.sub_apply]
  rw [integral_sub (hJ T).integrableOn (hJ 0).integrableOn]
  exact H
#print axioms ambientWeakShiftTelescope
end
end ASEP1D
