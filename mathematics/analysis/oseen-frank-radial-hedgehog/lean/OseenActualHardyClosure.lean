import OseenActualL2Operations
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace OseenStability
def scalarCore (f:V→ℝ) : Prop := ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ nearZero f

theorem scalarCore_sub (f g:V→ℝ) (hf:scalarCore f) (hg:scalarCore g) :
    scalarCore (fun x=>f x-g x) := by
  refine ⟨hf.1.sub hg.1,hf.2.1.sub hg.2.1,?_⟩
  filter_upwards [hf.2.2,hg.2.2] with y hy hz
  change f y=0 at hy
  change g y=0 at hz
  simp [hy,hz]

theorem rqL2mem (f:V→ℝ) (hf:scalarCore f) : L2mem (radialQuotient f) :=
  mem_l2_cont_compact _ (radialQuotient_cont f hf.1.continuous hf.2.2) (radialQuotient_support f hf.2.1)
theorem rdL2mem (f:V→ℝ) (hf:scalarCore f) : L2mem (radialDerivative f) :=
  mem_l2_cont_compact _ (radialDerivative_cont f hf.1 hf.2.2) (radialDerivative_support f hf.2.1)

theorem radialDerivative_sub (f g:V→ℝ) (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g) :
    radialDerivative (fun x=>f x-g x)=fun x=>radialDerivative f x-radialDerivative g x := by
  funext x
  have hd:=((hf.differentiable (by norm_num) x).hasFDerivAt.sub ((hg.differentiable (by norm_num) x).hasFDerivAt)).fderiv
  unfold radialDerivative dot pd
  rw [show fderiv ℝ (fun x=>f x-g x) x=_ from hd]
  simp only [ContinuousLinearMap.sub_apply]
  ring

theorem radialQuotient_sub (f g:V→ℝ) :
    radialQuotient (fun x=>f x-g x)=fun x=>radialQuotient f x-radialQuotient g x := by
  funext x;unfold radialQuotient;exact sub_div _ _ _

theorem hardy_L2_norm (f:V→ℝ) (hf:scalarCore f) :
    ‖asL2 (radialQuotient f) (rqL2mem f hf)‖≤2*‖asL2 (radialDerivative f) (rdL2mem f hf)‖ := by
  have hh:=actual_radial_hardy f hf.1 hf.2.1 hf.2.2
  rw [←l2_sq_integral _ (rqL2mem f hf),←l2_sq_integral _ (rdL2mem f hf)] at hh
  nlinarith only [hh,norm_nonneg (asL2 (radialQuotient f) (rqL2mem f hf)),norm_nonneg (asL2 (radialDerivative f) (rdL2mem f hf))]

theorem hardy_L2_difference (f g:V→ℝ) (hf:scalarCore f) (hg:scalarCore g) :
    ‖asL2 (radialQuotient f) (rqL2mem f hf)-asL2 (radialQuotient g) (rqL2mem g hg)‖≤
      2*‖asL2 (radialDerivative f) (rdL2mem f hf)-asL2 (radialDerivative g) (rdL2mem g hg)‖ := by
  have hh:=hardy_L2_norm (fun x=>f x-g x) (scalarCore_sub f g hf hg)
  have h1:asL2 (radialQuotient (fun x=>f x-g x)) (rqL2mem _ (scalarCore_sub f g hf hg))=
      asL2 (radialQuotient f) (rqL2mem f hf)-asL2 (radialQuotient g) (rqL2mem g hg) := by
    rw [←asL2_sub];apply l2_congr_ae; rw [radialQuotient_sub]
  have h2:asL2 (radialDerivative (fun x=>f x-g x)) (rdL2mem _ (scalarCore_sub f g hf hg))=
      asL2 (radialDerivative f) (rdL2mem f hf)-asL2 (radialDerivative g) (rdL2mem g hg) := by
    rw [←asL2_sub];apply l2_congr_ae;rw [radialDerivative_sub f g hf.1 hg.1]
  rwa [h1,h2] at hh

theorem weighted_cauchy (f:ℕ→V→ℝ) (hf:∀ n,scalarCore (f n))
    (hc:CauchySeq (fun n=>asL2 (radialDerivative (f n)) (rdL2mem _ (hf n)))) :
    CauchySeq (fun n=>asL2 (radialQuotient (f n)) (rqL2mem _ (hf n))) := by
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hc (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn=>?_⟩
  have h1:=hardy_L2_difference (f m) (f n) (hf m) (hf n)
  have h2:=hN m hm n hn
  rw [dist_eq_norm] at h2 ⊢
  linarith

theorem scalar_weighted_closure (f:ℕ→V→ℝ) (hf:∀ n,scalarCore (f n)) (u:V→ℝ) (hu:L2mem u)
    (ht:Tendsto (fun n=>asL2 (f n) (mem_l2_cont_compact _ (hf n).1.continuous (hf n).2.1))
      atTop (nhds (asL2 u hu)))
    (hc:CauchySeq (fun n=>asL2 (radialDerivative (f n)) (rdL2mem _ (hf n)))) :
    ∃ hq:L2mem (radialQuotient u),
      Tendsto (fun n=>asL2 (radialQuotient (f n)) (rqL2mem _ (hf n))) atTop
        (nhds (asL2 (radialQuotient u) hq)) := by
  obtain ⟨q,hq⟩:=cauchySeq_tendsto_of_complete (weighted_cauchy f hf hc)
  let fL(n:ℕ):L2:=asL2 (f n) (mem_l2_cont_compact _ (hf n).1.continuous (hf n).2.1)
  let qL(n:ℕ):L2:=asL2 (radialQuotient (f n)) (rqL2mem _ (hf n))
  have hfm:=tendstoInMeasure_of_tendsto_Lp ht
  have hqm:=tendstoInMeasure_of_tendsto_Lp hq
  obtain ⟨ns,hns,hqa⟩:=hqm.exists_seq_tendsto_ae
  have hfa:=ht.comp hns.tendsto_atTop
  obtain ⟨ms,hms,hfaa⟩:=
    (tendstoInMeasure_of_tendsto_Lp hfa).exists_seq_tendsto_ae
  have hfeq:∀ᵐ x ∂volume,∀ n,fL n x=f n x:=ae_all_iff.2 (fun n=>(mem_l2_cont_compact _ (hf n).1.continuous (hf n).2.1).coeFn_toLp)
  have hqeq:∀ᵐ x ∂volume,∀ n,qL n x=radialQuotient (f n) x:=ae_all_iff.2 (fun n=>(rqL2mem _ (hf n)).coeFn_toLp)
  have hueq:=hu.coeFn_toLp
  have he: (fun x=>q x)=ᵐ[volume]radialQuotient u := by
    filter_upwards [hqa,hfaa,hfeq,hqeq,hueq] with x hq1 hf1 hfeq hqeq hueq
    have hq2:=hq1.comp hms.tendsto_atTop
    have hf2:Tendsto (fun n=>f (ns (ms n)) x) atTop (nhds (u x)) := by
      convert hf1 using 1
      · funext n;exact (hfeq _).symm
      · unfold asL2
        rw [hueq]
    have hq3:Tendsto (fun n=>radialQuotient (f (ns (ms n))) x) atTop (nhds (q x)) := by
      convert hq2 using 1
      funext n;exact (hqeq _).symm
    have hh:Tendsto (fun n=>radialQuotient (f (ns (ms n))) x) atTop (nhds (radialQuotient u x)) := by
      exact hf2.div_const (radius x)
    exact tendsto_nhds_unique hq3 hh
  have hmem:L2mem (radialQuotient u) := (Lp.memLp q).ae_eq he
  refine ⟨hmem,?_⟩
  have hh:q=asL2 (radialQuotient u) hmem:=by
    apply Lp.ext
    exact he.trans hmem.coeFn_toLp.symm
  rwa [←hh]

#print axioms scalar_weighted_closure
end OseenStability
