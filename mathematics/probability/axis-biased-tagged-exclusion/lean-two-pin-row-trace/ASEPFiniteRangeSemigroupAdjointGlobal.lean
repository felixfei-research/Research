import ASEPFiniteRangeMarkedTaggedKVMartingaleBracketLindeberg
import ASEPActualPalmSemigroupAdjointGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000
def asepFiniteRangeGraphFirstDomain (ρ:ℝ) (D:Finset Site) (p:Site→ℝ):Submodule ℂ GlobalCloudL2:=
  Submodule.map (LinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2) (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure

theorem asepFiniteRangeGraphFirstDomainDense (ρ:ℝ) (D:Finset Site) (p:Site→ℝ):
    (asepFiniteRangeGraphFirstDomain ρ D p).topologicalClosure=⊤:=by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply lp.ext
  funext B
  let g:Finset Site→ℂ:=fun A=>if A=B then 1 else 0
  have hG:∀A,¬A⊆B→g A=0:=by intro A hA;unfold g;rw [if_neg (by intro e;subst A;exact hA (Finset.Subset.refl B))]
  have hmem:actualPalmCylinderLp B g hG∈asepFiniteRangeGraphFirstDomain ρ D p:=by
    apply Submodule.mem_map.mpr
    exact ⟨(actualPalmCylinderLp B g hG,asepFiniteRangeCylinderGeneratorLp ρ D p B g hG),
      (asepFiniteRangeCylinderGraph ρ D p).le_topologicalClosure (Submodule.subset_span ⟨B,g,hG,rfl⟩),rfl⟩
  have H:inner ℂ f (actualPalmCylinderLp B g hG)=0:=by rw [←inner_conj_symm,hf _ hmem];simp
  rw [lp.inner_eq_tsum] at H
  have he:∀A,inner ℂ (f A) ((actualPalmCylinderLp B g hG) A)=if A=B then star (f B) else 0:=by
    intro A
    change inner ℂ (f A) (g A)=_
    unfold g
    split_ifs with hAB
    · subst A;simp [RCLike.inner_apply]
    · simp
  simp_rw [he,tsum_ite_eq] at H
  exact star_eq_zero.mp H

theorem asepFiniteRangeGraphFirstDomainIsDense (ρ:ℝ) (D:Finset Site) (p:Site→ℝ):DenseRange (asepFiniteRangeGraphFirstDomain ρ D p).subtypeL:=by
  intro x
  have h:closure (↑(asepFiniteRangeGraphFirstDomain ρ D p):Set GlobalCloudL2)=Set.univ:=by
    rw [←Submodule.topologicalClosure_coe,asepFiniteRangeGraphFirstDomainDense,Submodule.top_coe]
  have he:Set.range ((asepFiniteRangeGraphFirstDomain ρ D p).subtypeL)=↑(asepFiniteRangeGraphFirstDomain ρ D p):=by
    ext y;constructor
    · rintro ⟨z,rfl⟩;exact z.property
    · intro hy;exact ⟨⟨y,hy⟩,rfl⟩
  rw [he,h]
  exact Set.mem_univ x

theorem asepFiniteRangeGraphDerivativeEquivalence (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (u v:GlobalCloudL2):
    (u,v)∈asepFiniteRangeClosedGeneratorGraph ρ D p ↔
      HasDerivWithinAt (fun t=>asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t u) v (Ici 0) 0:=by
  let P:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  have hP:∀t≥0,∀u,‖P t u‖≤‖u‖:=asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp
  have hP0:∀u,P 0 u=u:=by
    intro u;unfold P;rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,
      asepFiniteRangeHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  have hSem:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u):=by
    intro a b ha hb u;unfold P
    rw [asepFiniteRangeHilbertSemigroupRealAdd ρ hρ hρ1 D hD p hp a b ha hb,ContinuousLinearMap.mul_apply]
  rw [asepFiniteRangeClosedGraphActual ρ hρ hρ1 D hD p hp hpos]
  exact actualPalmIntegralGeneratorGraphDerivative P hP hP0 hSem (asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos) (u,v)

theorem asepFiniteRangeHilbertSemigroupAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (u f:GlobalCloudL2) (t:ℝ) (ht:0≤t):
    let DR:=D.image fun z=>-z
    let hDR:∀z∈DR,z≠0:=by intro z hz;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;simpa using hD w hw
    inner ℂ u (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t f)=
      inner ℂ (asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 DR hDR (fun z=>p (-z)) (fun z=>hp _) t u) f:=by
  dsimp only
  let DR:=D.image fun z=>-z
  have hDR:∀z∈DR,z≠0:=by intro z hz;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;simpa using hD w hw
  let pR:=fun z:Site=>p (-z)
  have hpR:∀z,0≤pR z:=fun z=>hp _
  have hposR:0<∑z∈DR,pR z:=by unfold DR pR;rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)];simpa using hpos
  let P:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  let R:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 DR hDR pR hpR
  have hP:∀t≥0,∀u,‖P t u‖≤‖u‖:=asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp
  have hR:∀t≥0,∀u,‖R t u‖≤‖u‖:=asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 DR hDR pR hpR
  have hP0:∀u,P 0 u=u:=by intro u;unfold P;rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp 0 le_rfl,asepFiniteRangeHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  have hR0:∀u,R 0 u=u:=by intro u;unfold R;rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 DR hDR pR hpR 0 le_rfl,asepFiniteRangeHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  have hPS:∀a b:ℝ,0≤a→0≤b→∀u,P (a+b) u=P a (P b u):=by
    intro a b ha hb u;unfold P;rw [asepFiniteRangeHilbertSemigroupRealAdd ρ hρ hρ1 D hD p hp a b ha hb,ContinuousLinearMap.mul_apply]
  have hRS:∀a b:ℝ,0≤a→0≤b→∀u,R (a+b) u=R a (R b u):=by
    intro a b ha hb u;unfold R;rw [asepFiniteRangeHilbertSemigroupRealAdd ρ hρ hρ1 DR hDR pR hpR a b ha hb,ContinuousLinearMap.mul_apply]
  let hPC:=asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 D hD p hp hpos
  let hRC:=asepFiniteRangeHilbertSemigroupRealStrongContinuous ρ hρ hρ1 DR hDR pR hpR hposR
  have hShift (Q:ℝ→GlobalCloudL2→L[ℂ] GlobalCloudL2) (hz:∀u,Q 0 u=u)
      (hs:∀a b:ℝ,0≤a→0≤b→∀u,Q (a+b) u=Q a (Q b u))
      (u v:GlobalCloudL2) (h:HasDerivWithinAt (fun t=>Q t u) v (Ici 0) 0) (a:ℝ) (ha:0≤a):
      HasDerivWithinAt (fun t=>Q t (Q a u)) (Q a v) (Ici 0) 0:=by
    have H:=((Q a).restrictScalars ℝ).hasFDerivAt (x:=Q 0 u) |>.hasFDerivWithinAt (s:=Set.univ)
    have hh:=H.comp_hasDerivWithinAt 0 h (mapsTo_univ _ _)
    apply hh.congr
    · intro t ht
      change Q t (Q a u)=Q a (Q t u)
      rw [←hs t a ht ha,←hs a t ha ht,add_comm]
    · change Q 0 (Q a u)=Q a (Q 0 u);rw [hz,hz]
  have hAdj:∀a b:GlobalCloudL2,HasDerivWithinAt (fun t=>R t a) b (Ici 0) 0→
    ∀f g:GlobalCloudL2,HasDerivWithinAt (fun t=>P t f) g (Ici 0) 0→inner ℂ a g=inner ℂ b f:=by
    intro a b ha f g hg
    have ha':=(asepFiniteRangeGraphDerivativeEquivalence ρ hρ hρ1 DR hDR pR hpR hposR a b).mpr ha
    have hg':=(asepFiniteRangeGraphDerivativeEquivalence ρ hρ hρ1 D hD p hp hpos f g).mpr hg
    exact (asepFiniteRangeActualAdjointGraphEquality ρ hρ hρ1 D hD p hp hpos (a,b)).mp ha' (f,g) hg'
  have hCore (a b f g:GlobalCloudL2) (ha:HasDerivWithinAt (fun t=>R t a) b (Ici 0) 0)
      (hf:HasDerivWithinAt (fun t=>P t f) g (Ici 0) 0):inner ℂ a (P t f)=inner ℂ (R t a) f:=by
    let H:=fun s:ℝ=>inner ℂ (R (t-s) a) (P s f)
    have hC:ContinuousOn H (Icc 0 t):=by
      apply ContinuousOn.inner
      · apply (hRC a).comp (continuous_const.sub continuous_id).continuousOn
        intro s hs;exact sub_nonneg.mpr hs.2
      · exact (hPC f).mono (fun _ hs=>hs.1)
    have hDer (s:ℝ) (hs:s∈Ioo 0 t):HasDerivAt H 0 s:=by
      have hF':HasDerivAt (fun x=>P x f) (P s g) s:=
        (actualPalmContractionDerivativePropagation (fun x=>(P x).restrictScalars ℝ) hP hP0 hPS hPC f g hf t s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hR':HasDerivAt (fun x=>R x a) (R (t-s) b) (t-s):=
        (actualPalmContractionDerivativePropagation (fun x=>(R x).restrictScalars ℝ) hR hR0 hRS hRC a b ha t (t-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩).hasDerivAt (Icc_mem_nhds (by linarith [hs.2]) (by linarith [hs.1]))
      have hR'':HasDerivAt (fun x=>R (t-x) a) (-(R (t-s) b)) s:=by
        simpa only [Function.comp_def,neg_one_smul] using hR'.scomp s ((hasDerivAt_id s).const_sub t)
      have hE:=hAdj (R (t-s) a) (R (t-s) b) (hShift R hR0 hRS a b ha (t-s) (by linarith [hs.2]))
        (P s f) (P s g) (hShift P hP0 hPS f g hf s hs.1.le)
      have h:=hR''.inner ℂ hF'
      rw [inner_neg_left,←hE,add_neg_cancel] at h
      exact h
    have HE:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hC hDer (intervalIntegrable_const (c:=(0:ℂ)))
    simp only [intervalIntegral.integral_zero] at HE
    unfold H at HE
    rw [sub_self,sub_zero,hR0,hP0] at HE
    exact sub_eq_zero.mp HE.symm
  change inner ℂ u (P t f)=inner ℂ (R t u) f
  refine (asepFiniteRangeGraphFirstDomainIsDense ρ D p).induction_on (p:=fun f=>inner ℂ u (P t f)=inner ℂ (R t u) f) f ?_ ?_
  · exact isClosed_eq (continuous_const.inner (P t).continuous) (continuous_const.inner continuous_id)
  · intro f'
    refine (asepFiniteRangeGraphFirstDomainIsDense ρ DR pR).induction_on
      (p:=fun u=>inner ℂ u (P t f')=inner ℂ (R t u) f') u ?_ ?_
    · exact isClosed_eq (continuous_id.inner continuous_const) ((R t).continuous.inner continuous_const)
    · intro u'
      obtain ⟨z,hz,hu⟩:=Submodule.mem_map.mp u'.property
      obtain ⟨w,hw,hf⟩:=Submodule.mem_map.mp f'.property
      change z.1=u' at hu
      change w.1=f' at hf
      change inner ℂ (u':GlobalCloudL2) (P t (f':GlobalCloudL2))=inner ℂ (R t (u':GlobalCloudL2)) (f':GlobalCloudL2)
      rw [←hu,←hf]
      exact hCore z.1 z.2 w.1 w.2
        ((asepFiniteRangeGraphDerivativeEquivalence ρ hρ hρ1 DR hDR pR hpR hposR z.1 z.2).mp hz)
        ((asepFiniteRangeGraphDerivativeEquivalence ρ hρ hρ1 D hD p hp hpos w.1 w.2).mp hw)

#print axioms asepFiniteRangeGraphFirstDomainDense
#print axioms asepFiniteRangeGraphFirstDomainIsDense
#print axioms asepFiniteRangeGraphDerivativeEquivalence
#print axioms asepFiniteRangeHilbertSemigroupAdjoint
end
end ASEPTwoPin
