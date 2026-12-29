import ASEPFiniteRangeHilbertTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def asepFiniteRangeCylinderResolventRange (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (lam:ℝ):Submodule ℂ GlobalCloudL2:=
  Submodule.span ℂ {u|∃(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
    u=(lam:ℂ) • actualPalmCylinderLp V g hG-asepFiniteRangeCylinderGeneratorLp ρ D p V g hG}

theorem asepFiniteRangeCylinderResolventOrthogonalRecurrence (ρ:ℝ) (D:Finset Site) (p:Site→ℝ)
    (lam:ℝ) (h:GlobalCloudL2) (ho:h∈(asepFiniteRangeCylinderResolventRange ρ D p lam)ᗮ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (n:ℕ):
    inner ℂ h (asepFiniteRangeCylinderIterateLp ρ D p V g hG (n+1))=
      (lam:ℂ)*inner ℂ h (asepFiniteRangeCylinderIterateLp ρ D p V g hG n):=by
  let q:=asepFiniteRangeCylinderIterate ρ D p V g n
  have hq:∀B,¬B⊆q.1→q.2 B=0:=asepFiniteRangeCylinderIterateSupport ρ D p V g hG n
  let u:GlobalCloudL2:=(lam:ℂ) • actualPalmCylinderLp q.1 q.2 hq-asepFiniteRangeCylinderGeneratorLp ρ D p q.1 q.2 hq
  have hu:u∈asepFiniteRangeCylinderResolventRange ρ D p lam:=Submodule.subset_span ⟨q.1,q.2,hq,rfl⟩
  have hz:inner ℂ h u=0:=by
    rw [←inner_conj_symm,ho u hu];simp
  unfold u at hz
  rw [inner_sub_right,inner_smul_right,sub_eq_zero] at hz
  exact hz.symm

theorem asepFiniteRangeOrthogonalCylinderTaylor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (lam:ℝ) (h:GlobalCloudL2) (ho:h∈(asepFiniteRangeCylinderResolventRange ρ D p lam)ᗮ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (t:ℝ) (ht:0≤t) (hs:(8*(∑i∈D,p i))*t<1):
    inner ℂ h (asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht (actualPalmCylinderLp V g hG))=
      (Real.exp (lam*t):ℂ)*inner ℂ h (actualPalmCylinderLp V g hG):=by
  let U:=asepFiniteRangeCylinderIterateLp ρ D p V g hG
  let J:=innerSL ℂ h
  have he:∀k:ℕ,inner ℂ h (U k)=(lam:ℂ)^k*inner ℂ h (actualPalmCylinderLp V g hG):=by
    intro k
    induction k with
    | zero=>simp [U,asepFiniteRangeCylinderIterateLp,asepFiniteRangeCylinderIterate]
    | succ k ih=>
      change inner ℂ h (asepFiniteRangeCylinderIterateLp ρ D p V g hG (k+1))=_
      rw [asepFiniteRangeCylinderResolventOrthogonalRecurrence ρ D p lam h ho V g hG k,show inner ℂ h (asepFiniteRangeCylinderIterateLp ρ D p V g hG k)=_ from ih,pow_succ]
      ring
  rw [asepFiniteRangeHilbertTaylor ρ hρ hρ1 D hD p hp V g hG t ht hs]
  change J (∑'k:ℕ,((t^k/(k.factorial:ℝ):ℝ):ℂ) • U k)=_
  rw [J.map_tsum (asepFiniteRangeHilbertTaylorSummable ρ hρ hρ1 D p hp V g hG t ht hs)]
  have hterm:∀k:ℕ,J (((t^k/(k.factorial:ℝ):ℝ):ℂ) • U k)=
    (((lam*t)^k/(k.factorial:ℝ):ℝ):ℂ)*inner ℂ h (actualPalmCylinderLp V g hG):=by
    intro k
    rw [map_smul]
    change ((t^k/(k.factorial:ℝ):ℝ):ℂ)*inner ℂ h (U k)=_
    rw [he]
    push_cast
    rw [mul_pow]
    ring
  change (∑' k:ℕ,J (((t^k/(k.factorial:ℝ):ℝ):ℂ) • U k))=_
  simp_rw [hterm]
  rw [tsum_mul_right,←Complex.ofReal_tsum,←show Real.exp (lam*t)=∑'k:ℕ,(lam*t)^k/(k.factorial:ℝ) by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]]

theorem asepFiniteRangeCylinderResolventDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (lam:ℝ) (hlam:0<lam):
    (asepFiniteRangeCylinderResolventRange ρ D p lam).topologicalClosure=⊤:=by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro h ho
  rw [Submodule.mem_bot]
  let C:=8*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let t:=1/(C+1)
  have ht:0<t:=by unfold t;positivity
  have hs:C*t<1:=by unfold t;rw [mul_one_div,div_lt_one (by positivity)];linarith
  let T:=asepFiniteRangeHilbertSemigroup ρ hρ hρ1 D hD p hp t ht.le
  let J:=actualPalmSupClosureL2Map ρ hρ hρ1
  let H:=innerSL ℂ h
  let e:ℂ:=(Real.exp (lam*t):ℂ)
  have hSup:∀F:actualPalmCylinderSupClosure,H (T (J F))=e*H (J F):=by
    intro F
    refine actualPalmCylinderSupInclusionDense.induction_on (p:=fun G=>H (T (J G))=e*H (J G)) F ?_ ?_
    · exact isClosed_eq (H.continuous.comp (T.continuous.comp J.continuous))
        (continuous_const.mul (H.continuous.comp J.continuous))
    · intro G
      obtain ⟨V,g,hG,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 G
      have hG':actualPalmCylinderSupInclusion G=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g:=by
        apply Subtype.ext
        apply lp.ext
        exact he
      rw [hG',show J (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)=actualPalmCylinderLp V g hG from
        actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 V g hG]
      exact asepFiniteRangeOrthogonalCylinderTaylor ρ hρ hρ1 D hD p hp lam h ho V g hG t ht.le hs
  have hAll:∀f:GlobalCloudL2,H (T f)=e*H f:=by
    intro f
    refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>H (T f)=e*H f) f ?_ ?_
    · exact isClosed_eq (H.continuous.comp T.continuous) (continuous_const.mul H.continuous)
    · intro g
      obtain ⟨F,hF⟩:=g.property
      change J F=(g:GlobalCloudL2) at hF
      change H (T (g:GlobalCloudL2))=e*H (g:GlobalCloudL2)
      rw [←hF]
      exact hSup F
  have hh:=congrArg norm (hAll h)
  change ‖inner ℂ h (T h)‖=‖e*inner ℂ h h‖ at hh
  rw [norm_mul,show ‖e‖=Real.exp (lam*t) by unfold e;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)],
      inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  have hc:=asepFiniteRangeHilbertSemigroupContract ρ hρ hρ1 D hD p hp t ht.le h
  have hn:=norm_inner_le_norm (𝕜:=ℂ) h (T h)
  have hepos:1<Real.exp (lam*t):=Real.one_lt_exp_iff.mpr (mul_pos hlam ht)
  by_contra hne
  have hhp:0<‖h‖:=norm_pos_iff.mpr hne
  have hbound:‖inner ℂ h (T h)‖≤‖h‖^2:=hn.trans (by nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg h)])
  nlinarith [mul_pos (sub_pos.mpr hepos) (sq_pos_of_ne_zero hhp.ne')]

#print axioms asepFiniteRangeCylinderResolventOrthogonalRecurrence
#print axioms asepFiniteRangeOrthogonalCylinderTaylor
#print axioms asepFiniteRangeCylinderResolventDense
end
end ASEPTwoPin
