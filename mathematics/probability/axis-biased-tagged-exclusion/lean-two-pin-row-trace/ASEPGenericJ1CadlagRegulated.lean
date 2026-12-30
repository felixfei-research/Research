import ASEPGenericJ1EvaluationMeasurable
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepJ1CadlagRightOscillation (x:ASEPJ1CadlagPath)(t:ASEPBrownianInterval)(e:ℝ)(he:0<e):
    ∃d>0,∀u v:ASEPBrownianInterval,t≤u→t≤v→dist u t<d→dist v t<d→∀k,|x.val.eval k u-x.val.eval k v|<e:=by
  obtain ⟨d0,hd0,H0⟩:=Metric.continuousWithinAt_iff.mp (x.property.1 0 t) (e/2) (by positivity)
  obtain ⟨d1,hd1,H1⟩:=Metric.continuousWithinAt_iff.mp (x.property.1 1 t) (e/2) (by positivity)
  refine ⟨min d0 d1,lt_min hd0 hd1,?_⟩
  intro u v hu hv hud hvd k
  fin_cases k
  · change |x.val.eval 0 u-x.val.eval 0 v|<e
    have h1:=H0 hu (hud.trans_le (min_le_left _ _))
    have h2:=H0 hv (hvd.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at h1 h2
    exact (abs_sub_le _ (x.val.eval 0 t) _).trans_lt (by rw [abs_sub_comm (x.val.eval 0 t)];linarith)
  · change |x.val.eval 1 u-x.val.eval 1 v|<e
    have h1:=H1 hu (hud.trans_le (min_le_right _ _))
    have h2:=H1 hv (hvd.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    exact (abs_sub_le _ (x.val.eval 1 t) _).trans_lt (by rw [abs_sub_comm (x.val.eval 1 t)];linarith)
theorem asepJ1CadlagLeftOscillation (x:ASEPJ1CadlagPath)(t:ASEPBrownianInterval)(e:ℝ)(he:0<e):
    ∃d>0,∀u v:ASEPBrownianInterval,u<t→v<t→dist u t<d→dist v t<d→∀k,|x.val.eval k u-x.val.eval k v|<e:=by
  obtain ⟨a0,ha0⟩:=x.property.2 0 t
  obtain ⟨a1,ha1⟩:=x.property.2 1 t
  have H0:∀ᶠu in 𝓝[Set.Iio t] t,dist (x.val.eval 0 u) a0<e/2:=ha0.eventually (Metric.ball_mem_nhds _ (by positivity))
  have H1:∀ᶠu in 𝓝[Set.Iio t] t,dist (x.val.eval 1 u) a1<e/2:=ha1.eventually (Metric.ball_mem_nhds _ (by positivity))
  have HH:∀ᶠu in 𝓝[Set.Iio t] t,dist (x.val.eval 0 u) a0<e/2∧dist (x.val.eval 1 u) a1<e/2:=H0.and H1
  rw [eventually_nhdsWithin_iff] at HH
  obtain ⟨d,hd,H⟩:=Metric.eventually_nhds_iff.mp HH
  refine ⟨d,hd,?_⟩
  intro u v hu hv hud hvd k
  have h1:=H hud hu
  have h2:=H hvd hv
  fin_cases k
  · change |x.val.eval 0 u-x.val.eval 0 v|<e
    have h1:=h1.1;have h2:=h2.1
    rw [Real.dist_eq] at h1 h2
    exact (abs_sub_le _ a0 _).trans_lt (by rw [abs_sub_comm a0];linarith)
  · change |x.val.eval 1 u-x.val.eval 1 v|<e
    have h1:=h1.2;have h2:=h2.2
    rw [Real.dist_eq] at h1 h2
    exact (abs_sub_le _ a1 _).trans_lt (by rw [abs_sub_comm a1];linarith)
def asepJ1RegulatedPrefix (x:ASEPJ1CadlagPath)(e t:ℝ):Prop:=
    ∃K:Finset ℝ,∀u v:ASEPBrownianInterval,(u:ℝ)<t→(v:ℝ)<t→
      (∀a∈K,a≤(u:ℝ)↔a≤(v:ℝ))→∀k,|x.val.eval k u-x.val.eval k v|<e
theorem asepJ1RegulatedPrefixExtend (x:ASEPJ1CadlagPath)(e s t:ℝ)(hs:asepJ1RegulatedPrefix x e s)
    (H:∀u v:ASEPBrownianInterval,s≤(u:ℝ)→s≤(v:ℝ)→(u:ℝ)<t→(v:ℝ)<t→∀k,|x.val.eval k u-x.val.eval k v|<e):
    asepJ1RegulatedPrefix x e t:=by
  obtain ⟨K,hK⟩:=hs
  refine ⟨insert s K,?_⟩
  intro u v hu hv h k
  have he:=h s (Finset.mem_insert_self _ _)
  by_cases hu':s≤(u:ℝ)
  · exact H u v hu' (he.mp hu') hu hv k
  · exact hK u v (lt_of_not_ge hu') (lt_of_not_ge (fun h'=>hu' (he.mpr h'))) (fun a ha=>h a (Finset.mem_insert_of_mem ha)) k
theorem asepJ1CadlagRegulatedPrefixOne (x:ASEPJ1CadlagPath)(e:ℝ)(he:0<e):asepJ1RegulatedPrefix x e 1:=by
  let G:Set ℝ:={t|0≤t∧t≤1∧asepJ1RegulatedPrefix x e t}
  have h0:(0:ℝ)∈G:=by
    refine ⟨le_rfl,by norm_num,⟨∅,?_⟩⟩
    intro u v hu;exact (lt_irrefl 0 (u.property.1.trans_lt hu)).elim
  have hG:G.Nonempty:=⟨0,h0⟩
  have hb:BddAbove G:=⟨1,fun u hu=>hu.2.1⟩
  let b:=sSup G
  have hb0:0≤b:=le_csSup hb h0
  have hb1:b≤1:=csSup_le hG fun u hu=>hu.2.1
  let bb:ASEPBrownianInterval:=⟨b,hb0,hb1⟩
  obtain ⟨d,hd,H⟩:=asepJ1CadlagLeftOscillation x bb e he
  obtain ⟨s,hs,hbs⟩:=exists_lt_of_lt_csSup hG (show b-d<b by linarith)
  have hs':asepJ1RegulatedPrefix x e s:=hs.2.2
  have hGood:asepJ1RegulatedPrefix x e b:=asepJ1RegulatedPrefixExtend x e s b hs' (by
    intro u v hu hv hut hvt k
    have hU:dist u bb<d:=by rw [Subtype.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hut)];change -((u:ℝ)-b)<d;linarith
    have hV:dist v bb<d:=by rw [Subtype.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hvt)];change -((v:ℝ)-b)<d;linarith
    exact H u v hut hvt hU hV k)
  have h1:b=1:=by
    by_contra hne
    have hlt:b<1:=lt_of_le_of_ne hb1 hne
    obtain ⟨r,hr,Hr⟩:=asepJ1CadlagRightOscillation x bb e he
    let a:=min r (1-b)/2
    have ha:0<a:=div_pos (lt_min hr (sub_pos.mpr hlt)) (by norm_num)
    have har:a<r:=lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)) (by linarith)
    have ha1:a<1-b:=lt_of_le_of_lt (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) (by linarith)
    have hGood':asepJ1RegulatedPrefix x e (b+a):=asepJ1RegulatedPrefixExtend x e b (b+a) hGood (by
      intro u v hu hv hut hvt k
      have hU:dist u bb<r:=by rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu)];change (u:ℝ)-b<r;linarith
      have hV:dist v bb<r:=by rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv)];change (v:ℝ)-b<r;linarith
      exact Hr u v hu hv hU hV k)
    have hMem:b+a∈G:=⟨by linarith,by linarith,hGood'⟩
    have hle:b+a≤b:=le_csSup hb hMem
    linarith
  simpa [h1] using hGood
theorem asepJ1CadlagFiniteInteriorOscillation (x:ASEPJ1CadlagPath)(e:ℝ)(he:0<e):
    ∃K:Finset ℝ,(∀a∈K,0<a∧a<1)∧∀u v:ASEPBrownianInterval,(u:ℝ)<1→(v:ℝ)<1→
      (∀a∈K,a≤(u:ℝ)↔a≤(v:ℝ))→∀k,|x.val.eval k u-x.val.eval k v|<e:=by
  obtain ⟨K,hK⟩:=asepJ1CadlagRegulatedPrefixOne x e he
  refine ⟨K.filter fun a=>0<a∧a<1,fun a ha=>(Finset.mem_filter.mp ha).2,?_⟩
  intro u v hu hv H k
  apply hK u v hu hv _ k
  intro a ha
  by_cases h1:0<a
  · by_cases h2:a<1
    · exact H a (Finset.mem_filter.mpr ⟨ha,h1,h2⟩)
    · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true ((le_of_not_gt h1).trans u.property.1) ((le_of_not_gt h1).trans v.property.1)
theorem asepJ1CadlagDyadicStepLimit (x:ASEPJ1CadlagPath):
    Tendsto (fun n=>asepJ1FloorStep n x.val) atTop (𝓝 x.val):=by
  apply Metric.tendsto_nhds.2
  intro e he
  obtain ⟨K,hK,H⟩:=asepJ1CadlagFiniteInteriorOscillation x (e/2) (by positivity)
  have hpow:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=by simp_rw [←inv_pow];exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim:Tendsto (fun n:ℕ=>(K.card:ℝ)*((2:ℝ)^n)⁻¹) atTop (𝓝 0):=by simpa using hpow.const_mul (K.card:ℝ)
  filter_upwards [asepFiniteInteriorDyadicWarp K hK,hlim.eventually (gt_mem_nhds (show 0<e/2 by positivity))] with n hn hsmall
  obtain ⟨l,hl,hl'⟩:=hn
  rw [dist_comm]
  apply lt_of_le_of_lt _ (show e/2<e by linarith)
  apply asepJ1DistControl x.val _ l (e/2) (by positivity)
  · intro t;exact (hl t).trans hsmall.le
  · intro k t
    let u:=asepDyadicFloorNode n (l t)
    change |x.val.eval k t-x.val.eval k u|≤e/2
    by_cases ht:(t:ℝ)=1
    · have htop:t=(⊤:ASEPBrownianInterval):=Subtype.ext ht
      have hu:1≤u.val:=(asepDyadicCeilFloorCharacter n 1 (l t)).mpr (by rw [(asepDyadicCeilEndpoints n).2,htop,OrderIso.map_top];exact le_rfl)
      have hut:u=t:=Subtype.ext (by linarith [u.property.2])
      rw [hut,sub_self,abs_zero];positivity
    · have ht':(t:ℝ)<1:=lt_of_le_of_ne t.property.2 ht
      have hlt:l t<(⊤:ASEPBrownianInterval):=by rw [←l.map_top];exact l.lt_iff_lt.mpr (lt_of_le_of_ne le_top (fun h=>ht (congrArg Subtype.val h)))
      have huf: u.val≤(l t:ℝ):=sub_nonneg.mp (asepDyadicFloorNodeClose n (l t)).1
      have hu':(u:ℝ)<1:=huf.trans_lt hlt
      apply le_of_lt (H t u ht' hu' _ k)
      intro a ha
      let aa:ASEPBrownianInterval:=⟨a,(hK a ha).1.le,(hK a ha).2.le⟩
      have ha':(l aa:ℝ)=asepDyadicCeilReal n a:=hl' aa ha
      change aa≤t↔a≤(asepDyadicFloorNode n (l t)).val
      rw [asepDyadicCeilFloorCharacter,←ha']
      exact l.le_iff_le.symm
#print axioms asepJ1CadlagDyadicStepLimit
#print axioms asepJ1RegulatedPrefixExtend
#print axioms asepJ1CadlagRegulatedPrefixOne
#print axioms asepJ1CadlagFiniteInteriorOscillation
#print axioms asepJ1CadlagRightOscillation
#print axioms asepJ1CadlagLeftOscillation
end
end ASEPTwoPin
