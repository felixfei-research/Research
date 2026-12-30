import ASEP1DLabFieldCountMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
def labFieldCountClipWeight (S D:Finset ℤ) (K:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  2*max 0 (min (labFieldCountAdapted S D t a) (K:ℝ))+1
theorem labFieldCountClipWeight_adapted (S D:Finset ℤ) (K:ℕ) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (labFieldCountClipWeight S D K t):=by
  unfold labFieldCountClipWeight labFieldCountAdapted
  exact (((measurable_const.max ((labFieldAdapted_measurable S (labFieldCountQ D) t).measurable.min measurable_const)).const_mul 2).add measurable_const).stronglyMeasurable
theorem labFieldCountClipWeight_bounds (S D:Finset ℤ) (K:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    0≤labFieldCountClipWeight S D K t a∧|labFieldCountClipWeight S D K t a|≤2*(K:ℝ)+1:=by
  unfold labFieldCountClipWeight
  have h:0≤max 0 (min (labFieldCountAdapted S D t a) (K:ℝ)):=le_max_left _ _
  have h':max 0 (min (labFieldCountAdapted S D t a) (K:ℝ))≤K:=max_le (by positivity) (min_le_right _ _)
  have hn:0≤2*max 0 (min (labFieldCountAdapted S D t a) (K:ℝ))+1:=by positivity
  rw [abs_of_nonneg hn]
  exact ⟨hn,by linarith⟩
theorem labFieldCountClipWeight_integral_bound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (K:ℕ) (t:NNReal):
    (∫a,labFieldCountClipWeight S D K t a∂pathLaw S ρ hρ hρ1 p hp)≤2*labFieldRateBound S D p 1*(t:ℝ)+1:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=labFieldCountClipWeight S D K t
  let N:=fun a=>labFieldCount S D a t
  have hgI:Integrable g μ:=Integrable.of_bound ((labFieldCountClipWeight_adapted S D K t).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).aestronglyMeasurable _ (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact (labFieldCountClipWeight_bounds S D K t a).2)
  have hNI:=labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos t
  have h:∀ᵐa∂μ,g a≤2*N a+1:=by
    filter_upwards [labFieldCount_adapted_exactAE S D hS ρ hρ hρ1 p hp,labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a he hf
    unfold g labFieldCountClipWeight N
    rw [he t]
    have hn:0≤labFieldCount S D a t:=by rw [labFieldCount_eqCard S D a t (hf D t)];positivity
    have H:max 0 (min (labFieldCount S D a t) (K:ℝ))≤labFieldCount S D a t:=max_le hn (min_le_left _ _)
    linarith
  calc
    _≤∫a,2*N a+1∂μ:=integral_mono_ae hgI ((hNI.const_mul 2).add (integrable_const _)) h
    _=2*(∫a,N a∂μ)+1:=by rw [integral_add (hNI.const_mul 2) (integrable_const _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    _≤_:=by linarith [labFieldCount_mean_bound S D hS ρ hρ hρ1 p hp hpos t]
def labFieldCountClipGrid (S D:Finset ℤ) (K n:ℕ) (T:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  ∑j∈Finset.range (n+1),
    labFieldCountClipWeight S D K (τ j) a*(labFieldCount S D a (τ (j+1))-labFieldCount S D a (τ j))
theorem labFieldCountClipGrid_eventuallyAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (K:ℕ) (T:NNReal):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      labFieldCountClipGrid S D K n T a=labCountClipMoment K (labFieldCountNat S D a T):=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,labFieldCount_adapted_exactAE S D hS ρ hρ hρ1 p hp] with a hf0 ha
  have hf:=hf0 D
  obtain ⟨δ,hδ,hsmall⟩:=labFieldCountNat_smallStep S D a hf T
  filter_upwards [rankMeshWidth_small 0 T (zero_le _) δ hδ] with n hn
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have hs:Monotone τ:=by intro j k hjk;unfold τ rankMeshTime;gcongr
  have HH(j:ℕ)(hj:j∈Finset.range (n+1)):labFieldCountClipWeight S D K (τ j) a*(labFieldCount S D a (τ (j+1))-labFieldCount S D a (τ j))=
      labCountClipMoment K (labFieldCountNat S D a (τ (j+1)))-labCountClipMoment K (labFieldCountNat S D a (τ j)):=by
    have ht:τ (j+1)≤T:=(hs (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans (le_of_eq hT)
    have hwidth:(τ (j+1):ℝ)-(τ j:ℝ)<δ:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
    have hs':τ j≤τ (j+1):=hs (Nat.le_succ _)
    have H:=labCountClipMoment_diff K (labFieldCountNat S D a (τ j)) (labFieldCountNat S D a (τ (j+1))) (labFieldCountNat_mono S D a hf hs') (hsmall _ _ hs' ht hwidth)
    rw [H]
    unfold labFieldCountClipWeight
    rw [ha (τ j),←labFieldCountNat_eq S D a (τ j) (hf _),←labFieldCountNat_eq S D a (τ (j+1)) (hf _),max_eq_right (le_min (by positivity) (by positivity))]
  unfold labFieldCountClipGrid
  change (∑j∈Finset.range (n+1),labFieldCountClipWeight S D K (τ j) a*(labFieldCount S D a (τ (j+1))-labFieldCount S D a (τ j)))=_
  rw [Finset.sum_congr rfl HH,Finset.sum_range_sub (fun j=>labCountClipMoment K (labFieldCountNat S D a (τ j))) (n+1),h0,hT]
  have hn0:labFieldCountNat S D a 0=0:=by
    have H:=labFieldCountNat_eq S D a 0 (hf 0)
    rw [labFieldCount_initial S D a (hf 0)] at H
    exact_mod_cast H
  rw [hn0]
  simp [labCountClipMoment]
#print axioms labFieldCountClipWeight_adapted
#print axioms labFieldCountClipWeight_bounds
#print axioms labFieldCountClipWeight_integral_bound
#print axioms labFieldCountClipGrid_eventuallyAE
end
end ASEP1D
