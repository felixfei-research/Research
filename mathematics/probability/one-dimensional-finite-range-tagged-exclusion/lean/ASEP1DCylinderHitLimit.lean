import ASEP1DCylinderGridHitBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankMesh_ceil_near (T:NNReal) (hT:0<T) (s:NNReal) (hs:s≤T) (n:ℕ):
    ∃i≤n+1,s≤rankMeshTime 0 (rankMeshWidth 0 T n) i∧
      (rankMeshTime 0 (rankMeshWidth 0 T n) i:ℝ)<(s:ℝ)+(rankMeshWidth 0 T n:ℝ):=by
  let d:=rankMeshWidth 0 T n
  have hd:0<d:=rankMeshWidth_pos 0 T hT n
  let i:=⌈(s:ℝ)/(d:ℝ)⌉₊
  have hD:((n+1:ℕ):ℝ)*(d:ℝ)=(T:ℝ):=by
    have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul 0 T n)
    simpa [d] using H
  have hdp:0<(d:ℝ):=hd
  have h1:(s:ℝ)/(d:ℝ)≤((n+1:ℕ):ℝ):=by
    apply (div_le_iff₀ hdp).mpr
    rw [hD];exact NNReal.coe_le_coe.mpr hs
  have h2:i≤n+1:=Nat.ceil_le.mpr h1
  have h3:(s:ℝ)/(d:ℝ)≤(i:ℝ):=Nat.le_ceil _
  have h4:(i:ℝ)<(s:ℝ)/(d:ℝ)+1:=Nat.ceil_lt_add_one (div_nonneg s.2 d.2)
  refine ⟨i,h2,?_,?_⟩
  · apply NNReal.coe_le_coe.mp
    change (s:ℝ)≤0+((i:ℕ):NNReal)*d
    push_cast
    simp only [zero_add]
    exact (div_le_iff₀ hdp).mp h3
  · change (0+((i:ℕ):NNReal)*d:NNReal) < ((s:ℝ)+(d:ℝ):ℝ)
    push_cast
    simp only [zero_add]
    have H:=mul_lt_mul_of_pos_right h4 hdp
    rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hdp),one_mul] at H
    exact H
theorem envCylinderGridHit_ae_eventually (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D V:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (A:Set ActualPalmConfig) (hA:∀η ξ:ActualPalmConfig,(∀x∈V,η x=ξ x)→(η∈A↔ξ∈A))
    (T:NNReal) (hT:0<T):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      (∃s≤T,asepFiniteRangeMarkedEnvRegularization D a s∈A)→
      ∀ᶠn:ℕ in atTop,a∈cylinderGridHit (fun i=>envCylinderEvent D A (rankMeshTime 0 (rankMeshWidth 0 T n) i)) (n+1):=by
  filter_upwards [asepFiniteRangeMarkedEnvRatVariationFiniteAE D ρ hρ hρ1 p hp] with a hfin
  rintro ⟨s,hs,hsa⟩
  have hloc:∀x:Site,∃u:NNReal,s<u∧∀v:NNReal,s≤v→v<u→asepFiniteRangeMarkedEnvRegularization D a v x=asepFiniteRangeMarkedEnvRegularization D a s x:=
    fun x=>asepFiniteRangeMarkedEnvRightLocallyConstant D a x s hfin
  choose u hu hU using hloc
  have hF:∀x∈V,0<((u x:NNReal):ℝ)-(s:ℝ):=fun x _=>sub_pos.mpr (hu x)
  have E:∀ᶠn:ℕ in atTop,∀x∈V,(rankMeshWidth 0 T n:ℝ)<((u x:NNReal):ℝ)-(s:ℝ):=by
    rw [Finset.eventually_all]
    intro x hx
    exact rankMeshWidth_small 0 T (zero_le _) _ (hF x hx)
  filter_upwards [E] with n hn
  obtain ⟨i,hi,hsi,hib⟩:=rankMesh_ceil_near T hT s hs n
  have hx:∀x∈V,asepFiniteRangeMarkedEnvRegularization D a (rankMeshTime 0 (rankMeshWidth 0 T n) i) x=asepFiniteRangeMarkedEnvRegularization D a s x:=by
    intro x hx
    apply hU x _ hsi
    have H:=hn x hx
    exact NNReal.coe_lt_coe.mp (by linarith)
  have ha:asepFiniteRangeMarkedEnvRegularization D a (rankMeshTime 0 (rankMeshWidth 0 T n) i)∈A:=(hA _ _ hx).mpr hsa
  simp only [cylinderGridHit,mem_iUnion,Finset.mem_range]
  exact ⟨i,by omega,ha⟩
#print axioms rankMesh_ceil_near
#print axioms envCylinderGridHit_ae_eventually
end
end ASEP1D
