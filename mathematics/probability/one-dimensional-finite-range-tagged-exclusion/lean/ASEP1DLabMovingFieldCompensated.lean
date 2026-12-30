import ASEP1DLabMovingFieldDrift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def labMovingFieldMartingale (S D:Finset ℤ) (p:ℤ→ℝ) (q:NNReal→ℤ→ℤ→ℝ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  labMovingFieldTotal S D q a t-∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p (q v.toNNReal) (actualLabOccupation S a v.toNNReal)
def labMovingFieldMesh (S D:Finset ℤ) (p:ℤ→ℝ) (q:NNReal→ℤ→ℤ→ℝ) (T:NNReal) (n:ℕ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  labFieldPieceMartingale S D p (fun i=>q (τ i)) τ (n+1) t a
theorem labMovingFieldMartingale_meshErrorAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0) (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J) (hQ:∀u z,Measurable (fun v:NNReal=>q v u z))
    (K:ℝ) (hK:0≤K) (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (T:NNReal):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀n:ℕ,∀t:NNReal,t≤T→
      |labMovingFieldMartingale S D p q t a-labMovingFieldMesh S D p q T n t a|≤
        (rankMeshWidth 0 T n:ℝ)*(K*labFieldCount S D a T+labFieldRateBound S D p K*(T:ℝ)):=by
  have H:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀n:ℕ,∀t:NNReal,
    labMovingFieldMesh S D p q T n t a=∑i∈Finset.range (n+1),
      (labFieldJumpTotal S D (q (rankMeshTime 0 (rankMeshWidth 0 T n) i)) a (rankMeshTime 0 (rankMeshWidth 0 T n) i) (labTimeClip (rankMeshTime 0 (rankMeshWidth 0 T n) i) (rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)) t)-
       ∫v in (rankMeshTime 0 (rankMeshWidth 0 T n) i:ℝ)..(labTimeClip (rankMeshTime 0 (rankMeshWidth 0 T n) i) (rankMeshTime 0 (rankMeshWidth 0 T n) (i+1)) t:ℝ),labFieldRate S D p (q (rankMeshTime 0 (rankMeshWidth 0 T n) i)) (actualLabOccupation S a v.toNNReal)):=by
    rw [ae_all_iff];intro n
    let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
    have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
    exact labFieldPieceMartingale_exactAE S D hS ρ hρ hρ1 p hp (fun i=>q (τ i)) (fun i=>hq (τ i)) (fun _=>J) (fun _=>hJ) (fun i=>hB (τ i)) τ hτ (n+1)
  filter_upwards [H,labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a ha hf
  intro n t ht
  unfold labMovingFieldMartingale
  rw [ha n t,Finset.sum_sub_distrib]
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  let A:=labMovingFieldTotal S D q a t
  let B:=∑i∈Finset.range (n+1),labFieldJumpTotal S D (q (τ i)) a (τ i) (labTimeClip (τ i) (τ (i+1)) t)
  let X:=∫v in (0:ℝ)..(t:ℝ),labFieldRate S D p (q v.toNNReal) (actualLabOccupation S a v.toNNReal)
  let Y:=∑i∈Finset.range (n+1),∫v in (τ i:ℝ)..(labTimeClip (τ i) (τ (i+1)) t:ℝ),labFieldRate S D p (q (τ i)) (actualLabOccupation S a v.toNNReal)
  change |A-X-(B-Y)|≤_
  rw [show A-X-(B-Y)=(A-B)-(X-Y) by ring]
  have h1:|A-B|≤K*(d:ℝ)*labFieldCount S D a T:=labMovingFieldTotal_meshError S D q K hK hLip a (hf D) T t ht n
  have h2:|X-Y|≤labFieldRateBound S D p (K*(d:ℝ))*(T:ℝ):=labMovingFieldDrift_meshError S D p hp q hq J hJ hB hQ K hK hLip a T t ht n
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by unfold labFieldRateBound d;ring))
theorem labMovingFieldMesh_maximal (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0) (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J)
    (A:ℝ) (hA:∀t,labFieldSquareRateBound S D p (q t)≤A) (T:NNReal) (n:ℕ) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labMovingFieldMesh S D p q T n t a|}≤ENNReal.ofReal ((T:ℝ)*A/ε^2):=by
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have H:=labFieldPieceMartingale_maximal S D hS ρ hρ hρ1 p hp hpos (fun i=>q (τ i)) (fun i=>hq (τ i)) (fun _=>J) (fun _=>hJ) (fun i=>hB (τ i)) τ hτ (n+1) ε hε
  rw [hT] at H
  apply H.trans
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold labFieldPieceEnergy
  calc
    _≤∑i∈Finset.range (n+1),((τ (i+1):ℝ)-(τ i:ℝ))*A:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hA (τ i)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ _))))
    _=_:=by rw [←Finset.sum_mul,Finset.sum_range_sub (fun i=>(τ i:ℝ)) (n+1),hT,h0,NNReal.coe_zero,sub_zero]
#print axioms labMovingFieldMartingale_meshErrorAE
#print axioms labMovingFieldMesh_maximal
end
end ASEP1D
