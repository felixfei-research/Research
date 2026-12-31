import OseenActualH10PhysicalSupport
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
open OseenRecovery

def StandardAdmissible (u:V→V) (J:V→M):Prop :=
    H1Data u J ∧ (∀ᵐ x ∂volume.restrict Ball,vdot (u x) (u x)=1) ∧
    standardH10 (differenceField u radialCartesian) (differenceJet J radialGradient)

def QBall (k:V) (v:V→V) (J:V→M):ℝ :=
    k 0*(∫ x in Ball,(DH J x)^2)+k 1*(∫ x in Ball,(CH J x)^2)+
    k 2*(∫ x in Ball,dot (BHVec J x) (BHVec J x))-2*k 0*(∫ x in Ball,dot (PH v x) (PH v x))

theorem StandardAdmissible_iff (u:V→V) (J:V→M):StandardAdmissible u J↔Admissible u J := by
  unfold StandardAdmissible Admissible
  rw [standardH10_iff_ordinary]

def StandardStrictLinearStable (k:V):Prop :=
    (∀ v:V→V,∀ J:V→M,standardH10 v J→(∀ᵐ x ∂volume,dot (radial x) (v x)=0)→
      (¬v=ᵐ[volume]0)→0<QBall k v J) ∧
    (∀ v:V→V,smoothInfiniteBallCore v→tangentCore v→
      (∀ t,StandardAdmissible (actualVariation v t) (actualVariationJet v t)) ∧
      HasDerivAt (physicalEnergyCurve k v) 0 0 ∧
      HasDerivAt (deriv (physicalEnergyCurve k v)) (2*QBall k v (jet v)) 0)

theorem standardLinearStable_of_actual (k:V) (hk:StrictLinearStable k):StandardStrictLinearStable k := by
  constructor
  · intro v J h ht hv
    have ho:ordinaryH10 v J:=(standardH10_iff_ordinary v J).1 h
    have hQ:QH k v J=QBall k v J:=QH_ball_identity k v J ho
    rw [←hQ]
    exact hk.1 v J ho ht hv
  · intro v hv ht
    have hC:∀ i,ContDiff ℝ 3 (fun x=>v x i):=fun i=>(contDiff_infty.mp (hv.1 i)) 3
    have hS:smoothBallCore v:=⟨ht.1,hC,hv.2.2⟩
    obtain ⟨ha,h1,h2⟩:=hk.2 v hS ht
    have hstd:standardH10 v (jet v):=ordinaryCore_standardH10 v ⟨hC,hv.2.1,hv.2.2⟩
    have hQ:QH k v (jet v)=QBall k v (jet v):=QH_ball_identity k v (jet v) ((standardH10_iff_ordinary _ _).1 hstd)
    exact ⟨fun t=>(StandardAdmissible_iff _ _).2 (ha t),h1,hQ ▸ h2⟩

theorem exact_original_paper_main_standard :
    ∃ (u:V→V) (J:V→M) (U:Set V),
      StandardAdmissible u J ∧ (∀ x:V,x≠0→ContinuousAt u x) ∧ (∀ x:V,radius x=1→u x=x) ∧
      frankEnergy u J ![1,0,8]<16*Real.pi ∧
      (∃ δ>0,∀ κ:ℝ,0<κ→κ<δ→frankEnergy u J ![1,κ,8]<16*Real.pi) ∧
      IsOpen U ∧ U.Nonempty ∧
      ∀ k∈U,(∀ i,0<k i) ∧ 0<stabilityMargin k ∧ StandardStrictLinearStable k ∧
        frankEnergy u J k<frankEnergy radialCartesian radialGradient k ∧
        ∀ η>0,∃ (w:V→V) (L:V→M),
          StandardAdmissible w L ∧ (∀ x:V,x≠0→ContinuousAt w x) ∧
          (∀ x:V,radius x=1→w x=x) ∧
          h1SquaredDistance w radialCartesian L radialGradient<η ∧
          frankEnergy w L k<frankEnergy radialCartesian radialGradient k := by
  obtain ⟨u,J,U,ha,hc,ht,hE,hκ,ho,hne,h⟩:=exact_original_paper_main
  refine ⟨u,J,U,(StandardAdmissible_iff _ _).2 ha,hc,ht,hE,hκ,ho,hne,?_⟩
  intro k hk
  obtain ⟨hp,hm,hs,hl,hclose⟩:=h k hk
  refine ⟨hp,hm,standardLinearStable_of_actual k hs,hl,?_⟩
  intro η hη
  obtain ⟨w,L,ha,hc,ht,hd,hE⟩:=hclose η hη
  exact ⟨w,L,(StandardAdmissible_iff _ _).2 ha,hc,ht,hd,hE⟩

#print axioms exact_original_paper_main_standard
end OseenStability
