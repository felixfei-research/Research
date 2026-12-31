import OseenActualSmoothH10Equivalence
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability
theorem L2Converges.support_ae {f:ℕ→V→ℝ} {u:V→ℝ} (h:L2Converges f u) (K:Set V)
    (hz:∀ n x,x∉K→f n x=0):∀ᵐ x ∂volume,x∉K→u x=0 := by
  obtain ⟨hf,hu,hconv⟩:=h
  obtain ⟨ns,hns,hA⟩:=(tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  have hh:∀ᵐ x ∂volume,∀ n,asL2 (f n) (hf n) x=f n x:=ae_all_iff.2 (fun n=>(hf n).coeFn_toLp)
  filter_upwards [hA,hh,hu.coeFn_toLp] with x ht he hu'
  intro hx
  have ht':Tendsto (fun n=>asL2 (f (ns n)) (hf (ns n)) x) atTop (nhds (u x)) := by
    change asL2 u hu x=u x at hu'
    simpa only [hu'] using ht
  have hzero:(fun n=>asL2 (f (ns n)) (hf (ns n)) x)=fun _=>0 := by
    funext n;rw [he,hz (ns n) x hx]
  rw [hzero] at ht'
  exact tendsto_nhds_unique ht' tendsto_const_nhds

theorem ordinaryH10_support (v:V→V) (J:V→M) (h:ordinaryH10 v J):
    (∀ᵐ x ∂volume,x∉Ball→v x=0) ∧ (∀ᵐ x ∂volume,x∉Ball→J x=0) := by
  obtain ⟨a,ha,hv,hj⟩:=h
  have hvz(i:Fin 3):∀ᵐ x ∂volume,x∉Ball→v x i=0 := (hv i).support_ae Ball (fun n x hx=>(outsideK_zero (a n) x (fun h=>hx ((ha n).2.2 h))).1 ▸ rfl)
  have hJz(i j:Fin 3):∀ᵐ x ∂volume,x∉Ball→J x i j=0 := (hj i j).support_ae Ball (fun n x hx=>(outsideK_zero (a n) x (fun h=>hx ((ha n).2.2 h))).2 ▸ rfl)
  constructor
  · filter_upwards [ae_all_iff.2 hvz] with x hx
    intro hnot;funext i;exact hx i hnot
  · filter_upwards [ae_all_iff.2 (fun i=>ae_all_iff.2 (hJz i))] with x hx
    intro hnot;funext i j;exact hx i j hnot

theorem QH_ball_identity (k:V) (v:V→V) (J:V→M) (h:ordinaryH10 v J):
    QH k v J =
    k 0*(∫ x in Ball,(DH J x)^2)+k 1*(∫ x in Ball,(CH J x)^2)+
    k 2*(∫ x in Ball,dot (BHVec J x) (BHVec J x))-2*k 0*(∫ x in Ball,dot (PH v x) (PH v x)) := by
  obtain ⟨hv,hj⟩:=ordinaryH10_support v J h
  have hd:∀ᵐ x ∂volume,x∉Ball→(DH J x)^2=0 := by
    filter_upwards [hj] with x hx
    intro hnot;simp [DH,hx hnot,tr]
  have hc:∀ᵐ x ∂volume,x∉Ball→(CH J x)^2=0 := by
    filter_upwards [hj] with x hx
    intro hnot;simp [CH,hx hnot,curl,dot]
  have hb:∀ᵐ x ∂volume,x∉Ball→dot (BHVec J x) (BHVec J x)=0 := by
    filter_upwards [hj] with x hx
    intro hnot;simp [BHVec,hx hnot,curl,cross,dot]
  have hp:∀ᵐ x ∂volume,x∉Ball→dot (PH v x) (PH v x)=0 := by
    filter_upwards [hv] with x hx
    intro hnot
    have he:PH v x=0:=by funext i;unfold PH radialQuotient;change v x i/radius x=(0:ℝ);rw [hx hnot];simp
    simp [he,dot]
  unfold QH
  rw [OseenRecovery.supportedWholeIntegral _ hd,OseenRecovery.supportedWholeIntegral _ hc,
    OseenRecovery.supportedWholeIntegral _ hb,OseenRecovery.supportedWholeIntegral _ hp]
  rfl

#print axioms ordinaryH10_support
#print axioms QH_ball_identity
end OseenStability
