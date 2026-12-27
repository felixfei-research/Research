import FrohlichActualClusterCompact
/-! The literal combined position chart preserves product Lebesgue
measure, including the independent translation of the second electron
and phonon cluster. -/
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

def clusterShuffle (A B C D:Type*)[MeasurableSpace A][MeasurableSpace B][MeasurableSpace C][MeasurableSpace D]:
    (A×B)×(C×D)≃ᵐ(A×C)×(B×D):=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl A).prodCongr
      ((MeasurableEquiv.prodAssoc).symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc))).trans
          MeasurableEquiv.prodAssoc.symm)

theorem cluster_shuffle_apply {A B C D:Type*}[MeasurableSpace A][MeasurableSpace B][MeasurableSpace C][MeasurableSpace D]
    (p:(A×B)×(C×D)):clusterShuffle A B C D p=((p.1.1,p.2.1),(p.1.2,p.2.2)):=rfl

theorem cluster_shuffle_preserving (A B C D:Type*)[MeasureSpace A][MeasureSpace B][MeasureSpace C][MeasureSpace D]
    [SigmaFinite (volume:Measure A)][SigmaFinite (volume:Measure B)]
    [SigmaFinite (volume:Measure C)][SigmaFinite (volume:Measure D)]:
    MeasurePreserving (clusterShuffle A B C D) volume volume:=by
  have h1:=volume_preserving_prodAssoc (α₁:=A) (β₁:=B) (γ₁:=C×D)
  have h2:MeasurePreserving (MeasurableEquiv.prodAssoc.symm: B×(C×D)≃ᵐ(B×C)×D) volume volume:=
    (volume_preserving_prodAssoc (α₁:=B) (β₁:=C) (γ₁:=D)).symm _
  have h3:MeasurePreserving ((MeasurableEquiv.prodComm: B×C≃ᵐC×B).prodCongr (MeasurableEquiv.refl D)) volume volume:=
    (Measure.measurePreserving_swap (μ:=(volume:Measure B)) (ν:=(volume:Measure C))).prod (MeasurePreserving.id volume)
  have h4:=volume_preserving_prodAssoc (α₁:=C) (β₁:=B) (γ₁:=D)
  have h5:MeasurePreserving (MeasurableEquiv.prodAssoc.symm:A×(C×(B×D))≃ᵐ(A×C)×(B×D)) volume volume:=
    (volume_preserving_prodAssoc (α₁:=A) (β₁:=C) (γ₁:=B×D)).symm _
  exact h5.comp (((MeasurePreserving.id (volume:Measure A)).prod (h4.comp (h3.comp h2))).comp h1)

variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {a b:ℕ}

def clusterPhononChart (a b:ℕ):Sector (a+b)≃ᵐSector a×Sector b:=
  (MeasurableEquiv.piCongrLeft (fun _:Fin a⊕Fin b=>PhysSpace) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin a⊕Fin b=>PhysSpace))

theorem cluster_phonon_chart_apply (t:Sector (a+b)):
    clusterPhononChart a b t=(t∘Fin.castAdd b,t∘Fin.natAdd a):=by
  apply Prod.ext
  · funext i
    change (MeasurableEquiv.piCongrLeft (fun _:Fin a⊕Fin b=>PhysSpace) finSumFinEquiv.symm t) (Sum.inl i)=_
    simpa [finSumFinEquiv_apply_left] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin a⊕Fin b=>PhysSpace) finSumFinEquiv.symm t (Fin.castAdd b i))
  · funext j
    change (MeasurableEquiv.piCongrLeft (fun _:Fin a⊕Fin b=>PhysSpace) finSumFinEquiv.symm t) (Sum.inr j)=_
    simpa [finSumFinEquiv_apply_right] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin a⊕Fin b=>PhysSpace) finSumFinEquiv.symm t (Fin.natAdd a j))

theorem cluster_phonon_chart_preserving:
    MeasurePreserving (clusterPhononChart a b) volume volume:=by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _:Fin a⊕Fin b=>PhysSpace)).comp
    (volume_measurePreserving_piCongrLeft (fun _:Fin a⊕Fin b=>PhysSpace) finSumFinEquiv.symm)

def clusterJointChart (z:PhysSpace):PhysicalJointSpace (ι⊕κ) (a+b)≃ᵐ
    PhysicalJointSpace ι a×PhysicalJointSpace κ b:=
  (((MeasurableEquiv.sumPiEquivProdPi (fun _:ι⊕κ=>PhysSpace)).prodCongr (clusterPhononChart a b)).trans
    (clusterShuffle (ι→PhysSpace) (κ→PhysSpace) (Sector a) (Sector b))).trans
      ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.subRight ((fun _:κ=>z),(fun _:Fin b=>z))))

theorem cluster_joint_chart_apply (z:PhysSpace)(p:PhysicalJointSpace (ι⊕κ) (a+b)):
    clusterJointChart z p=(clusterLeftPoint p,clusterRightPoint z p):=by
  unfold clusterJointChart
  change ((p.1∘Sum.inl,(clusterPhononChart a b p.2).1),
      (fun j=>p.1 (Sum.inr j)-z,fun j=>(clusterPhononChart a b p.2).2 j-z))=_
  rw [cluster_phonon_chart_apply]
  rfl

theorem cluster_joint_chart_preserving (z:PhysSpace):
    MeasurePreserving (clusterJointChart (ι:=ι) (κ:=κ) (a:=a) (b:=b) z)
      (physicalSectorMeasure (ι⊕κ) (a+b))
      ((physicalSectorMeasure ι a).prod (physicalSectorMeasure κ b)):=by
  unfold physicalSectorMeasure ν
  simp_rw [particleVolume_eq_volume]
  change MeasurePreserving (clusterJointChart (ι:=ι) (κ:=κ) (a:=a) (b:=b) z) volume volume
  have h1:MeasurePreserving ((MeasurableEquiv.sumPiEquivProdPi (fun _:ι⊕κ=>PhysSpace)).prodCongr (clusterPhononChart a b)) volume volume:=
    (volume_measurePreserving_sumPiEquivProdPi (fun _:ι⊕κ=>PhysSpace)).prod (cluster_phonon_chart_preserving (a:=a) (b:=b))
  have h2:=cluster_shuffle_preserving (ι→PhysSpace) (κ→PhysSpace) (Sector a) (Sector b)
  letI : Measure.IsAddHaarMeasure (volume:Measure (PhysicalJointSpace κ b)):=by
    have H:=physical_sector_measure_haar (ι:=κ) b
    unfold physicalSectorMeasure ν at H
    simp_rw [particleVolume_eq_volume] at H
    exact H
  letI : SigmaFinite (volume:Measure (ι→PhysSpace)):=inferInstance
  letI : SigmaFinite (volume:Measure (Sector a)):=inferInstance
  letI : SigmaFinite (volume:Measure (κ→PhysSpace)):=inferInstance
  letI : SigmaFinite (volume:Measure (Sector b)):=inferInstance
  letI : SigmaFinite (volume:Measure (PhysicalJointSpace ι a)):=Measure.prod.instSigmaFinite
  letI : SigmaFinite (volume:Measure (PhysicalJointSpace κ b)):=Measure.prod.instSigmaFinite
  have h3:MeasurePreserving ((MeasurableEquiv.refl (PhysicalJointSpace ι a)).prodCongr
      (MeasurableEquiv.subRight ((fun _:κ=>z),(fun _:Fin b=>z)))) volume volume:=
    (MeasurePreserving.id (volume:Measure (PhysicalJointSpace ι a))).prod (measurePreserving_sub_right (volume:Measure (PhysicalJointSpace κ b)) ((fun _:κ=>z),(fun _:Fin b=>z)))
  exact h3.comp (h2.comp h1)

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_joint_chart_preserving
