import FrohlichActualClusterMassOrbit
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

abbrev ClusterInternalGroup (ι κ:Type*)[Fintype ι][Fintype κ](a b:ℕ):=
  (Equiv.Perm ι×Equiv.Perm κ)×(Equiv.Perm (Fin a)×Equiv.Perm (Fin b))

def clusterBlockMap (g:ClusterInternalGroup ι κ a b):ClusterPermGroup ι κ a b:=
  (Equiv.sumCongr g.1.1 g.1.2,clusterPhononBlock g.2.1 g.2.2)

theorem cluster_block_map_injective:
    Injective (clusterBlockMap (ι:=ι) (κ:=κ) (a:=a) (b:=b)):=by
  intro g h hh
  have hE:=congrArg Prod.fst hh
  have hP:=congrArg Prod.snd hh
  apply Prod.ext
  · apply Prod.ext
    · apply Equiv.ext
      intro i
      have H:=congrArg (fun π:Equiv.Perm (ι⊕κ)=>π (Sum.inl i)) hE
      exact Sum.inl.inj H
    · apply Equiv.ext
      intro i
      have H:=congrArg (fun π:Equiv.Perm (ι⊕κ)=>π (Sum.inr i)) hE
      exact Sum.inr.inj H
  · apply Prod.ext
    · apply Equiv.ext
      intro i
      have H:=congrArg (fun π:Equiv.Perm (Fin (a+b))=>π (Fin.castAdd b i)) hP
      change clusterPhononBlock g.2.1 g.2.2 (Fin.castAdd b i)=clusterPhononBlock h.2.1 h.2.2 (Fin.castAdd b i) at H
      rw [cluster_phonon_left,cluster_phonon_left] at H
      apply Fin.ext
      exact congrArg (fun j:Fin (a+b)=>j.val) H
    · apply Equiv.ext
      intro i
      have H:=congrArg (fun π:Equiv.Perm (Fin (a+b))=>π (Fin.natAdd a i)) hP
      change clusterPhononBlock g.2.1 g.2.2 (Fin.natAdd a i)=clusterPhononBlock h.2.1 h.2.2 (Fin.natAdd a i) at H
      rw [cluster_phonon_right,cluster_phonon_right] at H
      apply Fin.ext
      have H':=congrArg (fun j:Fin (a+b)=>j.val) H
      change a+(g.2.2 i).val=a+(h.2.2 i).val at H'
      omega

theorem cluster_blocks_image:
    clusterBlocks ι κ a b=Finset.univ.image (clusterBlockMap (ι:=ι) (κ:=κ) (a:=a) (b:=b)):=by
  ext g
  constructor
  · intro hg
    obtain ⟨_,σ,τ,η,ξ,h⟩:=Finset.mem_filter.mp hg
    exact Finset.mem_image.mpr ⟨((σ,τ),(η,ξ)),Finset.mem_univ _,h.symm⟩
  · intro hg
    obtain ⟨g',_,rfl⟩:=Finset.mem_image.mp hg
    rcases g' with ⟨⟨σ,τ⟩,⟨η,ξ⟩⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,σ,τ,η,ξ,rfl⟩

theorem cluster_blocks_card_exact:
    (clusterBlocks ι κ a b).card=(Fintype.card ι).factorial*(Fintype.card κ).factorial*(a.factorial*b.factorial):=by
  rw [cluster_blocks_image,Finset.card_image_of_injective _ cluster_block_map_injective,Finset.card_univ]
  simp [ClusterInternalGroup,Fintype.card_perm]

theorem cluster_group_card_exact:
    Fintype.card (ClusterPermGroup ι κ a b)=(Fintype.card ι+Fintype.card κ).factorial*(a+b).factorial:=by
  simp [ClusterPermGroup,Fintype.card_perm]

theorem cluster_wave_canonical_amplitude (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)
    (h:actualClusterLabeled F G z p s≠0):
    actualClusterWave F G z p s=((clusterBlocks ι κ a b).card:ℂ)*actualClusterLabeled F G z p s:=by
  have h0:clusterTerm F G z p s 1=actualClusterLabeled F G z p s:=by
    unfold clusterTerm clusterSign physicalJointPerm
    simp
  have hSame(g:ClusterPermGroup ι κ a b)(hg:g∈clusterBlocks ι κ a b):
      clusterTerm F G z p s g=actualClusterLabeled F G z p s:=by
    have H:=cluster_term_same_block F G z p s 1 g hg
    simpa [h0] using H
  have hZero(g:ClusterPermGroup ι κ a b)(hg:g∉clusterBlocks ι κ a b):
      clusterTerm F G z p s g=0:=by
    have H:=cluster_term_different_block_zero F G z R S hR hS hd p s 1 g hg
    rw [h0,one_mul] at H
    exact H.resolve_left h
  have hT:(fun g:ClusterPermGroup ι κ a b=>clusterTerm F G z p s g)=fun g=>if g∈clusterBlocks ι κ a b then actualClusterLabeled F G z p s else 0:=by
    funext g;split_ifs with hg
    · exact hSame g hg
    · exact hZero g hg
  rw [actual_cluster_wave_apply]
  change (∑π:Equiv.Perm (ι⊕κ),∑τ:Equiv.Perm (Fin (a+b)),clusterTerm F G z p s (π,τ))=_
  rw [←Fintype.sum_prod_type (fun g:ClusterPermGroup ι κ a b=>clusterTerm F G z p s g),hT,←Finset.sum_filter]
  rw [show Finset.univ.filter (fun g:ClusterPermGroup ι κ a b=>g∈clusterBlocks ι κ a b)=clusterBlocks ι κ a b by ext g;simp]
  simp [nsmul_eq_mul]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_blocks_card_exact
#print axioms NeutralFrohlichFock.cluster_wave_canonical_amplitude
