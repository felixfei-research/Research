import ScottElectronExchange

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
variable {d N:ℕ}
set_option maxHeartbeats 1200000

def electronPosition (idx:Fin (d+3)≃Fin N×Fin 3)(x:Space (d+3))(j:Fin N):Space 3:=
  WithLp.toLp 2 (fun a=>x (idx.symm (j,a)))

theorem electron_position_exchange (idx:Fin (d+3)≃Fin N×Fin 3)(σ:Equiv.Perm (Fin N))
    (x:Space (d+3))(j:Fin N):
    electronPosition idx (electronCoordinateExchange idx σ x) j=electronPosition idx x (σ j):=by
  ext a
  exact electron_coordinate_exchange_apply idx σ x j a

def electronTagEmbed (idx:Fin (d+3)≃Fin N×Fin 3)(j:Fin N):Fin 3↪Fin (d+3) where
  toFun a:=idx.symm (j,a)
  inj' a b h:=congrArg Prod.snd (idx.symm.injective h)

def electronTagSplit (idx:Fin (d+3)≃Fin N×Fin 3)(j:Fin N):Fin (d+3)≃Fin d⊕Fin 3:=by
  classical
  let f:=electronTagEmbed idx j
  let q:Fin 3≃Set.range f:=Equiv.ofInjective f f.injective
  have hcard:Fintype.card ((Set.range f)ᶜ:Set (Fin (d+3)))=d:=by
    rw [Fintype.card_compl_set,Fintype.card_congr q.symm]
    simp
  let r:Fin d≃((Set.range f)ᶜ:Set (Fin (d+3))):=Fintype.equivOfCardEq (by simpa using hcard.symm)
  exact ((r.sumCongr q).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range f)))).symm

theorem electron_tag_coordinate (idx:Fin (d+3)≃Fin N×Fin 3)(j:Fin N)(a:Fin 3):
    (electronTagSplit idx j).symm (.inr a)=idx.symm (j,a):=by
  classical
  simp [electronTagSplit,electronTagEmbed,Equiv.ofInjective]

theorem electron_tag_position (idx:Fin (d+3)≃Fin N×Fin 3)(j:Fin N)(x:Space (d+3)):
    (physicalCoordinateSplit (electronTagSplit idx j) x).2=electronPosition idx x j:=by
  ext a
  rw [split_right_apply,electron_tag_coordinate]
  rfl

theorem electron_position_measurable (idx:Fin (d+3)≃Fin N×Fin 3)(j:Fin N):
    Measurable (fun x=>electronPosition idx x j):=by
  rw [show (fun x=>electronPosition idx x j)=(fun x=>(physicalCoordinateSplit (electronTagSplit idx j) x).2) by funext x;exact (electron_tag_position idx j x).symm]
  exact measurable_snd.comp (physicalCoordinateSplit (electronTagSplit idx j)).measurable

def electronPairCenter (idx:Fin (d+3)≃Fin N×Fin 3)(i j:Fin N)(y:Space d):Space 3:=
  electronPosition idx (sliceEmbed (electronTagSplit idx i) y 0) j

theorem electron_pair_center_measurable (idx:Fin (d+3)≃Fin N×Fin 3)(i j:Fin N):
    Measurable (electronPairCenter idx i j):=
  (electron_position_measurable idx j).comp
    ((physicalCoordinateSplit (electronTagSplit idx i)).symm.measurable.comp
      (measurable_id.prodMk measurable_const))

theorem electron_pair_center_exact (idx:Fin (d+3)≃Fin N×Fin 3){i j:Fin N}(hij:i≠j)
    (x:Space (d+3)):
    electronPairCenter idx i j (physicalCoordinateSplit (electronTagSplit idx i) x).1=electronPosition idx x j:=by
  let e:=electronTagSplit idx i
  ext a
  change sliceEmbed e (physicalCoordinateSplit e x).1 0 (idx.symm (j,a))=x (idx.symm (j,a))
  rw [slice_embed_coord]
  rcases h:e (idx.symm (j,a)) with k|b
  · simp only [Sum.elim_inl]
    rw [split_left_apply,show e.symm (.inl k)=idx.symm (j,a) by rw [←h,e.symm_apply_apply]]
  · have he:e.symm (.inr b)=idx.symm (j,a):=by rw [←h,e.symm_apply_apply]
    rw [show e.symm (.inr b)=idx.symm (i,b) from electron_tag_coordinate idx i b] at he
    exact (hij (congrArg Prod.fst (idx.symm.injective he))).elim

end
end ScottKinetic
#print axioms ScottKinetic.electron_tag_coordinate
#print axioms ScottKinetic.electron_pair_center_exact
#print axioms ScottKinetic.electron_pair_center_measurable
