import LondonActualNeutralLocalGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {X:Type*} [MeasurableSpace X] (μ:Measure X) [SigmaFinite μ]

abbrev LondonExceptOne (i:S):= {k:S//k≠i}
abbrev LondonExceptPair (i j:S):={k:S//¬(k=i∨k=j)}
abbrev LondonSelectedOne (i:S):={k:S//k=i}

instance london_selected_one_unique (i:S):Unique (LondonSelectedOne i) where
  default:=⟨i,rfl⟩
  uniq a:=Subtype.ext a.2

def londonSingleCoordinateSplit (i:S):(S→X)≃ᵐ (X×(LondonExceptOne i→X)):=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _:S=>X) (fun k=>k=i)).trans
    ((MeasurableEquiv.piUnique (fun _:LondonSelectedOne i=>X)).prodCongr (MeasurableEquiv.refl _))

lemma london_single_coordinate_split_preserving (i:S):
    MeasurePreserving (londonSingleCoordinateSplit (X:=X) i) (Measure.pi (fun _:S=>μ))
      (μ.prod (Measure.pi (fun _:LondonExceptOne i=>μ))):=by
  have h1:=measurePreserving_piEquivPiSubtypeProd (fun _:S=>μ) (fun k=>k=i)
  letI:Fintype (LondonSelectedOne i):=Subtype.fintype (fun k:S=>k=i)
  have h2:=measurePreserving_piUnique (fun _:LondonSelectedOne i=>μ)
  exact (h2.prod (MeasurePreserving.id _)).comp h1

lemma london_single_coordinate_split_apply (i:S)(x:S→X):
    londonSingleCoordinateSplit (X:=X) i x=(x i,fun k:LondonExceptOne i=>x k.1):=rfl

lemma london_single_coordinate_split_symm_update (i:S)(x:S→X)(t:X):
    (londonSingleCoordinateSplit (X:=X) i).symm (t,(londonSingleCoordinateSplit (X:=X) i x).2)=Function.update x i t:=by
  funext k
  unfold londonSingleCoordinateSplit
  change ((MeasurableEquiv.piEquivPiSubtypeProd (fun _:S=>X) (fun k=>k=i)).symm
    ((MeasurableEquiv.piUnique (fun _:LondonSelectedOne i=>X)).symm t,(fun k:LondonExceptOne i=>x k.1))) k=_
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  by_cases h:k=i
  · subst k
    simp [MeasurableEquiv.piUnique_symm_apply,uniqueElim]
  · simp [h,Function.update_of_ne h]

def londonPairCoordinateSplit (i j:S)(hij:i≠j):(S→X)≃ᵐ ((X×X)×(LondonExceptPair i j→X)):=
  let eq:=londonTwoAtomLabelEquiv i j hij
  let e: (Fin 2→X)≃ᵐ ({k:S//k=i∨k=j}→X):=MeasurableEquiv.piCongrLeft (fun _:{k:S//k=i∨k=j}=>X) eq
  let e2:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>X)
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _:S=>X) (fun k=>k=i∨k=j)).trans
    ((e.symm.trans e2).prodCongr (MeasurableEquiv.refl _))

lemma london_pair_coordinate_split_preserving (i j:S)(hij:i≠j):
    MeasurePreserving (londonPairCoordinateSplit (X:=X) i j hij) (Measure.pi (fun _:S=>μ))
      ((μ.prod μ).prod (Measure.pi (fun _:LondonExceptPair i j=>μ))):=by
  let eq:=londonTwoAtomLabelEquiv i j hij
  let e:(Fin 2→X)≃ᵐ ({k:S//k=i∨k=j}→X):=MeasurableEquiv.piCongrLeft (fun _:{k:S//k=i∨k=j}=>X) eq
  let e2:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>X)
  have h1:=measurePreserving_piEquivPiSubtypeProd (fun _:S=>μ) (fun k=>k=i∨k=j)
  have hp:MeasurePreserving e (Measure.pi (fun _:Fin 2=>μ)) (Measure.pi (fun _:{k:S//k=i∨k=j}=>μ)):=
    measurePreserving_piCongrLeft (fun _:{k:S//k=i∨k=j}=>μ) eq
  have h2:MeasurePreserving e2 (Measure.pi (fun _:Fin 2=>μ)) (μ.prod μ):=measurePreserving_piFinTwo _
  exact ((h2.comp (MeasurePreserving.symm e hp)).prod (MeasurePreserving.id _)).comp h1

lemma london_pair_coordinate_split_apply (i j:S)(hij:i≠j)(x:S→X):
    londonPairCoordinateSplit (X:=X) i j hij x=((x i,x j),fun k:LondonExceptPair i j=>x k.1):=by
  apply Prod.ext
  · let eq:=londonTwoAtomLabelEquiv i j hij
    let e:(Fin 2→X)≃ᵐ ({k:S//k=i∨k=j}→X):=MeasurableEquiv.piCongrLeft (fun _:{k:S//k=i∨k=j}=>X) eq
    let e2:=MeasurableEquiv.piFinTwo (fun _:Fin 2=>X)
    change e2 (e.symm (fun k:{k:S//k=i∨k=j}=>x k.1))=(x i,x j)
    rw [MeasurableEquiv.piFinTwo_apply]
    congr 1 <;> rfl
  · rfl

lemma london_pair_coordinate_split_update_left (i j:S)(hij:i≠j)(x:S→X)(t:X):
    londonPairCoordinateSplit (X:=X) i j hij (Function.update x i t)=
      ((t,x j),(londonPairCoordinateSplit (X:=X) i j hij x).2):=by
  rw [london_pair_coordinate_split_apply,london_pair_coordinate_split_apply]
  congr 1
  · congr 1
    · simp
    · rw [Function.update_of_ne (Ne.symm hij)]
  · funext k
    exact Function.update_of_ne (fun h=>k.2 (Or.inl h)) _ _

lemma london_pair_coordinate_split_update_right (i j:S)(hij:i≠j)(x:S→X)(t:X):
    londonPairCoordinateSplit (X:=X) i j hij (Function.update x j t)=
      ((x i,t),(londonPairCoordinateSplit (X:=X) i j hij x).2):=by
  rw [london_pair_coordinate_split_apply,london_pair_coordinate_split_apply]
  congr 1
  · congr 1
    · rw [Function.update_of_ne hij]
    · simp
  · funext k
    exact Function.update_of_ne (fun h=>k.2 (Or.inr h)) _ _

lemma london_pair_coordinate_split_swap (i j:S)(hij:i≠j)(x:S→X):
    londonPairCoordinateSplit (X:=X) i j hij (fun k:S=>x (Equiv.swap i j k))=
      ((x j,x i),(londonPairCoordinateSplit (X:=X) i j hij x).2):=by
  rw [london_pair_coordinate_split_apply,london_pair_coordinate_split_apply]
  congr 1
  · simp
  · funext k
    rw [Equiv.swap_apply_of_ne_of_ne (fun h=>k.2 (Or.inl h)) (fun h=>k.2 (Or.inr h))]

#print axioms london_single_coordinate_split_preserving
#print axioms london_pair_coordinate_split_preserving
#print axioms london_pair_coordinate_split_swap
end
end LondonLower
