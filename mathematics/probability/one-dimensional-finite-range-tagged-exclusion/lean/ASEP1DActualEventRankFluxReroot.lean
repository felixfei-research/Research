import ASEP1DActualEventRankFlux
import ASEP1DOrderArrowRerootCommute
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem physicalRankCorrection_reroot (η:ℤ→Bool) (hη:labTwoSided η) (u z k j:ℤ) (F:(ℤ→Bool)→ℝ):
    physicalRankCorrection (orderReroot η k) (u-orderPosition η k) z F j=physicalRankCorrection η u z F (k+j):=by
  unfold physicalRankCorrection
  rw [physicalLabelRank_reroot η hη u z j k,←orderArrowUpdate_reroot η hη u z k]
  have hθ:=orderArrowUpdate_twoSided η u z hη
  rw [orderReroot_comp _ hθ,orderReroot_comp _ hθ,show k+(physicalLabelRank η u z (k+j)-k)=physicalLabelRank η u z (k+j) by omega]
  push_cast
  ring
theorem finiteSum_sameSupport {α:Type*} [DecidableEq α] (A B:Finset α) (f:α→ℝ)
    (hA:∀i∉A,f i=0) (hB:∀i∉B,f i=0):∑i∈A,f i=∑i∈B,f i:=by
  calc
    _=∑i∈A∪B,f i:=Finset.sum_subset Finset.subset_union_left fun i hi hn=>hA i hn
    _=_:=(Finset.sum_subset Finset.subset_union_right fun i hi hn=>hB i hn).symm
theorem physicalRankFlux_reroot (η:ℤ→Bool) (hη:labTwoSided η) (u z k j:ℤ) (F:(ℤ→Bool)→ℝ):
    physicalRankFlux (orderReroot η k) (u-orderPosition η k) z F j=physicalRankFlux η u z F (k+j):=by
  let A:=physicalRankBlock (u-orderPosition η k) z
  let B:=physicalRankBlock u z
  let C:=A.image (fun i=>k+i)
  let G:=fun i=>if i≤k+j then physicalRankCorrection η u z F i else 0
  have h1:∀i∉B,G i=0:=by
    intro i hi
    unfold G
    rw [physicalRankCorrection_outsideBlock η u z F i hi]
    split_ifs <;> rfl
  have h2:∀i∉C,G i=0:=by
    intro i hi
    have H:i-k∉A:=fun H=>hi (Finset.mem_image.mpr ⟨i-k,H,by ring⟩)
    have HC:=physicalRankCorrection_outsideBlock (orderReroot η k) (u-orderPosition η k) z F (i-k) H
    rw [physicalRankCorrection_reroot η hη u z k (i-k) F,show k+(i-k)=i by ring] at HC
    unfold G
    rw [HC]
    split_ifs <;> rfl
  change ∑i∈A,(if i≤j then physicalRankCorrection (orderReroot η k) (u-orderPosition η k) z F i else 0)=∑i∈B,G i
  rw [←finiteSum_sameSupport C B G h2 h1]
  unfold C
  rw [Finset.sum_image (by intro a ha b hb H;change k+a=k+b at H;omega)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [physicalRankCorrection_reroot η hη u z k i F]
  unfold G
  simp only [add_le_add_iff_left]
#print axioms physicalRankCorrection_reroot
#print axioms finiteSum_sameSupport
#print axioms physicalRankFlux_reroot
end
end ASEP1D
