import ASEP1DWeakL1PullbackEvent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def orientedGradientSum (f:ℤ→ℝ) (j:ℤ):ℝ:=
  if 0≤j then ∑i∈Finset.range j.toNat,f i else -∑i∈Finset.range (-j).toNat,f (-(i:ℤ)-1)
theorem orientedGradientSum_telescope (f:ℤ→ℝ) (j:ℤ):
    orientedGradientSum (fun i=>f (i+1)-f i) j=f j-f 0:=by
  unfold orientedGradientSum
  split_ifs with hj
  · have H:=Finset.sum_range_sub (fun n:ℕ=>f n) j.toNat
    push_cast at H
    rw [Int.toNat_of_nonneg hj] at H
    exact H
  · let n:=(-j).toNat
    have hN:(n:ℤ)= -j:=Int.toNat_of_nonneg (by omega)
    have H:=Finset.sum_range_sub (fun n:ℕ=>f (-(n:ℤ))) n
    push_cast at H
    have E:∀i:ℕ,f (-(i:ℤ)-1+1)-f (-(i:ℤ)-1)=-(f (-((i:ℤ)+1))-f (-(i:ℤ))):=by intro i;rw [show -(i:ℤ)-1+1= -(i:ℤ) by omega,show -(i:ℤ)-1= -((i:ℤ)+1) by omega];ring
    simp_rw [E,Finset.sum_neg_distrib,neg_neg]
    change (∑i∈Finset.range n, (f (-((i:ℤ)+1))-f (-(i:ℤ))))=_
    simpa [hN] using H
theorem orderRerootHilbert_telescopeAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u:LineL2 ρ hρ hρ1) (j:ℤ):
    ∀ᵐη∂palmMeasure ρ hρ hρ1,u (orderReroot η j)-u η=
      orientedGradientSum (fun i=>(orderRerootHilbert ρ hρ hρ1 1 u-u) (orderReroot η i)) j:=by
  let μ:=palmMeasure ρ hρ hρ1
  let d:=orderRerootHilbert ρ hρ hρ1 1 u-u
  have hD:∀ᵐη∂μ,d η=u (orderReroot η 1)-u η:=by
    filter_upwards [Lp.coeFn_sub (orderRerootHilbert ρ hρ hρ1 1 u) u,orderRerootHilbert_ae ρ hρ hρ1 1 u] with η ha hb
    change d η=_
    rw [ha,Pi.sub_apply,hb]
  have hAll:∀ᵐη∂μ,∀i:ℤ,d (orderReroot η i)=u (orderReroot (orderReroot η i) 1)-u (orderReroot η i):=ae_all_iff.mpr fun i=>(orderRerootMP ρ hρ hρ1 i).quasiMeasurePreserving.tendsto_ae.eventually hD
  filter_upwards [hAll,ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hη hr hl
  have E:∀i:ℤ,d (orderReroot η i)=u (orderReroot η (i+1))-u (orderReroot η i):=by intro i;rw [hη i,orderReroot_comp η ⟨hr,hl⟩]
  change _=orientedGradientSum (fun i=>d (orderReroot η i)) j
  simp_rw [E]
  rw [orientedGradientSum_telescope (fun i=>u (orderReroot η i)),orderReroot_zero η]
#print axioms orientedGradientSum_telescope
#print axioms orderRerootHilbert_telescopeAE
end
end ASEP1D
