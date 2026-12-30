import ASEP1DWeakGradientMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem orderRerootHilbert_comp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (a b:ℤ) (u:LineL2 ρ hρ hρ1):
    orderRerootHilbert ρ hρ hρ1 a (orderRerootHilbert ρ hρ hρ1 b u)=orderRerootHilbert ρ hρ hρ1 (a+b) u:=by
  let P:=orderRerootHilbert ρ hρ hρ1
  apply Lp.ext
  filter_upwards [orderRerootHilbert_ae ρ hρ hρ1 a (P b u),(orderRerootMP ρ hρ hρ1 a).quasiMeasurePreserving.tendsto_ae.eventually (orderRerootHilbert_ae ρ hρ hρ1 b u),orderRerootHilbert_ae ρ hρ hρ1 (a+b) u,ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η h1 h2 h3 hr hl
  change P a (P b u) η=P (a+b) u η
  rw [h1,h2,h3,orderReroot_comp η ⟨hr,hl⟩ a b]
theorem orderRerootHilbert_zero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (u:LineL2 ρ hρ hρ1):
    orderRerootHilbert ρ hρ hρ1 0 u=u:=by
  apply Lp.ext
  filter_upwards [orderRerootHilbert_ae ρ hρ hρ1 0 u] with η h
  rw [h,orderReroot_zero]
theorem ambientFlux_shiftedAverage (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (J:LineL2 ρ hρ hρ1) (n:ℕ):
    ((n:ℝ)+1)⁻¹ • ∑k∈Finset.range (n+1),orderRerootHilbert ρ hρ hρ1 (k:ℤ) (-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))=
      ((n:ℝ)+1)⁻¹ • (orderRerootHilbert ρ hρ hρ1 (-1) J-orderRerootHilbert ρ hρ hρ1 (n:ℤ) J):=by
  let P:=orderRerootHilbert ρ hρ hρ1
  congr 1
  change (∑k∈Finset.range (n+1),P (k:ℤ) (-(J-P (-1) J)))=P (-1) J-P (n:ℤ) J
  have E(k:ℕ):P (k:ℤ) (-(J-P (-1) J))= -(P ((k:ℤ)+1-1) J-P ((k:ℤ)-1) J):=by
    rw [map_neg,map_sub]
    unfold P
    rw [orderRerootHilbert_comp,add_sub_cancel_right]
    rfl
  simp_rw [E,Finset.sum_neg_distrib]
  have H:=Finset.sum_range_sub (fun k:ℕ=>P ((k:ℤ)-1) J) (n+1)
  push_cast at H
  simp only [add_sub_cancel_right,zero_sub] at H
  simp only [add_sub_cancel_right]
  rw [←neg_sub]
  congr 1

#print axioms orderRerootHilbert_comp
#print axioms orderRerootHilbert_zero
#print axioms ambientFlux_shiftedAverage
end
end ASEP1D
