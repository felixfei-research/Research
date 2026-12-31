import SteklovRoofLengthPartition
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace SharpSteklov
namespace SteklovWindowMesh
set_option maxHeartbeats 3000000

def length (C : SteklovWindowMesh) (K : DiameterAlignedBody) : ℝ :=
  ∑ i∈C.good K.roof,C.rotatedLength K.roof i

theorem rotatedLength_nonneg (C : SteklovWindowMesh) (K : DiameterAlignedBody) {i : ℕ} (hi : i∈C.good K.roof) :
    0≤C.rotatedLength K.roof i := by
  have H:=C.shrunk i
  have H' := (actual_rotated_boundary_secant_controls C.ηpos.le (C.ηsmall.trans (by norm_num)) H.1
    (C.all_secants K.roof_concave hi (H.2 ⟨le_rfl,H.1.le⟩) (H.2 ⟨H.1.le,le_rfl⟩) H.1)).1
  change _≤C.rotatedLength K.roof i at H'
  exact (mul_nonneg (mul_nonneg (by linarith [C.ηsmall]) (Real.sqrt_nonneg _)) (sub_nonneg.mpr H.1.le)).trans H'

theorem length_nonneg (C : SteklovWindowMesh) (K : DiameterAlignedBody) : 0≤C.length K :=
  Finset.sum_nonneg (fun i hi=>C.rotatedLength_nonneg K hi)

theorem trimmed_length_budget (C : SteklovWindowMesh) (K : DiameterAlignedBody) :
    steklovGraphLength K.roof (Icc C.e (1-C.e))≤
      (1+2*C.η)*C.length K+(1+2/C.e)*C.step*(2+8/(C.e*C.η)+2*C.trim*(C.m:ℝ)) := by
  classical
  let B:=1+2/C.e
  have hB : 0≤B:=by dsimp [B];have:=C.epos;positivity
  let Good:=C.good K.roof
  let Bad:=(Finset.range C.m).filter fun i=>C.η<collarGridSpread K.roof C.e C.m i
  have hBad : (Bad.card:ℝ)≤8/(C.e*C.η) := by
    have H:= (K.actual_boundary_both_bad_windows_uniform C.epos C.esmall (η:=C.η) C.m).1
    have hη:=C.ηpos
    have hE:=C.epos
    apply (le_div_iff₀ (mul_pos hE hη)).2
    have Q := (le_div_iff₀ hE).mp H
    nlinarith only [Q]
  have hPart : Bad.card+Good.card=C.m := by
    simpa only [Bad,Good,good,Finset.card_range] using
      Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.range C.m)
        (fun i=>C.η<collarGridSpread K.roof C.e C.m i)
  have hCardG : (Good.card:ℝ)≤C.m := by exact_mod_cast (show Good.card≤C.m by omega)
  have hCG : (∑ i∈Good,steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2))))≤
      (1+2*C.η)*C.length K+(Good.card:ℝ)*(2*B*C.trim*C.step) := by
    have H:=Finset.sum_le_sum (s:=Good) (fun i hi=>C.good_cell_length K hi)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at H
    exact H
  have hCB : (∑ i∈Bad,steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2))))≤
      (Bad.card:ℝ)*(B*C.step) := by
    have H:=Finset.sum_le_sum (s:=Bad) (fun i hi=>C.cell_lip K (i:=i+1)
      (show i+1+1≤C.m+2 by have:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1;omega))
    rwa [Finset.sum_const,nsmul_eq_mul] at H
  have hWhole := C.length_partition K 1 C.m (by omega)
  have hFirst:=C.cell_lip K (i:=0) (by omega)
  have hLast:=C.cell_lip K (i:=C.m+1) (by omega)
  have H1:=steklov_roof_length_split_le K (C.grid_unit (show 0≤C.m+2 by omega)).1
    (C.grid_strict.monotone (show 0≤1 by omega))
    (C.grid_strict.monotone (show 1≤C.m+2 by omega))
    (C.grid_unit (show C.m+2≤C.m+2 by omega)).2
  have H2:=steklov_roof_length_split_le K (C.grid_unit (show 1≤C.m+2 by omega)).1
    (C.grid_strict.monotone (show 1≤C.m+1 by omega))
    (C.grid_strict.monotone (show C.m+1≤C.m+2 by omega))
    (C.grid_unit (show C.m+2≤C.m+2 by omega)).2
  have hSum : (∑ i∈Finset.range C.m,steklovGraphLength K.roof (Icc (C.grid (1+i)) (C.grid (1+i+1))))=
      (∑ i∈Bad,steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2))))+
      (∑ i∈Good,steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2)))) := by
    have H:=Finset.sum_filter_add_sum_filter_not (s:=Finset.range C.m)
      (p:=fun i=>C.η<collarGridSpread K.roof C.e C.m i)
      (f:=fun i=>steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2))))
    calc
      _ = ∑ i∈Finset.range C.m,steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2))) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show 1+i=i+1 by omega,show i+1+1=i+2 by omega]
      _ = _ := H.symm
  rw [hSum,show 1+C.m=C.m+1 by omega] at hWhole
  rw [C.grid_zero,C.grid_last] at H1
  rw [C.grid_last] at H2
  have hBG := mul_le_mul_of_nonneg_right hCardG (by have:=C.trimpos;have:=C.step_pos;positivity : 0≤2*B*C.trim*C.step)
  have hBB := mul_le_mul_of_nonneg_right hBad (mul_nonneg hB C.step_pos.le)
  -- normalize grid_last and grid_zero on the component estimates
  rw [C.grid_zero,Nat.zero_add] at hFirst
  rw [show C.m+1+1=C.m+2 by omega,C.grid_last] at hLast
  change _≤_+B*C.step*_
  change _≤B*C.step at hFirst hLast
  nlinarith only [H1,H2,hWhole,hFirst,hLast,hCG,hCB,hBG,hBB]
#print axioms SteklovWindowMesh.trimmed_length_budget
end SteklovWindowMesh
end SharpSteklov
