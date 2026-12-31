import SteklovGraphLengthBounds
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_roof_length_split_le (K : DiameterAlignedBody)
    {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hc : c≤1) :
    steklovGraphLength K.roof (Icc a c)≤
      steklovGraphLength K.roof (Icc a b)+steklovGraphLength K.roof (Icc b c) := by
  unfold steklovGraphLength
  have hF1:=(steklov_roof_graph_finite K (Icc_subset_Icc ha (hbc.trans hc))).ne
  have hF2:=(steklov_roof_graph_finite K (Icc_subset_Icc (ha.trans hab) hc)).ne
  rw [←ENNReal.toReal_add hF1 hF2]
  apply ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.mpr hF1,lt_top_iff_ne_top.mpr hF2⟩).ne
  rw [←Icc_union_Icc_eq_Icc hab hbc,image_union]
  exact measure_union_le _ _

theorem steklov_roof_length_singleton (K : DiameterAlignedBody) (x : ℝ) :
    steklovGraphLength K.roof (Icc x x)=0 := by
  letI:=Measure.noAtoms_hausdorff Plane one_pos
  unfold steklovGraphLength
  rw [Icc_self,image_singleton,measure_singleton,ENNReal.toReal_zero]

namespace SteklovWindowMesh
theorem grid_unit (C : SteklovWindowMesh) {i : ℕ} (hi : i≤C.m+2) :
    C.grid i∈Icc (0:ℝ) 1 := by
  have H:=C.grid_trim hi
  exact ⟨C.epos.le.trans H.1,H.2.trans (by linarith [C.epos])⟩

theorem grid_zero (C : SteklovWindowMesh) : C.grid 0=C.e:=by simp [grid,collarGridPoint]
theorem grid_last (C : SteklovWindowMesh) : C.grid (C.m+2)=1-C.e := by
  unfold grid collarGridPoint
  push_cast
  field_simp
  <;> ring

theorem grid_cell_width (C : SteklovWindowMesh) (i : ℕ) :
    C.grid (i+1)-C.grid i=C.step := by
  simp only [grid,collarGridPoint,Nat.cast_add,Nat.cast_one,step]
  ring

theorem length_partition (C : SteklovWindowMesh) (K : DiameterAlignedBody) (j k : ℕ)
    (hj : j+k≤C.m+2) :
    steklovGraphLength K.roof (Icc (C.grid j) (C.grid (j+k)))≤
      ∑ i∈Finset.range k,steklovGraphLength K.roof (Icc (C.grid (j+i)) (C.grid (j+i+1))) := by
  induction k with
  | zero => rw [Nat.add_zero,steklov_roof_length_singleton,Finset.sum_range_zero]
  | succ k ih =>
    have h1:=ih (by omega)
    have H := steklov_roof_length_split_le K (C.grid_unit (show j≤C.m+2 by omega)).1
      (C.grid_strict.monotone (show j≤j+k by omega))
      (C.grid_strict.monotone (show j+k≤j+k+1 by omega))
      (C.grid_unit (show j+k+1≤C.m+2 by omega)).2
    rw [Finset.sum_range_succ]
    exact H.trans (add_le_add_right h1 _)

theorem cell_lip (C : SteklovWindowMesh) (K : DiameterAlignedBody) {i : ℕ} (hi : i+1≤C.m+2) :
    steklovGraphLength K.roof (Icc (C.grid i) (C.grid (i+1)))≤(1+2/C.e)*C.step := by
  have hL:=C.grid_trim (show i≤C.m+2 by omega)
  have hR:=C.grid_trim hi
  have hSub : Icc (C.grid i) (C.grid (i+1))⊆Icc C.e (1-C.e):=Icc_subset_Icc hL.1 hR.2
  have H:=steklov_graph_length_lip (div_nonneg (by norm_num : (0:ℝ)≤2) C.epos.le)
    (C.grid_strict.monotone (show i ≤ i+1 by omega)) ((steklov_roof_trim_lip K C.epos).mono hSub)
  rwa [C.grid_cell_width] at H

theorem good_cell_length (C : SteklovWindowMesh) (K : DiameterAlignedBody) {i : ℕ} (hi : i∈C.good K.roof) :
    steklovGraphLength K.roof (Icc (C.grid (i+1)) (C.grid (i+2)))≤
      (1+2*C.η)*C.rotatedLength K.roof i+2*(1+2/C.e)*C.trim*C.step := by
  have hN:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  let l:=C.grid (i+1)
  let r:=C.grid (i+2)
  let p:=C.left i
  let q:=C.right i
  have hS:=C.shrunk i
  have hlp : l≤p := by change l≤l+C.trim*C.step;linarith [mul_pos C.trimpos C.step_pos]
  have hqr : q≤r := by change r-C.trim*C.step≤r;linarith [mul_pos C.trimpos C.step_pos]
  have hpq : p≤q := hS.1.le
  have hL0 := (C.grid_unit (show i+1≤C.m+2 by omega)).1
  have hR1 := (C.grid_unit (show i+2≤C.m+2 by omega)).2
  have hLT := C.grid_trim (show i+1≤C.m+2 by omega)
  have hRT := C.grid_trim (show i+2≤C.m+2 by omega)
  have H1:=steklov_roof_length_split_le K hL0 hlp (hpq.trans hqr) hR1
  have H2:=steklov_roof_length_split_le K (hL0.trans hlp) hpq hqr hR1
  have H3:=steklov_graph_length_lip (div_nonneg (by norm_num : (0:ℝ)≤2) C.epos.le) hlp
    ((steklov_roof_trim_lip K C.epos).mono (Icc_subset_Icc hLT.1 ((hpq.trans hqr).trans hRT.2)))
  have H4:=steklov_graph_length_lip (div_nonneg (by norm_num : (0:ℝ)≤2) C.epos.le) hqr
    ((steklov_roof_trim_lip K C.epos).mono (Icc_subset_Icc (hLT.1.trans (hlp.trans hpq)) hRT.2))
  have H5:=C.good_graph_length K hi
  change _≤steklovGraphLength K.roof (Icc l p)+steklovGraphLength K.roof (Icc p r) at H1
  change _≤steklovGraphLength K.roof (Icc p q)+steklovGraphLength K.roof (Icc q r) at H2
  have e1 : p-l=C.trim*C.step:=by unfold p left l;ring
  have e2 : r-q=C.trim*C.step:=by unfold q right r;ring
  rw [e1] at H3
  rw [e2] at H4
  nlinarith only [H1,H2,H3,H4,H5]

#print axioms SteklovWindowMesh.length_partition
#print axioms SteklovWindowMesh.good_cell_length
end SteklovWindowMesh
end SharpSteklov
