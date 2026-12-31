import SteklovParametricBothSpan
import SteklovActualFrontierFinite
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000
def steklovGraphLength (f : ℝ→ℝ) (I : Set ℝ) : ℝ :=
  (Measure.hausdorffMeasure (X:=Plane) 1 (euclideanGraph f '' I)).toReal

theorem steklov_graph_length_nonneg (f : ℝ→ℝ) (I : Set ℝ) : 0≤steklovGraphLength f I := ENNReal.toReal_nonneg

theorem steklov_roof_graph_finite (K : DiameterAlignedBody) {I : Set ℝ} (hI : I⊆Icc 0 1) :
    Measure.hausdorffMeasure (X:=Plane) 1 (euclideanGraph K.roof '' I) < ∞ := by
  have H : euclideanGraph K.roof '' I⊆frontier K.carrier := by
    rintro _ ⟨x,hx,rfl⟩
    exact K.roof_mem_actual_frontier (hI hx)
  exact (measure_mono H).trans_lt K.actual_frontier_hausdorff_measure_finite

theorem steklov_graph_length_lip {a b B : ℝ} (hB : 0≤B) (hab : a≤b) {f : ℝ→ℝ}
    (hf : LipschitzOnWith B.toNNReal f (Icc a b)) :
    steklovGraphLength f (Icc a b) ≤ (1+B)*(b-a) := by
  have H:=(lipschitzOn_euclideanGraph hf).hausdorffMeasure_image_le (d:=(1:ℝ)) zero_le_one
  rw [ENNReal.rpow_one,hausdorffMeasure_real,Real.volume_Icc] at H
  have H' : Measure.hausdorffMeasure (X:=Plane) 1 (euclideanGraph f '' Icc a b)≤ENNReal.ofReal ((1+B)*(b-a)) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal,show (1+B).toNNReal=(1+B.toNNReal) by
      apply NNReal.eq;simp [Real.coe_toNNReal _ hB,Real.coe_toNNReal _ (by positivity : 0≤1+B)]]
    exact H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H').trans_eq (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr hab)))

theorem steklov_roof_trim_lip (K : DiameterAlignedBody) {e : ℝ} (he : 0<e) :
    LipschitzOnWith (2/e).toNNReal K.roof (Icc e (1-e)) := by
  obtain ⟨x,hx,hW,_,_,hL,_⟩ := K.width_trimmed_positive_and_lip e he
  have hB : K.width x≤2 := by
    have hRoof := K.y_mem_unit (K.roof_mem hx)
    have hFloor := K.y_mem_unit (K.floor_mem hx)
    simp only [planeCart_y] at hRoof hFloor
    unfold DiameterAlignedBody.width
    linarith [hRoof.2,hFloor.1]
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  exact (hL.dist_le_mul y hy z hz).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right hB he.le)) dist_nonneg)

theorem SteklovWindowMesh.good_graph_length (C : SteklovWindowMesh) (K : DiameterAlignedBody)
    {i : ℕ} (hi : i∈C.good K.roof) :
    steklovGraphLength K.roof (Icc (C.left i) (C.right i))≤(1+2*C.η)*C.rotatedLength K.roof i := by
  have hN:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hS:=C.shrunk i
  have hL:=C.grid_trim (show i+1≤C.m+2 by omega)
  have hR:=C.grid_trim (show i+2≤C.m+2 by omega)
  have hT : Icc (C.left i) (C.right i)⊆Icc C.e (1-C.e) := fun x hx=>
    ⟨hL.1.trans (hS.2 hx).1,(hS.2 hx).2.trans hR.2⟩
  have hl := hT ⟨le_rfl,hS.1.le⟩
  have hr := hT ⟨hS.1.le,le_rfl⟩
  have hL0 : 0≤C.left i := C.epos.le.trans hl.1
  have hR1 : C.right i≤1 := hr.2.trans (by linarith [C.epos])
  have hCont : ContinuousOn K.roof (Icc (C.left i) (C.right i)) :=
    ((steklov_roof_trim_lip K C.epos).mono hT).continuousOn
  obtain ⟨f,hPos,_,hLip,hEq,_⟩:=actual_roof_fragment_rotated_graph K hL0 hR1 hS.1 C.ηpos.le
    (C.ηsmall.trans (by norm_num)) hCont (fun x hx y hy hxy=>C.all_secants K.roof_concave hi (hS.2 hx) (hS.2 hy) hxy)
  let l:=actualGraphLongitudinal K.roof (C.centerSlope K.roof i) (C.left i)
  let r:=actualGraphLongitudinal K.roof (C.centerSlope K.roof i) (C.right i)
  have H:=steklov_graph_length_lip (by have:=C.ηpos;positivity) (sub_nonneg.mp hPos.le) hLip
  have hMeasure : steklovGraphLength K.roof (Icc (C.left i) (C.right i))=steklovGraphLength f (Icc l r) := by
    unfold steklovGraphLength
    rw [←hEq,(actualCollarFrame (C.centerSlope K.roof i)).isometry.hausdorffMeasure_image (Or.inl (by norm_num))]
  rw [hMeasure]
  exact H
#print axioms steklov_graph_length_lip
#print axioms SteklovWindowMesh.good_graph_length
end SharpSteklov
