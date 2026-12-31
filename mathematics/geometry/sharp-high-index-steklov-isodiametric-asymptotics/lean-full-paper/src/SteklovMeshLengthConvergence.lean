import SteklovRoofHausdorff
import SteklovRoofLengthBudget
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
namespace SteklovWindowMesh
set_option maxHeartbeats 3000000

def widen (C : SteklovWindowMesh) (h : C.η≤1/8) : SteklovWindowMesh :=
  ⟨C.e,2*C.η,C.trim,C.m,C.epos,C.esmall,by have:=C.ηpos;positivity,by linarith,C.trimpos,C.trimsmall⟩

theorem grid_interior (C : SteklovWindowMesh) {i : ℕ} (hi : i≤C.m+2) :
    C.grid i∈Ioo (0:ℝ) 1 := by
  have H:=C.grid_trim hi
  exact ⟨C.epos.trans_le H.1,H.2.trans_lt (by linarith [C.epos])⟩

theorem shrunk_interior (C : SteklovWindowMesh) {i : ℕ} (hi : i<C.m) :
    C.left i∈Ioo (0:ℝ) 1 ∧ C.right i∈Ioo (0:ℝ) 1 := by
  have H:=C.shrunk i
  have hL:=C.grid_interior (show i+1≤C.m+2 by omega)
  have hR:=C.grid_interior (show i+2≤C.m+2 by omega)
  have H1:=H.2 ⟨le_rfl,H.1.le⟩
  have H2:=H.2 ⟨H.1.le,le_rfl⟩
  exact ⟨⟨hL.1.trans_le H1.1,H1.2.trans_lt hR.2⟩,⟨hL.1.trans_le H2.1,H2.2.trans_lt hR.2⟩⟩

theorem slope_tendsto (C : SteklovWindowMesh) (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    {i : ℕ} (hi : i+1≤C.m+2) :
    Tendsto (fun n=>collarGridSlope (K n).roof C.e C.m i) atTop (𝓝 (collarGridSlope L.roof C.e C.m i)) := by
  have HA:=steklov_roof_hausdorff_tendsto K L hD (C.grid_interior (show i≤C.m+2 by omega))
  have HB:=steklov_roof_hausdorff_tendsto K L hD (C.grid_interior hi)
  exact (HB.sub HA).div_const _

theorem spread_tendsto (C : SteklovWindowMesh) (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    {i : ℕ} (hi : i<C.m) :
    Tendsto (fun n=>collarGridSpread (K n).roof C.e C.m i) atTop (𝓝 (collarGridSpread L.roof C.e C.m i)) :=
  (C.slope_tendsto K L hD (show i+1≤C.m+2 by omega)).sub
    (C.slope_tendsto K L hD (show i+2+1≤C.m+2 by omega))

theorem rotatedLength_tendsto (C : SteklovWindowMesh) (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0))
    {i : ℕ} (hi : i<C.m) :
    Tendsto (fun n=>C.rotatedLength (K n).roof i) atTop (𝓝 (C.rotatedLength L.roof i)) := by
  have hS := C.slope_tendsto K L hD (show i+1+1≤C.m+2 by omega)
  have hL:=steklov_roof_hausdorff_tendsto K L hD (C.shrunk_interior hi).1
  have hR:=steklov_roof_hausdorff_tendsto K L hD (C.shrunk_interior hi).2
  have hDen : Tendsto (fun n=>Real.sqrt (1+(C.centerSlope (K n).roof i)^2)) atTop
      (𝓝 (Real.sqrt (1+(C.centerSlope L.roof i)^2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add (hS.pow 2))
  have hNe : Real.sqrt (1+(C.centerSlope L.roof i)^2)≠0:=ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  change Tendsto (fun n=>(C.right i+C.centerSlope (K n).roof i*(K n).roof (C.right i))/Real.sqrt (1+(C.centerSlope (K n).roof i)^2)-
     (C.left i+C.centerSlope (K n).roof i*(K n).roof (C.left i))/Real.sqrt (1+(C.centerSlope (K n).roof i)^2)) atTop _
  exact ((tendsto_const_nhds.add (hS.mul hR)).div hDen hNe).sub ((tendsto_const_nhds.add (hS.mul hL)).div hDen hNe)

theorem good_eventually_in_widen (C : SteklovWindowMesh) (h : C.η≤1/8)
    (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,C.good L.roof⊆(C.widen h).good (K n).roof := by
  classical
  have H (i : ℕ) (hi : i∈C.good L.roof) : ∀ᶠ n in atTop,i∈(C.widen h).good (K n).roof := by
    have hI:=Finset.mem_filter.mp hi
    have hi':=Finset.mem_range.mp hI.1
    have ht := C.spread_tendsto K L hD hi'
    have hS : collarGridSpread L.roof C.e C.m i<2*C.η := (le_of_not_gt hI.2).trans_lt (by linarith [C.ηpos])
    filter_upwards [(tendsto_order.1 ht).2 _ hS] with n hn
    exact Finset.mem_filter.mpr ⟨hI.1,not_lt_of_ge hn.le⟩
  change ∀ᶠ n in atTop,∀ i∈C.good L.roof,i∈(C.widen h).good (K n).roof
  rw [Filter.eventually_all_finset]
  exact H

theorem length_eventual_lower (C : SteklovWindowMesh) (h : C.η≤1/8)
    (K : ℕ→DiameterAlignedBody) (L : DiameterAlignedBody)
    (hD : Tendsto (fun n=>hausdorffDist (K n).carrier L.carrier) atTop (𝓝 0)) {A : ℝ}
    (hA : A<C.length L+C.length L.actualMirroredBody) :
    ∀ᶠ n in atTop,A<(C.widen h).length (K n)+(C.widen h).length (K n).actualMirroredBody := by
  classical
  have hDM:=steklov_mirrored_hausdorff_tendsto K L hD
  have H1 : Tendsto (fun n=>∑ i∈C.good L.roof,C.rotatedLength (K n).roof i) atTop (𝓝 (C.length L)) :=
    tendsto_finset_sum _ (fun i hi=>C.rotatedLength_tendsto K L hD (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
  have H2 : Tendsto (fun n=>∑ i∈C.good L.actualMirroredBody.roof,C.rotatedLength (K n).actualMirroredBody.roof i) atTop
      (𝓝 (C.length L.actualMirroredBody)) :=
    tendsto_finset_sum _ (fun i hi=>C.rotatedLength_tendsto (fun n=>(K n).actualMirroredBody) L.actualMirroredBody hDM
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
  filter_upwards [(tendsto_order.1 (H1.add H2)).1 _ hA,C.good_eventually_in_widen h K L hD,
    C.good_eventually_in_widen h (fun n=>(K n).actualMirroredBody) L.actualMirroredBody hDM] with n hn hU hL
  have HU := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>(C.widen h).rotatedLength (K n).roof i) hU
    (fun i hi _=>(C.widen h).rotatedLength_nonneg (K n) hi)
  have HL := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>(C.widen h).rotatedLength (K n).actualMirroredBody.roof i) hL
    (fun i hi _=>(C.widen h).rotatedLength_nonneg (K n).actualMirroredBody hi)
  exact hn.trans_le (add_le_add HU HL)
#print axioms SteklovWindowMesh.length_eventual_lower
end SteklovWindowMesh
end SharpSteklov
