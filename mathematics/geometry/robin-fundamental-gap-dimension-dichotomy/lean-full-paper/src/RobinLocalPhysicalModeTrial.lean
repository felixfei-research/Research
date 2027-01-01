import RobinCoreModePhysicalTrial
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def localPhysicalTrial (K:DiameterAlignedBody) (β l r:ℝ) (g:ℝ→ℝ) :=
  clampedModeTrial l r (physicalCoreFrequency K β) (physicalCoreMidline K) g
theorem local_physical_trial_value (K:DiameterAlignedBody) {β l r:ℝ} {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc l r,g x=0) {x y:ℝ} (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Icc (K.floor x) (K.roof x)) :
    localPhysicalTrial K β l r g (planeCart x y)=g x*sliceShiftMode (K.floor x) (K.roof x) β y := by
  by_cases hX:x∈Icc l r
  · have hp:planeCart x y∈K.carrier:=by
      have H:=K.verticalSection_eq_Icc (Ioo_subset_Icc_self hx)
      change y∈K.verticalSection x
      rw [H];exact hy
    have hY:|y|≤1:=by
      have H:=aligned_vertical_abs_le_thickness K hp
      rw [planeCart_y] at H
      exact H.trans (aligned_thickness_le_one K)
    unfold localPhysicalTrial
    rw [clamped_mode_eval hX (abs_le.mp hY),core_physical_frequency_formula K β hx]
    unfold physicalCoreMidline sliceShiftMode sliceCenter sliceCosMode;rw [add_comm (K.floor x) (K.roof x)]
  · simp [localPhysicalTrial,clampedModeTrial,planeCart_x,hSupp _ hX]
theorem local_physical_trial_lipschitz (K:DiameterAlignedBody) {β l r:ℝ} (hβ:0<β)
    (hl:0<l) (hr:r<1) (hlr:l≤r) (hW:∀ x∈Icc l r,1/2≤physicalCoreWidth K x)
    {g:ℝ→ℝ} {Lg:NNReal} (hg:LipschitzWith Lg g) {G:ℝ} (hG:0≤G) (hgb:∀ x,|g x|≤G) :
    ∃ L:NNReal,LipschitzWith L (localPhysicalTrial K β l r g) := by
  let e:=alignedThickness K
  have he:0<e:=(aligned_thickness_spec K).2.1
  let δ:=min l (1-r)
  have hδ:0<δ:=lt_min hl (by linarith)
  let C:=e/δ
  have hC:0≤C:=div_nonneg he.le hδ.le
  have hI:Icc l r⊆Icc δ (1-δ):=fun x hx=>⟨(min_le_left _ _).trans hx.1,by have H:=min_le_right l (1-r);dsimp [δ];linarith [hx.2]⟩
  have hLip:=aligned_roof_floor_trim_lip K hδ
  have hR:LipschitzOnWith C.toNNReal K.roof (Icc l r):=hLip.1.mono hI
  have hF:LipschitzOnWith C.toNNReal K.floor (Icc l r):=hLip.2.mono hI
  have hMid:LipschitzOnWith ((C+C)/2).toNNReal (physicalCoreMidline K) (Icc l r):=by
    apply real_lip_div_const (add_nonneg hC hC) _ (by norm_num)
    rw [Real.toNNReal_add hC hC]
    exact hR.add hF
  have hWidth:LipschitzOnWith ((C+C)/e).toNNReal (physicalCoreWidth K) (Icc l r):=by
    apply real_lip_div_const (add_nonneg hC hC) _ he
    rw [Real.toNNReal_add hC hC]
    exact hR.sub hF
  have hFreq:LipschitzOnWith (((8*π)*((C+C)/e))/e).toNNReal (physicalCoreFrequency K β) (Icc l r):=by
    apply real_lip_div_const (by positivity) _ he
    rw [Real.toNNReal_mul (by positivity : 0≤8*π)]
    exact (moving_frequency_lipschitz (mul_pos hβ he)).comp hWidth (fun x hx=>hW x hx)
  have hKb (x:ℝ) (hx:x∈Icc l r):|physicalCoreFrequency K β x|≤2*π/e:=by
    have H:=moving_frequency_abs (mul_pos hβ he) (hW x hx)
    unfold physicalCoreFrequency
    rw [abs_div,abs_of_pos he,abs_of_nonneg H.1]
    exact div_le_div_of_nonneg_right H.2 he.le
  have hCb (x:ℝ) (hx:x∈Icc l r):|physicalCoreMidline K x|≤e:=by
    have hx':x∈Icc (0:ℝ) 1:=⟨hl.le.trans hx.1,hx.2.trans hr.le⟩
    have hR:=aligned_vertical_abs_le_thickness K (K.roof_mem hx')
    have hF:=aligned_vertical_abs_le_thickness K (K.floor_mem hx')
    rw [planeCart_y] at hR hF
    unfold physicalCoreMidline
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ))]
    exact (div_le_iff₀ (by norm_num : 0<(2:ℝ))).mpr ((abs_add_le _ _).trans (by linarith))
  exact clamped_mode_trial_lipschitz hlr hFreq hMid hg (show 0≤2*π/e by positivity) he.le hG hKb hCb hgb
theorem local_physical_trial_H1 (K:DiameterAlignedBody) {β l r:ℝ} (hβ:0<β)
    (hl:0<l) (hr:r<1) (hlr:l≤r) (hW:∀ x∈Icc l r,1/2≤physicalCoreWidth K x)
    {g:ℝ→ℝ} {Lg:NNReal} (hg:LipschitzWith Lg g) {G:ℝ} (hG:0≤G) (hgb:∀ x,|g x|≤G) :
    ∃ v:H1 (alignedRobinRegion K),
      (H1Mass (alignedRobinRegion K) v:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] localPhysicalTrial K β l r g ∧
      (H1Trace (alignedRobinCentered K) v:Point 2→ℝ)=ᵐ[surfaceMeasure (alignedRobinCentered K)] localPhysicalTrial K β l r g ∧
      ∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i v.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
        fun z=>lineDeriv ℝ (localPhysicalTrial K β l r g) z (EuclideanSpace.single i 1) := by
  obtain ⟨L,hL⟩:=local_physical_trial_lipschitz K hβ hl hr hlr hW hg hG hgb
  obtain ⟨v,hMass,hPart⟩:=lipschitz_physical_H1 (alignedRobinRegion K) hL
  exact ⟨v,hMass,lipschitz_physical_trace (alignedRobinCentered K) hL v hMass,hPart⟩
#print axioms local_physical_trial_value
#print axioms local_physical_trial_lipschitz
#print axioms local_physical_trial_H1
end RobinFull
