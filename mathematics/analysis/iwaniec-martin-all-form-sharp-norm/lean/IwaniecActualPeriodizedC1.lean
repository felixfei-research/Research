import IwaniecActualEuclideanPeriodization

/-! Literal C¹ periodization of a compactly supported Euclidean
primitive and its coordinate jets. The derivative is obtained from
the original chart, including the periodic seam where the primitive
and jet vanish on a collar. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

structure ActualEuclideanC1Test (d U : Type*) [Fintype d] [DecidableEq d]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  value : C(d→ℝ,U)
  jet : d→C(d→ℝ,U)
  derivative : ∀ x j,HasDerivAt (fun s : ℝ=>value
    (x+s • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))) (jet j x) 0

theorem actual_euclidean_periodization_derivative (F : ActualEuclideanC1Test d U) (c : ℝ) (hc : c<1/2)
    (hV : ActualCubeSupport c F.value) (hJ : ∀ j,ActualCubeSupport c (F.jet j))
    (x : d→ℝ) (j : d) :
    HasDerivAt (fun s : ℝ=>actualPeriodize F.value (actualTorusFold
      (x+s • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
      (actualPeriodize (F.jet j) (actualTorusFold x)) 0 := by
  let y := actualTorusRep (actualTorusFold x)
  let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
  have hyFold : actualTorusFold y=actualTorusFold x := actual_torus_rep_fold _
  have hy (k : d) : y k∈Ico (-1/2:ℝ) (1/2) := actual_circle_rep_bounds _
  have he (s : ℝ) (k : d) : (y+s • e) k=if k=j then y k+s else y k := by
    by_cases h : k=j
    · subst k; simp [e]
    · simp [e,Pi.single_eq_of_ne h,h]
  have hEq : (fun s : ℝ=>actualPeriodize F.value (actualTorusFold (x+s • e)))=
      (fun s : ℝ=>actualPeriodize F.value (actualTorusFold (y+s • e))) := by
    funext s
    rw [actualTorusFold_add,actualTorusFold_add,hyFold]
  change HasDerivAt (fun s : ℝ=>actualPeriodize F.value (actualTorusFold (x+s • e))) (F.jet j y) 0
  rw [hEq]
  by_cases hEnd : y j= -1/2
  · have hz : F.jet j y=0 := hJ j y ⟨j,by rw [hEnd,abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0)]; linarith⟩
    rw [hz]
    apply (hasDerivAt_const (x:=(0:ℝ)) (c:=(0:U))).congr_of_eventuallyEq
    have hT : Tendsto (fun s : ℝ=>|s|) (𝓝 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs : Continuous (fun s : ℝ=>|s|)).tendsto (0:ℝ)
    have hδ : 0<min (1/4:ℝ) (1/2-c) := lt_min (by norm_num) (by linarith)
    filter_upwards [hT.eventually (Iio_mem_nhds hδ)] with s hs
    have hb := abs_lt.mp (hs.trans_le (min_le_left _ _))
    have hbc := abs_lt.mp (hs.trans_le (min_le_right _ _))
    by_cases hs0 : 0≤s
    · have hrep (k : d) : (y+s • e) k∈Ico (-1/2:ℝ) (1/2) := by
        rw [he]
        by_cases hk : k=j
        · subst k; rw [if_pos rfl,hEnd]; exact ⟨by linarith,by linarith only [hb.2]⟩
        · rw [if_neg hk]; exact hy k
      unfold actualPeriodize
      rw [actual_torus_fold_rep _ hrep]
      apply hV
      refine ⟨j,?_⟩
      rw [he,if_pos rfl,hEnd,abs_of_nonpos (by linarith only [hb.2])]
      linarith only [hbc.2]
    · let v := Function.update (y+s • e) j (y j+s+1)
      have hF : actualTorusFold v=actualTorusFold (y+s • e) := by
        funext k
        by_cases hk : k=j
        · subst k
          change ((v j:ℝ):UnitAddCircle)=(((y+s • e) j:ℝ):UnitAddCircle)
          rw [show v j=y j+s+1 by simp [v],he,if_pos rfl,AddCircle.coe_add_period]
        · change ((v k:ℝ):UnitAddCircle)=(((y+s • e) k:ℝ):UnitAddCircle)
          rw [show v k=(y+s • e) k by simp [v,Function.update_of_ne hk]]
      have hv (k : d) : v k∈Ico (-1/2:ℝ) (1/2) := by
        by_cases hk : k=j
        · subst k
          rw [show v j=y j+s+1 by simp [v],hEnd]
          exact ⟨by linarith only [hb.1],by linarith only [lt_of_not_ge hs0]⟩
        · rw [show v k=(y+s • e) k by simp [v,Function.update_of_ne hk],he,if_neg hk]
          exact hy k
      unfold actualPeriodize
      rw [←hF,actual_torus_fold_rep _ hv]
      apply hV
      refine ⟨j,?_⟩
      rw [show v j=y j+s+1 by simp [v],hEnd,abs_of_nonneg (by linarith only [hb.1])]
      linarith only [hbc.1]
  · have hy0 : y j∈Ioo (-1/2:ℝ) (1/2) :=
      ⟨lt_of_le_of_ne (hy j).1 (Ne.symm hEnd),(hy j).2⟩
    have hN : ∀ᶠ s : ℝ in 𝓝 0,y j+s∈Ioo (-1/2:ℝ) (1/2) := by
      exact ((continuous_const.add continuous_id).tendsto (0:ℝ)).eventually
        (Ioo_mem_nhds (by simpa using hy0.1) (by simpa using hy0.2))
    apply (F.derivative y j).congr_of_eventuallyEq
    filter_upwards [hN] with s hs
    have hRep (k : d) : (y+s • e) k∈Ico (-1/2:ℝ) (1/2) := by
      rw [he]
      by_cases hk : k=j
      · subst k; rw [if_pos rfl]; exact ⟨hs.1.le,hs.2⟩
      · rw [if_neg hk]; exact hy k
    unfold actualPeriodize
    rw [actual_torus_fold_rep _ hRep]

def actualPeriodizedC1 (F : ActualEuclideanC1Test d U) (c : ℝ) (hc : c<1/2)
    (hV : ActualCubeSupport c F.value) (hJ : ∀ j,ActualCubeSupport c (F.jet j)) :
    ActualTorusC1Test d U where
  value := ⟨actualPeriodize F.value,actual_periodize_continuous _ c hc hV F.value.continuous⟩
  jet j := ⟨actualPeriodize (F.jet j),actual_periodize_continuous _ c hc (hJ j) (F.jet j).continuous⟩
  derivative x j := actual_euclidean_periodization_derivative F c hc hV hJ x j

#print axioms IwaniecMartin.actual_euclidean_periodization_derivative
#print axioms IwaniecMartin.actualPeriodizedC1
end IwaniecMartin
