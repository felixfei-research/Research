import IwaniecActualMollifierAverageRep

/-! Smooth primitive translation bounds used by the constrained
projection: actual coordinate mean-value estimates in the lifted
periodic charts give Haar L² translation estimates, and finite
coordinate telescoping gives the bound on every small cube. -/
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

theorem actual_periodic_coordinate_path_derivative (φ : ActualTorusC1Test d U)
    (x : d→ℝ) (j : d) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>φ.value (actualTorusFold
      (x+s • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
      (φ.jet j (actualTorusFold (x+t • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)))) t := by
  let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
  have h := φ.derivative (x+t • e) j
  have h' : HasDerivAt (fun s : ℝ=>φ.value (actualTorusFold (x+t • e+s • e)))
      (φ.jet j (actualTorusFold (x+t • e))) (t-t) := by simpa [e] using h
  have hh := h'.comp_sub_const t t
  convert hh using 1
  funext s
  change φ.value (actualTorusFold (x+s • e))=
    φ.value (actualTorusFold (x+t • e+(s-t) • e))
  congr 1
  rw [sub_smul]
  abel

theorem actual_periodic_coordinate_value_bound (φ : ActualTorusC1Test d U)
    (j : d) (q : ActualTorus d) (t : ℝ) :
    ‖φ.value (q+actualCoordinateShift j t)-φ.value q‖≤‖φ.jet j‖*|t| := by
  obtain ⟨x,rfl⟩ := actualTorusFold_surjective q
  let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
  let f (s : ℝ) := φ.value (actualTorusFold (x+s • e))
  let f' (s : ℝ) := φ.jet j (actualTorusFold (x+s • e))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Set.univ) (f:=f) (f':=f') (x:=0) (y:=t)
    (fun s _=>(actual_periodic_coordinate_path_derivative φ x j s).hasDerivWithinAt)
    (fun s _=>ContinuousMap.norm_coe_le_norm _ _) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hz : actualTorusFold (0:d→ℝ)=0 := by
    funext j
    simp [actualTorusFold]
  simpa [f,actualCoordinateShift,e,actualTorusFold_add,Real.norm_eq_abs,hz] using h

theorem actual_periodic_test_coordinate_L2_bound (φ : ActualTorusC1Test d U) (j : d) (t : ℝ) :
    ‖actualTorusShift (actualCoordinateShift j t) (actualWeakTestValue φ)-actualWeakTestValue φ‖≤
      ‖φ.jet j‖*|t| := by
  let u := actualWeakTestValue φ
  have hu : (u:ActualTorus d→U)=ᵐ[μ] φ.value := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ _
  have hy := hu.comp_tendsto (actualTorusTranslation_preserving (actualCoordinateShift j t)).quasiMeasurePreserving.tendsto_ae
  have hb : ∀ᵐ q ∂μ,‖(actualTorusShift (actualCoordinateShift j t) u-u) q‖≤‖φ.jet j‖*|t| := by
    filter_upwards [hu,hy,actualTorusShift_rep (actualCoordinateShift j t) u,
      Lp.coeFn_sub (actualTorusShift (actualCoordinateShift j t) u) u] with q hx hx' hs hsub
    rw [hsub]
    change ‖actualTorusShift (actualCoordinateShift j t) u q-u q‖≤_
    change u (q+actualCoordinateShift j t)=φ.value (q+actualCoordinateShift j t) at hx'
    rw [hs,hx,hx']
    exact actual_periodic_coordinate_value_bound φ j q t
  have hn := Lp.norm_le_of_ae_bound (by positivity : 0≤‖φ.jet j‖*|t|) hb
  simpa [u,measureUnivNNReal] using hn

theorem actual_torus_fold_finset_sum {ι : Type*} (s : Finset ι) (v : ι→d→ℝ) :
    actualTorusFold (∑ i∈s,v i)=∑ i∈s,actualTorusFold (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext j
    simp [actualTorusFold]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha,actualTorusFold_add,ih]

theorem actual_coordinate_fold_decompose (x : d→ℝ) :
    actualTorusFold x=∑ j,actualCoordinateShift j (x j) := by
  unfold actualCoordinateShift
  rw [←actual_torus_fold_finset_sum]
  congr 1
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

theorem actual_sum_shift_norm_bound {ι : Type*} (s : Finset ι) (y : ι→ActualTorus d) (v : H2 μ U) :
    ‖actualTorusShift (∑ i∈s,y i) v-v‖≤∑ i∈s,‖actualTorusShift (y i) v-v‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [actualTorusShift_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,←actualTorusShift_add,Finset.sum_insert ha]
    calc
      _ = ‖(actualTorusShift (y a) (actualTorusShift (∑ i∈s,y i) v)-actualTorusShift (y a) v)+
        (actualTorusShift (y a) v-v)‖ := by congr 1; abel
      _ ≤ ‖actualTorusShift (y a) (actualTorusShift (∑ i∈s,y i) v)-actualTorusShift (y a) v‖+
          ‖actualTorusShift (y a) v-v‖ := norm_add_le _ _
      _ = ‖actualTorusShift (∑ i∈s,y i) v-v‖+‖actualTorusShift (y a) v-v‖ := by
        rw [←map_sub,LinearIsometryEquiv.norm_map]
      _ ≤ _ := by linarith only [ih]

theorem actual_periodic_test_general_L2_bound (φ : ActualTorusC1Test d U) (x : d→ℝ) :
    ‖actualTorusShift (actualTorusFold x) (actualWeakTestValue φ)-actualWeakTestValue φ‖≤
      ∑ j,‖φ.jet j‖*|x j| := by
  rw [actual_coordinate_fold_decompose]
  exact (actual_sum_shift_norm_bound Finset.univ (fun j=>actualCoordinateShift j (x j))
    (actualWeakTestValue φ)).trans (Finset.sum_le_sum fun j _=>actual_periodic_test_coordinate_L2_bound φ j (x j))

theorem actual_periodic_test_supported_shift_bound (φ : ActualTorusC1Test d U)
    (x : d→ℝ) (t : ℝ) (hx : ∀ j,|x j|≤t) :
    ‖actualTorusShift (actualTorusFold x) (actualWeakTestValue φ)-actualWeakTestValue φ‖≤
      (∑ j,‖φ.jet j‖)*t := by
  apply (actual_periodic_test_general_L2_bound φ x).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _))

#print axioms IwaniecMartin.actual_periodic_coordinate_path_derivative
#print axioms IwaniecMartin.actual_periodic_test_coordinate_L2_bound
#print axioms IwaniecMartin.actual_periodic_test_general_L2_bound
#print axioms IwaniecMartin.actual_periodic_test_supported_shift_bound
end IwaniecMartin
