import IwaniecActualCompactSupportAuto

/-! The actual cutoff used for Euclidean truncation: a smooth
one-dimensional plateau, then a tensor product with literal coordinate
jets. Its derivative is uniformly bounded, vanishes on the plateau
and outside the support, and scales inversely with radius. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators ENat
namespace IwaniecMartin
variable {d : Type*} [Fintype d] [DecidableEq d]

def actualFlatCutoff (x : ℝ) : ℝ := Real.smoothTransition ((4-x^2)/3)

theorem actual_flat_cutoff_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) actualFlatCutoff :=
  (Real.smoothTransition.contDiff (n:=(⊤ : ℕ∞))).comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

theorem actual_flat_cutoff_bounds (x : ℝ) : 0≤actualFlatCutoff x ∧ actualFlatCutoff x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem actual_flat_cutoff_one (x : ℝ) (hx : |x|≤1) : actualFlatCutoff x=1 := by
  have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hx
  rw [sq_abs] at h
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem actual_flat_cutoff_zero (x : ℝ) (hx : 2≤|x|) : actualFlatCutoff x=0 := by
  have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (abs_nonneg _)).mpr hx
  rw [sq_abs] at h
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem actual_flat_cutoff_jet_one (x : ℝ) (hx : |x|≤1) : deriv actualFlatCutoff x=0 := by
  have hm : IsLocalMax actualFlatCutoff x := by
    apply IsMaxOn.isLocalMax (s:=Set.univ) _ (by simp)
    intro y _
    rw [actual_flat_cutoff_one x hx]
    exact (actual_flat_cutoff_bounds y).2
  exact hm.deriv_eq_zero

theorem actual_flat_cutoff_jet_zero (x : ℝ) (hx : 2≤|x|) : deriv actualFlatCutoff x=0 := by
  have hm : IsLocalMin actualFlatCutoff x := by
    apply IsMinOn.isLocalMin (s:=Set.univ) _ (by simp)
    intro y _
    rw [actual_flat_cutoff_zero x hx]
    exact (actual_flat_cutoff_bounds y).1
  exact hm.deriv_eq_zero

theorem actual_flat_cutoff_jet_uniform : ∃ K≥0,∀ x,|deriv actualFlatCutoff x|≤K := by
  have hc : Continuous (fun x=>|deriv actualFlatCutoff x|) :=
    ((actual_flat_cutoff_smooth.of_le (by simp : (1:WithTop ℕ∞)≤↑(⊤:ℕ∞))).continuous_deriv_one).abs
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_isMaxOn
    ⟨0,by norm_num⟩ hc.continuousOn
  refine ⟨|deriv actualFlatCutoff z|,abs_nonneg _,?_⟩
  intro x
  by_cases h : x∈Icc (-2:ℝ) 2
  · exact hmax h
  · have hx : 2≤|x| := by
      rw [mem_Icc,not_and_or] at h
      rcases h with h|h
      · rw [abs_of_nonpos (by linarith only [lt_of_not_ge h])]; linarith only [lt_of_not_ge h]
      · rw [abs_of_nonneg (by linarith only [lt_of_not_ge h])]; exact (lt_of_not_ge h).le
    rw [actual_flat_cutoff_jet_zero x hx,abs_zero]
    exact abs_nonneg _

def actualEuclideanCutoff (L : ℝ) (hL : 0<L) : ActualEuclideanC1Test d ℝ where
  value := ⟨fun x=>∏ j,actualFlatCutoff (x j/L),
    continuous_finset_prod _ (fun j _=>actual_flat_cutoff_smooth.continuous.comp (show Continuous (fun x : d→ℝ=>x j/L) by fun_prop))⟩
  jet j := ⟨fun x=>L⁻¹*deriv actualFlatCutoff (x j/L)*(∏ i∈Finset.univ.erase j,actualFlatCutoff (x i/L)),
    (continuous_const.mul (((actual_flat_cutoff_smooth.of_le (by simp : (1:WithTop ℕ∞)≤↑(⊤:ℕ∞))).continuous_deriv_one).comp
      (show Continuous (fun x : d→ℝ=>x j/L) by fun_prop))).mul
    (continuous_finset_prod _ (fun i _=>actual_flat_cutoff_smooth.continuous.comp (show Continuous (fun x : d→ℝ=>x i/L) by fun_prop)))⟩
  derivative x j := by
    let e := (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ)
    let C := ∏ i∈Finset.univ.erase j,actualFlatCutoff (x i/L)
    have he (s : ℝ) : (∏ i,actualFlatCutoff ((x+s • e) i/L)) =
        actualFlatCutoff ((x j+s)/L)*C := by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [e]
      · apply Finset.prod_congr rfl
        intro i hi
        simp [e,Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    have h1 : HasDerivAt (fun s : ℝ=>(x j+s)/L) (1/L) 0 := ((hasDerivAt_id (0:ℝ)).const_add (x j)).div_const L
    have h2 : HasDerivAt actualFlatCutoff (deriv actualFlatCutoff (x j/L)) ((x j+0)/L) := by
      simpa only [add_zero] using (actual_flat_cutoff_smooth.differentiable (by norm_num) (x j/L)).hasDerivAt
    have h := (h2.comp 0 h1).mul_const C
    convert h using 1
    · funext s
      exact he s
    · simp [C,one_div,mul_comm]

theorem actual_euclidean_cutoff_bounds (L : ℝ) (hL : 0<L) (x : d→ℝ) :
    0≤(actualEuclideanCutoff L hL).value x ∧ (actualEuclideanCutoff L hL).value x≤1 := by
  change 0≤∏ j,actualFlatCutoff (x j/L) ∧ (∏ j,actualFlatCutoff (x j/L))≤1
  exact ⟨Finset.prod_nonneg (fun j _=>(actual_flat_cutoff_bounds _).1),
    (Finset.prod_le_prod (fun j _=>(actual_flat_cutoff_bounds _).1) (fun j _=>(actual_flat_cutoff_bounds _).2)).trans_eq Finset.prod_const_one⟩

theorem actual_euclidean_cutoff_one (L : ℝ) (hL : 0<L) (x : d→ℝ) (hx : ‖x‖≤L) :
    (actualEuclideanCutoff L hL).value x=1 := by
  change (∏ j,actualFlatCutoff (x j/L))=1
  apply Finset.prod_eq_one
  intro j _
  apply actual_flat_cutoff_one
  rw [abs_div,abs_of_nonneg hL.le,div_le_iff₀ hL,one_mul]
  exact (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans hx)

theorem actual_euclidean_cutoff_support (L : ℝ) (hL : 0<L) :
    ActualCubeSupport (2*L) (actualEuclideanCutoff (d:=d) L hL).value := by
  intro x hx
  obtain ⟨j,hj⟩ := hx
  change (∏ i,actualFlatCutoff (x i/L))=0
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply actual_flat_cutoff_zero
  rw [abs_div,abs_of_nonneg hL.le,le_div_iff₀ hL]
  exact hj

theorem actual_euclidean_cutoff_jet_support (L : ℝ) (hL : 0<L) (j : d) :
    ActualCubeSupport (2*L) ((actualEuclideanCutoff L hL).jet j) := by
  intro x hx
  obtain ⟨i,hi⟩ := hx
  have hi' : 2≤|x i/L| := by rw [abs_div,abs_of_nonneg hL.le,le_div_iff₀ hL]; exact hi
  change L⁻¹*deriv actualFlatCutoff (x j/L)*(∏ k∈Finset.univ.erase j,actualFlatCutoff (x k/L))=0
  by_cases h : i=j
  · subst i; rw [actual_flat_cutoff_jet_zero _ hi',mul_zero,zero_mul]
  · have hz : (∏ k∈Finset.univ.erase j,actualFlatCutoff (x k/L))=0 := Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ i⟩) (actual_flat_cutoff_zero _ hi')
    rw [hz,mul_zero]

theorem actual_euclidean_cutoff_jet_plateau (L : ℝ) (hL : 0<L) (j : d)
    (x : d→ℝ) (hx : ‖x‖≤L) : (actualEuclideanCutoff L hL).jet j x=0 := by
  have h : |x j/L|≤1 := by
    rw [abs_div,abs_of_nonneg hL.le,div_le_iff₀ hL,one_mul]
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm x j).trans hx
  change L⁻¹*deriv actualFlatCutoff (x j/L)*(∏ k∈Finset.univ.erase j,actualFlatCutoff (x k/L))=0
  rw [actual_flat_cutoff_jet_one _ h,mul_zero,zero_mul]

theorem actual_euclidean_cutoff_jet_bound (L : ℝ) (hL : 0<L) (K : ℝ) (hK : 0≤K)
    (hD : ∀ x,|deriv actualFlatCutoff x|≤K) (j : d) (x : d→ℝ) :
    |(actualEuclideanCutoff L hL).jet j x|≤K/L := by
  change |L⁻¹*deriv actualFlatCutoff (x j/L)*(∏ k∈Finset.univ.erase j,actualFlatCutoff (x k/L))|≤_
  have hp : 0≤(∏ k∈Finset.univ.erase j,actualFlatCutoff (x k/L)) :=
    Finset.prod_nonneg (fun k _=>(actual_flat_cutoff_bounds _).1)
  have hp' : (∏ k∈Finset.univ.erase j,actualFlatCutoff (x k/L))≤1 :=
    (Finset.prod_le_prod (fun k _=>(actual_flat_cutoff_bounds _).1) (fun k _=>(actual_flat_cutoff_bounds _).2)).trans_eq Finset.prod_const_one
  rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hL.le),abs_of_nonneg hp]
  have h1 := mul_le_mul_of_nonneg_left (hD (x j/L)) (inv_nonneg.mpr hL.le)
  calc
    _ ≤ L⁻¹*|deriv actualFlatCutoff (x j/L)| *1 := mul_le_mul_of_nonneg_left hp' (by positivity)
    _ ≤ L⁻¹*K := by simpa only [mul_one] using h1
    _ = _ := by ring

#print axioms IwaniecMartin.actual_flat_cutoff_jet_uniform
#print axioms IwaniecMartin.actualEuclideanCutoff
#print axioms IwaniecMartin.actual_euclidean_cutoff_bounds
#print axioms IwaniecMartin.actual_euclidean_cutoff_one
#print axioms IwaniecMartin.actual_euclidean_cutoff_support
#print axioms IwaniecMartin.actual_euclidean_cutoff_jet_support
#print axioms IwaniecMartin.actual_euclidean_cutoff_jet_plateau
#print axioms IwaniecMartin.actual_euclidean_cutoff_jet_bound
end IwaniecMartin
