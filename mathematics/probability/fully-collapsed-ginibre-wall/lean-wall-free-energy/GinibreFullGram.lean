import GinibreCatalanTail

open Matrix MeasureTheory Set Filter
open scoped Topology BigOperators ComplexOrder Matrix.Norms.L2Operator

namespace GinibreWall

theorem posSemidef_norm_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : ‖A‖ ≤ A.trace.re := by
  let h := hA.isHermitian
  let U := h.eigenvectorUnitary
  let E : Matrix ι ι ℂ := diagonal fun i => (h.eigenvalues i : ℂ)
  have he : A = (U : Matrix ι ι ℂ)*E*star (U:Matrix ι ι ℂ) := h.spectral_theorem
  have htr : A.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues,Complex.re_sum]
    simp
  have hN : ‖A‖ = ‖E‖ := by
    rw [he, ← unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  rw [hN,htr]
  apply diagonal_norm_bound
  · exact Finset.sum_nonneg (fun i _ => hA.eigenvalues_nonneg i)
  · intro i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA.eigenvalues_nonneg i)]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

noncomputable def wholeGramIntegrand (n : ℕ) (a u : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((Real.exp (-2*a*u-u^2/n):ℝ):ℂ) • ((poly n (coeff u)).conjTranspose * poly n (coeff u))

theorem continuous_wholeGramIntegrand (n : ℕ) (a : ℝ) : Continuous (wholeGramIntegrand n a) :=
  continuous_gram_integrand a (continuous_true_poly n)

theorem diskExpMoment_real_critical (u : ℝ) :
    Real.exp (-(2*Real.sqrt 2*u)) * (diskExpMoment u).re = ∑' k, criticalTerm k u := by
  have hSn : HasSum (fun k => diskSeriesTerm u k) (diskExpMoment u).re := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by unfold diskSeriesTerm; positivity)]
    simpa only [Function.comp_apply,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (diskExpMoment_limit u)
  simp_rw [criticalTerm,tsum_mul_left,hSn.tsum_eq]

theorem wholeGramIntegrand_bound (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : Real.sqrt 2 ≤ a)
    (u : ℝ) (hu : 0 ≤ u) :
    ‖wholeGramIntegrand n a u‖ ≤ (n:ℝ) * (∑' k, criticalTerm k u) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let X := poly n (coeff u)
  let R := Real.exp (-2*a*u-u^2/n)
  let S := Real.exp (-(2*Real.sqrt 2*u))
  have hs : R ≤ S := by
    apply Real.exp_le_exp.mpr
    have h1 : 2*Real.sqrt 2*u ≤ 2*a*u := by gcongr
    have h2 : 0 ≤ u^2/(n:ℝ) := by positivity
    linarith
  have hX := Matrix.posSemidef_conjTranspose_mul_self X
  have htrn : 0 ≤ (Xᴴ*X).trace.re := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues,Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ => hX.eigenvalues_nonneg i)
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have htr := (div_le_iff₀ hnr).mp (trace_exp_gram_le_disk_exp n hn u)
  unfold wholeGramIntegrand
  change ‖(R:ℂ) • (Xᴴ*X)‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ R * (Xᴴ*X).trace.re := mul_le_mul_of_nonneg_left (posSemidef_norm_le_trace _ hX) (Real.exp_nonneg _)
    _ ≤ S * (Xᴴ*X).trace.re := mul_le_mul_of_nonneg_right hs htrn
    _ ≤ S * ((diskExpMoment u).re*n) := mul_le_mul_of_nonneg_left htr (Real.exp_nonneg _)
    _ = _ := by rw [← diskExpMoment_real_critical]; unfold S; ring

theorem wholeGramIntegrand_integrable (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    IntegrableOn (wholeGramIntegrand n a) (Ioi 0) := by
  apply (criticalSeries_integrable.const_mul (n:ℝ)).mono'
    (continuous_wholeGramIntegrand n a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact wholeGramIntegrand_bound n hn a ha u hu.le


noncomputable def qformComplexMap {ι : Type*} [DecidableEq ι] [Fintype ι] (x : ι → ℂ) :
    Matrix ι ι ℂ →L[ℂ] ℂ :=
  ∑ i, ∑ j, (star (x i)*x j) • matrixEntry i j

theorem qformComplexMap_eq {ι : Type*} [DecidableEq ι] [Fintype ι] (x : ι → ℂ) (A : Matrix ι ι ℂ) :
    qformComplexMap x A = star x ⬝ᵥ (A *ᵥ x) := by
  unfold qformComplexMap
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (star (x i)*x j)*A i j = _
  ring

theorem integral_complex_nonneg {f : ℝ → ℂ} {μ : Measure ℝ} (h : Integrable f μ)
    (hp : 0 ≤ᵐ[μ] f) : 0 ≤ ∫ u, f u ∂μ := by
  rw [RCLike.nonneg_iff]
  constructor
  · change 0 ≤ RCLike.re (∫ u, f u ∂μ)
    rw [← integral_re h]
    exact integral_nonneg_of_ae (hp.mono (fun u hu => (RCLike.nonneg_iff.mp hu).1))
  · change RCLike.im (∫ u, f u ∂μ) = 0
    rw [← integral_im h]
    exact integral_eq_zero_of_ae (hp.mono (fun u hu => (RCLike.nonneg_iff.mp hu).2))

theorem wholeGramIntegrand_psd (n : ℕ) (a u : ℝ) : (wholeGramIntegrand n a u).PosSemidef := by
  unfold wholeGramIntegrand
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul
    (RCLike.ofReal_nonneg.mpr (Real.exp_nonneg _))

theorem integral_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure ℝ} {F : ℝ → Matrix ι ι ℂ} (h : Integrable F μ)
    (hF : ∀ u, (F u).PosSemidef) : (∫ u, F u ∂μ).PosSemidef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    have hentry (i j : ι) := (matrixEntry i j).integral_comp_comm h
    have hi : (∫ u, F u ∂μ) j i = ∫ u, F u j i ∂μ := (hentry j i).symm
    have hj : (∫ u, F u ∂μ) i j = ∫ u, F u i j ∂μ := (hentry i j).symm
    rw [Matrix.conjTranspose_apply,hi,hj]
    change (starRingEnd ℂ) (∫ u, F u j i ∂μ) = _
    rw [← integral_conj]
    exact integral_congr_ae (Eventually.of_forall (fun u => congrFun (congrFun (hF u).1 i) j))
  · intro x
    rw [← qformComplexMap_eq x, ← (qformComplexMap x).integral_comp_comm h]
    apply integral_complex_nonneg ((qformComplexMap x).integrable_comp h)
    exact Eventually.of_forall (fun u => by change 0 ≤ qformComplexMap x (F u); rw [qformComplexMap_eq]; exact (hF u).2 x)

noncomputable def trueGramTail (n : ℕ) (a L : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ u in Ioi L, wholeGramIntegrand n a u

noncomputable def criticalTail (L : ℝ) : ℝ := ∫ u in Ioi L, ∑' k, criticalTerm k u

theorem trueGramTail_psd (n : ℕ) (hn : 0 < n) (a L : ℝ) (ha : Real.sqrt 2 ≤ a) (hL : 0 ≤ L) :
    (trueGramTail n a L).PosSemidef :=
  integral_psd ((wholeGramIntegrand_integrable n hn a ha).mono_set (Ioi_subset_Ioi hL))
    (wholeGramIntegrand_psd n a)

theorem trueGramTail_norm (n : ℕ) (hn : 0 < n) (a L : ℝ) (ha : Real.sqrt 2 ≤ a) (hL : 0 ≤ L) :
    ‖trueGramTail n a L‖ ≤ (n:ℝ) * criticalTail L := by
  have hf := (wholeGramIntegrand_integrable n hn a ha).mono_set (Ioi_subset_Ioi hL)
  have hg := (criticalSeries_integrable.mono_set (Ioi_subset_Ioi hL)).const_mul (n:ℝ)
  unfold trueGramTail criticalTail
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hf.norm hg (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact wholeGramIntegrand_bound n hn a ha u ((lt_of_le_of_lt hL hu).le)))

theorem integral_Ioi_tail_zero (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun L : ℝ => ∫ u in Ioi L, f u) atTop (𝓝 0) := by
  let C : ℝ := ∫ u in Ioi (0:ℝ), f u
  have h : Tendsto (fun L : ℝ => ∫ u in (0:ℝ)..L, f u) atTop (𝓝 C) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
  have hconst : Tendsto (fun _ : ℝ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hlim := hconst.sub h
  rw [sub_self] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  have hh := setIntegral_union (s := Ioc (0:ℝ) L) (t := Ioi L)
    (by rw [Set.disjoint_left]; intro u hu hv; exact (not_lt_of_ge hu.2) hv)
    measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hL))
  rw [Ioc_union_Ioi_eq_Ioi hL, ← intervalIntegral.integral_of_le hL] at hh
  change C - (∫ u in (0:ℝ)..L, f u) = _
  change C = _ at hh
  rw [hh,add_sub_cancel_left]

theorem criticalTail_tendsto : Tendsto criticalTail atTop (𝓝 0) :=
  integral_Ioi_tail_zero _ criticalSeries_integrable

theorem wallGramExp_split (n : ℕ) (hn : 0 < n) (a L : ℝ) (ha : Real.sqrt 2 ≤ a) (hL : 0 ≤ L) :
    wallGramExp n n a = trueGramInt n a L + trueGramTail n a L := by
  have hF := wholeGramIntegrand_integrable n hn a ha
  have he : wallGramExp n n a = ∫ u in Ioi 0, wholeGramIntegrand n a u := by
    rw [wallGramExp_matrix n hn]
    ext i j
    rw [integral_Ici_eq_integral_Ioi]
    exact ((matrixEntry i j).integral_comp_comm hF).symm |> Eq.symm
  have hs := setIntegral_union (s := Ioc (0:ℝ) L) (t := Ioi L)
    (by rw [Set.disjoint_left]; intro u hu hv; exact (not_lt_of_ge hu.2) hv)
    measurableSet_Ioi (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi hL))
  rw [Ioc_union_Ioi_eq_Ioi hL, ← intervalIntegral.integral_of_le hL] at hs
  rw [he]
  exact hs

#print axioms wallGramExp_split
#print axioms trueGramTail_psd
#print axioms criticalTail_tendsto
end GinibreWall
