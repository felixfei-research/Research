import RKBoundedFixedStepSamples
import RKStrictGram
import RKUniformNecessity
open Filter Set Metric MeasureTheory
open scoped BigOperators InnerProductSpace Topology ContDiff Matrix NNReal
namespace RKUniform
open RKCertificateDual
noncomputable section
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
theorem strict_gram_vectors_grow_actual_step_bounded
    (μ : Measure H) [μ.IsAddHaarMeasure]
    (A : Tableau n) (t h Λ : ℝ) (hh : 0 < h) (hΛ : 0 < Λ)
    (u : H) (p : Fin n → H) (r : Fin n → ℝ) (hu : ‖u‖=1)
    (horth : ∀ i, ⟪u,p i⟫_ℝ=0) (hr : ∀ i, r i≤0)
    (hstrict : ∀ i j, i≠j → A.c i=A.c j →
      ‖p i-p j‖ < Λ*‖h • (rayStageVec A p i-rayStageVec A p j)‖)
    (hbad : 0 < 2*h*(∑ i,A.b i*r i)-h^2*pairing (fun i j => m A.a A.b i j) p) :
    ∃ f : ℝ × H → H, (∃ M : ℝ, ∀ x, ‖f x‖≤M) ∧ ContDiff ℝ ∞ f ∧ (∀ s x, ⟪x,f (s,x)⟫_ℝ ≤ 0) ∧
       (∀ s x y, ‖f (s,x)-f (s,y)‖ ≤ Λ*‖x-y‖) ∧
       ‖u‖ < ‖step A t h u (fun s x => f (s,x))‖ := by
  classical
  let X (δ : ℝ) := witnessState A h u p r δ
  let K (δ : ℝ) := witnessSlope A h u p r δ
  let V (δ : ℝ) := normalizedSlope A h u p r δ
  let Z (δ : ℝ) (i j : Fin n) := h • (rayStageVec A (V δ) i-rayStageVec A (V δ) j)
  let D (δ : ℝ) (i : Fin n) := 1+h*δ^2*∑ j,A.a i j*radialAmplitude A h (dissNumerator A h p r) δ j
  let F := {e : Fin n × Fin n // e.1 ≠ e.2 ∧ A.c e.1 = A.c e.2}
  have hV (i) : ContinuousAt (fun δ => V δ i) 0 := normalizedSlope_cont A h u p r i
  have hK (i) : ContinuousAt (fun δ => K δ i) 0 := by
    simp_rw [K,witnessSlope_normalize]
    exact continuousAt_id.smul (hV i)
  have hX (i) : ContinuousAt (fun δ => X δ i) 0 := by
    unfold X witnessState
    exact continuousAt_const.add ((ca_finite_sum _ 0 (fun j =>
      continuousAt_const.smul (hK j))).const_smul h)
  have hX0 (i) : X 0 i=u := by simp [X,witnessState,witnessSlope]
  have hD (i) : ContinuousAt (fun δ => D δ i) 0 := by
    apply continuousAt_const.add ((by fun_prop : ContinuousAt (fun δ : ℝ => h*δ^2) 0).mul _)
    exact ca_finite_sum _ 0 (fun j => continuousAt_const.mul (radialAmplitude_cont A h _ j))
  have hZ (i j) : ContinuousAt (fun δ => Z δ i j) 0 := by
    unfold Z rayStageVec
    exact ((ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k))).sub
      (ca_finite_sum _ 0 (fun k => continuousAt_const.smul (hV k)))).const_smul h
  have hv0 : V 0=p := funext (normalizedSlope_zero A h u p r)
  have hL_each (e : F) : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    have hc : Continuous (fun L' : ℝ => L' * ‖Z 0 e.val.1 e.val.2‖) := by fun_prop
    have hh' : ‖p e.val.1-p e.val.2‖ < Λ * ‖Z 0 e.val.1 e.val.2‖ := by
      simpa [Z,hv0] using hstrict e.val.1 e.val.2 e.property.1 e.property.2
    exact mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hh'))
  have hL_pack : ∀ᶠ L' : ℝ in nhdsWithin Λ (Set.Iio Λ),
      0 < L' ∧ L'<Λ ∧ ∀ e : F, ‖p e.val.1-p e.val.2‖ < L' * ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hΛ),self_mem_nhdsWithin,
      Filter.eventually_all.mpr hL_each] with L' h0 h1 hp
    exact ⟨h0,h1,hp⟩
  obtain ⟨L',hL0,hL1,hLt⟩ := hL_pack.exists
  let L : ℝ≥0 := ⟨L',le_of_lt hL0⟩
  have hZpos (e : F) : 0 < ‖Z 0 e.val.1 e.val.2‖ := by
    by_contra! hn
    exact (not_lt_of_ge (norm_nonneg _)) ((hLt e).trans_le (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hL0) hn))
  have hRe_each (e : F) : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      R' < ‖Z 0 e.val.1 e.val.2‖ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hZpos e))
  have hR_pack : ∀ᶠ R' : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < R' ∧ ∀ e : F, R' < ‖Z 0 e.val.1 e.val.2‖ := by
    filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hRe_each] with R' hp h
    exact ⟨hp,h⟩
  obtain ⟨R',hR0,hRz⟩ := hR_pack.exists
  have hZev (e : F) : ∀ᶠ δ : ℝ in nhds 0,
      R' < ‖Z δ e.val.1 e.val.2‖ ∧
      ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖ := by
    have hz := (hZ e.val.1 e.val.2).norm
    have hl := ((hV e.val.1).sub (hV e.val.2)).norm
    exact (hz.eventually (Ioi_mem_nhds (hRz e))).and
      (hl.eventually_lt ((continuousAt_const (y := (L:ℝ))).mul hz) (by simpa [hv0,L] using hLt e))
  let B₀ := 1+∑ i, ‖p i‖
  have hB0 : 0 < B₀ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hVev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, ‖V δ i‖ < B₀ := by
    have hh := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (p j)) (Finset.mem_univ i)
    have h0 : ‖V 0 i‖ < B₀ := by rw [hv0]; dsimp [B₀]; linarith
    exact (hV i).norm.eventually (Iio_mem_nhds h0)
  have hXev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, dist (X δ i) u < 1/4 :=
    ((hX i).dist continuousAt_const).eventually (Iio_mem_nhds (by change dist (X 0 i) u < _; rw [hX0,dist_self]; norm_num))
  have hDev (i : Fin n) : ∀ᶠ δ : ℝ in nhds 0, D δ i ≠ 0 :=
    (hD i).eventually (isOpen_ne.mem_nhds (by simp [D] : D 0 i ≠ 0))
  let ψ : ContDiffBump (0:H) := ⟨1/2,1,by norm_num,by norm_num⟩
  obtain ⟨Kψ,hKψ⟩ := RKExactExtension.compact_contDiff_lipschitz (ψ : H → ℝ) ψ.contDiff ψ.hasCompactSupport
  obtain ⟨C,hC⟩ := RKExactExtension.compact_contDiff_lipschitz (RKExactExtension.sampleProjection u)
    (RKExactExtension.sampleProjection_structure u hu).1 (RKExactExtension.sampleProjection_structure u hu).2.1
  let Q := ∑ i, -4*r i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => by linarith [hr i]
  let budget (δ : ℝ) := (L:ℝ)+(C:ℝ)*(δ*B₀) + Q*(δ^2+δ*(2*(Kψ:ℝ)/R'))
  have hbudget : Continuous budget := by dsimp [budget]; fun_prop
  have hBev : ∀ᶠ δ : ℝ in nhds 0, budget δ < Λ :=
    hbudget.continuousAt.eventually (Iio_mem_nhds (by simpa [budget,L] using hL1))
  have hRev : ∀ᶠ δ : ℝ in nhds 0, δ*R' < 1/4 :=
    (show Continuous (fun δ : ℝ => δ*R') by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by norm_num))
  have hGev := normalizedGrowth_positive A h u p r hu horth hbad
  have hall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ ∧
      (∀ e : F, R'<‖Z δ e.val.1 e.val.2‖ ∧
        ‖V δ e.val.1 - V δ e.val.2‖ < (L:ℝ)*‖Z δ e.val.1 e.val.2‖) ∧
      (∀ i, ‖V δ i‖<B₀) ∧ (∀ i, dist (X δ i) u < 1/4) ∧
      (∀ i, D δ i≠0) ∧ budget δ<Λ ∧ δ*R'<1/4 ∧
      ‖u‖ < ‖u+h • ∑ i,A.b i • K δ i‖ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hZev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hVev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hXev),
      mem_nhdsWithin_of_mem_nhds (Filter.eventually_all.mpr hDev),mem_nhdsWithin_of_mem_nhds hBev,
      mem_nhdsWithin_of_mem_nhds hRev,hGev] with δ hp hz hv hx hd hb hr hG
    exact ⟨hp,hz,hv,hx,hd,hb,hr,hG⟩
  obtain ⟨δ,hδ,hz,hv,hx,hd,hb,hrsmall,hG⟩ := hall.exists
  have hsNorm (i : Fin n) : ‖X δ i‖ ≤ 5/4 := by
    have hh' := norm_add_le (X δ i-u) u
    rw [sub_add_cancel,hu,← dist_eq_norm] at hh'
    linarith [hx i]
  have hsMin (i : Fin n) : (1:ℝ)/2 ≤ ‖X δ i‖^2 := by
    have hh' := norm_add_le (u-X δ i) (X δ i)
    rw [sub_add_cancel,hu,← dist_eq_norm,dist_comm u] at hh'
    have hh'' : (3:ℝ)/4 ≤ ‖X δ i‖ := by linarith [hx i]
    nlinarith
  have hre (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ = δ^2*r i :=
    witnessDissipation_exact A h u p r hu horth δ i (hd i)
  have hsum : (∑ i, -⟪X δ i,K δ i⟫_ℝ/‖X δ i‖^2) ≤ δ^2*Q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hre,div_le_iff₀ (by linarith [hsMin i] : 0 < ‖X δ i‖^2)]
    have hq0 : 0 ≤ δ^2*(-r i) := mul_nonneg (sq_nonneg _) (by linarith [hr i])
    nlinarith [mul_nonneg hq0 (show 0 ≤ ‖X δ i‖^2-1/2 by linarith [hsMin i])]
  have hseptime (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) : A.c i=A.c j :=
    mul_right_cancel₀ (ne_of_gt hh) (add_left_cancel he)
  have hsep (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) (hne : i≠j) :
      δ*R' ≤ dist (X δ i) (X δ j) := by
    have hs := (hz ⟨(i,j),hne,hseptime i j he⟩).1
    rw [dist_eq_norm,witnessState_normalize_diff,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hs) (le_of_lt hδ)
  have hcmp (i j : Fin n) (he : t+A.c i*h=t+A.c j*h) :
      dist (K δ i) (K δ j) ≤ (L:ℝ)*dist (X δ i) (X δ j) := by
    by_cases hn : i=j
    · rw [hn,dist_self,dist_self,mul_zero]
    · have hs := (hz ⟨(i,j),hn,hseptime i j he⟩).2
      have hk (i : Fin n) : K δ i=δ • V δ i := witnessSlope_normalize A h u p r δ i
      have hXd : X δ i-X δ j=δ • Z δ i j := witnessState_normalize_diff A h u p r δ i j
      rw [dist_eq_norm,dist_eq_norm,hk i,hk j,← smul_sub,hXd,norm_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos hδ]
      calc
        _ ≤ δ*((L:ℝ)*‖Z δ i j‖) := mul_le_mul_of_nonneg_left hs.le hδ.le
        _ = _ := by ring
  have hqb (i : Fin n) : ‖K δ i‖ ≤ δ*B₀ := by
    change ‖witnessSlope A h u p r δ i‖ ≤ _
    rw [witnessSlope_normalize,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (hv i).le hδ.le
  have hsem (i : Fin n) : ⟪X δ i,K δ i⟫_ℝ ≤ 0 := by
    rw [hre i]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hr i)
  apply smooth_fixed_step_growth_from_finite_samples_bounded μ A t h u (X δ) (K δ) hu C hC L (δ*B₀)
    (δ*R') 2 Λ (by positivity) (by positivity) (by norm_num)
    (fun i => (hx i).le) (fun i => by linarith [hsNorm i]) hsep hqb hsem
    hcmp ψ rfl Kψ hKψ _ (fun _ => rfl) hG
  have hu' : (∑ i, -⟪X δ i,K δ i⟫_ℝ/‖X δ i‖^2)*(1+2*(Kψ:ℝ)/(δ*R')) ≤
      (δ^2*Q)*(1+2*(Kψ:ℝ)/(δ*R')) := mul_le_mul_of_nonneg_right hsum (by positivity)
  have he : δ^2*Q*(1+2*(Kψ:ℝ)/(δ*R')) = Q*(δ^2+δ*(2*(Kψ:ℝ)/R')) := by
    field_simp [ne_of_gt hδ,ne_of_gt hR0] <;> ring
  rw [he] at hu'
  exact le_trans (add_le_add_left hu' _) hb.le
end
end RKUniform
#print axioms RKUniform.strict_gram_vectors_grow_actual_step_bounded
