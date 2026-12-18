import MZRealConjugateTransformDraft

open Set MeasureTheory Filter
open scoped Topology BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace MZResidue.FiniteAuxiliary.RealData
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000

section Generic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem mode_norm_le (P : Finset ℂ) (R : P→F) (hω : ∀ p : P,p.val.re=0) (t : ℝ) :
    ‖purePoleTerms P R t‖≤∑ p : P,‖R p‖ := by
  simpa [purePoleTerms,norm_smul,Complex.norm_exp,Complex.mul_re,hω] using
    (norm_sum_le Finset.univ fun p : P => Complex.exp (p.val*(t:ℂ)) • R p)

private theorem mode_integrable (P : Finset ℂ) (R : P→F) (hω : ∀ p : P,p.val.re=0)
    (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • purePoleTerms P R t) (Ioi 0) := by
  have hc : Continuous (purePoleTerms P R) := by unfold purePoleTerms; fun_prop
  apply vectorLaplace_integrable (M := ∑ p : P,‖R p‖) (γ := 0) hc.continuousOn _ z (by simpa)
  intro t ht
  simpa using mode_norm_le P R hω t

private theorem vectorLaplace_fast_bound (f : ℝ→F) (a B : ℝ) (ha : 0<a) (hf : Continuous f)
    (hb : ∀ t>0,‖f t‖≤B*Real.exp (-a*t)) (z : ℂ) (hz : 0≤z.re) :
    ‖vectorLaplace f z‖≤B/a := by
  let g := fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f t
  have hi := vectorLaplace_integrable hf.continuousOn hb z (add_pos_of_pos_of_nonneg ha hz)
  have hM := (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul B
  have hnorm (t : ℝ) (ht : t∈Ioi (0:ℝ)) : ‖g t‖≤B*Real.exp (-a*t) := by
    have hr : ‖Complex.exp (-z*(t:ℂ))‖≤1 := by
      rw [Complex.norm_exp,Real.exp_le_one_iff]
      simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) ht.le
    exact (norm_smul _ _).trans_le
      ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (hb t ht))
  calc
    ‖vectorLaplace f z‖ ≤ ∫ t : ℝ in Ioi 0,‖g t‖ := norm_integral_le_integral_norm g
    _ ≤ ∫ t : ℝ in Ioi 0,B*Real.exp (-a*t) := setIntegral_mono_on hi.norm hM measurableSet_Ioi hnorm
    _ = B/a := by
      rw [integral_const_mul,integral_exp_mul_Ioi (a := -a) (by linarith)]
      simp [div_eq_mul_inv]

private theorem transform_decompose (P : Finset ℂ) (R : P→F) (hω : ∀ p : P,p.val.re=0)
    (K Kf : ℝ→F) (a B : ℝ) (ha : 0<a) (hKf : Continuous Kf)
    (hb : ∀ t>0,‖Kf t‖≤B*Real.exp (-a*t)) (hK : ∀ t,K t=purePoleTerms P R t+Kf t)
    (z : ℂ) (hz : 0<z.re) :
    vectorLaplace K z=(∑ p : P,(z-p.val)⁻¹ • R p)+vectorLaplace Kf z := by
  rw [←vectorLaplace_poles P R hω z hz]
  unfold vectorLaplace
  simp_rw [hK,smul_add]
  exact integral_add (mode_integrable P R hω z hz)
    (vectorLaplace_integrable hKf.continuousOn hb z (add_pos ha hz))

/-- Isolate the actual time-domain coefficients with a right-hand Laplace
limit. No analyticity of the approximating residue or assumed pairing. -/
theorem residue_from_right (P : Finset ℂ) (R : P→F) (hω : ∀ p : P,p.val.re=0)
    (K Kf : ℝ→F) (a B : ℝ) (ha : 0<a) (hKf : Continuous Kf)
    (hb : ∀ t>0,‖Kf t‖≤B*Real.exp (-a*t)) (hK : ∀ t,K t=purePoleTerms P R t+Kf t)
    (p : P) :
    Tendsto (fun δ : ℝ => (δ:ℂ) • vectorLaplace K ((δ:ℂ)+p.val)) (𝓝[>] 0) (𝓝 (R p)) := by
  let L := 𝓝[>] (0:ℝ)
  let term := fun (q : P) (δ : ℝ) => (δ:ℂ) • (((δ:ℂ)+p.val-q.val)⁻¹ • R q)
  let limit := fun q : P => if q=p then R p else 0
  have hcast : Tendsto (fun δ : ℝ => (δ:ℂ)) L (𝓝 (0:ℂ)) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : L≤𝓝 (0:ℝ))
  have hterm (q : P) : Tendsto (term q) L (𝓝 (limit q)) := by
    by_cases hq : q=p
    · subst q
      simp only [limit,if_pos rfl]
      apply (tendsto_const_nhds (x := R p) : Tendsto (fun _ : ℝ => R p) L _).congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with δ hδ
      unfold term
      rw [add_sub_cancel_right,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hδ.ne'),one_smul]
    · have hq₀ : p.val-q.val≠0 := sub_ne_zero.mpr (fun he => hq (Subtype.ext he.symm))
      have hd : Continuous (fun δ : ℝ => (δ:ℂ)+p.val-q.val) := by fun_prop
      have hdi : Tendsto (fun δ : ℝ => ((δ:ℂ)+p.val-q.val)⁻¹) L (𝓝 ((p.val-q.val)⁻¹)) := by
        have hzero : ((0:ℝ):ℂ)+p.val-q.val≠0 := by simpa using hq₀
        simpa using (hd.continuousAt.inv₀ hzero).tendsto.mono_left (nhdsWithin_le_nhds : L≤𝓝 (0:ℝ))
      simpa [term,limit,hq] using hcast.smul (hdi.smul (tendsto_const_nhds (x := R q)))
  have hs : Tendsto (fun δ => ∑ q : P,term q δ) L (𝓝 (R p)) := by
    have hh := tendsto_finset_sum Finset.univ (fun q _ => hterm q)
    have he : (∑ q : P,limit q)=R p := by simp [limit]
    rwa [he] at hh
  have hfast : Tendsto (fun δ : ℝ => (δ:ℂ) • vectorLaplace Kf ((δ:ℂ)+p.val)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun δ : ℝ => δ*(B/a)) L (𝓝 0) := by
      simpa using (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : L≤𝓝 (0:ℝ))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with δ hδ
    have hz : 0≤((δ:ℂ)+p.val).re := by simpa [Complex.add_re,hω p] using hδ.le
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<δ from hδ)] using
      mul_le_mul_of_nonneg_left (vectorLaplace_fast_bound Kf a B ha hKf hb _ hz) hδ.le
  have hh := hs.add hfast
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with δ hδ
  have hz : 0<((δ:ℂ)+p.val).re := by simpa [Complex.add_re,hω p] using hδ
  rw [transform_decompose P R hω K Kf a B ha hKf hb hK _ hz,smul_add,Finset.smul_sum]

end Generic

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "op" => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)

theorem residue_conjugate_pair (P : Finset ℂ) (R : P→Mat) (hω : ∀ p : P,p.val.re=0)
    (σ : P≃P) (hσ : ∀ p : P,(σ p).val=star p.val)
    (K Kf : ℝ→Mat) (a B MK : ℝ) (ha : 0<a) (hKf : Continuous Kf) (hKc : Continuous K)
    (hb : ∀ t>0,‖Kf t‖≤B*Real.exp (-a*t)) (hK : ∀ t,K t=purePoleTerms P R t+Kf t)
    (hKr : ∀ t≥0,conjMatrix (K t)=K t) (hKb : ∀ t>0,‖K t‖≤MK) (p : P) :
    conjMatrix (R p)=R (σ p) := by
  have hp := residue_from_right P R hω K Kf a B ha hKf hb hK p
  have hp' := residue_from_right P R hω K Kf a B ha hKf hb hK (σ p)
  have hcmp := conjMatrix.continuous.continuousAt.tendsto.comp hp
  apply tendsto_nhds_unique _ hp'
  apply hcmp.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with δ hδ
  have hz : 0<((δ:ℂ)+p.val).re := by simpa [Complex.add_re,hω p] using hδ
  have hi := vectorLaplace_integrable (M := MK) (γ := 0) hKc.continuousOn
    (fun t ht => by simpa using hKb t ht) ((δ:ℂ)+p.val) (by simpa)
  change conjMatrix ((δ:ℂ) • vectorLaplace K ((δ:ℂ)+p.val)) =
    (δ:ℂ) • vectorLaplace K ((δ:ℂ)+(σ p).val)
  rw [conj_matrix_smul,conj_laplace K _ hi,hσ]
  simp only [Complex.star_def,Complex.conj_ofReal,map_add]
  congr 1
  unfold vectorLaplace
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hKr t ht.le]

theorem fast_kernel_is_real (P : Finset ℂ) (R : P→Mat)
    (σ : P≃P) (hσ : ∀ p : P,(σ p).val=star p.val)
    (hR : ∀ p,conjMatrix (R p)=R (σ p))
    (K Kf : ℝ→Mat) (hK : ∀ t,K t=purePoleTerms P R t+Kf t)
    (hr : ∀ t≥0,conjMatrix (K t)=K t) (t : ℝ) (ht : 0≤t) :
    conjMatrix (Kf t)=Kf t := by
  have hm : conjMatrix (purePoleTerms P R t)=purePoleTerms P R t := by
    unfold purePoleTerms
    simp only [map_sum,conj_matrix_smul,hR]
    have he (p : P) :
        star (Complex.exp (p.val*(t:ℂ))) • R (σ p) =
           Complex.exp ((σ p).val*(t:ℂ)) • R (σ p) := by
      congr 1
      rw [hσ]
      simpa only [neg_neg,star_neg] using conj_weight_exp (-p.val) t
    simp_rw [he]
    exact Equiv.sum_comp σ (fun p => Complex.exp (p.val*(t:ℂ)) • R p)
  have h := hr t ht
  rw [hK t,map_add,hm] at h
  exact add_left_cancel h

/-- Starting with the original real observed response and its reconstructed
memory, derive the actual conjugate pairing and real fast kernel. -/
theorem real_data_from_original_symbol (D : Mat) (C K Kf : ℝ→Mat) (γ MC a B : ℝ)
    (hγ : 0<γ) (ha : 0<a) (hc : ContinuousOn C (Ici 0)) (hk : Continuous K) (hKf : Continuous Kf)
    (hCr : ∀ t≥0,conjMatrix (C t)=C t) (hDr : conjMatrix D=D)
    (hcB : ∀ t>0,‖C t‖≤MC*Real.exp (-γ*t))
    (hfB : ∀ t>0,‖Kf t‖≤B*Real.exp (-a*t)) (hB : 0≤B)
    (hDet : ∀ z : ℂ,0<z.re → (vectorLaplace C z).det≠0)
    (hK : ∀ z : ℂ,0<z.re → vectorLaplace K z=(vectorLaplace C z)⁻¹-z • (1:Mat)+D)
    (P : Finset ℂ) (R : P→Mat)
    (hP : ∀ z,z∈P ↔ z.re=0 ∧ (vectorLaplace C z).det=0)
    (hSplit : ∀ t,K t=purePoleTerms P R t+Kf t) :
    ∃ σ : P≃P,Function.Involutive σ ∧ (∀ p : P,(σ p).val=star p.val) ∧
      (∀ p : P,conjMatrix (R p)=R (σ p)) ∧ (∀ t≥0,conjMatrix (Kf t)=Kf t) := by
  have hω (p : P) : p.val.re=0 := ((hP p.val).mp p.property).1
  let MK := (∑ p : P,‖R p‖)+B
  have hKb (t : ℝ) (ht : 0<t) : ‖K t‖≤MK := by
    rw [hSplit]
    refine (norm_add_le _ _).trans (add_le_add (mode_norm_le P R hω t) ((hfB t ht).trans ?_))
    exact mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (by nlinarith))
  have hKr := original_reconstructed_memory_real D C K γ MC MK hγ hc hk hCr hDr hcB hKb hDet hK
  obtain ⟨σ,hσ,hωσ⟩ := finite_pole_conjugation C γ MC hγ hc hCr hcB P hP
  have hR p := residue_conjugate_pair P R hω σ hωσ K Kf a B MK ha hKf hk hfB hSplit hKr hKb p
  exact ⟨σ,hσ,hωσ,hR,fast_kernel_is_real P R σ hωσ hR K Kf hSplit hKr⟩

#print axioms real_data_from_original_symbol
end MZResidue.FiniteAuxiliary.RealData
