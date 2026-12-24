import LiebActualHarrimanWallRatio

/-! Scale-homogeneous AC estimate and a single wall-quotient budget
controlled by the actual marginal derivative energy. This permits an
honest countable filler sum; no per-cell inverse mass divergence appears. -/
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace LiebFiniteSpinSewing
noncomputable section

theorem actual_AC_L2_marginal_scaled_sup
    (a da : ℝ→ℝ) (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da)
    (t ell : ℝ) (hℓ : 0<ell) :
    Real.sqrt ell*|a t|≤Real.sqrt (∫ z,(a z)^2)+Real.sqrt (∫ z,(da z)^2)*ell := by
  let I := Icc t (t+ell)
  let μ : Measure ℝ := volume.restrict I
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    unfold I; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  let D := Real.sqrt (∫ z,(da z)^2)
  let A := Real.sqrt (∫ z,(a z)^2)
  let q := Real.sqrt ell
  have hq : 0<q := Real.sqrt_pos.mpr hℓ
  have hq2 : q^2=ell := Real.sq_sqrt hℓ.le
  have hD : 0≤D := Real.sqrt_nonneg _
  have hVol (b : ℝ) : (∫ _ : ℝ,b ∂μ)=ell*b := by
    rw [integral_const]
    change (volume.restrict (Icc t (t+ell))).real univ • b=ell*b
    rw [measureReal_restrict_apply_univ,Measure.real_def,Real.volume_Icc,show t+ell-t=ell by ring,
      ENNReal.toReal_ofReal hℓ.le,smul_eq_mul]
  have hI : Integrable (fun z=>|a z|) μ :=
    ((ha.restrict I).norm.integrable (by norm_num : (1:ℝ≥0∞)≤2))
  have hEach (z : ℝ) (hz : z∈I) : |a t|≤|a z|+D*q := by
    have h := actual_AC_abs_increment a da hd hRep t z hz.1
    have hs : Real.sqrt (z-t)≤q := Real.sqrt_le_sqrt (show z-t≤ell by linarith only [hz.2])
    have hstep : |a z-a t|≤D*q := h.trans (mul_le_mul_of_nonneg_left hs hD)
    have ht := abs_add_le (a t-a z) (a z)
    rw [sub_add_cancel,abs_sub_comm] at ht
    linarith only [ht,hstep]
  have hMono := integral_mono_ae (f:=fun _ : ℝ=>|a t|) (g:=fun z=>|a z|+D*q)
    (integrable_const _) (hI.add (integrable_const _)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Icc] with z hz
      exact hEach z hz)
  rw [hVol,integral_add hI (integrable_const _),hVol] at hMono
  have hA := actual_L2_abs_integral_Icc a ha t (t+ell) (by linarith)
  rw [show t+ell-t=ell by ring] at hA
  apply (mul_le_mul_left hq).mp
  calc
    q*(q*|a t|)=ell*|a t| := by rw [←hq2]; ring
    _ ≤ (∫ z,|a z| ∂μ)+ell*(D*q) := hMono
    _ ≤ A*q+ell*(D*q) := add_le_add_right hA _
    _ = q*(A+D*ell) := by ring

theorem actual_AC_marginal_square_homogeneous
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hMass : (∫ z,(a z)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da) (t : ℝ) :
    (a t)^2≤4*Real.sqrt m*Real.sqrt (∫ z,(da z)^2) := by
  let A := Real.sqrt m
  let D := Real.sqrt (∫ z,(da z)^2)
  have hA : 0<A := Real.sqrt_pos.mpr hm
  have hD : 0≤D := Real.sqrt_nonneg _
  have hA2 : A^2=m := Real.sq_sqrt hm.le
  have hBound (ell : ℝ) (hℓ : 0<ell) : Real.sqrt ell*|a t|≤A+D*ell := by
    have h := actual_AC_L2_marginal_scaled_sup a da ha hd hRep t ell hℓ
    rwa [hMass] at h
  change (a t)^2≤4*A*D
  by_cases hDz : D=0
  · rw [hDz,mul_zero]
    by_cases hX : a t=0
    · simp [hX]
    · have hAbs : 0 < |a t| := abs_pos.mpr hX
      let ell := ((A+1)/|a t|)^2
      have hℓ : 0<ell := sq_pos_of_pos (div_pos (by linarith) hAbs)
      have he : Real.sqrt ell*|a t|=A+1 := by
        unfold ell
        rw [Real.sqrt_sq (by positivity),div_mul_cancel₀ _ hAbs.ne']
      have h := hBound ell hℓ
      rw [he,hDz,zero_mul,add_zero] at h
      linarith
  · have hDpos : 0<D := lt_of_le_of_ne hD (Ne.symm hDz)
    let ell := A/D
    have hℓ : 0<ell := div_pos hA hDpos
    have he : D*ell=A := by unfold ell; field_simp [hDz]
    have h := hBound ell hℓ
    rw [he] at h
    have hs := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (by positivity : 0≤A+A)).mpr h
    rw [mul_pow,Real.sq_sqrt hℓ.le,sq_abs] at hs
    have hh := mul_le_mul_of_nonneg_left hs hD
    rw [←mul_assoc,he] at hh
    have hz : A*(a t)^2≤A*(4*A*D) := by nlinarith only [hh]
    exact (mul_le_mul_left hA).mp hz

theorem actual_Harriman_AC_phase_rate_energy
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hMass : (∫ z,(a z)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da) :
    ∃ K≥0,(∀ t,|(a t)^2/m|≤K) ∧ m*K^2=16*(∫ z,(da z)^2) := by
  let A := Real.sqrt m
  let D := Real.sqrt (∫ z,(da z)^2)
  let K := 4*D/A
  have hA : 0<A := Real.sqrt_pos.mpr hm
  have hA2 : A^2=m := Real.sq_sqrt hm.le
  have hD : 0≤D := Real.sqrt_nonneg _
  have hD2 : D^2=(∫ z,(da z)^2) := Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
  refine ⟨K,by unfold K; positivity,?_,?_⟩
  · intro t
    rw [abs_of_nonneg (by positivity : 0≤(a t)^2/m)]
    apply (div_le_iff₀ hm).mpr
    have h := actual_AC_marginal_square_homogeneous a da m hm hMass ha hd hRep t
    have he : K*m=4*A*D := by unfold K; rw [←hA2]; field_simp [hA.ne'] <;> ring
    rw [he]
    exact h
  · unfold K
    rw [div_pow,mul_pow,hA2,hD2]
    field_simp [hm.ne'] <;> ring

theorem actual_harriman_wall_ratio_AC_energy
    {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℝ×Y)) [SigmaFinite μ]
    (a da : ℝ→ℝ) (m : ℝ) (hm : 0<m) (hMass : (∫ z,(a z)^2)=m)
    (ha : MemLp a 2) (hd : MemLp da 2) (hRep : HasACIntervalRepresentation a da)
    (n : ℕ) (f : ℝ×Y→ℝ) (hf : Measurable f)
    (hfI : Integrable (fun x=>(f x)^2) μ) (hfM : (∫ x,(f x)^2 ∂μ)=m)
    (i j : Fin (n+1)) (hij:i≠j) :
    let F (X : Fin (n+1)→ℝ×Y) := (‖normalizedHarrimanSlater a m n f X‖/((X j).1-(X i).1))^2
    Integrable F (Measure.pi (fun _=>μ)) ∧
    (∫ X,F X ∂(Measure.pi (fun _=>μ)))≤
      (16*((((n+1).factorial:ℝ)*(2*Real.pi*(n+1)))^2)/
      (((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)))*(∫ z,(da z)^2) := by
  dsimp only
  obtain ⟨K,hK,hRate,hE⟩ := actual_Harriman_AC_phase_rate_energy a da m hm hMass ha hd hRep
  have hC := actual_AC_interval_representation_continuous a da hd hRep
  have hI := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  have h := actual_harriman_wall_ratio_L2 μ a m K hm hK hC hI hRate n f hf hfI hfM i j hij
  refine ⟨h.1,h.2.trans_eq ?_⟩
  let C := ((n+1).factorial:ℝ)*(2*Real.pi*(n+1))
  let B := ((n+1:ℕ):ℝ)*((n+1).factorial:ℝ)
  have hB : B≠0 := by unfold B; positivity
  calc
    _ = (C^2/B)*(m*K^2) := by unfold C B; ring
    _ = _ := by rw [hE]; unfold C B; ring

#print axioms actual_AC_L2_marginal_scaled_sup
#print axioms actual_AC_marginal_square_homogeneous
#print axioms actual_Harriman_AC_phase_rate_energy
#print axioms actual_harriman_wall_ratio_AC_energy
end
end LiebFiniteSpinSewing
