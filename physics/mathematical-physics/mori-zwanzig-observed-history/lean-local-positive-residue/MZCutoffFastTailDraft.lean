import MZCutoffPicardDraft

open Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue
set_option maxHeartbeats 600000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

private theorem fast_discarded_decay {K : ℝ → Mat} {τ a A : ℝ} (hτ : 0≤τ) (ha : 0<a)
    (hA : 0≤A) (hK : ∀ u>0,‖K u‖≤A*Real.exp (-(2*a)*u))
    (u : ℝ) : ‖discardedKernel K τ u‖≤A*Real.exp (-a*u)*Real.exp (-a*τ) := by
  by_cases hu : u≤τ
  · unfold discardedKernel sharpCutoffKernel
    rw [indicator_of_mem (show u∈Iic τ from hu),sub_self,norm_zero]
    positivity
  · have hlt := lt_of_not_ge hu
    unfold discardedKernel sharpCutoffKernel
    rw [indicator_of_notMem (show u∉Iic τ from hu),sub_zero]
    refine (hK u (hτ.trans_lt hlt)).trans ?_
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA

private theorem fast_left_forward_decay {C K : ℝ → Mat} {τ a M A u : ℝ}
    (hτ : 0≤τ) (ha : 0<a) (hM : 0≤M) (hA : 0≤A) (hu : 0≤u)
    (hCb : ∀ t>0,‖C t‖≤M*Real.exp (-a*t))
    (hKb : ∀ t>0,‖K t‖≤A*Real.exp (-(2*a)*t)) :
    ‖forwardMatrix C (discardedKernel K τ) u‖≤
      (Fintype.card I:ℝ)*M*A*(2/a)*Real.exp (-(a/2)*u)*Real.exp (-a*τ) := by
  let W := (Fintype.card I:ℝ)*M*A
  have hW : 0≤W := by positivity
  have hP (s : ℝ) (hs : s∈Ioc (0:ℝ) u) :
      ‖C s*discardedKernel K τ (u-s)‖≤W*Real.exp (-a*u)*Real.exp (-a*τ) := by
    calc
      _ ≤ (Fintype.card I:ℝ)*(‖C s‖*‖discardedKernel K τ (u-s)‖) := mat_norm_mul_dim _ _
      _ ≤ (Fintype.card I:ℝ)*((M*Real.exp (-a*s))*
          (A*Real.exp (-a*(u-s))*Real.exp (-a*τ))) := by
        gcongr
        exacts [hCb s hs.1,fast_discarded_decay hτ ha hA hKb (u-s)]
      _ = _ := by
        rw [show -a*u=(-a*s)+(-a*(u-s)) by ring, Real.exp_add]
        dsimp [W]; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := u) (f := fun s => C s*discardedKernel K τ (u-s))
    (C := W*Real.exp (-a*u)*Real.exp (-a*τ))
    (fun s hs => by rw [uIoc_of_le hu] at hs; exact hP s hs)
  have he : u≤(2/a)*Real.exp ((a/2)*u) := by
    have hh : (a/2)*u≤Real.exp ((a/2)*u) := by
      simpa using Real.pow_div_factorial_le_exp ((a/2)*u) (by positivity) 1
    have ha' : 0<a/2 := by positivity
    have h := (div_le_div_of_nonneg_right hh ha'.le)
    calc
      _ = ((a/2)*u)/(a/2) := by field_simp
      _ ≤ _ := h
      _ = _ := by ring
  unfold forwardMatrix
  simp only [sub_zero,abs_of_nonneg hu] at h
  refine h.trans ?_
  calc
    _ ≤ (W*Real.exp (-a*u)*Real.exp (-a*τ))*((2/a)*Real.exp ((a/2)*u)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      have hn : Real.exp (-a*u)*Real.exp ((a/2)*u)=Real.exp (-(a/2)*u) := by
        rw [←Real.exp_add]; congr 1; ring
      calc
        _ = W*(2/a)*(Real.exp (-a*u)*Real.exp ((a/2)*u))*Real.exp (-a*τ) := by ring
        _ = _ := by rw [hn]

private theorem cutoff_error_pointwise {C K Cτ : ℝ → Mat} {τ a M A B t : ℝ}
    (hτ : 0≤τ) (ha : 0<a) (hM : 0≤M) (hA : 0≤A) (hB : 0≤B) (ht : 0≤t)
    (hCb : ∀ u>0,‖C u‖≤M*Real.exp (-a*u))
    (hKb : ∀ u>0,‖K u‖≤A*Real.exp (-(2*a)*u))
    (hBound : ∀ v∈Icc (0:ℝ) t,‖Cτ v‖≤ B)
    (hvar : ∀ t≥0,Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t) :
    ‖Cτ t-C t‖ ≤ (((Fintype.card I:ℝ)^2*M*A*(4/a^2))*Real.exp (-a*τ))*B := by
  let W := (Fintype.card I:ℝ)^2*M*A*(2/a)*Real.exp (-a*τ)*B
  have hW : 0≤W := by positivity
  have hPt (u : ℝ) (hu : u∈Ioc (0:ℝ) t) :
      ‖forwardMatrix C (discardedKernel K τ) u * Cτ (t-u)‖ ≤ W*Real.exp (-(a/2)*u) := by
    have htu : t-u∈Icc (0:ℝ) t := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1.le⟩
    calc
      _ ≤ (Fintype.card I:ℝ)*(‖forwardMatrix C (discardedKernel K τ) u‖*‖Cτ (t-u)‖) :=
        mat_norm_mul_dim _ _
      _ ≤ (Fintype.card I:ℝ)*(((Fintype.card I:ℝ)*M*A*(2/a)*Real.exp (-(a/2)*u)*Real.exp (-a*τ))*B) := by
        gcongr
        exacts [fast_left_forward_decay hτ ha hM hA hu.1.le hCb hKb,hBound _ htu]
      _ = _ := by dsimp [W]; ring
  have hExp : IntegrableOn (fun u : ℝ => W*Real.exp (-(a/2)*u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(a/2)) (by linarith) 0).const_mul _
  rw [hvar t ht,add_sub_cancel_left]
  unfold forwardMatrix
  calc
    _ ≤ ∫ u : ℝ in 0..t, ‖forwardMatrix C (discardedKernel K τ) u*Cτ (t-u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ u : ℝ in Ioc 0 t, W*Real.exp (-(a/2)*u) := by
      rw [intervalIntegral.integral_of_le ht]
      apply integral_mono_of_nonneg (ae_of_all _ fun u => norm_nonneg _) (hExp.mono_set Ioc_subset_Ioi_self)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hPt u hu
    _ ≤ ∫ u : ℝ in Ioi 0,W*Real.exp (-(a/2)*u) :=
      setIntegral_mono_set hExp (ae_of_all _ fun _ => by positivity)
        (Eventually.of_forall fun u hu => hu.1)
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (a := -(a/2)) (by linarith)]
      simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
      dsimp [W]
      field_simp
      <;> ring

theorem actual_fast_tail_uniform_bound {C K Cτ : ℝ → Mat} {τ a M A : ℝ}
    (hτ : 0≤τ) (ha : 0<a) (hM : 0≤M) (hA : 0≤A)
    (hCb : ∀ t≥0,‖C t‖≤M*Real.exp (-a*t))
    (hKb : ∀ t>0,‖K t‖≤A*Real.exp (-(2*a)*t))
    (hcτ : ContinuousOn Cτ (Ici 0))
    (hvar : ∀ t≥0,Cτ t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) Cτ t)
    (hq : (((Fintype.card I:ℝ)^2*M*A*(4/a^2))*Real.exp (-a*τ))<1) :
    ∀ t≥0,‖Cτ t-C t‖≤
      M*((Fintype.card I:ℝ)^2*M*A*(4/a^2)*Real.exp (-a*τ))/
        (1-((Fintype.card I:ℝ)^2*M*A*(4/a^2)*Real.exp (-a*τ))) := by
  let q := ((Fintype.card I:ℝ)^2*M*A*(4/a^2))*Real.exp (-a*τ)
  have hq₀ : 0≤q := by dsimp [q]; positivity
  intro t ht
  obtain ⟨u,hu,hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) t).Nonempty from ⟨0,le_rfl,ht⟩)
    ((hcτ.mono (fun v hv => hv.1)).norm)
  let B := ‖Cτ u‖
  have hB : 0≤B := norm_nonneg _
  have hm (v : ℝ) (hv : v∈Icc (0:ℝ) t) : ‖Cτ v‖≤B := hMax hv
  have h0 (v : ℝ) (hv : v∈Icc (0:ℝ) t) : ‖Cτ v-C v‖≤q*B :=
    cutoff_error_pointwise hτ ha hM hA hB hv.1 (fun x hx => hCb x hx.le) hKb
      (fun x hx => hm x ⟨hx.1,hx.2.trans hv.2⟩) hvar
  have hB' : B≤M+q*B := by
    change ‖Cτ u‖≤_
    calc
      _ = ‖(Cτ u-C u)+C u‖ := by rw [sub_add_cancel]
      _ ≤ ‖Cτ u-C u‖+‖C u‖ := norm_add_le _ _
      _ ≤ q*B+M := add_le_add (h0 u hu) ((hCb u hu.1).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hu.1])) hM).trans_eq (mul_one _)))
      _ = _ := add_comm _ _
  have hb : B≤M/(1-q) := (le_div_iff₀ (sub_pos.mpr hq)).mpr (by nlinarith)
  exact (h0 t ⟨ht,le_rfl⟩).trans
    ((mul_le_mul_of_nonneg_left hb hq₀).trans_eq (by dsimp [q]; ring))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

/-- No-pole side of the original cutoff theorem: the constructed sharp-cutoff
solutions converge with a single exponential error bound uniform in all time. -/
theorem observed_no_pole_sharp_cutoff_convergence (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous K ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      (¬P.Nonempty → ∃ (a B T : ℝ),0<a ∧ 0≤B ∧ 0≤T ∧
        ∀ τ≥T, ∃ Cτ : ℝ → Mat,
          ContinuousOn Cτ (Ici 0) ∧ Cτ 0=1 ∧
          (∀ t≥0,Cτ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) Cτ t) ∧
          (∀ t≥0,Cτ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) Cτ t) ∧
          (∀ t∈Icc (0:ℝ) τ,Cτ t=C 0 t) ∧
          ∀ t≥0,‖Cτ t-C 0 t‖≤B*Real.exp (-a*τ)) := by
  obtain ⟨P,η,R,Kf,K,hη,hP,hPSD,hKf,hK,hmode,⟨A,hA,hKb⟩,hSym,hC0',hCeq,hExist⟩ :=
    observed_memory_sharp_cutoff_variation U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  refine ⟨P,η,R,Kf,K,hη,hP,hPSD,hK,hSym,?_⟩
  intro hnp
  have hE : IsEmpty P := ⟨fun p => hnp ⟨p.val,p.property⟩⟩
  let a := min γ (η/4)
  have ha : 0<a := lt_min (hγ₀.trans hgap) (by linarith)
  have haγ : a≤γ := min_le_left _ _
  have haη : 2*a≤η/2 := by have H : a≤η/4 := min_le_right _ _; linarith
  let MC := M 0+‖(1:Mat)‖
  have hMC : 0≤MC := add_nonneg (hM 0) (norm_nonneg _)
  have hCbound (t : ℝ) (ht : 0≤t) : ‖C 0 t‖≤MC*Real.exp (-a*t) := by
    by_cases hz : t=0
    · subst t
      rw [hC0',mul_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_left (hM 0)
    · have hp : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
      have hB : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
        (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
          (fun i j => hdec 0 (by decide) i j t hp)
      exact hB.trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg (1:Mat)))
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr haγ) ht]))
        (Real.exp_nonneg _) hMC)
  have hFast (t : ℝ) (ht : 0<t) : ‖K t‖≤A*Real.exp (-(2*a)*t) := by
    have h0m : purePoleTerms P (fun p => R p 0) t=0 := by simp [purePoleTerms]
    rw [hmode,h0m,zero_add]
    exact (hKb t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr haη) ht.le])) hA)
  let Q := (Fintype.card I:ℝ)^2*MC*A*(4/a^2)
  have hQ : 0≤Q := by positivity
  have hLim : Tendsto (fun τ : ℝ => Q*Real.exp (-a*τ)) atTop (𝓝 0) := by
    have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_id)
    simpa [Function.comp_def,neg_mul] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => Q) atTop (𝓝 Q)).mul H
  obtain ⟨T,hSmall⟩ : ∃ T : ℝ,∀ τ≥T, Q*Real.exp (-a*τ)<1/2 :=
    eventually_atTop.mp (hLim.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨a,2*MC*Q,max T 0,ha,by positivity,le_max_right _ _,?_⟩
  intro τ hτ
  have hτ0 : 0≤τ := (le_max_right _ _).trans hτ
  have hQsmall := hSmall τ ((le_max_left _ _).trans hτ)
  obtain ⟨Cτ,hcτ,hcτ0,heq,hvar,hag⟩ := hExist τ hτ0
  refine ⟨Cτ,hcτ,hcτ0,heq,hvar,hag,?_⟩
  intro t ht
  let q := Q*Real.exp (-a*τ)
  have hb : ‖Cτ t-C 0 t‖≤MC*q/(1-q) :=
    actual_fast_tail_uniform_bound hτ0 ha hMC hA hCbound hFast hcτ hvar (by linarith) t ht
  refine hb.trans ?_
  have hq₀ : 0≤q := by positivity
  have hden : 0<1-q := by linarith
  calc
    _ ≤ 2*(MC*q) := (div_le_iff₀ hden).mpr (by
      have hh : 0≤(MC*q)*(1-2*q) := mul_nonneg (mul_nonneg hMC hq₀) (by linarith)
      nlinarith)
    _ = _ := by dsimp [q]; ring

#print axioms observed_no_pole_sharp_cutoff_convergence
end MZResidue
