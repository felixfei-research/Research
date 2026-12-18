import MZCutoffGramDraft

open Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder Interval Matrix
namespace MZResidue.Gram
set_option maxHeartbeats 1200000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "asOp" => TimeJet.timeJetToOp
local notation "Op" => (E →L[ℂ] E)

private theorem asOp_mul (A B : Mat) : asOp (A*B)=(asOp A).comp (asOp B) := by
  simp only [TimeJet.timeJetToOp_apply,map_mul]
  rfl

theorem compressed_operator_actual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (C : ℝ → Mat)
    (hC : ∀ t i j, C t i j=compressedEntry U J i j t) (t : ℝ) :
    asOp (C t) = J.toContinuousLinearMap.adjoint.comp ((U t).comp J.toContinuousLinearMap) := by
  let A := J.toContinuousLinearMap.adjoint.comp ((U t).comp J.toContinuousLinearMap)
  rw [TimeJet.timeJetToOp_apply]
  apply (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm.injective
  change (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) (C t)) =
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm A
  rw [StarAlgEquiv.symm_apply_apply]
  change C t = LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℂ) (A : E →ₗ[ℂ] E)
  ext i j
  rw [LinearMap.toMatrixOrthonormal_apply_apply,hC]
  simp [compressedEntry,e,A,OrthonormalBasis.repr_apply_apply,ContinuousLinearMap.adjoint_inner_right]

theorem compressed_operator_contraction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (C : ℝ → Mat)
    (hC : ∀ t i j, C t i j=compressedEntry U J i j t)
    (hU : ∀ s≥0,∀ v,‖U s v‖≤‖v‖) (t : ℝ) (ht : 0≤t) :
    ‖asOp (C t)‖≤1 := by
  have hJ : ‖J.toContinuousLinearMap‖≤1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun x => by simp)
  have hU' : ‖U t‖≤1 := ContinuousLinearMap.opNorm_le_bound _
    zero_le_one (fun x => by simpa using hU t ht x)
  rw [compressed_operator_actual U J C hC t]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul hJ ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hU' hJ (norm_nonneg _) zero_le_one)) (norm_nonneg _) zero_le_one).trans_eq (by norm_num)

private theorem op_inner_integrable {C F : ℝ → Mat} (hC : ContinuousOn C (Ici 0))
    (hF : ContinuousOn F (Ici 0)) (x : ℝ) (hx : 0≤x) :
    IntervalIntegrable (fun y => C (x-y)*F y) volume 0 x := by
  apply ContinuousOn.intervalIntegrable_of_Icc hx
  exact (hC.comp (continuous_const.sub continuous_id).continuousOn
    (fun y hy => sub_nonneg.mpr hy.2)).mul (hF.mono fun y hy => hy.1)

theorem operator_triangle_bound (C F : ℝ → Mat) (s M : ℝ) (hs : 0≤s) (hM : 0≤M)
    (hC : ContinuousOn C (Ici 0)) (hF : ContinuousOn F (Ici 0))
    (hc : ∀ r∈Icc (0:ℝ) s, ‖asOp (C r)‖≤1)
    (hf : ∀ r∈Icc (0:ℝ) s, ‖asOp (F r)‖≤M) :
    ‖asOp (firstPassTriangle C F s)‖≤s^2*M/2 := by
  let B := fun x : ℝ => ∫ y : ℝ in 0..x,C (x-y)*F y
  have hB (x : ℝ) (hx : x∈Icc (0:ℝ) s) : ‖asOp (B x)‖≤M*x := by
    unfold B
    rw [←(asOp : Mat →L[ℂ] Op).intervalIntegral_comp_comm (op_inner_integrable hC hF x hx.1)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (C := M) (f := fun y => asOp (C (x-y)*F y))
      (fun y hy => by
        rw [uIoc_of_le hx.1] at hy
        change ‖asOp (C (x-y)*F y)‖≤M
        rw [asOp_mul]
        apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
        have hl : x-y∈Icc (0:ℝ) s := ⟨sub_nonneg.mpr hy.2,(sub_le_self _ hy.1.le).trans hx.2⟩
        have hr : y∈Icc (0:ℝ) s := ⟨hy.1.le,hy.2.trans hx.2⟩
        exact (mul_le_mul (hc _ hl) (hf _ hr) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    simpa [abs_of_nonneg hx.1] using hh
  let Ce := fun t => C (max 0 t)
  let Fe := fun t => F (max 0 t)
  have hCe : Continuous Ce :=
    hC.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hFe : Continuous Fe :=
    hF.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hbcont' : Continuous (fun x : ℝ => ∫ y : ℝ in 0..x,Ce (x-y)*Fe y) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_id
    exact (hCe.comp (continuous_fst.sub continuous_snd)).mul (hFe.comp continuous_snd)
  have hbcont : ContinuousOn B (Icc 0 s) := by
    apply hbcont'.continuousOn.congr
    intro x hx
    unfold B
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hx.1] at hy
    simp [Ce,Fe,max_eq_right hy.1,max_eq_right (sub_nonneg.mpr hy.2)]
  have hBouter : ContinuousOn (fun x => B x*C (s-x)) (Icc 0 s) :=
    hbcont.mul (hC.comp (continuous_const.sub continuous_id).continuousOn
      (fun x hx => sub_nonneg.mpr hx.2))
  change ‖asOp (∫ x in (0:ℝ)..s,B x*C (s-x))‖ ≤ _
  rw [←(asOp : Mat →L[ℂ] Op).intervalIntegral_comp_comm (hBouter.intervalIntegrable_of_Icc hs)]
  refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
  calc
    _ ≤ ∫ x in (0:ℝ)..s,M*x := by
      apply intervalIntegral.integral_mono_on hs
        (((asOp : Mat →L[ℂ] Op).continuous.comp_continuousOn hBouter).norm.intervalIntegrable_of_Icc hs)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      intro x hx
      change ‖asOp (B x*C (s-x))‖≤M*x
      rw [asOp_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hB x hx) (hc _ ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩)
          (norm_nonneg _) (mul_nonneg hM hx.1)).trans_eq (mul_one _))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        show (∫ x : ℝ in (0:ℝ)..s,x) = ∫ x : ℝ in (0:ℝ)..s,x^1 by simp,integral_pow]
      ring


theorem exact_operator_first_passage_gram [Nonempty I]
    (C X K Kf : ℝ → Mat) (P : Finset ℂ) (R : P → Mat)
    (hC : ContinuousOn C (Ici 0)) (hC₀ : C 0=1) (hc : ∀ t≥0,‖asOp (C t)‖≤1)
    (hK : Continuous K) (hKf : Continuous Kf) (hmode : ∀ t,K t=purePoleTerms P R t+Kf t)
    (hR : ∀ p : P,R p≠0) (him : ∀ p : P,p.val.re=0)
    (S τ a F₀ : ℝ) (hS : 0<S) (hτ : S<τ) (ha : 0<a) (hF₀ : 0≤F₀)
    (hfast : ∀ t≥0,‖asOp (Kf t)‖≤F₀*Real.exp (-a*t))
    (hX : ContinuousOn X (Ici 0))
    (hv : ∀ t≥0,X t=C t+forwardMatrix (forwardMatrix C (discardedKernel K τ)) X t)
    (hag : ∀ t∈Icc (0:ℝ) τ,X t=C t)
    (hP : P.Nonempty) :
    let Γ := gramMatrix S C P R
    ∃ hΓ : Γ.PosDef,∃ lam>0,
      (∃ j, lam=hΓ.1.eigenvalues j) ∧ (∀ j, lam≤hΓ.1.eigenvalues j) ∧
      ∃ s∈Icc (0:ℝ) S,
        Real.sqrt ((P.card:ℝ)*lam/((Fintype.card I:ℝ)*S))-
          (S^2*F₀/2)*Real.exp (-a*τ) ≤ ‖asOp (X (τ+s)-C (τ+s))‖ := by
  classical
  letI : Nonempty P := ⟨⟨hP.choose,hP.choose_spec⟩⟩
  let Γ := gramMatrix S C P R
  have hΓ : Γ.PosDef := gramMatrix_posDef S C P R hS hC hC₀ hR
  obtain ⟨lam,hlam,lameig,lammin,hlamlow⟩ := smallest_eigen_bound Γ hΓ
  refine ⟨hΓ,lam,hlam,lameig,lammin,?_⟩
  let θ := fun j : P => Complex.exp (j.val*(τ:ℂ))
  let L := fun s => firstPassTriangle C (phaseFamily P R θ) s
  let err := fun s => X (τ+s)-C (τ+s)
  let δ := (S^2*F₀/2)*Real.exp (-a*τ)
  have hδ : 0≤δ := by positivity
  have hτ0 : 0<τ := hS.trans hτ
  have hθ : ∀ j : P,‖θ j‖=1 := by
    intro j
    dsimp [θ]
    rw [Complex.norm_exp]
    simp [Complex.mul_re,him j]
  have hθN : ∑ j : P,‖θ j‖^2 = (P.card:ℝ) := by
    simp [hθ,Fintype.card_coe]
  have hkShift : Continuous (fun y : ℝ => Kf (τ+y)) :=
    hKf.comp (continuous_const.add continuous_id)
  have hPhaseC : Continuous (phaseFamily P R θ) := by unfold phaseFamily; fun_prop
  have hDiff (s : ℝ) (hs : s∈Icc (0:ℝ) S) :
      ‖asOp (err s-L s)‖≤δ := by
    have hp := actual_first_passage_triangle C X K τ s hτ0.le hs.1
      (hs.2.trans hτ.le) hC hX hK hv hag
    have hpk (y : ℝ) : K (τ+y)=phaseFamily P R θ y+Kf (τ+y) := by
      rw [hmode]
      unfold purePoleTerms phaseFamily
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp [θ,Complex.ofReal_add,mul_add,Complex.exp_add]
    simp_rw [hpk] at hp
    change ‖asOp ((X (τ+s)-C (τ+s))-L s)‖≤_
    rw [hp,firstPassTriangle_add C _ _ s hs.1 hC hPhaseC.continuousOn hkShift.continuousOn]
    change ‖asOp (L s + firstPassTriangle C (fun y => Kf (τ+y)) s - L s)‖≤_
    rw [add_sub_cancel_left]
    have hF (v : ℝ) (hv : v∈Icc (0:ℝ) s) : ‖asOp (Kf (τ+v))‖≤F₀*Real.exp (-a*τ) := by
      refine (hfast _ (add_nonneg hτ0.le hv.1)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [mul_nonneg ha.le hv.1])) hF₀
    refine (operator_triangle_bound C (fun y => Kf (τ+y)) s (F₀*Real.exp (-a*τ))
      hs.1 (by positivity) hC hkShift.continuousOn (fun r hr => hc r hr.1) hF).trans ?_
    dsimp [δ]
    calc
      _ ≤ S^2*(F₀*Real.exp (-a*τ))/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hs.1 hs.2 2) (by positivity)) (by norm_num)
      _ = _ := by ring
  have hErrC : ContinuousOn err (Icc 0 S) := by
    exact (hX.comp (continuous_const.add continuous_id).continuousOn
      (fun s hs => add_nonneg hτ0.le hs.1)).sub
      (hC.comp (continuous_const.add continuous_id).continuousOn
        (fun s hs => add_nonneg hτ0.le hs.1))
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) S).Nonempty from ⟨0,le_rfl,hS.le⟩)
    ((asOp : Mat →L[ℂ] Op).continuous.comp_continuousOn hErrC).norm
  let B := ‖asOp (err u)‖+δ
  have hB : 0≤B := add_nonneg (norm_nonneg _) hδ
  have hL (s : ℝ) (hs : s∈Icc (0:ℝ) S) : ‖asOp (L s)‖≤B := by
    have hE : ‖asOp (err s)‖≤‖asOp (err u)‖ := hmax hs
    have hD := hDiff s hs
    have hN : ‖asOp (L s) - asOp (err s)‖≤δ := by
      rw [norm_sub_rev,←map_sub]
      exact hD
    calc
      _ = ‖asOp (L s)-asOp (err s)+asOp (err s)‖ := by rw [sub_add_cancel]
      _ ≤ ‖asOp (L s)-asOp (err s)‖+‖asOp (err s)‖ := norm_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
  have hcL : ContinuousOn L (Icc 0 S) :=
    (firstPassTriangle_continuousOn hC hPhaseC.continuousOn).mono (fun s hs => hs.1)
  have hInt : IntervalIntegrable (fun s => hsSq (L s)) volume 0 S := by
    apply ContinuousOn.intervalIntegrable_of_Icc hS.le
    unfold hsSq
    exact continuousOn_finset_sum _ (fun i _ => continuousOn_finset_sum _ (fun j _ =>
      ((((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hcL).norm).pow 2))
  have hUp : (∫ s in (0:ℝ)..S,hsSq (L s))≤(Fintype.card I:ℝ)*S*B^2 := by
    calc
      _ ≤ ∫ s in (0:ℝ)..S,(Fintype.card I:ℝ)*B^2 := by
        apply intervalIntegral.integral_mono_on hS.le hInt
          (continuous_const.intervalIntegrable _ _)
        intro s hs
        exact (hsSq_le_operator (L s)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hL s hs) 2) (by positivity))
      _ = _ := by rw [intervalIntegral.integral_const]; simp; ring
  have hLow := hlamlow θ
  rw [hθN,exact_gram_quadratic S C P R hS.le hC θ,Complex.ofReal_re] at hLow
  have hD : 0<(Fintype.card I:ℝ)*S := by positivity
  have hSq : (P.card:ℝ)*lam/((Fintype.card I:ℝ)*S)≤B^2 :=
    (div_le_iff₀ hD).mpr (by linarith [hLow.trans hUp])
  have hRoot := (Real.sqrt_le_iff).mpr ⟨hB,hSq⟩
  exact ⟨u,hu,sub_le_iff_le_add.mpr hRoot⟩

end MZResidue.Gram
