import MZBernsteinRolloutDraft

open Set Filter MeasureTheory
open scoped ENNReal Interval Matrix Matrix.Norms.Elementwise Topology BigOperators ComplexOrder
namespace MZResidue.Bernstein
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
open FiniteAuxiliary Weighted
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => (E →L[ℂ] E)
local notation "asOp" => TimeJet.timeJetToOp

private noncomputable def cutoffWeight (z : ℂ) (f : ℝ → Mat) (t : ℝ) : Mat :=
  Complex.exp (-z*(t:ℂ)) • f t

private theorem cutoff_weight_integrable {f : ℝ → Mat} {M γ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : ∀ t>0, ‖f t‖≤M*Real.exp (-γ*t))
    (z : ℂ) (hz : 0<γ+z.re) : IntegrableOn (cutoffWeight z f) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (a := -(γ+z.re)) (by linarith) 0).const_mul M).mono' ?_ ?_
  · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).smul hf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold cutoffWeight
    rw [norm_smul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have q := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_nonneg (-z.re*t))
    rw [show -(γ+z.re)*t=-z.re*t+ -γ*t by ring,Real.exp_add]
    exact q.trans_eq (by ring)

theorem observed_finite_bernstein_rollout (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcontU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P → ℂ → Mat) (T : Fin 3 → Mat)
      (V : ℂ → Mat) (Kf K : ℝ → Mat) (F : ℕ → ℝ),
      0<η ∧ (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ k≤2,F k=TimeJet.shiftExactConstant (-η/2) b (asOp ∘ T) k +
        (2*Real.pi:ℝ)⁻¹*(∫ y,‖TimeJet.line (-η/2) y‖^k*‖asOp (V (TimeJet.line (-η/2) y))‖)) ∧
      (∀ t,Kf t=smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,K t=purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∀ z,0<z.re → vectorLaplace K z=(actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      ∀ β>0,3*β<η/2 → ∀ n : ℕ,n≠0 →
        let r := fun p : P => R p 0
        let ω := fun p : P => p.val
        let Tn := logScale β 1 (asOp ∘ Kf)
        let A := modelGenerator (asOp (C 1 0)) (asOp ∘ r) ω β n Tn
        let hA := model_generator_complex (asOp (C 1 0)) (asOp ∘ r) ω β n Tn
        let X := flowMatrix A hA
        let L := modelMatrixKernel r ω β n Tn
        let Hβ := 2*F 0+3*F 1/β+F 2/β^2
        Module.finrank ℂ (BernsteinState (asOp ∘ r) n) =
          Fintype.card I + (∑ p : P,Module.finrank ℂ
            (LinearMap.range (asOp (r p)).toLinearMap))+(n+1)*Fintype.card I ∧
        (∀ t≥0,X t=C 0 t+forwardMatrix (forwardMatrix (C 0) (fun s => K s-L s)) X t) ∧
        ∀ α≥0,α<min β γ →
          let q := weightedL1 α (C 0)*weightedL1 α (fun s => K s-L s)
          let N := (weightedLInf α (C 0)).toReal
          q≤weightedL1 α (C 0)*(Hβ/(2*n))*((2*β-α)⁻¹-(3*β-α)⁻¹) ∧
          (q<1 → weightedLInf α X≤ENNReal.ofReal (N/(1-q)) ∧
            weightedLInf α (fun t => X t-C 0 t)≤ENNReal.ofReal (q*N/(1-q))) := by
  classical
  obtain ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKf,hK,hdef,hmode,⟨A,hA,hKab⟩,hSym,
    Kjet,hJet0,hJetC,hJetD,hJetInt,hJetBound⟩ := TimeJet.actual_fast_time_derivatives_operator_norm
      U J hcontU hcU hu h0 C M γ γ₀ b hM hγ₀ hgap hb hC0 hcont hd hdec
  let F : ℕ→ℝ := fun k => TimeJet.shiftExactConstant (-η/2) b (asOp ∘ T) k +
      (2*Real.pi:ℝ)⁻¹*(∫ y,‖TimeJet.line (-η/2) y‖^k*‖asOp (V (TimeJet.line (-η/2) y))‖)
  have hF (k : ℕ) (hk' : k≤2) : 0≤F k := by
    have hnorm := hJetBound k hk' 0 le_rfl
    rw [mul_zero,Real.exp_zero,mul_one] at hnorm
    exact (norm_nonneg _).trans hnorm
  have hFast (k : ℕ) (hk' : k≤2) (t : ℝ) (ht : 0≤t) :
      ‖asOp (Kjet k t)‖≤F k*Real.exp (-(η/2)*t) := by
    simpa only [neg_div,F] using hJetBound k hk' t ht
  have hω (p : P) : p.val.re=0 := ((hP p.val).mp p.property).1
  have hMode (t : ℝ) : asOp (K t) =
      (∑ p : P,Complex.exp (p.val*(t:ℂ)) • asOp (R p 0))+asOp (Kf t) := by
    rw [hmode]
    simp only [purePoleTerms,map_add,map_sum,map_smul]
  refine ⟨P,η,R,T,V,Kf,K,F,hη,hP,fun _ _=>rfl,hdef,hKf,hK,hmode,hSym,?_⟩
  have hc : ContinuousOn (C 0) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont 0 (by decide) i))
  have hcb (t : ℝ) (ht : 0<t) : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
    (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
      (fun i j => hdec 0 (by decide) i j t ht)
  let M_K := (∑ p : P,‖R p 0‖)+A
  have hMK : 0≤M_K := add_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hA
  have hkb (t : ℝ) (ht : 0<t) : ‖K t‖≤M_K := by
    have hMode : ‖purePoleTerms P (fun p => R p 0) t‖≤∑ p : P,‖R p 0‖ := by
      simpa [purePoleTerms,norm_smul,Complex.norm_exp,Complex.mul_re,
        show ∀ p : P,p.val.re=0 from fun p => ((hP p.val).mp p.property).1] using
        (norm_sum_le Finset.univ (fun p : P => Complex.exp (p.val*(t:ℂ)) • R p 0))
    rw [hmode]
    exact (norm_add_le _ _).trans
      (add_le_add hMode ((hKab t ht).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hA).trans_eq (mul_one _))))
  have hγ : 0<γ := hγ₀.trans hgap
  have hCzero : C 0 0=1 := by
    ext i j
    rw [hC0,compressedEntry,h0,J.inner_map_map,Matrix.one_apply]
    exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun I ℂ).orthonormal i j
  have hGL (z : ℂ) (hz : 0<z.re) : vectorLaplace (C 0) z=actualG U J z := by
    have hi := cutoff_weight_integrable
      ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hcb z (add_pos hγ hz)
    ext i j
    let F : Mat →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => I → ℂ) i)
    have hh := F.integral_comp_comm hi
    change (∫ t : ℝ in Ioi 0, F (cutoffWeight z (C 0) t)) =
      F (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) at hh
    change (∫ t : ℝ in Ioi 0, cutoffWeight z (C 0) t) i j =
      laplace (compressedEntry U J i j) z
    rw [show (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) i j =
      F (∫ t : ℝ in Ioi 0,cutoffWeight z (C 0) t) by rfl, ←hh]
    change laplace (fun t => C 0 t i j) z=laplace (compressedEntry U J i j) z
    simp_rw [hC0]
  let MC := M 0+‖(1:Mat)‖
  have hMC : 0≤MC := add_nonneg (hM 0) (norm_nonneg _)
  have hCb (t : ℝ) (ht : 0≤t) : ‖C 0 t‖≤MC*Real.exp (-γ*t) := by
    by_cases hz : t=0
    · subst t
      rw [hCzero,mul_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_left (hM 0)
    · exact (hcb t (lt_of_le_of_ne ht (Ne.symm hz))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_nonneg _))
  have hkb₀ (t : ℝ) (ht : 0≤t) : ‖K t‖≤M_K := by
    let f := fun s : ℝ => max (‖K s‖-M_K) 0
    have hf : ContinuousOn f (Ici 0) :=
      ContinuousOn.sup' (hK.norm.continuousOn.sub continuousOn_const) continuousOn_const
    have he : EqOn f (fun _ => (0:ℝ)) (Ioi 0) :=
      fun s hs => max_eq_right (sub_nonpos.mpr (hkb s hs))
    have hcl := he.of_subset_closure hf continuousOn_const Ioi_subset_Ici_self
      (by rw [closure_Ioi])
    have q : ‖K t‖-M_K ≤ f t := le_max_left _ _
    rw [hcl ht] at q
    exact sub_nonpos.mp q
  intro β hβ hmargin n hn
  refine ⟨?_,?_⟩
  · rw [bernstein_state_finrank,Module.finrank_eq_card_basis (EuclideanSpace.basisFun I ℂ).toBasis]
    rfl
  apply same_model_bernstein_rollout (C 1 0) (C 0) K (fun p : P => R p 0)
    (fun p : P => p.val) hω (asOp ∘ Kf) (asOp ∘ Kjet 1) (asOp ∘ Kjet 2)
    (η/2) γ (F 0) (F 1) (F 2) MC M_K hγ hMC hc hK hCb hkb₀ hMode
    (fun z hz => by rw [hGL z hz]; exact hSym z hz)
    (fun z hz => by rw [hGL z hz]; exact actualG_right_invertible U J hcontU hcU hu h0 z hz)
    (hF 0 (by decide)) (hF 1 (by decide)) (hF 2 (by decide))
    ?_ (fun t => hJetD 1 (by decide) t)
    ?_ (hFast 1 (by decide)) (hFast 2 (by decide)) β hβ hmargin n hn
  · rw [←hJet0]; exact fun t => hJetD 0 (by decide) t
  · rw [←hJet0]; exact hFast 0 (by decide)

#print axioms observed_finite_bernstein_rollout

end MZResidue.Bernstein
