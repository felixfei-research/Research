import MZWeightedActualFamilyDraft
import MZWeightedOperatorDraft

open Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder Interval ENNReal Matrix
namespace MZResidue.Weighted
set_option maxHeartbeats 2400000
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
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

local notation "Op" => E →L[ℂ] E

theorem observed_weighted_response_input (C : ℝ → Mat) (M γ α : ℝ)
    (hM : 0≤M) (hα : α<γ) (hC : ContinuousOn C (Ici 0))
    (hB : ∀ t≥0,‖C t‖≤M*Real.exp (-γ*t)) :
    IntegrableOn (fun s => ‖weight α C s‖) (Ioi 0) ∧ weightedLInf α C≠⊤ := by
  let L : Mat →L[ℂ] Op := asOp
  let A := ‖L‖*M
  have hA : 0≤A := by positivity
  have hb (t : ℝ) (ht : 0≤t) : ‖weight α C t‖≤A*Real.exp ((α-γ)*t) := by
    rw [weight_norm]
    calc
      _ ≤ Real.exp (α*t)*(‖L‖*‖C t‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.exp_nonneg _)
      _ ≤ Real.exp (α*t)*(‖L‖*(M*Real.exp (-γ*t))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB t ht) (ContinuousLinearMap.opNorm_nonneg L))
          (Real.exp_nonneg _)
      _ = _ := by
        dsimp [A]
        rw [show Real.exp (α*t)*(‖L‖*(M*Real.exp (-γ*t))) =
          (‖L‖*M)*(Real.exp (α*t)*Real.exp (-γ*t)) by ring,←Real.exp_add]
        congr 2
        ring
  constructor
  · refine ((integrableOn_exp_mul_Ioi (a := α-γ) (by linarith) 0).const_mul A).mono' ?_ ?_
    · exact ((weight_continuousOn α C _ hC).mono Ioi_subset_Ici_self).norm.aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact hb t ht.le
  · refine ((weightedLInf_le_of_pointwise α C A ?_).trans_lt ENNReal.ofReal_lt_top).ne
    intro t ht
    exact (hb t ht).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα.le) ht)))

theorem observed_weighted_pole_preserving_cutoff (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
      (V : ℂ → Mat) (Kf K : ℝ → Mat) (F₀ : ℝ), 0<η ∧ 0≤F₀ ∧
      (F₀ = TimeJet.shiftExactConstant (-η/2) b (asOp ∘ T) 0 + (2*Real.pi:ℝ)⁻¹*
        (∫ y,‖TimeJet.line (-η/2) y‖^0*‖asOp (V (TimeJet.line (-η/2) y))‖)) ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ t,Kf t=smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,K t=purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∀ z,0<z.re → vectorLaplace K z=(actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      ∃ X : ℝ → ℝ → Mat, ∀ τ≥0,
        let Mode := purePoleTerms P (fun p => R p 0)
        let B := fun t => cutoffIntegratedKernel Kf (C 1 0) τ t - ∫ s in (0:ℝ)..t,Mode s
        ContinuousOn (X τ) (Ici 0) ∧ X τ 0=1 ∧
        (∀ t≥0,X τ t=C 0 t+forwardMatrix
          (forwardMatrix (C 0) (fun s => K s-(Mode s+sharpCutoffKernel Kf τ s))) (X τ) t) ∧
        (∀ t≥0,X τ t=1+forwardMatrix B (X τ) t) ∧
        (∀ Y : ℝ → Mat,ContinuousOn Y (Ici 0) →
          (∀ t≥0,Y t=1+forwardMatrix B Y t) → ∀ t≥0,Y t=X τ t) ∧
        ∀ α≥0, α<min γ (η/2) →
          let q := weightedL1 α (C 0)*weightedL1 α (fun s => K s-(Mode s+sharpCutoffKernel Kf τ s))
          let N := (weightedLInf α (C 0)).toReal
          q ≤ weightedL1 α (C 0)*F₀*Real.exp (-((η/2)-α)*τ)/((η/2)-α) ∧
          (q<1 →
            weightedLInf α (X τ)≤ENNReal.ofReal (N/(1-q)) ∧
            weightedLInf α (fun t => X τ t-C 0 t)≤ENNReal.ofReal (q*N/(1-q))) := by
  classical
  obtain ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKf,hK,hdef,hmode,⟨A,hA,hKab⟩,hSym,
    Kjet,hJet0,hJetC,hJetD,hJetInt,hJetBound⟩ :=
    TimeJet.actual_fast_time_derivatives_operator_norm U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  let F₀ := TimeJet.shiftExactConstant (-η/2) b (asOp ∘ T) 0 + (2*Real.pi:ℝ)⁻¹*
    (∫ y,‖TimeJet.line (-η/2) y‖^0*‖asOp (V (TimeJet.line (-η/2) y))‖)
  have hFast (t : ℝ) (ht : 0≤t) :
      ‖asOp (Kf t)‖≤F₀*Real.exp ((-η/2)*t) := by
    rw [←hJet0]
    exact hJetBound 0 (by decide) t ht
  have hF₀ : 0≤F₀ := by
    have hNorm := hFast 0 le_rfl
    rw [mul_zero,Real.exp_zero,mul_one] at hNorm
    exact (norm_nonneg (asOp (Kf 0))).trans hNorm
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
  let Mode := purePoleTerms P (fun p => R p 0)
  have hm : Continuous Mode := by unfold Mode purePoleTerms; fun_prop
  let MC := M 0+‖(1:Mat)‖
  have hMC : 0≤MC := add_nonneg (hM 0) (norm_nonneg _)
  have hCb (t : ℝ) (ht : 0≤t) : ‖C 0 t‖≤MC*Real.exp (-γ*t) := by
    by_cases hz : t=0
    · subst t
      rw [hCzero,mul_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_left (hM 0)
    · exact (hcb t (lt_of_le_of_ne ht (Ne.symm hz))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (Real.exp_nonneg _))
  obtain ⟨X,hX⟩ := corrected_family_from_actual_kernel (C 0) K Kf Mode (C 1 0)
    γ (η/2) MC A M_K hγ (by positivity) hMC hA hc hK hKf hm hmode hCzero hCb
    (fun t ht => by simpa only [neg_div] using hKab t ht) hkb
    (fun z hz => by rw [hGL z hz]; exact hSym z hz)
    (fun z hz => by rw [hGL z hz]; exact actualG_right_invertible U J hcontU hcU hu h0 z hz)
  refine ⟨P,η,R,T,V,Kf,K,F₀,hη,hF₀,rfl,hP,hdef,hKf,hK,hmode,hSym,X,?_⟩
  intro τ hτ
  obtain ⟨hXc,hX0,hXv,hXi,hXu,hXagree⟩ := hX τ hτ
  have htail : (fun s => K s-(purePoleTerms P (fun p => R p 0) s+sharpCutoffKernel Kf τ s)) = discardedKernel Kf τ := by
    funext s
    rw [hmode s]
    unfold discardedKernel
    abel
  refine ⟨hXc,hX0,?_,hXi,hXu,?_⟩
  · intro t ht
    simpa only [htail] using hXv t ht
  intro α hα hαmin
  have hαγ := hαmin.trans_le (min_le_left γ (η/2))
  have hαη := hαmin.trans_le (min_le_right γ (η/2))
  obtain ⟨hCi,hCfinite⟩ := observed_weighted_response_input (C 0) MC γ α hMC hαγ hc hCb
  obtain ⟨hEi,hEb⟩ := exact_weighted_discarded_tail α (η/2) τ F₀ Kf hτ hαη hKf hF₀
    (fun t ht => by simpa only [neg_div] using hFast t ht)
  simp only [htail]
  refine ⟨(mul_le_mul_of_nonneg_left hEb ?_).trans_eq ?_,?_⟩
  · exact integral_nonneg (fun _ => norm_nonneg _)
  · ring
  · intro hq
    exact (weighted_cutoff_exact_bounds α τ (C 0) Kf (X τ) hτ hc hKf hXc
      (actual_tail_convolution_continuous (C 0) Kf τ hτ hc hKf) hCi hEi hCfinite hXv hq).2

#print axioms observed_weighted_pole_preserving_cutoff
end MZResidue.Weighted
