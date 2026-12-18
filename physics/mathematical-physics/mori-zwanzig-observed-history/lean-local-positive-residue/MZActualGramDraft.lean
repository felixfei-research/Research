import MZCutoffGramOpDraft
import MZCutoffDichotomyDraft

open Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder Interval Matrix
namespace MZResidue.Gram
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

private theorem picardResidue_ne_zero (G R : Mat) (hdet : G.det=0)
    (hr : Set.range R.mulVec={a | G.mulVec a=0}) : R≠0 := by
  intro hzero
  have hinj : Function.Injective G.mulVec := by
    intro a b hab
    apply sub_eq_zero.mp
    have hsub : G.mulVec (a-b)=0 := by rw [Matrix.mulVec_sub,hab,sub_self]
    have hm : a-b∈{a | G.mulVec a=0} := hsub
    rw [←hr] at hm
    obtain ⟨u,hu⟩ := hm
    rwa [hzero,Matrix.zero_mulVec,eq_comm] at hu
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet

theorem observed_actual_operator_gram_lower (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
      (∀ t,Kf t=smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      (∀ t,K t=purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∀ t≥0,‖asOp (Kf t)‖≤F₀*Real.exp ((-η/2)*t)) ∧ Continuous Kf ∧ Continuous K ∧
      (∀ z,0<z.re → vectorLaplace K z=(actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      ∃ X : ℝ → ℝ → Mat,
        (∀ τ≥0,ContinuousOn (X τ) (Ici 0) ∧ X τ 0=1 ∧
          (∀ t≥0,X τ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) (X τ) t) ∧
          (∀ t≥0,X τ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) (X τ) t) ∧
          (∀ t∈Icc (0:ℝ) τ,X τ t=C 0 t) ∧
          (∀ Y : ℝ → Mat,ContinuousOn Y (Ici 0) →
            (∀ t≥0,Y t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) Y t) →
            ∀ t≥0,Y t=X τ t)) ∧
        (P.Nonempty → ∀ S>0, ∀ τ>S,
          let Γ := gramMatrix S (C 0) P (fun p => R p 0)
          ∃ hΓ : Γ.PosDef,∃ lam>0,
            (∃ j,lam=hΓ.1.eigenvalues j) ∧ (∀ j,lam≤hΓ.1.eigenvalues j) ∧
            ∃ s∈Icc (0:ℝ) S,
              Real.sqrt ((P.card:ℝ)*lam/((Fintype.card I:ℝ)*S))-
                (S^2*F₀/2)*Real.exp ((-η/2)*τ) ≤
                ‖asOp (X τ (τ+s)-C 0 (τ+s))‖) := by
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
  have hh (τ : ℝ) (hτ : 0≤τ) :
      ∃ Cτ : ℝ → Mat, ContinuousOn Cτ (Ici 0) ∧ Cτ 0=1 ∧
        (∀ t≥0,Cτ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) Cτ t) ∧
        (∀ t≥0,Cτ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) Cτ t) ∧
        ∀ t∈Icc (0:ℝ) τ,Cτ t=C 0 t := by
    refine actual_sharp_cutoff_variation (C 0) K (C 1 0) γ (M 0) M_K τ hγ (hM 0) hMK
      hτ hc hK hcb hkb ?_ ?_
    · intro z hz
      rw [hGL z hz]
      exact actualG_right_invertible U J hcontU hcU hu h0 z hz
    · intro z hz
      rw [hGL z hz]
      exact hSym z hz
  let X := fun τ : ℝ => if h : 0≤τ then Classical.choose (hh τ h) else fun _ => (1:Mat)
  have hSel (τ : ℝ) (ht : 0≤τ) :
      ContinuousOn (X τ) (Ici 0) ∧ X τ 0=1 ∧
        (∀ t≥0,X τ t=1+forwardMatrix (cutoffIntegratedKernel K (C 1 0) τ) (X τ) t) ∧
        (∀ t≥0,X τ t=C 0 t+forwardMatrix (forwardMatrix (C 0) (discardedKernel K τ)) (X τ) t) ∧
        ∀ t∈Icc (0:ℝ) τ,X τ t=C 0 t := by
    simpa only [X,dif_pos ht] using Classical.choose_spec (hh τ ht)
  refine ⟨P,η,R,T,V,Kf,K,F₀,hη,hF₀,rfl,hdef,hP,hPSD,hmode,hFast,hKf,hK,hSym,X,?_,?_⟩
  · intro τ hτ
    obtain ⟨hXc,hX0,hInt,hVar,hAg⟩ := hSel τ hτ
    exact ⟨hXc,hX0,hInt,hVar,hAg,fun Y hYc hYEq =>
      sharp_cutoff_integrated_solution_unique (C 1 0) τ hK hYc hXc hYEq hInt⟩
  intro hPn S hS τ hτ
  obtain ⟨hXc,hX0,hInt,hVar,hAg⟩ := hSel τ (hS.trans hτ).le
  have hR (p : P) : R p 0≠0 :=
    picardResidue_ne_zero _ _ ((hP p.val).mp p.property).2 (hPSD p).2
  simpa only [neg_div] using exact_operator_first_passage_gram (C 0) (X τ) K Kf P (fun p => R p 0)
    hc hCzero (compressed_operator_contraction U J (C 0) hC0 hcU) hK hKf hmode hR
    (fun p => ((hP p.val).mp p.property).1) S τ (η/2) F₀ hS hτ (by positivity) hF₀
    (fun t ht => by simpa only [neg_div] using hFast t ht) hXc hVar hAg hPn

#print axioms observed_actual_operator_gram_lower
end MZResidue.Gram
