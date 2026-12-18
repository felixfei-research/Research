import MZRealObservedFromSymbolDraft
import MZTimeJetMapDraft

open Set Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise Interval
namespace MZResidue.FiniteAuxiliary.RealData
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 170000

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "op" => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)

theorem real_compressed_response (U : ℝ → H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H) (S : H→L[ℝ] H)
    (hInner : ∀ u v,inner ℂ (S u) (S v)=star (inner ℂ u v))
    (hcomm : ∀ t≥0,∀ v,S (U t v)=U t (S v))
    (hfix : ∀ i,S (J (e i))=J (e i))
    (C : ℝ→Mat) (hC : ∀ t i j,C t i j=compressedEntry U J i j t) :
    ∀ t≥0,conjMatrix (C t)=C t := by
  intro t ht
  ext i j
  simp only [conj_matrix_entry,hC,compressedEntry]
  rw [←hInner,hfix,hcomm t ht,hfix]

private theorem axis_laplace_eq_response (U : ℝ → H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H)
    (C : ℝ→Mat) (γ M : ℝ) (hγ : 0<γ) (hcont : ContinuousOn C (Ici 0))
    (hdec : ∀ t>0,‖C t‖≤M*Real.exp (-γ*t))
    (hC : ∀ t i j,C t i j=compressedEntry U J i j t)
    (z : ℂ) (hz : 0≤z.re) :
    vectorLaplace C z=actualG U J z := by
  have hi := vectorLaplace_integrable (hcont.mono Ioi_subset_Ici_self) hdec z
    (add_pos_of_pos_of_nonneg hγ hz)
  ext i j
  let F : Mat →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => I → ℂ) i)
  have hh := F.integral_comp_comm hi
  change (∫ t : ℝ in Ioi 0,F (Complex.exp (-z*(t:ℂ)) • C t)) =
    F (∫ t : ℝ in Ioi 0,Complex.exp (-z*(t:ℂ)) • C t) at hh
  change F (∫ t : ℝ in Ioi 0,Complex.exp (-z*(t:ℂ)) • C t) =
    laplace (compressedEntry U J i j) z
  rw [←hh]
  change laplace (fun t => C t i j) z=laplace (compressedEntry U J i j) z
  simp_rw [hC]

/-- Original real observed semigroup version of the finite real rollout
statement. It derives the actual pole pairing from the real compression and
does not take either realness of the reconstructed memory or its residues
as an input. -/
theorem actual_real_semigroup_bernstein_rollout
    (U : ℝ → H→L[ℂ] H) (J : E→ₗᵢ[ℂ] H) (S : H→L[ℝ] H)
    (hInner : ∀ u v,inner ℂ (S u) (S v)=star (inner ℂ u v))
    (hcomm : ∀ t≥0,∀ v,S (U t v)=U t (S v)) (hfix : ∀ i,S (J (e i))=J (e i))
    (hcontU : ∀ v,ContinuousOn (fun s => U s v) (Ici 0))
    (hcU : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (C : ℕ → ℝ → Mat) (M : ℕ → ℝ) (γ γ₀ b : ℝ)
    (hM : ∀ k,0≤M k) (hγ₀ : 0<γ₀) (hgap : γ₀<γ) (hb : γ₀<b)
    (hC0 : ∀ t i j, C 0 t i j=compressedEntry U J i j t)
    (hcont : ∀ k≤6,∀ i j,ContinuousOn (fun t => C k t i j) (Ici 0))
    (hd : ∀ k<6,∀ i j t,0<t → HasDerivAt (fun s => C k s i j) (C (k+1) t i j) t)
    (hdec : ∀ k≤6,∀ i j t,0<t → ‖C k t i j‖≤M k*Real.exp (-γ*t)) :
    ∃ (P : Finset ℂ) (η : ℝ) (R : P→ℂ→Mat) (T : Fin 3→Mat) (V : ℂ→Mat) (K Kf : ℝ→Mat),
      0<η ∧ (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      Continuous K ∧ Continuous Kf ∧
      (∀ t,Kf t=smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      (∀ t,K t=MZResidue.purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∀ z,0<z.re → vectorLaplace K z=(actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      ∃ σ : P≃P,Function.Involutive σ ∧ (∀ p : P,(σ p).val=star p.val) ∧
        ∃ hR : ∀ p : P,conjMatrix (R (σ p) 0)=R p 0,
          (∀ t≥0,conjMatrix (Kf t)=Kf t) ∧
          ∀ β>0,∀ n : ℕ,
            let Sj := euclideanConj (I := I)
            let r := fun p : P => op (R p 0)
            let ω := fun p : P => p.val
            let Cj := modelConjugation r Sj σ
              (fun p v => euclidean_conj_matrix (R p 0) (R (σ p) 0)
                (fun i j => congrArg (fun A : Mat => A i j) (hR p)) v) n
            let Tn := Bernstein.logScale β 1 (fun t=> op (Kf t))
            let A := modelGenerator (op (C 1 0)) r ω β n Tn
            ∃ Ar : fixedReal Cj →L[ℝ] fixedReal Cj,
              Module.finrank ℝ (fixedReal Cj)=Fintype.card I+
                (∑ p : P,Module.finrank ℂ (LinearMap.range (r p).toLinearMap))+(n+1)*Fintype.card I ∧
              ∃ input : fixedReal Sj → fixedReal Cj,∀ v : fixedReal Sj,∀ t≥0,
                (input v : BernsteinState r n)=((v:E),0) ∧
                (flow Ar t (input v) : BernsteinState r n)=flow A t ((v:E),0) ∧
                Sj ((flow A t ((v:E),0)).1)=(flow A t ((v:E),0)).1 := by
  classical
  obtain ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKf,hK,hdef,hmode,⟨A,hA,hKab⟩,hSym,hJet⟩ :=
    TimeJet.actual_fast_time_derivatives_operator_norm
      U J hcontU hcU hu h0 C M γ γ₀ b hM hγ₀ hgap hb hC0 hcont hd hdec
  have hγ : 0<γ := hγ₀.trans hgap
  have hc (k : ℕ) (hk : k≤6) : ContinuousOn (C k) (Ici 0) :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hcont k hk i))
  have hcb (t : ℝ) (ht : 0<t) : ‖C 0 t‖≤M 0*Real.exp (-γ*t) :=
    (Matrix.norm_le_iff (mul_nonneg (hM 0) (Real.exp_nonneg _))).mpr
      (fun i j => hdec 0 (by decide) i j t ht)
  have hGL := axis_laplace_eq_response U J (C 0) γ (M 0) hγ (hc 0 (by decide)) hcb hC0
  have hDet (z : ℂ) (hz : 0<z.re) : (vectorLaplace (C 0) z).det≠0 := by
    rw [hGL z hz.le]
    exact actualG_right_invertible U J hcontU hcU hu h0 z hz
  have hP' (z : ℂ) : z∈P ↔ z.re=0 ∧ (vectorLaplace (C 0) z).det=0 := by
    rw [hP z]
    constructor <;> rintro ⟨hre,hdet⟩ <;> refine ⟨hre,?_⟩
    · rwa [hGL z hre.ge]
    · rwa [hGL z hre.ge] at hdet
  have hSym' (z : ℂ) (hz : 0<z.re) :
      vectorLaplace K z=(vectorLaplace (C 0) z)⁻¹-z • (1:Mat)+C 1 0 := by
    rw [hGL z hz.le]
    exact hSym z hz
  have hCr := real_compressed_response U J S hInner hcomm hfix (C 0) hC0
  have hDr := real_drift_from_real_response (C 0) (C 1) hCr (hc 1 (by decide))
    (fun i j t ht => hd 0 (by decide) i j t ht)
  have hFb (t : ℝ) (ht : 0<t) : ‖Kf t‖≤A*Real.exp (-(η/2)*t) := by
    simpa only [neg_div] using hKab t ht
  obtain ⟨σ,hσ,hω,hPair,hkr⟩ := real_data_from_original_symbol (C 1 0) (C 0) K Kf γ (M 0)
    (η/2) A hγ (by positivity) (hc 0 (by decide)) hK hKf hCr hDr hcb hFb hA hDet hSym'
    P (fun p=>R p 0) hP' hmode
  have hR (p : P) : conjMatrix (R (σ p) 0)=R p 0 := by simpa only [hσ p] using hPair (σ p)
  refine ⟨P,η,R,T,V,K,Kf,hη,hP,hK,hKf,hdef,hmode,hSym,σ,hσ,hω,hR,hkr,?_⟩
  intro β hβ n
  exact real_euclidean_bernstein_rollout (C 1 0) Kf (fun p : P=>R p 0) (fun p : P=>p.val)
    σ hσ hω (fun p i j => congrArg (fun A : Mat=> A i j) (hR p))
    (fun i j => congrArg (fun A : Mat=> A i j) hDr)
    (fun t ht i j => congrArg (fun A : Mat=> A i j) (hkr t ht)) β hβ n

#print axioms actual_real_semigroup_bernstein_rollout

end MZResidue.FiniteAuxiliary.RealData
