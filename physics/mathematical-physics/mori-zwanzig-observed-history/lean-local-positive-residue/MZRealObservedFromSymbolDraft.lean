import MZRealConjugateResidueDraft

open Set Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise
namespace MZResidue.FiniteAuxiliary.RealData
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => (E→L[ℂ] E)
local notation "op" => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)

theorem real_drift_from_real_response (C C' : ℝ→Mat)
    (hCr : ∀ t≥0,conjMatrix (C t)=C t)
    (hc' : ContinuousOn C' (Ici 0))
    (hd : ∀ i j t,0<t → HasDerivAt (fun s => C s i j) (C' t i j) t) :
    conjMatrix (C' 0)=C' 0 := by
  have hreal (t : ℝ) (ht : 0<t) : conjMatrix (C' t)=C' t := by
    ext i j
    rw [conj_matrix_entry]
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd i j t ht)
    change HasDerivAt (fun s=>star (C s i j)) (star (C' t i j)) t at h
    have he : (fun s=>C s i j) =ᶠ[𝓝 t] (fun s=>star (C s i j)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact congrArg (fun Z : Mat => Z i j) (hCr s hs.le).symm
    exact (h.congr_of_eventuallyEq he).unique (hd i j t ht)
  have he : EqOn (fun t => conjMatrix (C' t)) C' (Ioi 0) := fun t ht => hreal t ht
  exact (he.of_subset_closure (conjMatrix.continuous.comp_continuousOn hc') hc'
    Ioi_subset_Ici_self (by rw [closure_Ioi])) (by simp)

/-- Starting with the exact observed transfer and reconstructed memory of a
real problem, obtain the actual conjugate-paired real model; no realness or
pairing is assumed for the memory, pole residues or fast kernel. -/
theorem observed_symbol_real_bernstein (C C' K Kf : ℝ→Mat) (γ MC a B : ℝ)
    (hγ : 0<γ) (ha : 0<a) (hc : ContinuousOn C (Ici 0)) (hc' : ContinuousOn C' (Ici 0))
    (hd : ∀ i j t,0<t → HasDerivAt (fun s => C s i j) (C' t i j) t)
    (hk : Continuous K) (hKf : Continuous Kf) (hCr : ∀ t≥0,conjMatrix (C t)=C t)
    (hcB : ∀ t>0,‖C t‖≤MC*Real.exp (-γ*t))
    (hfB : ∀ t>0,‖Kf t‖≤B*Real.exp (-a*t)) (hB : 0≤B)
    (hDet : ∀ z : ℂ,0<z.re → (vectorLaplace C z).det≠0)
    (hK : ∀ z : ℂ,0<z.re → vectorLaplace K z=(vectorLaplace C z)⁻¹-z • (1:Mat)+C' 0)
    (P : Finset ℂ) (R : P→Mat)
    (hP : ∀ z,z∈P ↔ z.re=0 ∧ (vectorLaplace C z).det=0)
    (hSplit : ∀ t,K t=purePoleTerms P R t+Kf t)
    (β : ℝ) (hβ : 0<β) (n : ℕ) :
    ∃ σ : P≃P,Function.Involutive σ ∧ (∀ p : P,(σ p).val=star p.val) ∧
      ∃ hR : ∀ p : P,conjMatrix (R (σ p))=R p,
        (∀ t≥0,conjMatrix (Kf t)=Kf t) ∧
        let Sj := euclideanConj (I := I)
        let r := fun p : P => op (R p)
        let ω := fun p : P => p.val
        let Cj := modelConjugation r Sj σ
          (fun p v => euclidean_conj_matrix (R p) (R (σ p))
            (fun i j => congrArg (fun A : Mat => A i j) (hR p)) v) n
        let T := Bernstein.logScale β 1 (fun t=> op (Kf t))
        let A := modelGenerator (op (C' 0)) r ω β n T
        ∃ Ar : fixedReal Cj →L[ℝ] fixedReal Cj,
          Module.finrank ℝ (fixedReal Cj)=Fintype.card I+
            (∑ p : P,Module.finrank ℂ (LinearMap.range (r p).toLinearMap))+(n+1)*Fintype.card I ∧
          ∃ input : fixedReal Sj → fixedReal Cj,∀ v : fixedReal Sj,∀ t≥0,
            (input v : BernsteinState r n)=((v:E),0) ∧
            (flow Ar t (input v) : BernsteinState r n)=flow A t ((v:E),0) ∧
            Sj ((flow A t ((v:E),0)).1)=(flow A t ((v:E),0)).1 := by
  have hDr := real_drift_from_real_response C C' hCr hc' hd
  obtain ⟨σ,hσ,hω,hR,hfr⟩ := real_data_from_original_symbol (C' 0) C K Kf γ MC a B hγ ha hc hk hKf
    hCr hDr hcB hfB hB hDet hK P R hP hSplit
  have hR' (p : P) : conjMatrix (R (σ p))=R p := by simpa only [hσ p] using hR (σ p)
  refine ⟨σ,hσ,hω,hR',hfr,?_⟩
  exact real_euclidean_bernstein_rollout (C' 0) Kf R (fun p : P => p.val) σ hσ hω
    (fun p i j => congrArg (fun A : Mat => A i j) (hR' p))
    (fun i j => congrArg (fun A : Mat => A i j) hDr)
    (fun t ht i j => congrArg (fun A : Mat => A i j) (hfr t ht)) β hβ n

#print axioms observed_symbol_real_bernstein

end MZResidue.FiniteAuxiliary.RealData
