import MZActualTimeJetDraft
import Mathlib.Analysis.CStarAlgebra.Matrix

open Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue.TimeJet
set_option maxHeartbeats 1200000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "E" => EuclideanSpace ℂ I
local notation "Op" => (E →L[ℂ] E)

noncomputable def timeJetToOp : Mat →L[ℂ] Op :=
  (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap

theorem timeJetToOp_apply (A : Mat) :
    timeJetToOp A = Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) A := rfl

private theorem map_shift_coeff (L : Mat →L[ℂ] Op) (b : ℝ) (T : Fin 3 → Mat)
    (k : ℕ) : ∀ i, L (shiftCoefficients b T k i)=shiftCoefficients b (L ∘ T) k i := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
      intro i
      fin_cases i <;> simp [shiftCoefficients, ih]

private theorem map_shift_jet (L : Mat →L[ℂ] Op) (b : ℝ) (T : Fin 3 → Mat)
    (k : ℕ) (t : ℝ) :
    L (shiftJet b T k t)=shiftJet b (L ∘ T) k t := by
  simp [shiftJet,smoothShiftTerms,map_shift_coeff]

private theorem map_contour_jet (L : Mat →L[ℂ] Op) {a A R : ℝ} {V : ℂ → Mat} (hA : 0≤A)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) (t : ℝ) :
    L (contourJet V a k t)=contourJet (L ∘ V) a k t := by
  unfold contourJet
  rw [show L ((2*Real.pi:ℝ)⁻¹ • ∫ y,jetInput V a k t y) =
    (2*Real.pi:ℝ)⁻¹ • L (∫ y,jetInput V a k t y) by
      exact (L.restrictScalars ℝ).map_smul _ _,
    ←L.integral_comp_comm (jetInput_integrable hA h hc hk t)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by simp [jetInput])

/-- The (M.6) constants in the Euclidean operator norm for the actual recovered jets. -/
theorem operator_timeJet_bound {a b A R : ℝ} {V : ℂ → Mat} (T : Fin 3 → Mat)
    (hA : 0≤A) (hab : 0<a+b)
    (h : ∀ z,a≤z.re → R≤‖z‖ → ‖V z‖≤A/‖z‖^4)
    (hc : Continuous (fun y => V (line a y))) {k : ℕ} (hk : k≤2) (t : ℝ) (ht : 0≤t) :
    ‖timeJetToOp (shiftJet b T k t+contourJet V a k t)‖ ≤
      (shiftExactConstant a b (timeJetToOp ∘ T) k + (2*Real.pi:ℝ)⁻¹ *
        (∫ y, ‖line a y‖^k*‖timeJetToOp (V (line a y))‖))*Real.exp (a*t) := by
  let L : Mat →L[ℂ] Op := timeJetToOp
  have hOp (z : ℂ) (hz : a≤z.re) (hr : R≤‖z‖) :
      ‖(L ∘ V) z‖≤(‖L‖*A)/‖z‖^4 :=
    (L.le_opNorm (V z)).trans ((mul_le_mul_of_nonneg_left (h z hz hr) (norm_nonneg L)).trans_eq
      (mul_div_assoc _ _ _).symm)
  have hcOp : Continuous (fun y => (L ∘ V) (line a y)) := L.continuous.comp hc
  rw [map_add,map_shift_jet,map_contour_jet _ hA h hc hk,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (shiftJet_bound _ _ hab _ k t ht)
    (contourJet_bound (show 0≤‖L‖*A by positivity) hOp hcOp hk t))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actual_fast_time_derivatives_operator_norm (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
      (V : ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,Kf t = smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      (∀ t,K t = purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∃ E₀≥0,∀ t>0,‖Kf t‖≤E₀*Real.exp ((-η/2)*t)) ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      ∃ Kjet : ℕ → ℝ → Mat,
        Kjet 0 = Kf ∧
        (∀ k≤2, Continuous (Kjet k)) ∧
        (∀ k<2,∀ t, HasDerivAt (timeJetToOp ∘ Kjet k) (timeJetToOp (Kjet (k+1) t)) t) ∧
        (∀ k≤2, Integrable (fun y => ‖line (-η/2) y‖^k*‖timeJetToOp (V (line (-η/2) y))‖)) ∧
        (∀ k≤2,∀ t≥0, ‖timeJetToOp (Kjet k t)‖ ≤
          (shiftExactConstant (-η/2) b (timeJetToOp ∘ T) k + (2*Real.pi:ℝ)⁻¹ *
            (∫ y, ‖line (-η/2) y‖^k*‖timeJetToOp (V (line (-η/2) y))‖))*Real.exp ((-η/2)*t)) := by
  obtain ⟨P,η,R,T,V,Kf,K,hη,hηb,hP,hPSD,hKfc,hKc,hKf,hK,hexp,hL,⟨A,R₀,hA,hTail,hV⟩,
    Kjet,hK0,hJ,hCont,hDer,hInt,hBnd⟩ :=
    actual_reconstructed_fast_time_derivatives U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  have hc : Continuous (fun y => V (line (-η/2) y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hV _ (by simp)).continuousAt.comp (continuous_line _).continuousAt
  let L : Mat →L[ℂ] Op := timeJetToOp
  have hOp (z : ℂ) (hz : -η/2≤z.re) (hr : R₀≤‖z‖) :
      ‖(L ∘ V) z‖≤(‖L‖*A)/‖z‖^4 :=
    (L.le_opNorm (V z)).trans ((mul_le_mul_of_nonneg_left (hTail z hz hr) (norm_nonneg L)).trans_eq
      (mul_div_assoc _ _ _).symm)
  have hcOp : Continuous (fun y => (L ∘ V) (line (-η/2) y)) := L.continuous.comp hc
  refine ⟨P,η,R,T,V,Kf,K,hη,hP,hPSD,hKfc,hKc,hKf,hK,hexp,hL,Kjet,hK0,hCont,?_,?_,?_⟩
  · intro k hk t
    exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hDer k hk t)
  · intro k hk
    exact jet_weight_integrable (show 0≤‖L‖*A by positivity) hOp hcOp hk
  · intro k hk t ht
    rw [hJ k t]
    exact operator_timeJet_bound T hA hηb hTail hc hk t ht

#print axioms actual_fast_time_derivatives_operator_norm
end MZResidue.TimeJet
