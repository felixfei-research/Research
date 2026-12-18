import MZShiftTimeJetDraft

open Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Elementwise ComplexOrder
namespace MZResidue.TimeJet
set_option maxHeartbeats 1200000
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I

theorem actual_reconstructed_fast_time_derivatives (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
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
      (V : ℂ → Mat) (Kf K : ℝ → Mat), 0<η ∧ 0< -η/2+b ∧
      (∀ z,z∈P ↔ z.re=0 ∧ (actualG U J z).det=0) ∧
      (∀ p : P, (R p 0).PosSemidef ∧
        Set.range (R p 0).mulVec = {u | (actualG U J p.val).mulVec u=0}) ∧
      Continuous Kf ∧ Continuous K ∧
      (∀ t,Kf t = smoothShiftTerms b T t+inverseContour V (-η/2) t) ∧
      (∀ t,K t = purePoleTerms P (fun p => R p 0) t+Kf t) ∧
      (∃ E₀≥0,∀ t>0,‖Kf t‖≤E₀*Real.exp ((-η/2)*t)) ∧
      (∀ z,0<z.re → vectorLaplace K z = (actualG U J z)⁻¹-z • (1:Mat)+C 1 0) ∧
      (∃ A R₀ : ℝ, 0≤A ∧ (∀ z,-η/2≤z.re → R₀≤‖z‖ → ‖V z‖≤A/‖z‖^4) ∧
        ∀ z,-η/2≤z.re → AnalyticAt ℂ V z) ∧
      ∃ Kjet : ℕ → ℝ → Mat,
        Kjet 0 = Kf ∧
        (∀ k t,Kjet k t=shiftJet b T k t+contourJet V (-η/2) k t) ∧
        (∀ k≤2, Continuous (Kjet k)) ∧
        (∀ k<2,∀ t, HasDerivAt (Kjet k) (Kjet (k+1) t) t) ∧
        (∀ k≤2, Integrable (fun y => ‖line (-η/2) y‖^k*‖V (line (-η/2) y)‖)) ∧
        (∀ k≤2,∀ t≥0, ‖Kjet k t‖ ≤
          (shiftExactConstant (-η/2) b T k + (2*Real.pi:ℝ)⁻¹ *
            (∫ y, ‖line (-η/2) y‖^k*‖V (line (-η/2) y)‖))*Real.exp ((-η/2)*t)) := by
  obtain ⟨P,η,R,B,T,A,R₀,hη,hηγ,hR₀,hP,hPSD,hB,hExact,hVa,hTail⟩ :=
    actual_memory_strip_fourth_order U J hcontU hcU hu h0 C M γ γ₀ b
      hM hγ₀ hgap hb hC0 hcont hd hdec
  let V := fun z => B z-∑ k : Fin 3,((z+(b:ℂ))⁻¹)^(k.val+1) • T k
  have ha : -η/2<0 := by linarith
  have hab : 0 < -η/2+b := by linarith
  have hV (z : ℂ) (hz : -η/2≤z.re) : AnalyticAt ℂ V z :=
    hVa z (by change -η<z.re; linarith)
  have hR (z : ℂ) (hz : -η/2≤z.re) (hr : R₀≤‖z‖) :
      ‖V z‖≤max 0 A/‖z‖^4 :=
    (hTail z (by linarith) hr).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨Kf,K,hKfc,hKc,hKdef,hKfdef,hexp,hL⟩ := reconstruct_continuous_memory ha
    (le_max_left 0 A) hab hR hV T P (fun p => R p 0)
    (fun p => ((hP p.val).mp p.property).1)
  refine ⟨P,η,R,T,V,Kf,K,hη,hab,hP,hPSD,hKfc,hKc,hKdef,hKfdef,hexp,?_,⟨max 0 A,R₀,le_max_left _ _,hR,hV⟩,?_⟩
  · intro z hz
    have hzP : z∉P := fun hh => (ne_of_gt hz) ((hP z).mp hh).1
    rw [hL z hz]
    dsimp only [V]
    rw [hExact z hzP]
    abel
  have hc : Continuous (fun y => V (line (-η/2) y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hV _ (by simp)).continuousAt.comp (continuous_line _).continuousAt
  let Kjet := fun k t => shiftJet b T k t+contourJet V (-η/2) k t
  refine ⟨Kjet,?_,fun _ _ => rfl,?_,?_,fun k hk => jet_weight_integrable
    (le_max_left 0 A) hR hc hk,?_⟩
  · funext t
    change shiftJet b T 0 t+contourJet V (-η/2) 0 t=Kf t
    rw [contourJet_zero,hKdef]
    rfl
  · intro k hk
    exact (shiftJet_continuous b T k).add
      (contourJet_continuous (le_max_left 0 A) hR hc hk)
  · intro k hk t
    exact (shiftJet_derivative b T k t).add
      (contourJet_derivative (le_max_left 0 A) hR hc (by omega : k+1≤2) t)
  · intro k hk t ht
    dsimp only [Kjet]
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (shiftJet_bound _ _ hab T k t ht)
      (contourJet_bound (le_max_left 0 A) hR hc hk t))


#print axioms actual_reconstructed_fast_time_derivatives
end MZResidue.TimeJet
