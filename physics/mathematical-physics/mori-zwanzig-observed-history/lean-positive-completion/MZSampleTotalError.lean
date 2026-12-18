import MZSampleCompletion
import MZConcreteOperator

open scoped BigOperators Matrix RealInnerProductSpace
open MZCompletion
namespace MZSample
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1000000

theorem decoded_centered {d : ℕ} (π : Labels d → ℝ) (hπ : ∀ a,0<π a)
    (f : p6Center π) : Centered π (p6decode π f) :=
  (p6_encode_center π _ (fun a => (hπ a).le)).mp
    (by simpa only [p6_encode_decode π hπ] using f.property)

theorem decoded_unit_ball {d : ℕ} (π : Labels d → ℝ) (hπ : ∀ a,0<π a)
    (f : p6Center π) (hf : ‖f‖≤1) : ∑ a,π a*(p6decode π f a)^2≤1 := by
  have hh := p6_inner_encode π (p6decode π f) (p6decode π f) (fun a => (hπ a).le)
  rw [p6_encode_decode π hπ,real_inner_self_eq_norm_sq] at hh
  simp only [pow_two] at ⊢
  rw [←hh]
  · change ‖f‖^2 ≤ 1
    nlinarith [norm_nonneg f]

theorem ideal_probe {n d : ℕ} (q : Word n d → ℝ) (π : Labels d → ℝ)
    (C : ℝ → (p6Center π →L[ℝ] p6Center π)) (h t M γ : ℝ)
    (hh : 0<h) (ht : 0≤t) (hM : 0≤M)
    (decay : ∀ t≥0, ‖C t‖≤M*Real.exp (-γ*t))
    (f g : p6Center π)
    (lag : ∀ k<n+1, finiteInputLag q π (p6decode π f) (p6decode π g) k =
      p6ConcreteProbe π f g (C (h*k))) :
    idealReadout q π (p6decode π f) (p6decode π g) h t =
      p6ConcreteProbe π f g (p6_response C h (n+1) t) := by
  rw [p6_response_probe C h t M γ (n+1) hh ht hM decay]
  unfold idealReadout
  apply tsum_congr
  intro k
  by_cases hk : k<n+1
  · have hle : (k:ℝ) / ((n+1:ℕ):ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast hk.le)
    push_cast at hle
    simp [tapered,hk,p6_taper,min_eq_left hle,lag k hk]
  · have hle : 1 ≤ (k:ℝ) / ((n+1:ℕ):ℝ) :=
      (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using (show ((n+1:ℕ):ℝ) ≤ k by exact_mod_cast Nat.le_of_not_gt hk))
    push_cast at hle
    simp [tapered,hk,p6_taper,min_eq_right hle]

theorem probe_sub_norm {d : ℕ} (π : Labels d → ℝ)
    (f g : p6Center π) (hf : ‖f‖≤1) (hg : ‖g‖≤1)
    (A B : p6Center π →L[ℝ] p6Center π) :
    |p6ConcreteProbe π f g A-p6ConcreteProbe π f g B| ≤ ‖A-B‖ := by
  rw [←map_sub]
  change |inner ℝ f ((A-B) g)| ≤ _
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖f‖ * (‖A-B‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left ((A-B).le_opNorm g) (norm_nonneg _)
    _ ≤ 1 * (‖A-B‖ * 1) := mul_le_mul hf
      (mul_le_mul_of_nonneg_left hg (norm_nonneg (A-B))) (by positivity) zero_le_one
    _ = _ := by ring

theorem finite_sample_total_error {B n d : ℕ} (hB : 0<B) (π : Labels d → ℝ)
    (hπ : ∑ a,π a=1) (hπ0 : ∀ a,0<π a) (q : Word n d → ℝ) (hq0 : ∀ u,0≤q u)
    (hs : ∑ u,q u=1) (hq : ∀ i a,massAt id q i a=π a)
    (δ : ℝ) (hδ : 0<δ) (hδ₁ : δ≤1)
    (pmin : ℝ) (hp : 0<pmin) (hpmin : ∀ a,pmin≤π a) (h : ℝ) (hh : 0<h)
    (C : ℝ → (p6Center π →L[ℝ] p6Center π)) (M L γ t₀ : ℝ)
    (hM : 0≤M) (hL : 0≤L) (hγ : 0<γ) (ht₀ : 0<t₀)
    (decay : ∀ t≥0, ‖C t‖ ≤ M*Real.exp (-γ*t))
    (lip : ∀ a≥0, ∀ b≥0, ‖C a-C b‖ ≤ L*|a-b|)
    (lag : ∀ (f g : p6Center π) (k : ℕ), k < n+1 →
      finiteInputLag q π (p6decode π f) (p6decode π g) k =
        p6ConcreteProbe π f g (C (h*k))) :
    let e := confidenceRadius B ((n+1)*(d+1)+n*(d+1)^2) δ
    let Good := fun samples : Fin B → Word n d =>
      ∀ z, |empirical B (observeWord z) samples-expected q z|≤e
    iidProb B q (fun s => ¬Good s) ≤ δ ∧
    ∀ s, Good s →
      ∃ (W : Type) (iw : Fintype W) (dw : DecidableEq W) (src : W → Fin B) (p : W → ℝ),
        letI : Fintype W := iw
        letI : DecidableEq W := dw
        let Q := fun w => corrected π s (src w)
        let S := storedTick (phaseQ Q) (tick (n+1) p)
        let μ := storedMass (phaseQ Q) (phi (n+1) p)
        Fintype.card (Active (phaseQ Q)) ≤ (d+1)*(1+(n+1)*d+n*d^2)*(n+1) ∧
        (∀ t x y, 0<t → 0<transition S h t x y) ∧
        (∀ t x, ∑ y,transition S h t x y=1) ∧
        (∀ t v, (∑ x,μ x*(transition S h t *ᵥ v) x) = ∑ x,μ x*v x) ∧
        (∀ a, (∑ x,if x.val.2=a then μ x else 0)=π a) ∧
        ∀ t (f g : p6Center π), 0≤t → ‖f‖≤1 → ‖g‖≤1 →
          |storedCorr p Q (transition S h t) (p6decode π f) (p6decode π g) -
            p6ConcreteProbe π f g (C t)| ≤
            M/(Real.exp 1*γ*(h*(n+1:ℝ))) +
              max (L*Real.sqrt (h*t₀)) (2*M*Real.exp (-((1-Real.exp (-γ*h))/h)*t₀)) +
            (d+1:ℝ)*(d+2)*e/pmin := by
  classical
  dsimp only
  obtain ⟨hconf, hex⟩ := finite_sample_completion hB π hπ hπ0 q hq0 hs hq δ hδ hδ₁ pmin hp hpmin h hh
  refine ⟨hconf, fun s hgood => ?_⟩
  obtain ⟨W,iw,dw,src,p,hcard,hpos,hrow,hstat,hm,herr⟩ := hex s hgood
  letI := iw
  letI := dw
  refine ⟨W,iw,dw,src,p,hcard,hpos,hrow,hstat,hm,?_⟩
  intro t f g ht hf hg
  let Q := fun w => corrected π s (src w)
  let S := storedTick (phaseQ Q) (tick (n+1) p)
  let X := storedCorr p Q (transition S h t) (p6decode π f) (p6decode π g)
  let Y := idealReadout q π (p6decode π f) (p6decode π g) h t
  let Z := p6ConcreteProbe π f g (C t)
  have he := herr t (p6decode π f) (p6decode π g) ht
    (decoded_centered π hπ0 f) (decoded_centered π hπ0 g)
    (decoded_unit_ball π hπ0 f hf) (decoded_unit_ball π hπ0 g hg)
  have hY := ideal_probe q π C h t M γ hh ht hM decay f g (lag f g)
  have han := (p6_uniform_bound C M L γ h t₀ (n+1) hM hL hγ hh ht₀
    (by omega) decay lip t ht).1
  have hd : |Y-Z| ≤ _ := calc
    _ = |p6ConcreteProbe π f g (p6_response C h (n+1) t) -
         p6ConcreteProbe π f g (C t)| := by rw [show Y = _ from hY]
    _ ≤ ‖p6_response C h (n+1) t-C t‖ := probe_sub_norm π f g hf hg _ _
    _ ≤ _ := by simpa only [Nat.cast_add,Nat.cast_one] using han
  change |X-Z| ≤ _
  change |X-Y| ≤ _ at he
  rw [show X-Z=(X-Y)+(Y-Z) by ring]
  exact (abs_add_le _ _).trans (by simpa only [add_comm] using add_le_add he hd)

#print axioms finite_sample_total_error
end MZSample
