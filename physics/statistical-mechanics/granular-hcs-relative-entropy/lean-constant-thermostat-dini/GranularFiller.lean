import GranularGainBound

open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace GranularLocal

theorem constant_thermostat_hot_cold {e Γ : ℝ} (he : 0≤e) (he1 : e≤1)
    (hΓ : 0<Γ) (u₀ : UnitSphere) :
    ∃ δ lam k : ℝ, 0<δ ∧ δ<Γ ∧ 0<lam ∧ 0<k ∧
    ∀ {W C D : ℝ}, 0≤W → 0≤C → 0≤D →
    ∃ R₀ : ℝ, ∀ {R : ℝ}, R₀≤R →
    ∀ v w : Vel, R≤‖v‖ → ‖v‖≤R+1 → ‖w‖≤W →
    ∀ φ : Vel→ℝ, Continuous φ →
    (∀ x,‖x‖≤2*R → (Γ-δ)*‖x‖-C-2*lam*R≤φ x) →
    φ v≤(Γ+δ)*R → φ w≤D →
      k*R^2 ≤ physicalAngularPair e φ v w := by
  obtain ⟨a,ha,ha'⟩ := uniform_physical_angular_gain he he1 u₀
  let B := physicalArea.real univ
  have hB : 0≤B := ENNReal.toReal_nonneg
  let δ := Γ*a/(128*(B+a+1))
  have hden : 0<128*(B+a+1) := by positivity
  have hδ : 0<δ := div_pos (mul_pos hΓ ha) hden
  have hδΓ : δ≤Γ/2 := by
    apply (div_le_iff₀ hden).mpr
    have h := mul_lt_mul_of_pos_left (show a<B+a+1 by linarith) hΓ
    have h' := mul_pos hΓ (show 0<B+a+1 by positivity)
    linarith only [show Γ*a<Γ*(B+a+1) from h, show 0<Γ*(B+a+1) from h',
      show Γ/2*(128*(B+a+1))=64*(Γ*(B+a+1)) by ring]
  have hδB : 6*δ*B≤Γ*a/16 := by
    have ht := mul_nonneg (mul_nonneg hΓ.le ha.le) hB
    have hh : 6*δ*B = (6*(Γ*a*B))/(128*(B+a+1)) := by
      dsimp [δ]; ring
    rw [hh]
    apply (div_le_iff₀ hden).mpr
    have hp := mul_le_mul_of_nonneg_left (show B≤B+a+1 by linarith) (mul_nonneg hΓ.le ha.le)
    have hh' := mul_nonneg (mul_nonneg hΓ.le ha.le) (show 0≤B+a+1 by positivity)
    ring_nf at hp hh' ⊢
    linarith only [hp,hh']
  refine ⟨δ,δ,Γ*a/16,hδ,by linarith,hδ,by positivity,?_⟩
  intro W C D hW hC hD
  let L := (3*Γ*W+2*C+D)*B
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨max (2*W+1) (16*L/(Γ*a)),?_⟩
  intro R hR v w hv0 hv1 hw φ hφ hfloor hhot hcold
  have hR₁ : 2*W+1≤R := (le_max_left _ _).trans hR
  have hR₂ : 16*L/(Γ*a)≤R := (le_max_right _ _).trans hR
  have hR0 : 0<R := by linarith
  have hL' : L≤Γ*a*R/16 := by
    have h := (div_le_iff₀ (mul_pos hΓ ha)).mp hR₂
    rw [mul_comm R] at h
    linarith
  obtain ⟨u,hu⟩ := hot_cold_physical_lower he he1 hδ.le (by linarith : δ≤Γ) hδ.le
    hC hD hW hR0 (by linarith) v w hv0 hv1 hw φ hφ hfloor hhot hcold
  let r := ‖v-w‖
  have ht : ‖v‖≤r+‖w‖ := by simpa [r] using norm_add_le (v-w) w
  have hr : R/2≤r := by linarith
  have hr0 : 0≤r := norm_nonneg _
  have hG : Γ-δ≥Γ/2 := by linarith
  have h₁ := mul_le_mul hG hr (by positivity : (0:ℝ)≤R/2) (by linarith : 0≤Γ-δ)
  have h₂ := mul_le_mul h₁ (ha' u) ha.le (mul_nonneg (sub_nonneg.mpr (by linarith)) hr0)
  have hδR := mul_le_mul_of_nonneg_right hδB hR0.le
  have hb : Γ*a*R/8 ≤ (Γ-δ)*r*(∫ n, gainAngular e u n ∂physicalArea) -
      ((2*δ+4*δ)*R+3*Γ*W+2*C+D)*B := by
    dsimp [L] at hL'
    ring_nf at h₂ hL' hδR ⊢
    linarith only [h₂,hL',hδR]
  have H := mul_le_mul hr hb (by positivity : 0≤Γ*a*R/8) hr0
  exact (show Γ*a/16*R^2 ≤ _ by convert H using 1 <;> ring).trans hu

theorem filler_log_lower {φ f g : Vel→ℝ} {Γ δ C lam R : ℝ}
    (hf : ∀ x,‖x‖≤2*R → Real.exp (-2*lam*R)≤f x)
    (hg : ∀ x,0<g x)
    (hφ : φ=testLog f g)
    (hcost : ∀ x,(Γ-δ)*‖x‖-C≤ -Real.log (g x)) :
    ∀ x,‖x‖≤2*R → (Γ-δ)*‖x‖-C-2*lam*R≤φ x := by
  intro x hx
  rw [hφ]
  have hf₀ := (Real.exp_pos _).trans_le (hf x hx)
  have h := Real.log_le_log (Real.exp_pos _) (hf x hx)
  rw [Real.log_exp] at h
  unfold testLog
  rw [Real.log_div hf₀.ne' (hg x).ne']
  linarith only [h,hcost x]

end GranularLocal
