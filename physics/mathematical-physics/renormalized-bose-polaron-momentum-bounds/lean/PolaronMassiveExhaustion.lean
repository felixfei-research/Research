import PolaronAngularInfrared
import PolaronStrictAcoustic
import Mathlib.Tactic

namespace BosePolaronActual

/-- An exact finite splitting estimate for the physical Bogoliubov
dispersion, including the quadratic UV contribution. -/
theorem actual_many_phonon_acoustic (c ξ r : ℝ)
    (hc : 0<c) (hξ : 0<ξ) (hr : 0≤r) (n : ℕ) (hn : 0<n) :
    (n:ℝ)*dispersion c ξ (r/(n:ℝ)) ≤ c*r+ξ*r^2/(n:ℝ) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let v := r/(n:ℝ)
  have hv : 0≤v := div_nonneg hr hn'.le
  have hsq : dispersion c ξ v ^2 = c^2*v^2+ξ^2*v^4 := by
    unfold dispersion
    exact Real.sq_sqrt (by positivity)
  have hnon : 0≤dispersion c ξ v := Real.sqrt_nonneg _
  have hsum : 0≤c*v+ξ*v^2 := by positivity
  have hcross : 0≤2*(c*v)*(ξ*v^2) := by positivity
  have hs : dispersion c ξ v ≤ c*v+ξ*v^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hs hn'.le
  have heq : (n:ℝ)*(c*v+ξ*v^2)=c*r+ξ*r^2/(n:ℝ) := by
    dsimp [v]; field_simp
    <;> ring
  rwa [heq] at hm

/-- Acoustic Lipschitz inequality after the exact many-phonon splitting
input has been passed through the ordered regulator limits. -/
theorem actual_acoustic_from_splitting (c ξ r EP EQ : ℝ)
    (hc : 0<c) (hξ : 0<ξ) (hr : 0≤r)
    (h : ∀ n : ℕ, 0<n → EP≤EQ+(n:ℝ)*dispersion c ξ (r/(n:ℝ))) :
    EP-EQ≤c*r := by
  by_contra! hbad
  let gap := EP-EQ-c*r
  have hgap : 0<gap := by dsimp [gap]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (ξ*r^2/gap+1)
  have hn' : 0<(n:ℝ) := by
    have hnon : 0≤ξ*r^2/gap := by positivity
    linarith
  have hn0 : 0<n := by exact_mod_cast hn'
  have hsmall : ξ*r^2/(n:ℝ)<gap := by
    apply (div_lt_iff₀ hn').2
    have ht := (div_lt_iff₀ hgap).1 (show ξ*r^2/gap<(n:ℝ) by linarith)
    nlinarith
  have ha := actual_many_phonon_acoustic c ξ r hc hξ hr n hn0
  have hp := h n hn0
  dsimp [gap] at hsmall
  linarith

/-- Iterating the original one-phonon HVZ comparison eliminates the
multiphonon energy infimum, using genuine finite momentum sums. -/
theorem actual_hvz_iterate {V : Type*} [AddCommGroup V]
    (E w : V → ℝ) (κ : ℝ)
    (h : ∀ Q k, E Q≤E (Q-k)+w k+κ) :
    ∀ ks : List V, ∀ Q, E Q≤E (Q-ks.sum)+(ks.map (fun k => w k+κ)).sum := by
  intro ks
  induction ks with
  | nil => intro Q; simp
  | cons k ks ih =>
    intro Q
    have h1 := h Q k
    have h2 := ih (Q-k)
    simp only [List.sum_cons,List.map_cons]
    have heq : Q-(k+ks.sum)=Q-k-ks.sum := by abel
    rw [heq]
    linarith

/-- The actual massive HVZ gap from the one-phonon bound D≥κ; no
multi-phonon minimizer or single-particle restriction is presumed. -/
theorem actual_massive_essential_gap {V : Type*} [AddCommGroup V]
    (E w : V → ℝ) (κ : ℝ) (P : V)
    (h : ∀ Q k, E Q≤E (Q-k)+w k+κ)
    (hfirst : ∀ k, E P+κ≤E (P-k)+w k+κ)
    (ks : List V) (hks : ks≠[]) :
    E P+κ≤E (P-ks.sum)+(ks.map (fun k => w k+κ)).sum := by
  cases ks with
  | nil => contradiction
  | cons k ks =>
    have h1 := hfirst k
    have h2 := actual_hvz_iterate E w κ h ks (P-k)
    simp only [List.sum_cons,List.map_cons]
    rw [show P-(k+ks.sum)=P-k-ks.sum by abel]
    linarith

/-- The near/far/middle radial trichotomy establishes the actual
one-phonon denominator in the massive approximating fibre. -/
theorem actual_massive_denominator (c ξ p r r0 R L κ D Eshift E0 m0 : ℝ)
    (hc : 0<c) (hξ : 0<ξ) (hp : 0≤p) (hr : 0≤r)
    (hr0 : 0<r0) (hR : r0≤R) (hfarR : 2*p/ξ≤R) (hL : L<c)
    (hm0 : 0<m0) (hD : D=Eshift-E0+dispersion c ξ r+κ)
    (hnear : r≤r0 → -L*r≤Eshift-E0)
    (hfar : R≤r → -p*r≤Eshift-E0)
    (hmiddle : r0≤r → r≤R → m0/2≤Eshift-E0+dispersion c ξ r) :
    κ≤D := by
  by_cases hzero : r=0
  · subst r; have := hnear hr0.le
    simp [dispersion] at *; linarith
  have hr' : 0<r := lt_of_le_of_ne hr (Ne.symm hzero)
  have hω := actual_dispersion c ξ r hc hξ hr'
  by_cases hlow : r≤r0
  · have hn := hnear hlow
    have hpos := mul_pos (sub_pos.mpr hL) hr'
    nlinarith [hω.1]
  by_cases hhigh : R≤r
  · have hf := hfar hhigh
    have ht := (div_le_iff₀ hξ).1 hfarR
    have hmult := mul_le_mul_of_nonneg_right hhigh hξ.le
    have hp' : 2*p≤ξ*r := by linarith
    have hn := mul_le_mul_of_nonneg_right hp' hr
    nlinarith [hω.2.1]
  have hm := hmiddle (le_of_not_ge hlow) (le_of_not_ge hhigh)
  linarith

#print axioms BosePolaronActual.actual_many_phonon_acoustic
#print axioms BosePolaronActual.actual_acoustic_from_splitting
#print axioms BosePolaronActual.actual_hvz_iterate
#print axioms BosePolaronActual.actual_massive_essential_gap
#print axioms BosePolaronActual.actual_massive_denominator
end BosePolaronActual

