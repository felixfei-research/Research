import SKPankovActualInverseWedgeExpectation

/-! The original central comparison and derived inverse-flow linear
estimate glue into one two-sided preterminal wedge
p_t(x) asymp sqrt(1-t) + |x|, with constants uniform in near-terminal
t and small x. This theorem uses the actual scale s=1-(k|x|)^2. -/

open Set Filter MeasureTheory
open scoped Interval Topology

namespace SKPankov
noncomputable section

theorem actual_preterminal_wedge_glue
    (p : ℝ → ℝ) (h k L U a l u δ : ℝ)
    (hh : 0<h) (hk : 0<k) (hL : 0<L) (hU : 0<U) (ha : 0≤a)
    (hl : 0<l) (hu : 0≤u) (hδ : 0<δ)
    (hEven : ∀ z,p (-z)=p z)
    (hCore : ∀ z,|z|≤h/k→L*h≤p z)
    (hUpper : ∀ z,p z≤U*h*Real.exp (a*|z|/h))
    (hAway : ∀ z,0<z→z<δ→h≤k*z→l*z≤p z ∧ p z≤u*z) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧
      ∀ z,|z|<δ→c*(h+|z|)≤p z ∧ p z≤C*(h+|z|) := by
  let c := min (L/(1+1/k)) (l/(1+k))
  let C := max (U*Real.exp (a/k)) u
  have hc₁ : 0<L/(1+1/k) := by positivity
  have hc₂ : 0<l/(1+k) := by positivity
  have hc : 0<c := lt_min hc₁ hc₂
  have hC : 0<C := (mul_pos hU (Real.exp_pos _)).trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro z hz
  by_cases hzK : |z|≤h/k
  · have hA : a*|z|/h≤a/k := by
      calc
        _ ≤ a*(h/k)/h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzK ha) hh.le
        _ = _ := by field_simp
    have hPL : L*h≤p z := hCore z hzK
    have hPU : p z≤U*h*Real.exp (a/k) :=
      (hUpper z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) (mul_pos hU hh).le)
    constructor
    · calc
        _ ≤ (L/(1+1/k))*(h+|z|) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (L/(1+1/k))*(h+h/k) := mul_le_mul_of_nonneg_left (add_le_add_left hzK _) hc₁.le
        _ = L*h := by field_simp
        _ ≤ _ := hPL
    · calc
        _ ≤ U*Real.exp (a/k)*h := by linarith only [hPU,show U*h*Real.exp (a/k)=U*Real.exp (a/k)*h by ring]
        _ ≤ C*h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hC.le
  · have hz₀ : 0 < |z| := lt_of_le_of_lt (by positivity : 0≤h/k) (lt_of_not_ge hzK)
    have hKz : h≤k*|z| := by
      have h := (div_lt_iff₀ hk).mp (lt_of_not_ge hzK)
      linarith only [h]
    have hVal : p z=p |z| := by
      rcases le_or_gt 0 z with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h,hEven]
    have hAwayZ := hAway |z| hz₀ hz hKz
    rw [hVal]
    constructor
    · calc
        _ ≤ (l/(1+k))*(h+|z|) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (l/(1+k))*(k*|z|+|z|) := mul_le_mul_of_nonneg_left (add_le_add_right hKz _) hc₂.le
        _ = l*|z| := by field_simp <;> ring
        _ ≤ _ := hAwayZ.1
    · calc
        _ ≤ u*|z| := hAwayZ.2
        _ ≤ C*|z| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh.le) hC.le

/-- Uniform quantitative constants in the complete preterminal wedge with
the actual original inverse-flow probability inputs on each heat-scale
strip. No away-from-zero density bound is a hypothesis. -/
theorem actual_preterminal_wedge_from_inverse_and_core
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ : ℝ → ℝ) (m A : ℝ → ℝ → ℝ) (W : Ω → ℝ → ℝ)
    (Y : ℝ → ℝ → Ω → ℝ → ℝ)
    (p : ℝ → ℝ → ℝ) (t₀ δ k Cγ L U a q H : ℝ)
    (hδ : 0<δ) (hk : 0<k) (hCγ : 0≤Cγ) (hL : 0<L) (hU : 0<U)
    (ha : 0≤a) (hq : 0<q) (hH : 0≤H)
    (hδScale : (k*δ)^2≤1-t₀) (hSmall : 2*Cγ*k≤1/8)
    (hγC : ContinuousOn γ (Ico t₀ 1))
    (hRate : ∀ r∈Ico t₀ 1,γ r≤Cγ/Real.sqrt (1-r))
    (hNN : ∀ r,0≤γ r) (hM : ∀ r y,|m r y|≤1) (hm0 : ∀ r,m r 0=0)
    (hAEven : ∀ r y,A r (-y)=A r y) (hANN : ∀ r y,0≤A r y)
    (hConc : ∀ r,ConcaveOn ℝ (Ici 0) (m r)) (hDeriv : ∀ r y,HasDerivAt (m r) (A r y) y)
    (hpNN : ∀ r z,0≤p r z) (hpEven : ∀ r z,p r (-z)=p r z)
    (hCore : ∀ r∈Ico t₀ 1,∀ z,|z|≤(5/(4*k))*Real.sqrt (1-r)→L*Real.sqrt (1-r)≤p r z)
    (hUpper : ∀ r∈Ico t₀ 1,∀ z,p r z≤U*Real.sqrt (1-r)*Real.exp (a*|z|/Real.sqrt (1-r)))
    (hPath : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
      ∀ᵐ ω ∂P,
        ContinuousOn (fun r=>γ r*m r (Y t x ω r)) (Icc (1-(k*x)^2) t) ∧
        IntervalIntegrable (fun r=>γ r*A r (Y t x ω r)) volume (1-(k*x)^2) t ∧
        (∀ r∈Icc (1-(k*x)^2) t,Y t x ω r=x-(W ω t-W ω r)-∫ v in r..t,γ v*m v (Y t x ω v)))
    (hGood : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
      ∃ G : Set Ω,MeasurableSet G ∧ q≤P.real G ∧
        ∀ᵐ ω ∂P,ω∈G→∀ r∈Icc (1-(k*x)^2) t,|W ω t-W ω r|≤x/8)
    (hMoment : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
      Integrable (fun ω=>Real.exp (a*|W ω t-W ω (1-(k*x)^2)|/(k*x))) P ∧
      (∫ ω,Real.exp (a*|W ω t-W ω (1-(k*x)^2)|/(k*x)) ∂P)≤H)
    (hInvMeas : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
      AEStronglyMeasurable (fun ω=>
        p (1-(k*x)^2) (Y t x ω (1-(k*x)^2))*Real.exp (-(∫ r in (1-(k*x)^2)..t,γ r*A r (Y t x ω r)))) P)
    (hDensity : ∀ t∈Ico t₀ 1,∀ x,0<x→x<δ→1-(k*x)^2≤t→
      p t x=∫ ω,p (1-(k*x)^2) (Y t x ω (1-(k*x)^2))*Real.exp (-(∫ r in (1-(k*x)^2)..t,γ r*A r (Y t x ω r))) ∂P) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧
      ∀ t∈Ico t₀ 1,∀ z,|z|<δ→c*(Real.sqrt (1-t)+|z|)≤p t z ∧ p t z≤C*(Real.sqrt (1-t)+|z|) := by
  let l := q*L*k*Real.exp (-(1/4:ℝ))
  let u := U*k*Real.exp (9*a/(8*k))*H
  let c := min (L/(1+1/k)) (l/(1+k))
  let C := max (U*Real.exp (a/k)) u
  have hl : 0<l := by dsimp [l]; positivity
  have hu : 0≤u := by dsimp [u]; positivity
  have hc₁ : 0<L/(1+1/k) := by positivity
  have hc₂ : 0<l/(1+k) := by positivity
  have hc : 0<c := lt_min hc₁ hc₂
  have hC : 0<C := (mul_pos hU (Real.exp_pos _)).trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro t ht z hz
  let h := Real.sqrt (1-t)
  have hh : 0<h := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hCentral (z : ℝ) (hz : |z|≤h/k) : L*h≤p t z := by
    apply hCore t ht z
    have he : h/k≤(5/(4*k))*h := by
      have hN : 0<h/k := div_pos hh hk
      calc
        _ ≤ 5/4*(h/k) := by linarith only [hN]
        _ = _ := by field_simp
    exact hz.trans he
  have hAway (x : ℝ) (hx : 0<x) (hxδ : x<δ) (hxy : h≤k*x) :
      l*x≤p t x ∧ p t x≤u*x := by
    let s := 1-(k*x)^2
    have hₛ : t₀≤s := by
      have hmul : 0<k*x := mul_pos hk hx
      have hδm : k*x≤k*δ := mul_le_mul_of_nonneg_left hxδ.le hk.le
      have hsquare : (k*x)^2≤(k*δ)^2 := (sq_le_sq₀ hmul.le (mul_pos hk hδ).le).mpr hδm
      dsimp [s]
      linarith only [hsquare,hδScale]
    have hs1 : s<1 := by dsimp [s]; linarith only [sq_pos_of_pos (mul_pos hk hx)]
    have hst : s≤t := by
      have hsquare : h^2≤(k*x)^2 := (sq_le_sq₀ hh.le (mul_pos hk hx).le).mpr hxy
      have hsq : h^2=1-t := Real.sq_sqrt (sub_nonneg.mpr ht.2.le)
      dsimp [s]
      linarith only [hsquare,hsq]
    have hγst : IntervalIntegrable γ volume s t :=
      (hγC.mono (fun _ hr=>⟨hₛ.trans hr.1,hr.2.trans_lt ht.2⟩)).intervalIntegrable_of_Icc hst
    have hRate' : ∀ r∈Icc s t,γ r≤Cγ/Real.sqrt (1-r) :=
      fun r hr => hRate r ⟨hₛ.trans hr.1,hr.2.trans_lt ht.2⟩
    have hsScale : Real.sqrt (1-s)=k*x := by
      dsimp [s]
      rw [show (1:ℝ)-(1-(k*x)^2)=(k*x)^2 by ring, Real.sqrt_sq (mul_pos hk hx).le]
    have hUP : ∀ y,p s y≤U*(k*x)*Real.exp (a*|y|/(k*x)) := by
      intro y
      have h := hUpper s ⟨hₛ,hs1⟩ y
      rw [hsScale] at h
      exact h
    have hLO : ∀ y,|y|≤(5/(4*k))*(k*x)→L*(k*x)≤p s y := by
      intro y hy
      have h := hCore s ⟨hₛ,hs1⟩ y
      rw [hsScale] at h
      exact h hy
    obtain ⟨G,hG,hqG,hGoodG⟩ := hGood t ht x hx hxδ hst
    obtain ⟨hMI,hMbound⟩ := hMoment t ht x hx hxδ hst
    exact actual_wedge_density_expectation_two_sided P γ W (Y t x) m A t x k Cγ hx hk hCγ ht.2
      hst hSmall hγst hRate' hNN hM hm0 hAEven hANN hConc hDeriv
      (hPath t ht x hx hxδ hst) (p s) (hpNN s) L U a hL hU ha hUP hLO G hG q hq hqG
      hGoodG H hMI hMbound (p t x) (hInvMeas t ht x hx hxδ hst) (hDensity t ht x hx hxδ hst)
  have hCoreUpper : ∀ y,p t y≤U*h*Real.exp (a*|y|/h) := hUpper t ht
  -- Explicit uniform witnesses as in the gluing proof.
  by_cases hzK : |z|≤h/k
  · have hA : a*|z|/h≤a/k := by
      calc
        _ ≤ a*(h/k)/h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzK ha) hh.le
        _ = _ := by field_simp
    have hPL := hCentral z hzK
    have hPU := (hCoreUpper z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA) (mul_pos hU hh).le)
    constructor
    · calc
        _ ≤ (L/(1+1/k))*(h+|z|) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ (L/(1+1/k))*(h+h/k) := mul_le_mul_of_nonneg_left (add_le_add_left hzK _) hc₁.le
        _ = L*h := by field_simp
        _ ≤ _ := hPL
    · calc
        _ ≤ U*Real.exp (a/k)*h := by linarith only [hPU,show U*h*Real.exp (a/k)=U*Real.exp (a/k)*h by ring]
        _ ≤ C*h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hC.le
  · have hz₀ : 0 < |z| := lt_of_le_of_lt (by positivity : 0≤h/k) (lt_of_not_ge hzK)
    have hKz : h≤k*|z| := by
      have h := (div_lt_iff₀ hk).mp (lt_of_not_ge hzK)
      linarith only [h]
    have hVal : p t z=p t |z| := by
      rcases le_or_gt 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_neg hz,hpEven]
    have hAwayZ := hAway |z| hz₀ hz hKz
    rw [hVal]
    constructor
    · calc
        _ ≤ (l/(1+k))*(h+|z|) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ ≤ (l/(1+k))*(k*|z|+|z|) := mul_le_mul_of_nonneg_left (add_le_add_right hKz _) hc₂.le
        _ = l*|z| := by field_simp <;> ring
        _ ≤ _ := hAwayZ.1
    · calc
        _ ≤ u*|z| := hAwayZ.2
        _ ≤ C*|z| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh.le) hC.le

#print axioms actual_preterminal_wedge_glue
#print axioms actual_preterminal_wedge_from_inverse_and_core

end
end SKPankov
