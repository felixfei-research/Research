import BrownianActualMoments

noncomputable section
namespace BrownianCoagulation
open Set

/-- Full slope collapse for the actual Brownian reciprocal transform.
The source-class analytic fractional-Laplace formulas and exact Beta
evaluations enter through hMom (all admissible positive slope envelopes);
bounded positive derivative is from the linear measure estimates. -/
theorem actual_reciprocal_slope_collapse (H D Lplus Lminus : ℝ → ℝ)
    (a cplus cminus l u : ℝ)
    (ha : 0<a) (hcplus : 0<cplus) (hcminus : 0<cminus) (hl : 0<l)
    (hH : ∀ s>0, 0<H s)
    (hbound : ∀ s>0, l ≤ D s ∧ D s ≤ u)
    (hpos : ∀ s>0, 0≤Lplus s ∧ 0≤Lminus s)
    (hode : ∀ s>0, a*D s=1+Lplus s*Lminus s*(H s)^2)
    (hMom : ∀ m M : ℝ, 0<m → m≤M →
      (∀ s>0, m≤D s ∧ D s≤M) →
      ∀ s>0, cplus*m^alpha*(H s)^(-1-alpha)≤Lplus s ∧
        Lplus s≤cplus*M^alpha*(H s)^(-1-alpha) ∧
        cminus*(H s)^(alpha-1)*M^(-alpha)≤Lminus s ∧
        Lminus s≤cminus*(H s)^(alpha-1)*m^(-alpha)) :
    ∃ d>0, (∀ s>0, D s=d) ∧ a*d=1+cplus*cminus := by
  let S : Set ℝ := D '' Ioi 0
  let m := sInf S
  let M := sSup S
  have hS : S.Nonempty := ⟨D 1,⟨1,by norm_num,rfl⟩⟩
  have hbelow : BddBelow S := ⟨l,by
    rintro y ⟨s,hs,rfl⟩
    exact (hbound s hs).1⟩
  have habove : BddAbove S := ⟨u,by
    rintro y ⟨s,hs,rfl⟩
    exact (hbound s hs).2⟩
  have hm0 : 0<m := lt_of_lt_of_le hl (le_csInf hS (by
    rintro y ⟨s,hs,rfl⟩
    exact (hbound s hs).1))
  have henv : ∀ s>0, m≤D s ∧ D s≤M := by
    intro s hs
    have hh : D s ∈ S := ⟨s,hs,rfl⟩
    exact ⟨csInf_le hbelow hh,le_csSup habove hh⟩
  have hmM := le_trans (henv 1 (by norm_num)).1 (henv 1 (by norm_num)).2
  have hM0 := lt_of_lt_of_le hm0 hmM
  have hr : ∀ s>0, 1+cplus*cminus*(M/m)^(-alpha)≤a*D s ∧
      a*D s≤1+cplus*cminus*(M/m)^alpha := by
    intro s hs
    obtain ⟨h1,h2,h3,h4⟩ := hMom m M hm0 hmM henv s hs
    exact actual_mixed_slope_bounds a (H s) m M cplus cminus (Lplus s) (Lminus s) (D s)
      (hH s hs) hm0 hM0 hcplus hcminus (hpos s hs).1 (hpos s hs).2 h1 h2 h3 h4 (hode s hs)
  have hml : (1+cplus*cminus*(M/m)^(-alpha))/a≤m := le_csInf hS (by
    rintro y ⟨s,hs,rfl⟩
    exact (div_le_iff₀ ha).mpr (by simpa [mul_comm] using (hr s hs).1))
  have hMu : M≤(1+cplus*cminus*(M/m)^alpha)/a := csSup_le hS (by
    rintro y ⟨s,hs,rfl⟩
    exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using (hr s hs).2))
  have hml' := (div_le_iff₀ ha).mp hml
  have hMu' := (le_div_iff₀ ha).mp hMu
  have heq : M=m := actual_ratio_rigidity a (cplus*cminus) m M ha (mul_pos hcplus hcminus) hm0 hmM
    (by simpa [mul_comm a m] using hml') (by simpa [mul_comm a M] using hMu')
  use m,hm0
  constructor
  · intro s hs
    have hi := (henv s hs).2
    rw [heq] at hi
    exact le_antisymm hi (henv s hs).1
  · rw [heq,div_self hm0.ne',Real.one_rpow] at hml' hMu'
    linarith

/-- The positive reciprocal transform with a global linear upper bound
has zero intercept once its derivative collapses to one value. -/
theorem actual_reciprocal_zero_intercept (H : ℝ → ℝ) (d c s : ℝ)
    (hd : 0<d) (hc : 0<c) (hs : 0<s)
    (hH : ∀ t>0, 0<H t ∧ H t≤t/c)
    (hD : ∀ t>0, HasDerivAt H d t) : H s=d*s := by
  have hline : ∀ t>0, t≤s → H s = H t+d*(s-t) := by
    intro t ht hts
    have hi := actual_reciprocal_envelope (H := H) (D := fun _ => d) d d t (s-t)
      ht (sub_nonneg.mpr hts) hD (by intros; simp) (by intros; simp)
    rw [show t+(s-t)=s by ring] at hi
    exact le_antisymm hi.2 hi.1
  let g := H s-d*s
  have hg : g=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · let t := min (s/2) ((-g)/(2*d))
      have ht : 0<t := lt_min (by positivity) (div_pos (neg_pos.mpr hneg) (by positivity))
      have hts : t≤s := le_trans (min_le_left _ _) (by linarith)
      have ht2 := (le_div_iff₀ (by positivity : 0<2*d)).mp (min_le_right (s/2) ((-g)/(2*d)))
      have he := hline t ht hts
      have hHt := (hH t ht).1
      dsimp [g] at hneg
      change t*(2*d)≤ -g at ht2
      dsimp [g] at ht2
      nlinarith
    · let t := min (s/2) (g*c/2)
      have ht : 0<t := lt_min (by positivity) (by positivity)
      have hts : t≤s := le_trans (min_le_left _ _) (by linarith)
      have ht2 : t≤g*c/2 := min_le_right _ _
      have hu := (le_div_iff₀ hc).mp (hH t ht).2
      have he := hline t ht hts
      have hdt : 0≤d*t := by positivity
      have hg' : g=H t-d*t := by dsimp [g]; linarith
      have ht3 : H t ≤ g/2 := by
        apply (le_of_mul_le_mul_right ?_ hc)
        nlinarith
      rw [hg'] at hpos
      linarith
  dsimp [g] at hg
  linarith

/-- Conclusion of the reciprocal method in the exact Brownian scope.
The constant is a/(1+Γ(1+α)Γ(1−α)). -/
theorem actual_brownian_laplace_rigidity (L D Lplus Lminus : ℝ → ℝ)
    (a cplus cminus c l u : ℝ)
    (ha : 0<a) (hcplus : 0<cplus) (hcminus : 0<cminus) (hc : 0<c) (hl : 0<l)
    (hL : ∀ s>0, c/s≤L s)
    (hD : ∀ s>0, HasDerivAt (fun x => 1/L x) (D s) s)
    (hbound : ∀ s>0, l≤D s ∧ D s≤u)
    (hpos : ∀ s>0, 0≤Lplus s ∧ 0≤Lminus s)
    (hode : ∀ s>0, a*D s=1+Lplus s*Lminus s*(1/L s)^2)
    (hMom : ∀ m M : ℝ, 0<m → m≤M →
      (∀ s>0, m≤D s ∧ D s≤M) →
      ∀ s>0, cplus*m^alpha*(1/L s)^(-1-alpha)≤Lplus s ∧
        Lplus s≤cplus*M^alpha*(1/L s)^(-1-alpha) ∧
        cminus*(1/L s)^(alpha-1)*M^(-alpha)≤Lminus s ∧
        Lminus s≤cminus*(1/L s)^(alpha-1)*m^(-alpha)) :
    ∀ s>0, L s=(a/(1+cplus*cminus))/s := by
  have hLp : ∀ s>0, 0<L s := by
    intro s hs
    exact lt_of_lt_of_le (div_pos hc hs) (hL s hs)
  have hrec : ∀ s>0, 0<1/L s := by intro s hs; exact div_pos one_pos (hLp s hs)
  obtain ⟨d,hd,hdEq,had⟩ := actual_reciprocal_slope_collapse (fun s => 1/L s)
    D Lplus Lminus a cplus cminus l u ha hcplus hcminus hl hrec hbound hpos hode hMom
  have hzero : ∀ t>0, 0<1/L t ∧ 1/L t≤t/c := by
    intro t ht
    refine ⟨hrec t ht,?_⟩
    calc
      1/L t≤1/(c/t) := div_le_div_of_nonneg_left (by norm_num) (div_pos hc ht) (hL t ht)
      _ = _ := by field_simp
  have hD' : ∀ t>0, HasDerivAt (fun x => 1/L x) d t := by
    intro t ht
    rw [← hdEq t ht]
    exact hD t ht
  intro s hs
  have he := actual_reciprocal_zero_intercept (fun x => 1/L x) d c s hd hc hs hzero hD'
  have hC : 0<1+cplus*cminus := by positivity
  have h1 : L s*(d*s)=1 := by
    change 1/L s=d*s at he
    have z := (div_eq_iff (hLp s hs).ne').mp he
    linarith [show L s*(d*s)=(d*s)*L s by ring]
  apply (eq_div_iff hs.ne').mpr
  apply (eq_div_iff hC.ne').mpr
  rw [← had]
  nlinarith only [h1,show (L s*s)*(a*d)=a*(L s*(d*s)) by ring,show a*(L s*(d*s))=a by rw [h1,mul_one]]

#print axioms BrownianCoagulation.actual_reciprocal_slope_collapse
#print axioms BrownianCoagulation.actual_reciprocal_zero_intercept
#print axioms BrownianCoagulation.actual_brownian_laplace_rigidity
end BrownianCoagulation
