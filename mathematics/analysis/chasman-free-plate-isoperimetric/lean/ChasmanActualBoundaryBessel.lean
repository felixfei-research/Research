import ChasmanActualBallSectors

namespace ChasmanFreePlate
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 1200000

/-- Magnitudes of the actual nonzero normal moment series of j1/i1,
with positive leading radial factor removed. j=n+1 is the power index. -/
def actualBoundaryTerm (d:ℕ) (s c:ℝ) (n:ℕ):ℝ :=
  2*((n:ℝ)+1)*(2*((n:ℝ)+1)+1+c)*actualBesselTerm ((d:ℝ)/2) s (n+1)

def actualBoundaryRatio (d:ℕ) (s c:ℝ) (n:ℕ):ℝ :=
  s/((d:ℝ)+2+2*((n:ℝ)+1)) *
  ((2*((n:ℝ)+1)+3+c)/(2*((n:ℝ)+1)+1+c)/(2*((n:ℝ)+1)))

lemma actual_boundary_term_positive {d:ℕ} {s c:ℝ}
    (hs:0<s) (hc:-1<c) (n:ℕ) : 0<actualBoundaryTerm d s c n := by
  unfold actualBoundaryTerm
  have hn:0≤(n:ℝ):=by positivity
  have hj:0<2*((n:ℝ)+1)+1+c:=by linarith
  have ha:=actual_bessel_term_positive (β:=(d:ℝ)/2) (by positivity) hs (n+1)
  positivity

lemma actual_boundary_ratio_step {d:ℕ} {s c:ℝ}
    (hc:-1<c) (n:ℕ) :
    actualBoundaryTerm d s c (n+1)=actualBoundaryTerm d s c n*actualBoundaryRatio d s c n := by
  unfold actualBoundaryTerm actualBoundaryRatio
  rw [actualBesselTerm]
  push_cast
  have hn : 0≤(n:ℝ):=by positivity
  have hj : 0<(n:ℝ)+1:=by positivity
  have hq : 0<2*((n:ℝ)+1)+1+c:=by linarith
  have hD : 0<(d:ℝ)+2+2*((n:ℝ)+1):=by positivity
  have hD' : 0<(n:ℝ)+1+(d:ℝ)/2+1:=by positivity
  have he : 0<(n:ℝ)+1+1:=by positivity
  field_simp [hj.ne',hq.ne',hD.ne',hD'.ne',he.ne']
  <;> ring

lemma actual_boundary_ratio_bound {d:ℕ} {s c:ℝ} (hs:0<s) (hc:-1<c)
    (n:ℕ) :
    actualBoundaryRatio d s c n ≤
      s/((d:ℝ)+2+2*((n:ℝ)+1))*(((n:ℝ)+2)/((n:ℝ)+1)/(2*((n:ℝ)+1))) := by
  let j:ℝ:=(n:ℝ)+1
  have hj:0<j:=by unfold j;positivity
  have hD:0<(d:ℝ)+2+2*j:=by positivity
  have hc' : 0<2*j+1+c:=by linarith
  have hQ:(2*j+3+c)/(2*j+1+c)≤(j+1)/j:=by
    apply (div_le_div_iff₀ hc' hj).2
    nlinarith only [hc]
  unfold actualBoundaryRatio
  rw [show (n:ℝ)+2=j+1 by unfold j;ring]
  change s/((d:ℝ)+2+2*j)*((2*j+3+c)/(2*j+1+c)/(2*j))≤
    s/((d:ℝ)+2+2*j)*((j+1)/j/(2*j))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hQ (by positivity)) (by positivity)

lemma actual_boundary_ratio_lt_one {d:ℕ} {s c:ℝ} (hs:0<s) (hD:s<(d:ℝ)+2) (hc:-1<c) (n:ℕ) :
    actualBoundaryRatio d s c n <1 := by
  let j:ℝ:=(n:ℝ)+1
  have hj:1≤j:=by
    unfold j
    have H:0≤(n:ℝ):=by positivity
    linarith
  have hjp : 0<j:=by linarith
  have hden:0<(d:ℝ)+2+2*j:=by positivity
  have h1:s/((d:ℝ)+2+2*j)<1:=(div_lt_one hden).2 (by linarith)
  have h2:(j+1)/j/(2*j)≤1:=by
    apply (div_le_iff₀ (by positivity:0<2*j)).2
    apply (div_le_iff₀ hjp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0≤2*j+1 by linarith)]
  have H:=actual_boundary_ratio_bound (d:=d) hs hc n
  rw [show (n:ℝ)+2=j+1 by unfold j;ring] at H
  change actualBoundaryRatio d s c n ≤ s/((d:ℝ)+2+2*j)*((j+1)/j/(2*j)) at H
  exact H.trans_lt ((mul_le_of_le_one_right (by positivity : 0≤s/((d:ℝ)+2+2*j)) h2).trans_lt h1)

lemma actual_boundary_ratio_half {d:ℕ} {s c:ℝ} (hs:0<s) (hD:s<(d:ℝ)+2) (hc:-1<c) (n:ℕ) :
    actualBoundaryRatio d s c (n+1) ≤ 1/2 := by
  let j:ℝ:=((n+1:ℕ):ℝ)+1
  have hj:2≤j:=by
    unfold j
    push_cast
    have H:0≤(n:ℝ):=by positivity
    linarith
  have hjp : 0<j:=by linarith
  have hden:0<(d:ℝ)+2+2*j:=by positivity
  have h1:s/((d:ℝ)+2+2*j)≤1:=(div_le_one hden).2 (by linarith)
  have h2:(j+1)/j/(2*j)≤1/2:=by
    apply (div_le_iff₀ (by positivity:0<2*j)).2
    apply (div_le_iff₀ hjp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (show 0≤j+1 by linarith)]
  have H:=actual_boundary_ratio_bound (d:=d) hs hc (n+1)
  rw [show ((n+1:ℕ):ℝ)+2=j+1 by unfold j;ring] at H
  change actualBoundaryRatio d s c (n+1) ≤ s/((d:ℝ)+2+2*j)*((j+1)/j/(2*j)) at H
  exact H.trans (by calc
    _≤1*((j+1)/j/(2*j)):=mul_le_mul_of_nonneg_right h1 (by positivity)
    _≤1/2:=by simpa using h2)

lemma actual_boundary_term_strict {d:ℕ} {s c:ℝ} (hs:0<s) (hD:s<(d:ℝ)+2) (hc:-1<c) (n:ℕ) :
    actualBoundaryTerm d s c (n+1)<actualBoundaryTerm d s c n := by
  rw [actual_boundary_ratio_step hc]
  exact mul_lt_of_lt_one_right (actual_boundary_term_positive hs hc n) (actual_boundary_ratio_lt_one hs hD hc n)

theorem actual_boundary_terms_summable {d:ℕ} {s c:ℝ} (hs:0<s) (hD:s<(d:ℝ)+2) (hc:-1<c) :
    Summable (actualBoundaryTerm d s c) := by
  have H (n:ℕ):actualBoundaryTerm d s c (n+2)≤actualBoundaryTerm d s c (n+1)/2:=by
    rw [show n+2=(n+1)+1 by omega,actual_boundary_ratio_step hc]
    have h:=mul_le_mul_of_nonneg_left (actual_boundary_ratio_half hs hD hc n)
      (actual_boundary_term_positive (d:=d) hs hc (n+1)).le
    linarith only [h]
  have hgeo : ∀ n:ℕ, actualBoundaryTerm d s c (n+1)≤actualBoundaryTerm d s c 1*(1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n+1+1=n+2 by omega]
      calc
        _≤actualBoundaryTerm d s c (n+1)/2:=H n
        _≤_:=by rw [pow_succ];linarith only [ih]
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_norm_bounded (g:=fun n:ℕ=>actualBoundaryTerm d s c 1*(1/2:ℝ)^n)
    ((summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)).mul_left _)
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (actual_boundary_term_positive (d:=d) hs hc (n+1)).le]
  exact hgeo n

/-- Strict negative ordinary Bessel moment after restoring positive
leading amplitude; positive modified Bessel moment from all positive
terms. Classical entire I-series convergence is the named input. -/
theorem actual_J_boundary_moment_negative {d:ℕ} {s c C:ℝ}
    (hs:0<s) (hd:s<(d:ℝ)+2) (hc:-1<c) (hC:0<C) :
    -C*actualAlternating (actualBoundaryTerm d s c)<0 := by
  have h:=actual_alternating_bounds (actual_boundary_terms_summable hs hd hc)
    (fun n=>(actual_boundary_term_positive hs hc n).le)
    (fun n=>(actual_boundary_term_strict hs hd hc n).le)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hC) (h.2.2 (actual_boundary_term_strict hs hd hc 2))

theorem actual_I_boundary_moment_positive {d:ℕ} {b2 c C:ℝ}
    (hb:0<b2) (hc:-1<c) (hC:0<C) (hS:Summable (actualBoundaryTerm d b2 c)) :
    0<C*(∑' n,actualBoundaryTerm d b2 c n) := by
  apply mul_pos hC
  exact hS.tsum_pos (fun n=>(actual_boundary_term_positive hb hc n).le) 0 (actual_boundary_term_positive hb hc 0)

/-- The actual negative and positive normal moments force a nonzero
ordinary-Bessel coefficient, same positive mixing ratio in every
degree-one mode. -/
theorem actual_degree_one_moment_normalization {MJ MI a b:ℝ}
    (hJ:MJ<0) (hI:0<MI) (hn:a≠0∨b≠0) (hM:a*MJ+b*MI=0) :
    a≠0 ∧ 0<(-MJ/MI) ∧ b=a*(-MJ/MI) := by
  have ha:a≠0:=by
    intro H;subst a
    simp at hM
    rcases hM with hb|hmi
    · simp [hb] at hn
    · exact hI.ne' hmi
  refine ⟨ha,div_pos (neg_pos.mpr hJ) hI,?_⟩
  field_simp [ne_of_gt hI]
  linarith only [hM]

#print axioms actual_boundary_ratio_step
#print axioms actual_boundary_term_strict
#print axioms actual_boundary_terms_summable
#print axioms actual_J_boundary_moment_negative
#print axioms actual_I_boundary_moment_positive
#print axioms actual_degree_one_moment_normalization
end
end ChasmanFreePlate
