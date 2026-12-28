import RubinsteinDukeSurvivalSpectralSandwich

open Finset Filter Metric
open scoped BigOperators Topology
namespace RubinsteinDuke

def rdLength (n:ℕ):ℝ:=(n:ℝ)+1

/-- Genuine finite-block survival comparisons, encoding the two distinct
limiting stochastic estimates. For arbitrary rate slack, a prefactor
independent of the macroscopic block T is allowed. The eventual
quantifier is for each fixed T (there is no uniform-in-T finite-size
assumption). Neither a principal eigenvalue nor a spectral limit appears
in these hypotheses. -/
def RDSurvivalBlockComparisons (d γ:ℝ)(burn:ℕ→ℝ):Prop:=
    (∀ ε:ℝ,0<ε→∃ C:ℝ,0<C ∧ ∀ T:ℝ,1≤T→
      ∀ᶠ n:ℕ in atTop, ∀ p:RDOneMark n,
        rdOneMarkSurvival n d (burn n+(rdLength n)^3*T) p≤C*Real.exp (-(γ-ε)*T)) ∧
    (∀ ε:ℝ,0<ε→∃ c:ℝ,0<c ∧ ∀ T:ℝ,1≤T→
      ∀ᶠ n:ℕ in atTop,
        c*Real.exp (-(γ+ε)*T)≤rdOneMarkMeanSurvival n d ((rdLength n)^3*T))

theorem rd_length_pos (n:ℕ):0<rdLength n:=by unfold rdLength;positivity

/-- Absorb the finite prefactors by choosing a sufficiently large fixed
block T and using half the rate slack. -/
theorem rd_survival_comparisons_without_prefactors {d γ:ℝ}{burn:ℕ→ℝ}
    (h:RDSurvivalBlockComparisons d γ burn):
    (∀ ε:ℝ,0<ε→∃ T:ℝ,0<T ∧ ∀ᶠ n:ℕ in atTop,∀ p:RDOneMark n,
      rdOneMarkSurvival n d (burn n+(rdLength n)^3*T) p≤Real.exp (-(γ-ε)*T)) ∧
    (∀ ε:ℝ,0<ε→∃ T:ℝ,0<T ∧ ∀ᶠ n:ℕ in atTop,
      Real.exp (-(γ+ε)*T)≤rdOneMarkMeanSurvival n d ((rdLength n)^3*T)):=by
  constructor
  · intro ε hε
    obtain ⟨C,hC,hC'⟩:=h.1 (ε/2) (by positivity)
    let T:=max 1 (|Real.log C|/(ε/2))
    have hT:1≤T:=le_max_left _ _
    have ht:0<T:=zero_lt_one.trans_le hT
    have hLog:Real.log C≤(ε/2)*T:=by
      have H:= (div_le_iff₀ (show 0<ε/2 by positivity)).mp (le_max_right 1 (|Real.log C|/(ε/2)))
      change |Real.log C|≤T*(ε/2) at H
      nlinarith only [H,le_abs_self (Real.log C)]
    refine ⟨T,ht,?_⟩
    filter_upwards [hC' T hT] with n hn
    intro p
    calc
      _≤C*Real.exp (-(γ-ε/2)*T):=hn p
      _=Real.exp (Real.log C-(γ-ε/2)*T):=by rw [Real.exp_sub,Real.exp_log hC,neg_mul,Real.exp_neg]; ring
      _≤_:=Real.exp_le_exp.mpr (by nlinarith only [hLog])
  · intro ε hε
    obtain ⟨c,hc,hc'⟩:=h.2 (ε/2) (by positivity)
    let T:=max 1 (|Real.log c|/(ε/2))
    have hT:1≤T:=le_max_left _ _
    have ht:0<T:=zero_lt_one.trans_le hT
    have hLog:-(ε/2)*T≤Real.log c:=by
      have H:= (div_le_iff₀ (show 0<ε/2 by positivity)).mp (le_max_right 1 (|Real.log c|/(ε/2)))
      change |Real.log c|≤T*(ε/2) at H
      nlinarith only [H,neg_abs_le (Real.log c)]
    refine ⟨T,ht,?_⟩
    filter_upwards [hc' T hT] with n hn
    calc
      _≤Real.exp (Real.log c-(γ+ε/2)*T):=Real.exp_le_exp.mpr (by nlinarith only [hLog])
      _=c*Real.exp (-(γ+ε/2)*T):=by rw [Real.exp_sub,Real.exp_log hc,neg_mul,Real.exp_neg];ring
      _≤_:=hn

/-- The actual one-mark eigenvalue sequence has the asserted cubic limit
from finite-block survival comparisons and a subcubic nonnegative burn-in.
This is the nonstochastic passage from the separate survival estimates
to the principal eigenvalue, not a proof of those estimates. -/
theorem rd_one_mark_cubic_limit_from_survival {d γ:ℝ}{burn b:ℕ→ℝ}
    (hd:0<d)(hγ:0<γ)(hburn:∀ n,0≤burn n)
    (hburn0:Tendsto (fun n:ℕ=>burn n/(rdLength n)^3) atTop (𝓝 0))
    (hEig:∀ n,0<b n ∧ ValidMarkedEigenvalue n 1 d (b n) ∧
      ∀ a,ValidMarkedEigenvalue n 1 d a→b n≤a)
    (hComp:RDSurvivalBlockComparisons d γ burn):
    Tendsto (fun n:ℕ=>(rdLength n)^3*b n) atTop (𝓝 γ):=by
  let z:=fun n:ℕ=>(rdLength n)^3*b n
  obtain ⟨hU,hL⟩:=rd_survival_comparisons_without_prefactors hComp
  have hz0:∀ n,0≤z n:=fun n=>mul_nonneg (pow_nonneg (rd_length_pos n).le _) (hEig n).1.le
  have upper:∀ ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,z n≤γ+ε:=by
    intro ε hε
    obtain ⟨T,hT,hT'⟩:=hL ε hε
    filter_upwards [hT'] with n hn
    have H:=rd_one_mark_equilibrium_survival_le_eigenmin n d ((rdLength n)^3*T) (b n) hd
      (mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT.le) (hEig n).2.2
    have HH:=Real.exp_le_exp.mp (hn.trans H)
    change z n≤γ+ε
    apply le_of_mul_le_mul_right _ hT
    dsimp [z]
    nlinarith only [HH]
  have lower:∀ ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,γ-ε≤z n:=by
    intro ε hε
    obtain ⟨T,hT,hT'⟩:=hU (ε/2) (by positivity)
    let δ:ℝ:=ε*T/(2*(γ+1))
    have hδ:0<δ:=by dsimp [δ];positivity
    have hsmall:∀ᶠ n:ℕ in atTop,burn n/(rdLength n)^3<δ:=
      hburn0.eventually (gt_mem_nhds hδ)
    filter_upwards [hT',upper 1 zero_lt_one,hsmall] with n hn hnU hnS
    have ht:0≤burn n+(rdLength n)^3*T:=add_nonneg (hburn n) (mul_nonneg (pow_nonneg (rd_length_pos n).le _) hT.le)
    obtain ⟨p,hp⟩:=rd_one_mark_worst_survival_ge_eigen n d (burn n+(rdLength n)^3*T) (b n) hd.le ht (hEig n).2.1
    have HE:=Real.exp_le_exp.mp (hp.trans (hn p))
    have hscale:z n*(burn n/(rdLength n)^3)=b n*burn n:=by
      dsimp [z];field_simp [(rd_length_pos n).ne'] <;> ring
    have hProd:z n*(burn n/(rdLength n)^3)≤ε*T/2:=by
      calc
        _≤(γ+1)*(burn n/(rdLength n)^3):=mul_le_mul_of_nonneg_right hnU (div_nonneg (hburn n) (pow_nonneg (rd_length_pos n).le _))
        _≤(γ+1)*δ:=mul_le_mul_of_nonneg_left hnS.le (by positivity)
        _=_:=by dsimp [δ];field_simp [show γ+1≠0 by positivity]
    rw [hscale] at hProd
    apply le_of_mul_le_mul_right _ hT
    dsimp [z]
    nlinarith only [HE,hProd]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [upper (ε/2) (by positivity),lower (ε/2) (by positivity)] with n hU' hL'
  rw [Real.dist_eq,abs_lt]
  change -ε<z n-γ ∧ z n-γ<ε
  constructor <;> linarith

/-- Conditional full signed-chain cubic gap asymptotic. The existing exact
finite Marked/Walsh decomposition and finite occupancy lower bound are
used to show the gap is eventually the one-mark rate. Inputs are only
the two finite-block survival probability comparisons and subcubic
burn-in, and the physical positive end rate d. -/
theorem rd_actual_full_signed_cubic_limit_from_survival (d:ℝ)(hd:0<d)(burn:ℕ→ℝ)
    (hburn:∀ n,0≤burn n)
    (hburn0:Tendsto (fun n:ℕ=>burn n/(rdLength n)^3) atTop (𝓝 0))
    (hComp:RDSurvivalBlockComparisons d (Real.pi^2/(2*d)) burn):
    ∃ gap:ℕ→ℝ,
      (∀ n,0<gap n ∧ (∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
        ∀ x,signedGenerator n d F x= -(gap n)*F x) ∧
        ∀ b:ℝ,0<b→(∃ F:SignedState (Fin (n+1))→ℝ,(∃ x,F x≠0) ∧
          ∀ x,signedGenerator n d F x= -b*F x)→gap n≤b) ∧
      Tendsto (fun n:ℕ=>(rdLength n)^3*gap n) atTop (𝓝 (Real.pi^2/(2*d))):=by
  let γ:ℝ:=Real.pi^2/(2*d)
  have hγ:0<γ:=by dsimp [γ];positivity
  have H:=fun n:ℕ=>actual_finite_signed_gap_with_occupancy_bound n d hd
  choose occ one hOcc hOne hOE hOneE hOccMin hOneMin hGap hGapE hGapMin hEq using H
  let gap:=fun n:ℕ=>min (occ n) (one n)
  have HT:=rd_one_mark_cubic_limit_from_survival hd hγ hburn hburn0
    (fun n=>⟨hOne n,hOneE n,hOneMin n⟩) hComp
  have hUpper:∀ᶠ n:ℕ in atTop,(rdLength n)^3*one n≤γ+1:=
    HT.eventually (ge_mem_nhds (show γ<γ+1 by linarith))
  have hLarge:∀ᶠ n:ℕ in atTop,2*(γ+1)≤rdLength n:=by
    obtain ⟨N,hN⟩:=exists_nat_gt (2*(γ+1))
    filter_upwards [eventually_ge_atTop N] with n hn
    have HH:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
    unfold rdLength
    linarith
  have hmatch:∀ᶠ n:ℕ in atTop,gap n=one n:=by
    filter_upwards [hUpper,hLarge] with n hn hnL
    have hp:=rd_length_pos n
    have hp2:0<(n:ℝ)+2:=by positivity
    have hOcc':one n≤2/((n:ℝ)+2)^2:=by
      have h1:one n≤(γ+1)/(rdLength n)^3:=(le_div_iff₀ (pow_pos hp 3)).mpr (by linarith)
      apply h1.trans
      apply (div_le_div_iff₀ (pow_pos hp 3) (pow_pos hp2 2)).mpr
      have hs:(n:ℝ)+2≤2*rdLength n:=by unfold rdLength;linarith [show 0≤(n:ℝ) by positivity]
      have hsq:((n:ℝ)+2)^2≤(2*rdLength n)^2:=by nlinarith [sq_nonneg (2*rdLength n-((n:ℝ)+2))]
      calc
        _≤(γ+1)*(2*rdLength n)^2:=mul_le_mul_of_nonneg_left hsq (by positivity)
        _=2*(2*(γ+1))*(rdLength n)^2:=by ring
        _≤2*(rdLength n)*(rdLength n)^2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnL (by norm_num)) (sq_nonneg _)
        _=_:=by ring
    exact hEq n hOcc'
  refine ⟨gap,fun n=>⟨hGap n,hGapE n,hGapMin n⟩,?_⟩
  exact HT.congr' (hmatch.mono (fun n h=>by change rdLength n ^ 3 * one n = rdLength n ^ 3 * gap n;rw [h]))

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_survival_comparisons_without_prefactors
#print axioms RubinsteinDuke.rd_one_mark_cubic_limit_from_survival
#print axioms RubinsteinDuke.rd_actual_full_signed_cubic_limit_from_survival
