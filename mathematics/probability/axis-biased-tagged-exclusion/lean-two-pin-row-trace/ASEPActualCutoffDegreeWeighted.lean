import ASEPActualCutoffDegreeDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualCutoffFirstArgument (γ L:ℝ) (n:ℕ):ℝ:=Real.log (1+(n:ℝ)/actualCutoffDegreeScale γ L n)
def actualCutoffSecondArgument (γ L:ℝ) (n:ℕ):ℝ:=Real.log (1+actualCutoffDegreeScale γ L n)

theorem cutoffSqrtFirstWeight (n b:ℝ) (hn:0≤n) (hb:0<b):
    Real.sqrt (n*b)/(n+b)≤1/2:=by
  have h0:0≤n*b:=mul_nonneg hn hb.le
  have hsq:=Real.sq_sqrt h0
  have hh:0≤Real.sqrt (n*b):=Real.sqrt_nonneg _
  have hp:0<n+b:=by linarith
  apply (div_le_iff₀ hp).2
  nlinarith [sq_nonneg (n-b),sq_nonneg (Real.sqrt (n*b)-(n+b)/2)]

theorem actualCutoffFirstWeightedDifference (γ L:ℝ) (hγ:0≤γ) (hγ1:γ≤1) (n:ℕ):
    Real.sqrt ((n:ℝ)*actualCutoffDegreeScale γ L n)*
      |actualCutoffFirstArgument γ L (n+1)-actualCutoffFirstArgument γ L n|≤1/2:=by
  have hb:=actualCutoffDegreeScale_pos γ L n
  have h:0≤actualCutoffFirstArgument γ L (n+1)-actualCutoffFirstArgument γ L n ∧
    actualCutoffFirstArgument γ L (n+1)-actualCutoffFirstArgument γ L n≤1/((n:ℝ)+actualCutoffDegreeScale γ L n):=by
    simpa [actualCutoffFirstArgument] using actualCutoffFirstFactorLogDifference γ L hγ hγ1 n
  rw [abs_of_nonneg h.1]
  apply (mul_le_mul_of_nonneg_left h.2 (Real.sqrt_nonneg _)).trans
  rw [mul_one_div]
  exact cutoffSqrtFirstWeight _ _ (by positivity) hb

theorem actualCutoffSecondWeightedDifference (γ L:ℝ) (hγ:0≤γ) (hγ1:γ≤1) (n:ℕ):
    Real.sqrt ((n:ℝ)*actualCutoffDegreeScale γ L n)*
      |actualCutoffSecondArgument γ L (n+1)-actualCutoffSecondArgument γ L n|≤1:=by
  let d:=actualCutoffSecondArgument γ L (n+1)-actualCutoffSecondArgument γ L n
  let b:=actualCutoffDegreeScale γ L n
  let b':=actualCutoffDegreeScale γ L (n+1)
  have hd:=actualCutoffSecondFactorLogDifference γ L hγ hγ1 n
  change 0≤d ∧ d≤1/((n:ℝ)+1) ∧ (d≠0→b'=((n:ℝ)+2)^γ) at hd
  change Real.sqrt ((n:ℝ)*b)*|d|≤1
  by_cases h0:d=0
  · simp [h0]
  · have hb':b'=((n:ℝ)+2)^γ:=hd.2.2 h0
    have hb:b≤b':=actualCutoffDegreeScale_mono γ L hγ n
    have hx:1≤(n:ℝ)+2:=by linarith [show 0≤(n:ℝ) by positivity]
    have hB:b'≤(n:ℝ)+2:=by
      rw [hb']
      simpa using Real.rpow_le_rpow_of_exponent_le hx hγ1
    have hsq: (n:ℝ)*b≤((n:ℝ)+1)^2:=by
      have h:=mul_le_mul_of_nonneg_left (hb.trans hB) (show 0≤(n:ℝ) by positivity)
      nlinarith
    have hs:Real.sqrt ((n:ℝ)*b)≤(n:ℝ)+1:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      rw [Real.sq_sqrt (mul_nonneg (by positivity) (actualCutoffDegreeScale_pos γ L n).le)]
      exact hsq
    rw [abs_of_nonneg hd.1]
    apply (mul_le_mul_of_nonneg_left hd.2.1 (Real.sqrt_nonneg _)).trans
    rw [mul_one_div]
    exact (div_le_one₀ (by positivity)).2 hs


def actualDoubleLogCutoff (χ1 χ2:ℝ→ℝ) (γ L R:ℝ) (n:ℕ):ℝ:=
  χ1 (actualCutoffFirstArgument γ L n/R)*χ2 (actualCutoffSecondArgument γ L n/R)

theorem actualDoubleLogCutoffWeighted (χ1 χ2:ℝ→ℝ) (M1 M2 γ L R:ℝ)
    (hR:0<R) (hM1:0≤M1) (hM2:0≤M2) (hγ:0≤γ) (hγ1:γ≤1)
    (hχ1:∀ x,0≤χ1 x ∧ χ1 x≤1) (hχ2:∀ x,0≤χ2 x ∧ χ2 x≤1)
    (hLip1:∀ x y,|χ1 x-χ1 y|≤M1*|x-y|)
    (hLip2:∀ x y,|χ2 x-χ2 y|≤M2*|x-y|) (n:ℕ):
    Real.sqrt ((n:ℝ)*actualCutoffDegreeScale γ L n)*
      |actualDoubleLogCutoff χ1 χ2 γ L R (n+1)-actualDoubleLogCutoff χ1 χ2 γ L R n|≤(M1/2+M2)/R:=by
  let a:=actualCutoffFirstArgument γ L (n+1)
  let a₀:=actualCutoffFirstArgument γ L n
  let b:=actualCutoffSecondArgument γ L (n+1)
  let b₀:=actualCutoffSecondArgument γ L n
  let W:=Real.sqrt ((n:ℝ)*actualCutoffDegreeScale γ L n)
  let A:=χ1 (a/R)
  let A₀:=χ1 (a₀/R)
  let B:=χ2 (b/R)
  let B₀:=χ2 (b₀/R)
  have hW:0≤W:=Real.sqrt_nonneg _
  have hA:|A|≤1:=by rw [abs_of_nonneg (hχ1 _).1];exact (hχ1 _).2
  have hB0:|B₀|≤1:=by rw [abs_of_nonneg (hχ2 _).1];exact (hχ2 _).2
  have h1:|A-A₀|≤M1/R*|a-a₀|:=by
    have hh:=hLip1 (a/R) (a₀/R)
    rw [←sub_div,abs_div,abs_of_pos hR] at hh
    change |A-A₀|≤_
    convert hh using 1
    ring
  have h2:|B-B₀|≤M2/R*|b-b₀|:=by
    have hh:=hLip2 (b/R) (b₀/R)
    rw [←sub_div,abs_div,abs_of_pos hR] at hh
    change |B-B₀|≤_
    convert hh using 1
    ring
  have ht:|A*B-A₀*B₀|≤|A-A₀|+|B-B₀|:=by
    rw [show A*B-A₀*B₀=(A-A₀)*B₀+A*(B-B₀) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have ha:=mul_le_mul_of_nonneg_left hB0 (abs_nonneg (A-A₀))
    have hb:=mul_le_mul_of_nonneg_right hA (abs_nonneg (B-B₀))
    linarith
  change W*|A*B-A₀*B₀|≤_
  apply (mul_le_mul_of_nonneg_left ht hW).trans
  rw [mul_add]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 hW) (mul_le_mul_of_nonneg_left h2 hW))
  rw [mul_left_comm W (M1/R),mul_left_comm W (M2/R)]
  have hf:W*|a-a₀|≤1/2:=actualCutoffFirstWeightedDifference γ L hγ hγ1 n
  have hs:W*|b-b₀|≤1:=actualCutoffSecondWeightedDifference γ L hγ hγ1 n
  have hf':M1/R*(W*|a-a₀|)≤M1/R*(1/2):=mul_le_mul_of_nonneg_left hf (by positivity)
  have hs':M2/R*(W*|b-b₀|)≤M2/R*1:=mul_le_mul_of_nonneg_left hs (by positivity)
  apply (add_le_add hf' hs').trans
  ring_nf
  exact le_rfl
#print axioms actualCutoffFirstWeightedDifference
#print axioms actualCutoffSecondWeightedDifference
#print axioms actualDoubleLogCutoffWeighted
end
end ASEPTwoPin
