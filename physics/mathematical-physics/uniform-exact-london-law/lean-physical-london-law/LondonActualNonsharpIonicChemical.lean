import LondonActualTwoElectronIonicGap
import LondonActualIonicManyBodyGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 10000000

/-- Uniform nonsharp ionic chemical constants. q already denotes the
physical atomic form with the +n/2 shift: the two-electron positive
gap and the two-spin Pauli gap for n≥3 suffice, with no assumption
that the sharp 3/8 gap has been formalized. -/
theorem actual_london_ionic_chemical_from_positive_gaps {γ ε:ℝ}(hγ:0<γ)(hε:0<ε):
    ∃θ c:ℝ,0<θ ∧ θ<1/2 ∧ 0<c ∧ ∀n:ℕ,∀m q:ℝ,0≤m→
      (n=0→0≤q)→(n=1→0≤q)→(n=2→ε*m≤q)→(3≤n→γ*((n:ℝ)-2)*m≤q)→
        (θ*((n:ℝ)-1)+c*|(n:ℝ)-1|)*m≤q:=by
  let θ:=min (1/8:ℝ) (min (ε/4) (γ/8))
  have hθ:0<θ:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ1:θ≤1/8:=min_le_left _ _
  have hθε:θ≤ε/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hθγ:θ≤γ/8:=(min_le_right _ _).trans (min_le_right _ _)
  let c:=θ
  refine ⟨θ,c,hθ,by linarith,hθ,?_⟩
  intro n m q hm h0 h1 h2 h3
  rcases n with _|n
  · simp [c]
    exact h0 rfl
  rcases n with _|n
  · simp
    exact h1 rfl
  rcases n with _|n
  · have H:=h2 rfl
    norm_num [c]
    have H2:=mul_le_mul_of_nonneg_right (show θ+θ≤ε by linarith) hm
    linarith only [H,H2]
  · have hn:3≤n+1+1+1:=by omega
    have hN:(3:ℝ)≤((n+1+1+1:ℕ):ℝ):=by exact_mod_cast hn
    have H:=h3 hn
    rw [abs_of_nonneg (show 0≤((n+1+1+1:ℕ):ℝ)-1 by linarith)]
    unfold c
    have hA:((n+1+1+1:ℕ):ℝ)-1≤2*(((n+1+1+1:ℕ):ℝ)-2):=by linarith
    have hB:=mul_le_mul_of_nonneg_left hA (show 0≤2*θ by positivity)
    have hC:=mul_le_mul_of_nonneg_right (show 4*θ≤γ by linarith) (show 0≤((n+1+1+1:ℕ):ℝ)-2 by linarith)
    have hD: (θ*(((n+1+1+1:ℕ):ℝ)-1)+θ*(((n+1+1+1:ℕ):ℝ)-1))≤γ*(((n+1+1+1:ℕ):ℝ)-2):=by
      nlinarith only [hB,hC]
    exact (mul_le_mul_of_nonneg_right hD hm).trans H

/-- Local IMS shell subtraction and the actual neutral energy shift
are absorbed by the strictly positive ionic margin, uniformly in
unbounded occupancy. -/
theorem actual_london_ionic_shell_absorption {θ c δ e m q:ℝ}(hc:0<c)(hm:0≤m)
    (hδ:0≤δ)(hδc:δ≤c/8)(he:|e|≤c/4)
    (n:ℕ)(hn:n≠1)
    (hq:(θ*((n:ℝ)-1)+c*|(n:ℝ)-1|)*m≤q):
    (e+θ*((n:ℝ)-1)+(c/2)*|(n:ℝ)-1|)*m≤q-δ*(n:ℝ)*m:=by
  have hN:1≤|(n:ℝ)-1|:=by
    rcases n with _|n
    · norm_num
    · have hn':1≤n:=by omega
      have H:(2:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast (show 2≤n+1 by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hN2:(n:ℝ)≤2*|(n:ℝ)-1|:=by
    have H:=le_abs_self ((n:ℝ)-1)
    linarith
  have hn0:0≤(n:ℝ):=by positivity
  have hE:e≤c/4:=(le_abs_self e).trans he
  have hA:=mul_le_mul_of_nonneg_right hδc hn0
  have hB:=mul_le_mul_of_nonneg_left hN2 (show 0≤c/8 by positivity)
  have hC:=mul_le_mul_of_nonneg_left hN (show 0≤c/4 by positivity)
  have HD:e+δ*(n:ℝ)≤(c/2)*|(n:ℝ)-1|:=by linarith only [hE,hA,hB,hC]
  have HH:=mul_le_mul_of_nonneg_right HD hm
  linarith only [HH,hq]

#print axioms actual_london_ionic_chemical_from_positive_gaps
#print axioms actual_london_ionic_shell_absorption
end
end LondonLower
