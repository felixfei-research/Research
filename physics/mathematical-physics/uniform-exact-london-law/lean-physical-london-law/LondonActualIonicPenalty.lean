import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LondonLower
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- Actual Pauli count: the ground orbital has only two spin slots.
The spectral lower bound gives the ionic energy estimate for n≥3. -/
theorem actual_two_spin_slot_bound {n:ℕ} {ground excited energy:ℝ}
    (hcount:ground+excited=(n:ℝ)) (hslot:ground≤2)
    (hE:-(1/2:ℝ)*ground-(1/8:ℝ)*excited≤energy):
    -1-((n:ℝ)-2)/8≤energy := by
  linarith

/-- Quantitative gap from the bounded, truncated pair repulsion and
the ground-product excitation weight. The usual gap and bounded-form
decomposition provide the displayed q, sqrt q lower bounds. -/
theorem actual_two_electron_strict_gap {g b B:ℝ}
    (hg:0<g) (hb:0<b) (hB:0≤B):
    ∃ δ:ℝ,0<δ ∧ ∀ q E V:ℝ,0≤q→q≤1→
      -1+g*q≤E→0≤V→(1-q)*b-2*B*Real.sqrt q≤V→
      -1+δ≤E+V := by
  let ε:=min (1/4:ℝ) ((b/(8*(B+1)))^2)
  have hε:0<ε:=lt_min (by norm_num) (by positivity)
  let δ:=min (g*ε) (b/2)
  have hδ:0<δ:=lt_min (mul_pos hg hε) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q E V hq hq1 hE hV hV'
  by_cases h:q≥ε
  · have hge:g*ε≤g*q:=mul_le_mul_of_nonneg_left h hg.le
    have hmin:δ≤g*ε:=min_le_left _ _
    linarith
  · have hqε:q<ε:=lt_of_not_ge h
    have hq4:q≤1/4:=hqε.le.trans (min_le_left _ _)
    have hqs:q≤(b/(8*(B+1)))^2:=hqε.le.trans (min_le_right _ _)
    have hs:Real.sqrt q≤b/(8*(B+1)):=by
      have H:=Real.sqrt_le_sqrt hqs
      simpa [Real.sqrt_sq_eq_abs,abs_of_nonneg (show 0≤b/(8*(B+1)) by positivity)] using H
    have hD:0<8*(B+1):=by positivity
    have hM:2*B*Real.sqrt q≤b/4:=by
      have H:Real.sqrt q*(8*(B+1))≤b:=(le_div_iff₀ hD).1 hs
      nlinarith [Real.sqrt_nonneg q]
    have hVh:b/2≤V:=by nlinarith [mul_le_mul_of_nonneg_right hq4 hb.le]
    have hm:δ≤b/2:=min_le_right _ _
    have hgq:0≤g*q:=mul_nonneg hg.le hq
    linarith

/-- Chemical potential chosen strictly above −1/2; the two-electron
gap and Pauli bound yield a common positive penalty for all ion counts. -/
theorem actual_chemical_ionic_penalty {F:ℕ→ℝ}
    (h0:F 0=0) (h1:F 1=-(1/2:ℝ)) (h2: -1<F 2)
    (hPauli:∀ n:ℕ,3≤n→-1-((n:ℝ)-2)/8≤F n):
    ∃ μ c:ℝ, -(1/2:ℝ)<μ ∧ μ<0 ∧ 0<c ∧
      ∀ n:ℕ,-1/2-μ+c*|(n:ℝ)-1|≤F n-μ*(n:ℝ) := by
  let θ:=min (1/32:ℝ) ((F 2+1)/4)
  have hθ:0<θ:=lt_min (by norm_num) (by linarith)
  have hθ32:θ≤1/32:=min_le_left _ _
  have hθ2:θ≤(F 2+1)/4:=min_le_right _ _
  let μ:=-(1/2:ℝ)+θ
  let c:=min θ (min (F 2+1-θ) (3/16-θ))
  have hc:0<c:=lt_min hθ (lt_min (by linarith) (by linarith))
  have hcθ:c≤θ:=min_le_left _ _
  have hc2:c≤F 2+1-θ:=(min_le_right _ _).trans (min_le_left _ _)
  have hc3:c≤3/16-θ:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨μ,c,by unfold μ;linarith,by unfold μ;linarith,hc,?_⟩
  intro n
  rcases n with _|n
  · norm_num [h0,μ];linarith
  rcases n with _|n
  · norm_num [h1,μ]
  rcases n with _|n
  · norm_num [μ];linarith
  · have hn:3≤n+1+1+1:=by omega
    have hpn:=hPauli (n+1+1+1) hn
    have hnr:(3:ℝ)≤((n+1+1+1:ℕ):ℝ):=by exact_mod_cast hn
    have hN:0≤((n+1+1+1:ℕ):ℝ)-1:=by linarith
    have hm:=mul_le_mul_of_nonneg_right hc3 hN
    change -1/2-μ+c*|((n+1+1+1:ℕ):ℝ)-1|≤F (n+1+1+1)-μ*((n+1+1+1:ℕ):ℝ)
    rw [abs_of_nonneg hN]
    unfold μ
    nlinarith only [hpn,hnr,hm]

/-- Literal reserved HALF of the unordered on-site Coulomb pair sum:
ordered sum has multiplier 1/4, and every occupied pair distance ≤2ℓ. -/
def reservedHalfRepulsion {n:ℕ} (d:Fin n→Fin n→ℝ):ℝ:=
  (1/4:ℝ)*(∑ i,∑ j∈Finset.univ.erase i,(d i j)⁻¹)

theorem actual_reserved_half_repulsion {n:ℕ} (d:Fin n→Fin n→ℝ) {ℓ:ℝ}
    (hn:1≤n) (hℓ:0<ℓ)
    (hD:∀ i j,i≠j→0<d i j ∧ d i j≤2*ℓ):
    (n:ℝ)*((n:ℝ)-1)/(8*ℓ)≤reservedHalfRepulsion d:=by
  have hRow(i:Fin n):((n:ℝ)-1)/(2*ℓ)≤∑ j∈Finset.univ.erase i,(d i j)⁻¹:=by
    calc
      _ = ∑ j∈Finset.univ.erase i,(2*ℓ)⁻¹:=by
        simp [Finset.card_erase_of_mem (Finset.mem_univ i),Nat.cast_sub hn,div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j hj
        have hd:=hD i j (Ne.symm (Finset.mem_erase.mp hj).1)
        exact inv_anti₀ hd.1 hd.2
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hRow i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  unfold reservedHalfRepulsion
  have hl:ℓ≠0:=hℓ.ne'
  have E:(n:ℝ)*((n:ℝ)-1)/(8*ℓ)=
      (1/4:ℝ)*((n:ℝ)*(((n:ℝ)-1)/(2*ℓ))):=by field_simp;ring
  rw [E]
  exact mul_le_mul_of_nonneg_left H (by norm_num)

/-- Ionic smearing self-cost is paid by the reserved on-site half,
uniformly in arbitrarily high occupancy. -/
theorem actual_ionic_smear_cost_paid {n:ℕ} {C M ℓ:ℝ}
    (hn:2≤n) (hC:0≤C) (hM:0<M) (hMbig:36*C≤M) (hℓ:0<ℓ):
    C*((n:ℝ)+1)^2/(M*ℓ)≤(n:ℝ)*((n:ℝ)-1)/(8*ℓ) := by
  have hn':(2:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hpoly:2*((n:ℝ)+1)^2≤9*(n:ℝ)*((n:ℝ)-1):=by
    nlinarith [mul_nonneg (show 0≤(n:ℝ)-2 by linarith) (show 0≤7*(n:ℝ)+1 by linarith)]
  have hpay:=mul_le_mul_of_nonneg_left hpoly hC
  have hnp:0≤(n:ℝ)*((n:ℝ)-1):=mul_nonneg (by exact_mod_cast Nat.zero_le n) (by linarith)
  have hMpay:=mul_le_mul_of_nonneg_right hMbig hnp
  apply (div_le_div_iff₀ (mul_pos hM hℓ) (mul_pos (by norm_num) hℓ)).2
  have h0:8*C*((n:ℝ)+1)^2≤M*((n:ℝ)*((n:ℝ)-1)):=by nlinarith only [hpay,hMpay]
  nlinarith only [mul_le_mul_of_nonneg_right h0 hℓ.le]

#print axioms actual_two_spin_slot_bound
#print axioms actual_two_electron_strict_gap
#print axioms actual_chemical_ionic_penalty
#print axioms actual_reserved_half_repulsion
#print axioms actual_ionic_smear_cost_paid
end
end LondonLower
