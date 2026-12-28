import ASEPActualGlobalRowTrace
import ASEPActualTwoPinL2Extension
open Finset BigOperators ENNReal Filter Topology
namespace ASEPTwoPin
noncomputable section

def rowTrace (n:ℕ) (h:Finset Site→ℂ) (z:Site) (d:ℤ) : ℝ≥0∞ := by
  classical
  exact ∑' p:ℤ×Finset Site, if z≠(p.1,d) ∧ p.2.card=n ∧ z∈p.2 ∧ (p.1,d)∈p.2 then ENNReal.ofReal (‖h p.2‖^2) else 0

theorem rowTrace_eq_pins (n:ℕ) (h:Finset Site→ℂ) (z:Site) (d:ℤ) :
    rowTrace n h z d=∑' t:ℤ, if z≠(t,d) then complexPinMass n h z (t,d) else 0 := by
  classical
  unfold rowTrace
  trans (∑' t:ℤ, ∑' B:Finset Site, if z≠(t,d) ∧ B.card=n ∧ z∈B ∧ (t,d)∈B then ENNReal.ofReal (‖h B‖^2) else 0)
  · exact ENNReal.tsum_prod (f:=fun (t:ℤ) (B:Finset Site)=>if z≠(t,d) ∧ B.card=n ∧ z∈B ∧ (t,d)∈B then ENNReal.ofReal (‖h B‖^2) else 0)
  apply tsum_congr;intro t
  by_cases ht:z≠(t,d) <;> simp [ht,complexPinMass]

theorem pinMass_finite (n:ℕ) (h:Finset Site→ℂ) (S:Finset (Finset Site))
    (hcard:∀ B∈S,B.card=n) (hsupp:∀ B∉S,h B=0) (a b:Site) :
    complexPinMass n h a b=ENNReal.ofReal (∑ B∈S,if a∈B ∧ b∈B then ‖h B‖^2 else 0) := by
  classical
  unfold complexPinMass
  rw [tsum_eq_sum (s:=S) (fun B hB=>by rw [hsupp B hB]; simp)]
  rw [ENNReal.ofReal_sum_of_nonneg (fun B hB=>by split_ifs <;> positivity)]
  apply Finset.sum_congr rfl;intro B hB
  simp [hcard B hB];split_ifs <;> simp

theorem actualRowTraceFiniteSupport (n:ℕ) (h:Finset Site→ℂ) (S:Finset (Finset Site))
    (hcard:∀ B∈S,B.card=n) (hsupp:∀ B∉S,h B=0) (z:Site) (d:ℤ) :
    rowTrace n h z d≤4*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  classical
  rw [rowTrace_eq_pins,ENNReal.tsum_eq_iSup_sum]
  apply iSup_le;intro T
  rw [←Finset.sum_filter]
  simp_rw [pinMass_finite n h S hcard hsupp]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun t ht=>Finset.sum_nonneg fun _ _=>by split_ifs <;> positivity)]
  exact (actualGlobalFiniteRowTrace n (fun B=>‖h B‖) S hcard (fun B hB=>by simp [hsupp B hB]) z d _
    (fun t ht=>(Finset.mem_filter.mp ht).2)).trans (mul_le_mul_left' (norm_exchange_le n h) _)

theorem cut_row_bound (n:ℕ) (h:Finset Site→ℂ) (hcard:∀ B,B.card≠n→h B=0)
    (hl2:Summable (fun B=>‖h B‖^2)) (t:ℝ) (ht:0<t) (z:Site) (d:ℤ) :
    rowTrace n (cut h t) z d≤4*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  classical
  let F:=level_set_finite h hl2 t ht
  have hs :∀ B∉F.toFinset,cut h t B=0:=by
    intro B hB
    have hle:‖h B‖≤t:=le_of_not_gt (fun hc=>hB (F.mem_toFinset.mpr hc))
    simp [cut,max_eq_right (sub_nonpos.mpr hle)]
  have hn :∀ B∈F.toFinset,B.card=n:=by
    intro B hB; by_contra hc
    have hgt:=F.mem_toFinset.mp hB
    change t<‖h B‖ at hgt
    rw [hcard B hc,norm_zero] at hgt;linarith
  exact (actualRowTraceFiniteSupport n (cut h t) F.toFinset hn hs z d).trans (mul_le_mul_left' (cut_energy n h t) _)

/-- Actual pin plus entire horizontal row trace on homogeneous square-summable complex clouds. -/
theorem actualRowTraceL2 (n:ℕ) (h:Finset Site→ℂ)
    (hcard:∀ B,B.card≠n→h B=0) (hl2:Summable (fun B=>‖h B‖^2)) (z:Site) (d:ℤ) :
    rowTrace n h z d≤4*((n-1:ℕ):ℝ≥0∞)*complexExchangeEnergy n h := by
  classical
  unfold rowTrace
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le;intro S
  let t:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos:∀ k,0<t k:=fun k=>by unfold t;positivity
  have hterm : ∀ p:ℤ×Finset Site, Tendsto (fun k=>if z≠(p.1,d) ∧ p.2.card=n ∧ z∈p.2 ∧ (p.1,d)∈p.2 then ENNReal.ofReal (‖cut h (t k) p.2‖^2) else 0) atTop
      (𝓝 (if z≠(p.1,d) ∧ p.2.card=n ∧ z∈p.2 ∧ (p.1,d)∈p.2 then ENNReal.ofReal (‖h p.2‖^2) else 0)) := by
    intro p;split_ifs
    · have hh:Tendsto (fun k=>max (‖h p.2‖-t k) 0) atTop (𝓝 ‖h p.2‖) := by
        simpa [max_eq_left (norm_nonneg _)] using ((tendsto_const_nhds : Tendsto (fun _:ℕ=>‖h p.2‖) atTop (𝓝 ‖h p.2‖)).sub ht).max (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0))
      simpa [cut_norm] using ENNReal.tendsto_ofReal (hh.pow 2)
    · exact tendsto_const_nhds
  apply le_of_tendsto (tendsto_finset_sum S (fun p _=>hterm p))
  filter_upwards with k
  apply (ENNReal.sum_le_tsum S).trans
  exact cut_row_bound n h hcard hl2 (t k) (hpos k) z d

#print axioms rowTrace_eq_pins
#print axioms actualRowTraceFiniteSupport
#print axioms actualRowTraceL2
end
end ASEPTwoPin
