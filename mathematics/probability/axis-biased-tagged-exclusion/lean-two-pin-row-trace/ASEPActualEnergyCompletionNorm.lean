import ASEPActualBallCompletion
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualEdgeGradient (n:ℕ) (f:Finset Site→ℂ) (e:MarkedEdge):ℂ:=by
  classical exact if neighbor e.1.1 e.1.2 ∧ e.2.card=n then f e.2-f (swapSet e.1.1 e.1.2 e.2) else 0

theorem actualEnergy_gradient (n:ℕ) (f:Finset Site→ℂ):
    complexExchangeEnergy n f=∑' e:MarkedEdge,ENNReal.ofReal (‖actualEdgeGradient n f e‖^2):=by
  classical
  unfold complexExchangeEnergy
  apply tsum_congr;intro e
  unfold actualEdgeGradient
  split_ifs <;> simp

theorem actualEdgeGradient_sub (n:ℕ) (f g:Finset Site→ℂ) (e:MarkedEdge):
    actualEdgeGradient n (fun B=>f B-g B) e=actualEdgeGradient n f e-actualEdgeGradient n g e:=by
  classical
  unfold actualEdgeGradient
  split_ifs
  · ring
  · simp

abbrev ActualEdgeLp:=lp (fun _:MarkedEdge=>ℂ) 2

def actualGradientLp (n:ℕ) (f:Finset Site→ℂ) (he:complexExchangeEnergy n f≠⊤):ActualEdgeLp:=
  ⟨actualEdgeGradient n f,memℓp_gen (by
    have h:=ENNReal.summable_toReal (by rw [←actualEnergy_gradient];exact he)
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    convert h using 1
    funext e
    norm_num [Real.rpow_natCast])⟩

theorem actualEnergy_ofGradientLp (n:ℕ) (f:Finset Site→ℂ) (u:ActualEdgeLp)
    (hu:∀ e,u e=actualEdgeGradient n f e):
    complexExchangeEnergy n f=ENNReal.ofReal (‖u‖^2):=by
  rw [actualEnergy_gradient]
  have hnorm:‖u‖^2=∑' e:MarkedEdge,‖u e‖^2:=by
    simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) u)
  have hs:Summable fun e:MarkedEdge=>‖u e‖^2:=by
    have h:=lp.memℓp u
    exact (by simpa using h.summable (by norm_num : 0<(2:ℝ≥0∞).toReal) )
  rw [hnorm,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hs]
  simp_rw [hu]

theorem actualGradientEnergyDifference (n:ℕ) (f g:Finset Site→ℂ)
    (hf:complexExchangeEnergy n f≠⊤) (hg:complexExchangeEnergy n g≠⊤):
    complexExchangeEnergy n (fun B=>f B-g B)=ENNReal.ofReal (‖actualGradientLp n f hf-actualGradientLp n g hg‖^2):=by
  apply actualEnergy_ofGradientLp
  intro e
  rw [actualEdgeGradient_sub]
  rfl

theorem actualEnergyLimit_exists (n:ℕ) (f:ℕ→Finset Site→ℂ)
    (hf:∀ k,complexExchangeEnergy n (f k)≠⊤) (hc:actualEnergyCauchy n f):
    ∃ E:ℝ≥0∞,E≠⊤ ∧ Tendsto (fun k=>complexExchangeEnergy n (f k)) atTop (𝓝 E):=by
  let u:ℕ→ActualEdgeLp:=fun k=>actualGradientLp n (f k) (hf k)
  have hu:CauchySeq u:=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩:=hc (ε/2) (by positivity)
    refine ⟨N,?_⟩
    intro i hi j hj
    have hh:=hN i hi j hj
    rw [actualGradientEnergyDifference n (f i) (f j) (hf i) (hf j)] at hh
    have hsq:‖u i-u j‖^2≤(ε/2)^2:=(ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hh
    rw [dist_eq_norm]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq).trans_lt (by linarith)
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete hu
  refine ⟨ENNReal.ofReal (‖v‖^2),ENNReal.ofReal_ne_top,?_⟩
  have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv.norm.pow 2)
  convert h using 1
  funext k
  exact actualEnergy_ofGradientLp n (f k) (u k) (fun _=>rfl)

#print axioms actualGradientEnergyDifference
#print axioms actualEnergyLimit_exists
end
end ASEPTwoPin
