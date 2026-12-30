import ASEP1DBulkMismatchMesh
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def bulkMismatch_eventualMesh (D:Finset Site) (N M:ℕ) (x:Site) (V:Finset Site):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  ⋂n:ℕ,⋂(_h:M≤n),bulkMismatch_meshEvent D N n x V

theorem bulkMismatch_eventualNull (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(N M:ℕ) (x:Site) (V:Finset Site):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (bulkMismatch_eventualMesh D N M x V)=0:=by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  change _≤(0:ENNReal)+↑ε
  rw [zero_add]
  let C:=8*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let K:=actualPalmMarkedTaylorTailConstant (insert x V).card
  let B:=(N:ℝ)*C^2*K
  have hK:0≤K:=actualPalmMarkedTaylorTailConstantNonneg _
  have hB:0≤B:=by unfold B;positivity
  obtain ⟨n,hn⟩:=exists_nat_gt (max (M:ℝ) (max (2*C+1) (B/(ε:ℝ))))
  have hnM:M≤n:=by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hn))
  have hn0:0<n:=by
    have H:(2*C+1)<(n:ℝ):=(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
    exact_mod_cast (show (0:ℝ)<n by linarith)
  have hnC:2*C≤(n:ℝ):=by
    have H:(2*C+1)<(n:ℝ):=(le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
    linarith
  have hsmall:C/(n:ℝ)≤1/2:=by apply (div_le_iff₀ (by positivity:(0:ℝ)<n)).mpr;linarith
  have hnB:B/(ε:ℝ)<(n:ℝ):=(le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hε':0<(ε:ℝ):=by exact_mod_cast hε
  have hBε:B/(n:ℝ)≤ε:=by
    apply (div_le_iff₀ (by positivity:(0:ℝ)<n)).mpr
    have H: B<(n:ℝ)*(ε:ℝ):=(div_lt_iff₀ hε').mp hnB
    nlinarith
  calc
    _≤asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (bulkMismatch_meshEvent D N n x V):=measure_mono (by
      intro a ha
      exact Set.mem_iInter.mp (Set.mem_iInter.mp ha n) hnM)
    _≤ENNReal.ofReal (B/(n:ℝ)):=by
      have H:=bulkMismatch_meshBound D ρ hρ hρ1 p hp N n x V hn0 hsmall
      apply H.trans_eq
      congr 1
      unfold B K C
      ring
    _≤ε:=by rw [←ENNReal.ofReal_coe_nnreal];exact ENNReal.ofReal_le_ofReal hBε

theorem bulkMismatch_noEventuallyAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀N M:ℕ,∀x:Site,∀V:Finset Site,a∉bulkMismatch_eventualMesh D N M x V:=by
  rw [ae_all_iff]
  intro N
  rw [ae_all_iff]
  intro M
  rw [ae_all_iff]
  intro x
  rw [ae_all_iff]
  intro V
  exact measure_eq_zero_iff_ae_notMem.mp (bulkMismatch_eventualNull D ρ hρ hρ1 p hp N M x V)


#print axioms bulkMismatch_eventualNull
#print axioms bulkMismatch_noEventuallyAE
end
end ASEP1D
