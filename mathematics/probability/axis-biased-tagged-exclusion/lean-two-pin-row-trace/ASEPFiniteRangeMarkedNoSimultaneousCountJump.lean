import ASEPFiniteRangeMarkedMeshJumpDetection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedEventualDoubleMesh (D:Finset Site) (N M:ℕ):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  ⋂n:ℕ,⋂(_h:M≤n),asepFiniteRangeMarkedDoubleMeshEvent D N n

theorem asepFiniteRangeMarkedEventualDoubleMeshNull (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (N M:ℕ):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (asepFiniteRangeMarkedEventualDoubleMesh D N M)=0:=by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  change _≤(0:ENNReal)+↑ε
  rw [zero_add]
  let C:=16*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let B:=2*(N:ℝ)*C^2
  have hB:0≤B:=by positivity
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
    _≤asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (asepFiniteRangeMarkedDoubleMeshEvent D N n):=measure_mono (by
      intro a ha
      exact Set.mem_iInter.mp (Set.mem_iInter.mp ha n) hnM)
    _≤ENNReal.ofReal (2*(N:ℝ)*C^2/(n:ℝ)):=asepFiniteRangeMarkedDoubleMeshBound D ρ hρ hρ1 p hp N n hn0 hsmall
    _≤ε:=by rw [←ENNReal.ofReal_coe_nnreal];exact ENNReal.ofReal_le_ofReal hBε

theorem asepFiniteRangeMarkedNoDoubleJumpAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∀u:NNReal,u<t→∀c:(ASEPFiniteRangeCountRegister D),
      (∀v:NNReal,u<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)→
      asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a t)≤asepFiniteRangeCountTotal D c+1:=by
  have H:∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀N M:ℕ,a∉asepFiniteRangeMarkedEventualDoubleMesh D N M:=by
    rw [ae_all_iff]
    intro N
    rw [ae_all_iff]
    intro M
    exact measure_eq_zero_iff_ae_notMem.mp (asepFiniteRangeMarkedEventualDoubleMeshNull D ρ hρ hρ1 p hp N M)
  filter_upwards [H] with a ha
  intro t ht u hu c hc
  by_contra hj
  have hj':asepFiniteRangeCountTotal D c+2≤asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a t):=by omega
  obtain ⟨N,hN⟩:=exists_nat_gt t
  obtain ⟨M,hM⟩:=asepFiniteRangeMarkedDoubleJumpMeshEventually D a N t ht hN.le u hu c hc hj'
  apply ha N M
  unfold asepFiniteRangeMarkedEventualDoubleMesh
  exact Set.mem_iInter.mpr fun n=>Set.mem_iInter.mpr fun hn=>hM n hn

theorem asepFiniteRangeMarkedSingleCountJumpAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀t:NNReal,0<t→∃c:(ASEPFiniteRangeCountRegister D),∃u:NNReal,u<t∧
      (∀v:NNReal,u<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)∧
      c≤asepFiniteRangeMarkedCountRegularization D a t∧
      asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a t)≤asepFiniteRangeCountTotal D c+1:=by
  filter_upwards [asepFiniteRangeMarkedNoDoubleJumpAE D ρ hρ hρ1 p hp] with a ha
  intro t ht
  obtain ⟨u,hu,c,hc⟩:=asepFiniteRangeMarkedCountRegularizationLeftConstant D a t ht
  refine ⟨c,u,hu,hc,?_,ha t ht u hu c hc⟩
  obtain ⟨v,hv1,hv2⟩:=exists_between hu
  rw [←hc v hv1 hv2]
  exact asepFiniteRangeMarkedCountRegularizationMono D a hv2.le

#print axioms asepFiniteRangeMarkedEventualDoubleMeshNull
#print axioms asepFiniteRangeMarkedNoDoubleJumpAE
#print axioms asepFiniteRangeMarkedSingleCountJumpAE
end
end ASEPTwoPin
