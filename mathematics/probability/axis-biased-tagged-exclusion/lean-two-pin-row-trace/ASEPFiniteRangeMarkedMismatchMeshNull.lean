import ASEPFiniteRangeMarkedRegularizedMismatchMesh
import ASEPFiniteRangeMarkedNoSimultaneousCountJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedEventualMismatchMesh (D:Finset Site) (N M:ℕ) (i:{z:Site // z∈D}) (x:Site):Set (ASEPFiniteRangeMarkedRealTimePath D):=
  ⋂n:ℕ,⋂(_h:M≤n),asepFiniteRangeMarkedMismatchMeshEvent D N n i x

theorem asepFiniteRangeMarkedEventualMismatchMeshNull (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
(N M:ℕ) (i:{z:Site // z∈D}) (x:Site):
    asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (asepFiniteRangeMarkedEventualMismatchMesh D N M i x)=0:=by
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
    _≤asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp (asepFiniteRangeMarkedMismatchMeshEvent D N n i x):=measure_mono (by
      intro a ha
      exact Set.mem_iInter.mp (Set.mem_iInter.mp ha n) hnM)
    _≤ENNReal.ofReal (2*(N:ℝ)*C^2/(n:ℝ)):=asepFiniteRangeMarkedMismatchMeshBound D ρ hρ hρ1 p hp N n i x hn0 hsmall
    _≤ε:=by rw [←ENNReal.ofReal_coe_nnreal];exact ENNReal.ofReal_le_ofReal hBε

theorem asepFiniteRangeMarkedNoEventuallyMismatchAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
:
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀N M:ℕ,∀i:{z:Site // z∈D},∀x:Site,a∉asepFiniteRangeMarkedEventualMismatchMesh D N M i x:=by
  rw [ae_all_iff]
  intro N
  rw [ae_all_iff]
  intro M
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro x
  exact measure_eq_zero_iff_ae_notMem.mp (asepFiniteRangeMarkedEventualMismatchMeshNull D ρ hρ hρ1 p hp N M i x)

#print axioms asepFiniteRangeMarkedEventualMismatchMeshNull
#print axioms asepFiniteRangeMarkedNoEventuallyMismatchAE
end
end ASEPTwoPin
