import ScottHilbertSynthesis
import ScottActualRawCellBridge

namespace ScottActual
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def lapAmp (A : Space→E) (k:Space) : ℝ := ‖k‖^2*‖A k‖

theorem weighted_from_two_memLp (A:Space→E)(ha:MemLp A 2 volume)
    (hl:MemLp (lapAmp A) 2 volume) : MemLp (weightedAmp A) 2 volume := by
  convert ha.norm.add hl using 1
  funext k
  unfold weightedAmp ambientWeight lapAmp
  simp [Pi.add_apply]
  ring

theorem ampEnergy_from_l2 (A:Space→E) (ha:MemLp A 2 volume)
    (hl:MemLp (lapAmp A) 2 volume) {M N:ℝ}
    (hm:(∫ k:Space,‖A k‖^2)≤M)(hn:(∫ k,lapAmp A k ^ 2)≤N) :
    ampEnergy A≤2*(M+N) := by
  have hi1:Integrable (fun k:Space=>‖A k‖^2):=
    (memLp_two_iff_integrable_sq_norm ha.1).mp ha
  have hi2:Integrable (fun k=>lapAmp A k ^ 2):=hl.integrable_sq
  have hW:=weighted_from_two_memLp A ha hl
  have hI:=hW.integrable_sq
  unfold ampEnergy
  have H : ∀ k, weightedAmp A k ^ 2 ≤ 2*(‖A k‖^2+lapAmp A k ^ 2) := by
    intro k
    have he:weightedAmp A k=‖A k‖+lapAmp A k := by
      unfold weightedAmp ambientWeight lapAmp
      ring
    rw [he]
    nlinarith [sq_nonneg (‖A k‖-lapAmp A k)]
  have hI':Integrable (fun k:Space=>2*(‖A k‖^2+lapAmp A k ^ 2)):=
    (hi1.add hi2).const_mul _
  calc
    _≤∫ k:Space, 2*(‖A k‖^2+lapAmp A k ^ 2):=integral_mono hI hI' H
    _=2*((∫ k:Space,‖A k‖^2)+∫ k,lapAmp A k ^ 2):=by
      rw [integral_const_mul,integral_add hi1 hi2]
    _≤2*(M+N):=by linarith

/-- A local scaled density represented by an actual Fourier synthesis of
a Hilbert-valued amplitude. The weighted H² estimate is not assumed.
Instead, the actual L² spectral mass and the second-multiplier L²
mass are bounded separately. Identification by Plancherel, the
physical Fourier inversion and the two energy bounds remain explicit. -/
def SpectralDensityCell (d:Space→ℝ)(K M:ℝ) : Prop :=
  ∃ A:Space→E, MemLp A 2 volume ∧ MemLp (lapAmp A) 2 volume ∧
      (∫ k:Space,‖A k‖^2) ≤ K*M ∧ (∫ k,lapAmp A k ^ 2) ≤ K*M ∧
      ∀ x ∈ ball (0:Space) 1, d x = ‖fourierSynthesis A x‖^2

def spectralCellCoeff (K:ℝ) : ℝ :=
  4*K*(6*unitVolume+2*Real.sqrt (6*unitVolume)*Real.sqrt (30*unitVolume))

theorem spectralCellCoeff_pos {K:ℝ}(hK:0<K) : 0<spectralCellCoeff K := by
  unfold spectralCellCoeff
  have hV:=unitVolume_pos
  positivity

theorem spectral_cell_density_holder (d:Space→ℝ){K M:ℝ}(hK:0<K)(hM:0≤M)
    (data:SpectralDensityCell (E:=E) d K M) :
    (0≤d 0 ∧ d 0≤spectralCellCoeff K*M) ∧
    ∀ y ∈ ball (0:Space) 1,|d y-d 0|≤(spectralCellCoeff K*M)*Real.sqrt (dist y 0) := by
  obtain ⟨A,ha,hl,hm,hn,hRep⟩:=data
  have hW:=weighted_from_two_memLp A ha hl
  have hE:=ampEnergy_from_l2 A ha hl hm hn
  have h4:ampEnergy A≤4*K*M:=by linarith
  have h0:(0:Space)∈ball (0:Space) 1:=mem_ball_self zero_lt_one
  have he0:=hRep 0 h0
  have hV:=unitVolume_pos
  have ha0:=ampEnergy_nonneg A
  let B:=2*Real.sqrt (6*unitVolume)*Real.sqrt (30*unitVolume)
  have hB:0≤B:=by dsimp[B];positivity
  have hC:0≤4*K*M:=by positivity
  constructor
  · rw [he0]
    refine ⟨sq_nonneg _,(synthesis_density_bound A ha.1 hW 0).trans ?_⟩
    have h1:=mul_le_mul_of_nonneg_left h4 (show 0≤6*unitVolume by positivity)
    change 6*unitVolume*ampEnergy A≤spectralCellCoeff K*M
    calc
      _≤6*unitVolume*(4*K*M):=h1
      _≤spectralCellCoeff K*M:=by
        unfold spectralCellCoeff
        change 6*unitVolume*(4*K*M)≤4*K*(6*unitVolume+B)*M
        nlinarith [mul_nonneg hB hC]
  · intro y hy
    rw [hRep y hy,he0]
    have H:=synthesis_density_holder A ha.1 hW y 0
    change |‖fourierSynthesis A y‖^2-‖fourierSynthesis A 0‖^2|≤_
    refine H.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    change B*ampEnergy A≤spectralCellCoeff K*M
    calc
      _≤B*(4*K*M):=mul_le_mul_of_nonneg_left h4 hB
      _≤spectralCellCoeff K*M:=by
        unfold spectralCellCoeff
        change B*(4*K*M)≤4*K*(6*unitVolume+B)*M
        nlinarith [mul_nonneg (show 0≤6*unitVolume by positivity) hC]

end
end ScottActual
#print axioms ScottActual.weighted_from_two_memLp
#print axioms ScottActual.ampEnergy_from_l2
#print axioms ScottActual.spectral_cell_density_holder
