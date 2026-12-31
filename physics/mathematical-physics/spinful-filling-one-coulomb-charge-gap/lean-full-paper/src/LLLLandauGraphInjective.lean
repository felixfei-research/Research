import LLLLandauWeakGraph
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace LLLCharge
noncomputable section
open MeasureTheory Set Complex
open scoped Topology ENNReal

def landauInteriorWeight (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (L-p.1) * p.2 * (L-p.2)

theorem landau_interior_weight_smooth (L : ℝ) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (landauInteriorWeight L) := by
  unfold landauInteriorWeight
  fun_prop

theorem landau_interior_weight_pos_ae {L : ℝ} (hL : 0<L) :
    ∀ᵐ p ∂landauSquareMeasure L, 0<landauInteriorWeight L p := by
  unfold landauSquareMeasure landauLineMeasure
  rw [← restrict_Ioo_eq_restrict_Ioc,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  unfold landauInteriorWeight
  have h1 := hp.1.1
  have h2 := hp.1.2
  have h3 := hp.2.1
  have h4 := hp.2.2
  exact mul_pos (mul_pos (mul_pos h1 (sub_pos.mpr h2)) h3) (sub_pos.mpr h4)

theorem landau_test_zero_Dx {L : ℝ} (hL : 0<L) {z : LandauAmbient L}
    (hz : z∈landauH1 L) (h0 : z.1=0) : z.2.1=0 := by
  let w := landauInteriorWeight L
  let u := z.2.1
  have hw := landau_interior_weight_smooth L
  have hW : Continuous (fun p : ℝ × ℝ => (w p:ℂ)) :=
    Complex.ofRealCLM.continuous.comp hw.continuous
  have hI : Integrable (fun p => w p • u p) (landauSquareMeasure L) := by
    have hi := (landau_square_memLp hW L).integrable_mul (Lp.memLp u)
    simpa only [Complex.real_smul,Pi.mul_apply] using hi
  have H : ∀ᵐ p ∂landauSquareMeasure L, w p • u p=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hI.locallyIntegrable
    intro g hg hgc
    let q : ℝ × ℝ → ℂ := fun p => ((g p*w p:ℝ):ℂ)
    have hq : ContDiff ℝ 2 q :=
      Complex.ofRealCLM.contDiff.comp ((hg.mul hw).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    have hb : ∀ y, q (L,y)=0 ∧ q (0,y)=0 := by
      intro y
      simp [q,w,landauInteriorWeight]
    have E := landau_weak_Dx_graph hq hL.le hb hz
    rw [h0] at E
    simp [landauPair] at E
    have K := landau_pair_integral hq.continuous u
    change landauPair q u = 0 at E
    calc
      _ = (∫ p, q p*u p ∂landauSquareMeasure L) := by
        congr 1
        funext p
        simp [q,Complex.real_smul]
        ring
      _ = landauPair q u := K.symm
      _ = 0 := E
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H,landau_interior_weight_pos_ae hL] with p hp hwpos
  have Hwp : w p ≠ 0 := ne_of_gt hwpos
  exact (smul_eq_zero.mp hp).resolve_left Hwp

theorem landau_test_zero_Dy {L : ℝ} (hL : 0<L) {z : LandauAmbient L}
    (hz : z∈landauH1 L) (h0 : z.1=0) : z.2.2=0 := by
  let w := landauInteriorWeight L
  let u := z.2.2
  have hw := landau_interior_weight_smooth L
  have hW : Continuous (fun p : ℝ × ℝ => (w p:ℂ)) :=
    Complex.ofRealCLM.continuous.comp hw.continuous
  have hI : Integrable (fun p => w p • u p) (landauSquareMeasure L) := by
    have hi := (landau_square_memLp hW L).integrable_mul (Lp.memLp u)
    simpa only [Complex.real_smul,Pi.mul_apply] using hi
  have H : ∀ᵐ p ∂landauSquareMeasure L, w p • u p=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hI.locallyIntegrable
    intro g hg hgc
    let q : ℝ × ℝ → ℂ := fun p => ((g p*w p:ℝ):ℂ)
    have hq : ContDiff ℝ 2 q :=
      Complex.ofRealCLM.contDiff.comp ((hg.mul hw).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    have hb : ∀ x, q (x,L)=0 ∧ q (x,0)=0 := by
      intro x
      simp [q,w,landauInteriorWeight]
    have E := landau_weak_magY_graph hq hL.le hb hz
    rw [h0] at E
    simp [landauPair] at E
    have K := landau_pair_integral hq.continuous u
    change landauPair q u = 0 at E
    calc
      _ = (∫ p, q p*u p ∂landauSquareMeasure L) := by
        congr 1
        funext p
        simp [q,Complex.real_smul]
        ring
      _ = landauPair q u := K.symm
      _ = 0 := E
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H,landau_interior_weight_pos_ae hL] with p hp hwpos
  have Hwp : w p ≠ 0 := ne_of_gt hwpos
  exact (smul_eq_zero.mp hp).resolve_left Hwp

theorem landau_closed_graph_injective {L : ℝ} (hL : 0<L) :
    Function.Injective (fun z : landauH1Submodule L => z.1.1) := by
  intro a b E
  have hz : ((a:LandauAmbient L)-(b:LandauAmbient L))∈landauH1 L :=
    (landauH1Submodule L).sub_mem a.2 b.2
  have h0 : ((a:LandauAmbient L)-(b:LandauAmbient L)).1=0 :=
    sub_eq_zero.mpr E
  have hx := landau_test_zero_Dx hL hz h0
  have hy := landau_test_zero_Dy hL hz h0
  apply Subtype.ext
  exact sub_eq_zero.mp (Prod.ext h0 (Prod.ext hx hy))

#print axioms landau_test_zero_Dx
#print axioms landau_test_zero_Dy
#print axioms landau_closed_graph_injective
end
end LLLCharge
