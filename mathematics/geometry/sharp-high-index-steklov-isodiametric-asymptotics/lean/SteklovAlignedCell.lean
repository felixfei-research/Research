import SteklovDiameterTrim
import SteklovCellEnergy

/-!
Quantitative near-identity parameters for the actual convex-body patch,
using the section-width chords and secants of the diameter-normalized
Euclidean body.
-/
noncomputable section
open Set Metric Filter
open scoped NNReal Topology

namespace SharpSteklov
namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

def cellHalf (q : ℝ) : ℝ := K.width q/2
def cellCenter (x : ℝ) : ℝ := (K.roof x+K.floor x)/2
def cellScale (q x : ℝ) : ℝ := K.width x/K.width q

theorem cellScale_center_sides {q : ℝ} (hW : K.width q ≠ 0) (x : ℝ) :
    K.cellCenter x+K.cellScale q x*K.cellHalf q = K.roof x ∧
      K.cellCenter x+K.cellScale q x*(-K.cellHalf q) = K.floor x := by
  constructor <;> unfold cellCenter cellScale cellHalf <;> field_simp [hW] <;>
    simp only [width] <;> ring

theorem width_variation_trim {ε H x y : ℝ} (hε : 0 < ε) (hH : 0 ≤ H)
    (hF : LipschitzOnWith (Real.toNNReal (H/ε)) K.roof (Icc ε (1-ε)))
    (hG : LipschitzOnWith (Real.toNNReal (H/ε)) (fun x => -K.floor x) (Icc ε (1-ε)))
    (hx : x ∈ Icc ε (1-ε)) (hy : y ∈ Icc ε (1-ε)) :
    |K.width x-K.width y| ≤ (2*H/ε)*dist x y := by
  have ha : |K.roof x-K.roof y| ≤ (H/ε)*dist x y := by
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (div_nonneg hH hε.le)] using hF.dist_le_mul x hx y hy
  have hb : |(-K.floor x)-(-K.floor y)| ≤ (H/ε)*dist x y := by
    simpa only [Real.dist_eq,Real.coe_toNNReal _ (div_nonneg hH hε.le)] using hG.dist_le_mul x hx y hy
  rw [show K.width x-K.width y=(K.roof x-K.roof y)+((-K.floor x)-(-K.floor y)) by
    unfold width; ring]
  exact (abs_add_le _ _).trans
    (by linarith only [ha,hb,show (H/ε)*dist x y+(H/ε)*dist x y=(2*H/ε)*dist x y by ring])

theorem cellScale_close_to_one {ε H x q δ : ℝ} (hε : 0 < ε) (hH : 0 < H) (hδ : 0 ≤ δ)
    (hF : LipschitzOnWith (Real.toNNReal (H/ε)) K.roof (Icc ε (1-ε)))
    (hG : LipschitzOnWith (Real.toNNReal (H/ε)) (fun x => -K.floor x) (Icc ε (1-ε)))
    (hx : x ∈ Icc ε (1-ε)) (hq : q ∈ Icc ε (1-ε))
    (hW : ε*H ≤ K.width q) (hDist : dist x q ≤ δ) :
    |K.cellScale q x-1| ≤ 2*δ/ε^2 := by
  have hW0 := (mul_pos hε hH).trans_le hW
  rw [cellScale,show K.width x/K.width q-1=(K.width x-K.width q)/K.width q by
    field_simp [hW0.ne'] <;> ring,abs_div,abs_of_pos hW0]
  apply (div_le_iff₀ hW0).2
  calc
    _ ≤ (2*H/ε)*dist x q := K.width_variation_trim hε hH.le hF hG hx hq
    _ ≤ (2*H/ε)*δ := mul_le_mul_of_nonneg_left hDist (by positivity)
    _ = (2*δ/ε^2)*(ε*H) := by field_simp [hε.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)

theorem cellChart_hasDerivAt_and_shear_bound {ε H x q y : ℝ} (hε : 0 < ε) (hH : 0 ≤ H)
    (hF : LipschitzOnWith (Real.toNNReal (H/ε)) K.roof (Icc ε (1-ε)))
    (hG : LipschitzOnWith (Real.toNNReal (H/ε)) (fun x => -K.floor x) (Icc ε (1-ε)))
    (hx : x ∈ Ioo ε (1-ε)) (hW : 0 < K.width q)
    (hDf : DifferentiableAt ℝ K.roof x) (hDg : DifferentiableAt ℝ K.floor x)
    (hy : y ∈ Icc (-K.cellHalf q) (K.cellHalf q)) :
    HasDerivAt (K.cellScale q) ((deriv K.roof x-deriv K.floor x)/K.width q) x ∧
      HasDerivAt K.cellCenter ((deriv K.roof x+deriv K.floor x)/2) x ∧
      |(deriv K.roof x+deriv K.floor x)/2 +
        ((deriv K.roof x-deriv K.floor x)/K.width q)*y| ≤ 2*H/ε := by
  refine ⟨(hDf.hasDerivAt.sub hDg.hasDerivAt).div_const _,
    (hDf.hasDerivAt.add hDg.hasDerivAt).div_const _,?_⟩
  have hN : Icc ε (1-ε) ∈ 𝓝 x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self
  have hhf : |deriv K.roof x| ≤ H/ε := by
    simpa only [Real.norm_eq_abs,Real.coe_toNNReal _ (div_nonneg hH hε.le)] using
      norm_deriv_le_of_lipschitzOn hN hF
  have hhg : |deriv K.floor x| ≤ H/ε := by
    have h := norm_deriv_le_of_lipschitzOn hN hG
    have hNegFloor : HasDerivAt (fun z : ℝ => -K.floor z) (-deriv K.floor x) x :=
      hDg.hasDerivAt.neg
    rw [hNegFloor.deriv] at h
    simpa only [Real.norm_eq_abs,abs_neg,Real.coe_toNNReal _ (div_nonneg hH hε.le)] using h
  have hs : |deriv K.roof x+deriv K.floor x| ≤ H/ε+H/ε :=
    (abs_add_le _ _).trans (add_le_add hhf hhg)
  have hd : |deriv K.roof x-deriv K.floor x| ≤ H/ε+H/ε := by
    simpa only [sub_eq_add_neg,abs_neg] using
      (abs_add_le (deriv K.roof x) (-deriv K.floor x)).trans
        (add_le_add hhf (by simpa only [abs_neg] using hhg))
  have hy' := abs_le.mpr hy
  have hProd : |((deriv K.roof x-deriv K.floor x)/K.width q)*y| ≤ H/ε := by
    rw [abs_mul,abs_div,abs_of_pos hW]
    calc
      _ ≤ ((H/ε+H/ε)/K.width q)*K.cellHalf q :=
        mul_le_mul (div_le_div_of_nonneg_right hd hW.le) hy' (abs_nonneg _)
          (div_nonneg (by positivity) hW.le)
      _ = _ := by unfold cellHalf; field_simp [hε.ne',hW.ne'] <;> ring
  calc
    _ ≤ |(deriv K.roof x+deriv K.floor x)/2| +
        |((deriv K.roof x-deriv K.floor x)/K.width q)*y| := abs_add_le _ _
    _ ≤ (H/ε+H/ε)/2+H/ε := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact add_le_add (div_le_div_of_nonneg_right hs (by norm_num)) hProd
    _ = _ := by ring

end DiameterAlignedBody

#print axioms DiameterAlignedBody.cellScale_close_to_one
#print axioms DiameterAlignedBody.cellChart_hasDerivAt_and_shear_bound

end SharpSteklov
