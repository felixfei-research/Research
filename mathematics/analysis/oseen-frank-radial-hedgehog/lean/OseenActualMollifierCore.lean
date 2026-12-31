import OseenActualOrdinaryH10
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Convolution
noncomputable section
namespace OseenStability

def mollBump (δ:ℝ) (hδ:0<δ) (n:ℕ):ContDiffBump (0:V) :=
  ⟨δ/(2*((n:ℝ)+1)),δ/((n:ℝ)+1),by positivity,by
    apply div_lt_div_of_pos_left hδ (by positivity)
    have h:0<(n:ℝ)+1:=by positivity
    linarith⟩
def mollKernel (δ:ℝ) (hδ:0<δ) (n:ℕ):V→ℝ := (mollBump δ hδ n).normed volume

def mollify (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ):V→ℝ :=
  mollKernel δ hδ n ⋆[lsmul ℝ ℝ,volume] f

theorem mollKernel_smooth (δ:ℝ) (hδ:0<δ) (n:ℕ):
    ContDiff ℝ 3 (mollKernel δ hδ n) := (mollBump δ hδ n).contDiff_normed

theorem mollKernel_compact (δ:ℝ) (hδ:0<δ) (n:ℕ):
    HasCompactSupport (mollKernel δ hδ n) := (mollBump δ hδ n).hasCompactSupport_normed

theorem mollKernel_nonneg (δ:ℝ) (hδ:0<δ) (n:ℕ) (x:V):
    0≤mollKernel δ hδ n x := (mollBump δ hδ n).nonneg_normed x

theorem mollKernel_integral (δ:ℝ) (hδ:0<δ) (n:ℕ):
    (∫ x,mollKernel δ hδ n x)=1 :=(mollBump δ hδ n).integral_normed

theorem mollify_smooth (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (hf:LocallyIntegrable f volume):
    ContDiff ℝ 3 (mollify δ hδ n f) :=
  (mollKernel_compact δ hδ n).contDiff_convolution_left _ (mollKernel_smooth δ hδ n) hf

theorem mollify_integrand (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ)
    (hf:LocallyIntegrable f volume) (x:V):
    Integrable (fun t=>mollKernel δ hδ n t*f (x-t)) := by
  have hh:ConvolutionExistsAt (mollKernel δ hδ n) f x (lsmul ℝ ℝ) volume :=
    (mollKernel_compact δ hδ n).convolutionExists_left _ (mollKernel_smooth δ hδ n).continuous hf x
  exact hh

theorem mollify_as_integral (δ:ℝ) (hδ:0<δ) (n:ℕ) (f:V→ℝ) (x:V):
    mollify δ hδ n f x=∫ t,mollKernel δ hδ n t*f (x-t) :=rfl

theorem mollify_ae_tendsto (δ:ℝ) (hδ:0<δ) (f:V→ℝ) (hf:LocallyIntegrable f volume):
    ∀ᵐ x ∂volume,Tendsto (fun n=>mollify δ hδ n f x) atTop (nhds (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K:=2) (φ:=mollBump δ hδ) ?_ ?_ hf
  · change Tendsto (fun n:ℕ=>δ/((n:ℝ)+1)) atTop (nhds 0)
    have h:=tendsto_natCast_atTop_atTop (R:=ℝ)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (h.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))).const_mul δ
  · apply Eventually.of_forall;intro n
    change δ/((n:ℝ)+1)≤2*(δ/(2*((n:ℝ)+1)))
    have hh:0<(n:ℝ)+1:=by positivity
    field_simp <;> norm_num
#print axioms mollify_smooth
#print axioms mollify_ae_tendsto
end OseenStability
