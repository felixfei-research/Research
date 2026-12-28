import LuRowlettActualRadialMollifier
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

def positiveRadiusBump (r:{r:ℝ // 0<r}) : ContDiffBump (0:ℂ) where
  rIn:=r.val/2
  rOut:=r.val
  rIn_pos:=by linarith [r.property]
  rIn_lt_rOut:=by linarith [r.property]

def approximateKernel (r:{r:ℝ // 0<r}):ℂ→ℝ := (positiveRadiusBump r).normed volume

theorem actualMollificationComm (F g:ℂ→ℝ):actualMollification F g=actualMollification g F := by
  funext x
  unfold actualMollification
  rw [convolution_mul_swap,convolution_def]
  simp [mul_comm]

theorem actualMollificationAssoc (F g k:ℂ→ℝ) (hF:Integrable F volume)
    (hg:Continuous g) (hgc:HasCompactSupport g)
    (hk:Continuous k) (hkc:HasCompactSupport k) :
    actualMollification (actualMollification F g) k=actualMollification F (actualMollification g k) := by
  funext x
  unfold actualMollification
  let L:=ContinuousLinearMap.mul ℝ ℝ
  have hgI:Integrable g volume:=hg.integrable_of_hasCompactSupport hgc
  have hnG:LocallyIntegrable (fun x=>‖g x‖) volume:=hgI.norm.locallyIntegrable
  have hgnk:Continuous ((fun x=>‖g x‖) ⋆[L,volume] fun x=>‖k x‖):=
    hkc.norm.continuous_convolution_right L hnG hk.norm
  have hgnkc:HasCompactSupport ((fun x=>‖g x‖) ⋆[L,volume] fun x=>‖k x‖):=
    hgc.norm.convolution L hkc.norm
  exact convolution_assoc L L L L (fun a b c=>mul_assoc a b c)
    hF.aestronglyMeasurable hg.aestronglyMeasurable hk.aestronglyMeasurable
    (Eventually.of_forall (hgc.convolutionExists_right L hF.locallyIntegrable hg))
    (Eventually.of_forall (hkc.norm.convolutionExists_right L hnG hk.norm))
    (hgnkc.convolutionExists_right L hF.norm.locallyIntegrable hgnk x)

theorem actualMollificationApproxAE (F:ℂ→ℝ) (hF:LocallyIntegrable F volume):
    ∀ᵐ x∂(volume:Measure ℂ),Tendsto (fun r=>actualMollification F (approximateKernel r) x)
      positiveRadiusFilter (𝓝 (F x)) := by
  have hrad:Tendsto (fun r=>(positiveRadiusBump r).rOut) positiveRadiusFilter (𝓝 0):=positiveRadiusTendsto
  have hc:∀ᶠ r in positiveRadiusFilter,(positiveRadiusBump r).rOut≤2*(positiveRadiusBump r).rIn:=
    Eventually.of_forall (fun r=>by simp [positiveRadiusBump]; linarith)
  have h:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrad hc hF
  filter_upwards [h] with x hx
  convert hx using 1
  funext r
  rw [actualMollificationComm F]
  unfold actualMollification approximateKernel
  rfl

theorem actualMollificationApproxContinuous (F:ℂ→ℝ) (hF:Continuous F) (x:ℂ):
    Tendsto (fun r=>actualMollification F (approximateKernel r) x) positiveRadiusFilter (𝓝 (F x)) := by
  have hrad:Tendsto (fun r=>(positiveRadiusBump r).rOut) positiveRadiusFilter (𝓝 0):=positiveRadiusTendsto
  have hx:=ContDiffBump.convolution_tendsto_right_of_continuous (φ:=positiveRadiusBump) (μ:=volume) hrad hF x
  convert hx using 1
  funext r
  rw [actualMollificationComm F]
  unfold actualMollification approximateKernel
  rfl

theorem translatedKernelSupport (g:ℂ→ℝ) (x:ℂ) (r:ℝ) (hg:tsupport g⊆closedBall 0 r):
    tsupport (fun w=>g (x-w))⊆closedBall x r:=by
  apply closure_minimal _ isClosed_closedBall
  intro w hw
  have ht: x-w∈tsupport g:=subset_tsupport g hw
  have hb:=hg ht
  simpa [mem_closedBall,dist_zero_right,dist_eq_norm, norm_sub_rev] using hb

theorem complexSecondPartialLaplace (H:ℂ→ℝ) (hH:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) H) (x:ℂ):
    (Δ H) x=complexPartial (complexPartial H 1) 1 x+
      complexPartial (complexPartial H Complex.I) Complex.I x:=by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold complexPartial
  rw [fderiv_clm_apply ((hH.fderiv_right (m:=1) (by rw [←WithTop.coe_one,←WithTop.coe_add,WithTop.coe_le_coe]; exact le_top)).differentiable le_rfl).differentiableAt (differentiableAt_const _),
    fderiv_clm_apply ((hH.fderiv_right (m:=1) (by rw [←WithTop.coe_one,←WithTop.coe_add,WithTop.coe_le_coe]; exact le_top)).differentiable le_rfl).differentiableAt (differentiableAt_const _)]
  simp

#print axioms actualMollificationAssoc
#print axioms actualMollificationApproxAE
#print axioms actualMollificationApproxContinuous
#print axioms complexSecondPartialLaplace
end
end LuRowlettLogPotential
