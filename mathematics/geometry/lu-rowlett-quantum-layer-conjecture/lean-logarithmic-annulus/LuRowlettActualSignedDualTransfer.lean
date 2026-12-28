import LuRowlettActualNormalTestEnergy
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def annularTestEnergy (φ dx dy:ℝ×ℝ→ℝ) :=
  (∫ w in annulus,(onComplex φ w)^2)+(∫ w in annulus,(onComplex dx w)^2)+(∫ w in annulus,(onComplex dy w)^2)

def normalEnergyConstant (B:ℝ) := 2+(1+2*B^2)*Real.sqrt annularL2Bound

structure AnnularSmoothTest where
  φ : ℝ×ℝ→ℝ
  dx : ℝ×ℝ→ℝ
  dy : ℝ×ℝ→ℝ
  φL2 : MemLp φ 2 planarMeasure
  dxL2 : MemLp dx 2 planarMeasure
  dyL2 : MemLp dy 2 planarMeasure
  derivX : ∀ x y,HasDerivAt (fun t=>φ (t,y)) (dx (x,y)) x
  derivY : ∀ x y,HasDerivAt (fun t=>φ (x,t)) (dy (x,y)) y
  cutoff : ℝ
  zeroX : ∀ x≤cutoff,∀ y,φ (x,y)=0
  zeroY : ∀ y≤cutoff,∀ x,φ (x,y)=0
  support : ∀ w∉annulus,onComplex φ w=0 ∧ onComplex dx w=0 ∧ onComplex dy w=0

def AnnularSmoothTest.energy (T:AnnularSmoothTest) := annularTestEnergy T.φ T.dx T.dy

theorem AnnularSmoothTest.energyNonneg (T:AnnularSmoothTest) : 0≤T.energy := by
  unfold AnnularSmoothTest.energy annularTestEnergy
  exact add_nonneg (add_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (integral_nonneg (fun _=>sq_nonneg _))) (integral_nonneg (fun _=>sq_nonneg _))

theorem onComplexMemLp2 (φ:ℝ×ℝ→ℝ) (hφ:MemLp φ 2 planarMeasure) :
    MemLp (onComplex φ) 2 annulusMeasure:=
  (hφ.comp_measurePreserving Complex.volume_preserving_equiv_real_prod).mono_measure Measure.restrict_le_self

theorem actualNormalWeightedH1Energy (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (B:ℝ) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ (T:AnnularSmoothTest) (n nx ny:ℂ→ℝ),
      Measurable n → Measurable nx → Measurable ny →
      (∀ᵐ w∂annulusMeasure,|n w|≤1) →
      (∀ᵐ w∂annulusMeasure,nx w^2+ny w^2≤B^2*(scaleFactor μ h γ r.val)^2*unsmoothedNormalizedMetric μ h f γ r.val w) →
      weightedNormalTestMass (unsmoothedNormalizedMetric μ h f γ r.val) n (onComplex T.φ) (scaleFactor μ h γ r.val)+
      weightedNormalTestGradient n nx ny (onComplex T.φ) (onComplex T.dx) (onComplex T.dy)≤
      normalEnergyConstant B*(1+scaleFactor μ h γ r.val)^2*T.energy := by
  filter_upwards [actualMetricWeightedH1Test μ h0 R hμ h f hm hc fm fc hf0 γ hγ] with r hr
  intro T n nx ny hn hnx hny hn1 hD
  let a:=unsmoothedNormalizedMetric μ h f γ r.val
  let s:=scaleFactor μ h γ r.val
  let φ:=onComplex T.φ
  let dx:=onComplex T.dx
  let dy:=onComplex T.dy
  have hp:=onComplexMemLp2 T.φ T.φL2
  have hdx:=onComplexMemLp2 T.dx T.dxL2
  have hdy:=onComplexMemLp2 T.dy T.dyL2
  obtain ⟨hA,hAb⟩:=hr T.φ T.dx T.dy T.φL2 T.dxL2 T.dyL2 T.derivX T.derivY T.cutoff T.zeroX T.zeroY T.support
  have hMb:= (normalTestEnergyBound a n nx ny φ dx dy s B
    (unsmoothedMetricMeasurable μ h f hm fm γ r.val) hn hnx hny hp.aestronglyMeasurable hdx.aestronglyMeasurable hdy.aestronglyMeasurable
    (Eventually.of_forall (unsmoothedMetricNonneg μ h f γ r.val)) hn1 hD hA
    (realL2SquareIntegrable dx hdx) (realL2SquareIntegrable dy hdy)).2.2
  have hE:0≤T.energy:=T.energyNonneg
  have hgrad:(∫ w in annulus,(dx w)^2)+(∫ w in annulus,(dy w)^2)≤T.energy:=by
    unfold AnnularSmoothTest.energy annularTestEnergy
    dsimp [dx,dy]
    linarith [integral_nonneg (μ:=annulusMeasure) (fun w=>sq_nonneg (onComplex T.φ w))]
  have hs:0≤s:=mul_nonneg (Real.rpow_nonneg r.property.le _) (Real.exp_nonneg _)
  have hC:0≤(1+2*B^2)*Real.sqrt annularL2Bound:=by positivity
  have hA' : (∫ w in annulus,a w*φ w^2)≤Real.sqrt annularL2Bound*T.energy:=hAb
  calc
    _≤2*((∫ w in annulus,(dx w)^2)+(∫ w in annulus,(dy w)^2))+
      (1+2*B^2)*s^2*(∫ w in annulus,a w*φ w^2):=hMb
    _≤2*T.energy+(1+2*B^2)*s^2*(Real.sqrt annularL2Bound*T.energy):=
      add_le_add (by linarith) (mul_le_mul_of_nonneg_left hA' (by positivity))
    _≤_:=by
      unfold normalEnergyConstant
      have hs2:s^2≤(1+s)^2:=by nlinarith
      have he2:1≤(1+s)^2:=by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left hs2 (mul_nonneg hC hE),mul_le_mul_of_nonneg_left he2 (show 0≤2*T.energy by positivity)]

/-- The remaining geometric signed dual-functional bound may be supplied on
actual smooth compactly supported tests; the coefficient tends to zero when
the scale escapes. The metric and multiplier energy estimate is native. -/
theorem actualSignedDualTransfer (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (B:ℝ)
    (hscale:Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop)
    (ω:{r:ℝ // 0<r}→ℝ) (hω:Tendsto ω positiveRadiusFilter (𝓝 0))
    (hω0:∀ r,0≤ω r)
    (J:{r:ℝ // 0<r}→AnnularSmoothTest→ℝ)
    (n nx ny:{r:ℝ // 0<r}→ℂ→ℝ)
    (hn:∀ r,Measurable (n r)) (hnx:∀ r,Measurable (nx r)) (hny:∀ r,Measurable (ny r))
    (hn1:∀ r,∀ᵐ w∂annulusMeasure,|n r w|≤1)
    (hnD:∀ r,∀ᵐ w∂annulusMeasure,nx r w^2+ny r w^2≤B^2*(scaleFactor μ h γ r.val)^2*unsmoothedNormalizedMetric μ h f γ r.val w)
    (hdual:∀ r T,|J r T|≤ω r/(scaleFactor μ h γ r.val)*
      Real.sqrt (weightedNormalTestMass (unsmoothedNormalizedMetric μ h f γ r.val) (n r) (onComplex T.φ) (scaleFactor μ h γ r.val)+
      weightedNormalTestGradient (n r) (nx r) (ny r) (onComplex T.φ) (onComplex T.dx) (onComplex T.dy))) :
    ∀ ε>0,∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ T:AnnularSmoothTest,
      |J r T|≤ε*Real.sqrt T.energy := by
  intro ε hε
  let C:=Real.sqrt (normalEnergyConstant B)
  have hC:0<C:=Real.sqrt_pos.2 (by unfold normalEnergyConstant; positivity)
  have he:=hω.eventually_lt_const (show 0<ε/(2*C) by positivity)
  filter_upwards [actualNormalWeightedH1Energy μ h0 R hμ h f hm hc fm fc hf0 γ hγ B,
    Filter.tendsto_atTop.mp hscale 1,he] with r hr hs hw
  intro T
  let s:=scaleFactor μ h γ r.val
  have hs0:0<s:=lt_of_lt_of_le zero_lt_one hs
  have hE:=hr T (n r) (nx r) (ny r) (hn r) (hnx r) (hny r) (hn1 r) (hnD r)
  have hsrt:Real.sqrt (normalEnergyConstant B*(1+s)^2*T.energy)=C*(1+s)*Real.sqrt T.energy:=by
    rw [Real.sqrt_mul (mul_nonneg (by unfold normalEnergyConstant; positivity) (sq_nonneg _)),
      Real.sqrt_mul (by unfold normalEnergyConstant; positivity),Real.sqrt_sq (by linarith)]
  have hcoef:ω r/s*(C*(1+s))≤ε:=by
    have hs2:(1+s)/s≤2:=(div_le_iff₀ hs0).2 (by linarith)
    have hw2:ω r*(2*C)<ε:=(lt_div_iff₀ (by positivity)).mp hw
    calc
      _=ω r*C*((1+s)/s):=by ring
      _≤ω r*C*2:=mul_le_mul_of_nonneg_left hs2 (mul_nonneg (hω0 r) hC.le)
      _≤_:=by linarith
  calc
    _≤ω r/s*Real.sqrt _:=hdual r T
    _≤ω r/s*Real.sqrt (normalEnergyConstant B*(1+s)^2*T.energy):=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (div_nonneg (hω0 r) hs0.le)
    _= (ω r/s*(C*(1+s)))*Real.sqrt T.energy:=by rw [hsrt]; ring
    _≤_:=mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

#print axioms actualNormalWeightedH1Energy
#print axioms actualSignedDualTransfer
end
end LuRowlettLogPotential
