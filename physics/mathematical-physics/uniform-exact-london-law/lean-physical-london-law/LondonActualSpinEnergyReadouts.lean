import LondonActualSpinEnergyCarrier
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter UniformSpace
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {S:Type*}[Fintype S][DecidableEq S][Nonempty S]
variable {A:(S→Fin 2)→(S→Fin 2)→ℂ}{c:ℂ}
variable {μ:Measure LondonSpace}[IsAddHaarMeasure μ]
variable {hDim:finrank ℝ LondonSpace=3}{b:OrthonormalBasis (Fin 3) ℝ LondonSpace}{y:S→LondonSpace}
abbrev LondonSpinEnergyCore := LondonSpinEnergyCarrier μ hDim b y A c
abbrev LondonSpinEnergyComplete := LondonSpinEnergyHilbert μ hDim b y A c

def londonSpinCarrierLinear:LondonSpinEnergyCore (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)→ₗ[ℂ] LondonCompactSpinCore A c where
  toFun:=LondonSpinEnergyCarrier.core
  map_add':=fun _ _=>rfl
  map_smul':=fun _ _=>rfl

lemma londonSpinEnergyMass_bound (f:LondonSpinEnergyCarrier μ hDim b y A c)(σ:S→Fin 2):
    ‖londonCompactSpinMassLinear μ σ f.core‖≤‖f‖:=by
  let K:=∑t:S→Fin 2,londonGlobalCoreKinetic μ b (fun q=>f.core.val q t)
  let M:=londonSpinfulMass μ f.core.val
  have hM:0≤M:=Finset.sum_nonneg (fun t _=>londonGlobalCoreMass_nonneg μ (fun q=>f.core.val q t))
  have hK:0≤K:=Finset.sum_nonneg (fun t _=>londonGlobalCoreKinetic_nonneg μ b (fun q=>f.core.val q t))
  have H:= (londonSpinCoreForm_bounds μ hDim b y f.core).1
  change (1/4:ℝ)*K+M≤(londonSpinCoreForm μ hDim b y f.core f.core).re at H
  rw [←londonSpinEnergyCarrier_norm f] at H
  have HH:‖londonCompactSpinMassLinear μ σ f.core‖^2≤M:=by
    rw [londonCompactSpinMass_norm]
    exact Finset.single_le_sum (f:=fun t:S→Fin 2=>londonGlobalCoreMass μ (fun q=>f.core.val q t))
      (fun t _=>londonGlobalCoreMass_nonneg μ _) (Finset.mem_univ σ)
  nlinarith only [H,hM,hK,HH,norm_nonneg f,norm_nonneg (londonCompactSpinMassLinear μ σ f.core)]

lemma londonSpinEnergyGrad_bound (f:LondonSpinEnergyCarrier μ hDim b y A c)(σ:S→Fin 2)(i:S)(j:Fin 3):
    ‖londonCompactSpinGradLinear μ b σ i j f.core‖≤2*‖f‖:=by
  let K:=∑t:S→Fin 2,londonGlobalCoreKinetic μ b (fun q=>f.core.val q t)
  let M:=londonSpinfulMass μ f.core.val
  have hM:0≤M:=Finset.sum_nonneg (fun t _=>londonGlobalCoreMass_nonneg μ (fun q=>f.core.val q t))
  have H:= (londonSpinCoreForm_bounds μ hDim b y f.core).1
  change (1/4:ℝ)*K+M≤(londonSpinCoreForm μ hDim b y f.core f.core).re at H
  rw [←londonSpinEnergyCarrier_norm f] at H
  have HH:‖londonCompactSpinGradLinear μ b σ i j f.core‖^2≤K:=by
    rw [londonCompactSpinGrad_norm]
    have h1:(∫q,‖fderiv ℝ (fun x=>f.core.val x σ) q (Pi.single i (b j))‖^2 ∂londonManyMeasure μ S)≤
        londonGlobalCoreSiteKinetic μ b (fun q=>f.core.val q σ) i:=
      Finset.single_le_sum (f:=fun k:Fin 3=>∫q,‖fderiv ℝ (fun x=>f.core.val x σ) q (Pi.single i (b k))‖^2 ∂londonManyMeasure μ S)
        (fun k _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_univ j)
    have h2:londonGlobalCoreSiteKinetic μ b (fun q=>f.core.val q σ) i≤londonGlobalCoreKinetic μ b (fun q=>f.core.val q σ):=
      Finset.single_le_sum (f:=fun k:S=>londonGlobalCoreSiteKinetic μ b (fun q=>f.core.val q σ) k)
        (fun k _=>londonGlobalCoreSiteKinetic_nonneg μ b _ k) (Finset.mem_univ i)
    have h3:londonGlobalCoreKinetic μ b (fun q=>f.core.val q σ)≤K:=
      Finset.single_le_sum (f:=fun t:S→Fin 2=>londonGlobalCoreKinetic μ b (fun q=>f.core.val q t))
        (fun t _=>londonGlobalCoreKinetic_nonneg μ b _) (Finset.mem_univ σ)
    exact h1.trans (h2.trans h3)
  nlinarith only [H,hM,HH,norm_nonneg f,norm_nonneg (londonCompactSpinGradLinear μ b σ i j f.core)]

def londonSpinCoreMassCLM (σ:S→Fin 2):LondonSpinEnergyCarrier μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  ((londonCompactSpinMassLinear μ σ).comp londonSpinCarrierLinear).mkContinuous 1 (fun f=>by
    simpa only [one_mul] using londonSpinEnergyMass_bound f σ)

def londonSpinCoreGradCLM (σ:S→Fin 2)(i:S)(j:Fin 3):LondonSpinEnergyCarrier μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  ((londonCompactSpinGradLinear μ b σ i j).comp londonSpinCarrierLinear).mkContinuous 2 (fun f=>londonSpinEnergyGrad_bound f σ i j)

def londonSpinCompletionEmbed:LondonSpinEnergyCarrier μ hDim b y A c→ₗᵢ[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=
  Completion.toComplₗᵢ (𝕜:=ℂ) (E:=LondonSpinEnergyCarrier μ hDim b y A c)

def londonSpinEnergyExtend (L:LondonSpinEnergyCarrier μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S)):
    LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  let e:LondonSpinEnergyCarrier μ hDim b y A c→L[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=Completion.toComplL
  L.extend e Completion.denseRange_coe (londonSpinCompletionEmbed (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)).isometry.isUniformInducing

lemma londonSpinEnergyExtend_core (L:LondonSpinEnergyCarrier μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S))(f:LondonSpinEnergyCarrier μ hDim b y A c):
    londonSpinEnergyExtend L (londonSpinCompletionEmbed f)=L f:=by
  let e:LondonSpinEnergyCarrier μ hDim b y A c→L[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=Completion.toComplL
  exact ContinuousLinearMap.extend_eq L e Completion.denseRange_coe
    (londonSpinCompletionEmbed (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c)).isometry.isUniformInducing f

def londonSpinEnergyMass (σ:S→Fin 2):LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  londonSpinEnergyExtend (londonSpinCoreMassCLM σ)
def londonSpinEnergyGrad (σ:S→Fin 2)(i:S)(j:Fin 3):LondonSpinEnergyHilbert μ hDim b y A c→L[ℂ] Lp ℂ 2 (londonManyMeasure μ S):=
  londonSpinEnergyExtend (londonSpinCoreGradCLM σ i j)
lemma londonSpinEnergyMass_core (f:LondonSpinEnergyCarrier μ hDim b y A c)(σ:S→Fin 2):
    londonSpinEnergyMass σ (londonSpinCompletionEmbed f)=londonCompactSpinMassLinear μ σ f.core:=
  londonSpinEnergyExtend_core _ f
lemma londonSpinEnergyGrad_core (f:LondonSpinEnergyCarrier μ hDim b y A c)(σ:S→Fin 2)(i:S)(j:Fin 3):
    londonSpinEnergyGrad σ i j (londonSpinCompletionEmbed f)=londonCompactSpinGradLinear μ b σ i j f.core:=
  londonSpinEnergyExtend_core _ f

/-- Actual full mass/Cartesian derivative norm equivalence persists
through the physical complex energy completion. -/
theorem actual_london_completed_spin_energy_bounds (u:LondonSpinEnergyHilbert μ hDim b y A c):
    let M:=∑σ:S→Fin 2,‖londonSpinEnergyMass σ u‖^2
    let K:=∑σ:S→Fin 2,∑i:S,∑j:Fin 3,‖londonSpinEnergyGrad σ i j u‖^2
    (1/4:ℝ)*K+M≤‖u‖^2 ∧
    ‖u‖^2≤(1+(Fintype.card S:ℝ)+londonGlobalFormShift S+londonNuclearConstant y+(Fintype.card S:ℝ)^2)*(K+M):=by
  let M:=fun u:LondonSpinEnergyHilbert μ hDim b y A c=>∑σ:S→Fin 2,‖londonSpinEnergyMass σ u‖^2
  let K:=fun u:LondonSpinEnergyHilbert μ hDim b y A c=>∑σ:S→Fin 2,∑i:S,∑j:Fin 3,‖londonSpinEnergyGrad σ i j u‖^2
  let C:ℝ:=1+(Fintype.card S:ℝ)+londonGlobalFormShift S+londonNuclearConstant y+(Fintype.card S:ℝ)^2
  have hM:Continuous M:=continuous_finset_sum _ (fun σ _=>(londonSpinEnergyMass (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c) σ).continuous.norm.pow 2)
  have hK:Continuous K:=continuous_finset_sum _ (fun σ _=>continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>(londonSpinEnergyGrad (μ:=μ) (hDim:=hDim) (b:=b) (y:=y) (A:=A) (c:=c) σ i j).continuous.norm.pow 2)))
  have hN:Continuous (fun v:LondonSpinEnergyHilbert μ hDim b y A c=>‖v‖^2):=continuous_norm.pow 2
  have hClosed:IsClosed {v:LondonSpinEnergyHilbert μ hDim b y A c | (1/4:ℝ)*K v+M v≤‖v‖^2 ∧ ‖v‖^2≤C*(K v+M v)}:=
    (isClosed_le ((continuous_const.mul hK).add hM) hN).inter (isClosed_le hN (continuous_const.mul (hK.add hM)))
  change (1/4:ℝ)*K u+M u≤‖u‖^2 ∧ ‖u‖^2≤C*(K u+M u)
  let e:LondonSpinEnergyCarrier μ hDim b y A c→ₗᵢ[ℂ] LondonSpinEnergyHilbert μ hDim b y A c:=londonSpinCompletionEmbed
  have hD:DenseRange e:=Completion.denseRange_coe
  refine hD.induction_on u hClosed (fun f=>?_)
  change (1/4:ℝ)*K (e f)+M (e f)≤‖e f‖^2 ∧ ‖e f‖^2≤C*(K (e f)+M (e f))
  have hM':M (e f)=londonSpinfulMass μ f.core.val:=by
    unfold M e londonSpinfulMass
    simp_rw [londonSpinEnergyMass_core,londonCompactSpinMass_norm]
  have hK':K (e f)=∑σ:S→Fin 2,londonGlobalCoreKinetic μ b (fun q=>f.core.val q σ):=by
    unfold K e londonGlobalCoreKinetic londonGlobalCoreSiteKinetic
    simp_rw [londonSpinEnergyGrad_core,londonCompactSpinGrad_norm]
  rw [hM',hK',e.norm_map,londonSpinEnergyCarrier_norm]
  exact londonSpinCoreForm_bounds μ hDim b y f.core

#print axioms londonSpinEnergyExtend_core
#print axioms actual_london_completed_spin_energy_bounds
end
end LondonLower
