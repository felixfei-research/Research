import ASEPActualAdjointPinGraphBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

def adjointGlobalDegreeConstant (α s:ℝ):ℝ:=
  (2*Real.pi^2)*s^(2+2*α)*(64*(8:ℝ)^(2*α)*(2+8*(α⁻¹)^2))*576000

theorem adjointGraphDegreeCoeff (n:ℕ) (α s T q:ℝ) (hα:0<α) (hs:0≤s) (hT:1≤T) (hq:2≤q):
    let x:ℝ:=(n:ℝ)+1
    let t:=T*x
    let w:=x^(-q)
    ENNReal.ofReal (w^2*s^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t))*
      (ENNReal.ofReal (adjointRadiusConstant α (n+1))*((n+1:ℕ)*16*(36000*((n+1:ℕ):ℝ≥0∞))))≤
      ENNReal.ofReal (adjointGlobalDegreeConstant α s):=by
  intro x t w
  have hx:1≤x:=by unfold x;linarith [show 0≤(n:ℝ) by positivity]
  have hx0:0<x:=by linarith
  have ht:0<t:=by unfold t;positivity
  have hxt:(n:ℝ)≤t:=by
    have h:=mul_le_mul_of_nonneg_right hT hx0.le
    unfold t x at *
    linarith
  have hratio:2*Real.pi^2*(n:ℝ)/t≤2*Real.pi^2:=by
    apply (div_le_iff₀ ht).2
    exact mul_le_mul_of_nonneg_left hxt (by positivity)
  have hw: w^2≤x⁻¹^4:=by
    unfold w
    have hh:x^(-q)≤x^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hsq: (x^(-q))^2≤(x^(-2:ℝ))^2:=(sq_le_sq₀ (by positivity) (by positivity)).2 hh
    rw [show x^(-2:ℝ)=x⁻¹^2 by rw [Real.rpow_neg hx0.le,Real.rpow_two,←inv_pow],←pow_mul] at hsq
    norm_num at hsq
    simpa only [inv_pow] using hsq
  have hlog:0≤Real.log (2+x):=Real.log_nonneg (by linarith)
  have hlog1:Real.log (2+x)≤2*x:=by linarith [Real.log_le_sub_one_of_pos (show 0<2+x by positivity)]
  have hlsq:(Real.log (2+x))^2≤4*x^2:=by
    nlinarith [(sq_le_sq₀ hlog (by positivity:0≤2*x)).2 hlog1]
  let K:=64*(8:ℝ)^(2*α)*(2+8*(α⁻¹)^2)
  have hK:0≤K:=by unfold K;positivity
  have hrad:adjointRadiusConstant α (n+1)≤K*x^2:=by
    unfold adjointRadiusConstant K
    push_cast
    change 16*8^(2*α)*(2+8*(α⁻¹)^2)*(Real.log (2+x))^2≤_
    have h:=mul_le_mul_of_nonneg_left hlsq (show 0≤16*8^(2*α)*(2+8*(α⁻¹)^2) by positivity)
    nlinarith
  have he:((n+1:ℕ):ℝ≥0∞)*16*(36000*((n+1:ℕ):ℝ≥0∞))=ENNReal.ofReal (576000*x^2):=by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hx0.le]
    have hxx:ENNReal.ofReal x=((n+1:ℕ):ℝ≥0∞):=by
      unfold x
      rw [show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast;ring,ENNReal.ofReal_natCast]
    rw [hxx]
    norm_num
    ring
  rw [he,←ENNReal.ofReal_mul (p:=adjointRadiusConstant α (n+1)) (adjointRadiusConstant_nonneg _ _),←ENNReal.ofReal_mul (p:=w^2*s^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t)) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤(x⁻¹^4*s^(2+2*α)*(2*Real.pi^2))*((K*x^2)*(576000*x^2)):=by
      have hnon:=adjointRadiusConstant_nonneg α (n+1)
      gcongr
    _=_:=by
      unfold adjointGlobalDegreeConstant K
      field_simp

theorem actualAdjointPinAllDegreeGraph (lam T q α ρ:ℝ)
    (hlam:0<lam) (hT:1≤T) (hq:2≤q) (hα:0<α) (v:Fin 2→ℝ) (a:Site)
    (g:ℕ→Finset Site→ℂ) (hg:∀n,Summable fun B=>‖g n B‖^2)
    (hE:∀n,complexExchangeEnergy (n+1) (g n)≠⊤):
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by
      intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let u:=fun n=>actualPinSliceVec a (g n) (hg n)
    let inv:=fun n=>actualReferenceResolventInverse n lam (t n/2) hlam (by have:=ht n;positivity) (u n)
    (∑'k:ℕ,∫⁻ z:UnitTorus2,ENNReal.ofReal ((w (k+1)*|actualReferenceFiberDrift ρ v z|^(1+α)*Real.sqrt
      (actualReferenceFiberAuxEnergy (k+1) lam (t (k+1))
        (actualReferenceFiberOfSpectrum (k+1) (by omega) (inv (k+1)) (actualReferenceVecL2 (inv (k+1))) z)))^2))≤
      ENNReal.ofReal (adjointGlobalDegreeConstant α (|ρ| *(∑j:Fin 2,|v j|)))*
        (∑'k:ℕ,complexExchangeEnergy (k+2) (g (k+1))):=by
  intro x t w ht u inv
  let s:=|ρ| *(∑j:Fin 2,|v j|)
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  let n:=k+1
  have hn:0<n:=by omega
  have hb:=actualAdjointPinGraphBound n hn lam (t n) α ρ (w n) hlam (ht n) hα v a (g n) (hg n) (hE n)
  apply hb.trans
  have he: ENNReal.ofReal (w n^2*s^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t n))*
      (ENNReal.ofReal (adjointRadiusConstant α (n+1))*((n+1:ℕ)*16*(36000*((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (n+1) (g n))))=
      (ENNReal.ofReal (w n^2*s^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t n))*
      (ENNReal.ofReal (adjointRadiusConstant α (n+1))*((n+1:ℕ)*16*(36000*((n+1:ℕ):ℝ≥0∞)))))*complexExchangeEnergy (n+1) (g n):=by ac_rfl
  change ENNReal.ofReal (w n^2*s^(2+2*α)*(2*Real.pi^2*(n:ℝ)/t n))*
      (ENNReal.ofReal (adjointRadiusConstant α (n+1))*((n+1:ℕ)*16*(36000*((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (n+1) (g n))))≤_
  rw [he]
  exact mul_le_mul_right' (adjointGraphDegreeCoeff n α s T q hα (by unfold s;positivity) hT hq) _

#print axioms actualAdjointPinAllDegreeGraph
#print axioms adjointGraphDegreeCoeff
end
end ASEPTwoPin
