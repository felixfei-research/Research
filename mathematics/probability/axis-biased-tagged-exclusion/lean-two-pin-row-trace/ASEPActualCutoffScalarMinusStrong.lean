import ASEPActualCutoffBallCommutation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualDegreeScalarStrong (s:ℕ→ℕ→ℂ) (hb:∀i n,‖s i n‖≤1) (hlim:∀n,Tendsto (fun i=>s i n) atTop (𝓝 1))
    (g:ℕ→Finset Site→ℂ) (hm:(∑'n,homogeneousSqMass n (g n))≠⊤):
    Tendsto (fun i=>∑'n,homogeneousSqMass n (fun B=>(s i n-1)*g n B)) atTop (𝓝 0):=by
  let M:=fun n=>homogeneousSqMass n (g n)
  let F:=fun i n=>‖s i n-1‖^2*(M n).toReal
  let G:=fun n=>4*(M n).toReal
  have hM:∀n,M n≠⊤:=fun n=>ne_top_of_le_ne_top hm (ENNReal.le_tsum n)
  have hMs:Summable fun n=>(M n).toReal:=ENNReal.summable_toReal hm
  have hFG:∀i n,F i n≤G n:=by
    intro i n
    have h:‖s i n-1‖≤2:=by
      apply (norm_sub_le _ _).trans
      rw [norm_one]
      linarith [hb i n]
    have h2:‖s i n-1‖^2≤4:=by nlinarith [(sq_le_sq₀ (norm_nonneg _) (by norm_num:0≤(2:ℝ))).2 h]
    exact mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg
  have hfLim:∀n,Tendsto (fun i=>F i n) atTop (𝓝 0):=by
    intro n
    have h:=((hlim n).sub (tendsto_const_nhds (x:=1))).norm.pow 2
    have ht:=h.mul (tendsto_const_nhds (x:=(M n).toReal))
    simpa [F] using ht
  have h:=actualSummableDominatedCount F G (hMs.mul_left 4) (fun _=>by dsimp [G];positivity)
    (fun _ _=>by dsimp [F];positivity) hFG hfLim
  have he:∀i,(∑'n,homogeneousSqMass n (fun B=>(s i n-1)*g n B))=ENNReal.ofReal (∑'n,F i n):=by
    intro i
    have hS:Summable (F i):=Summable.of_nonneg_of_le (fun _=>by dsimp [F];positivity) (hFG i) (hMs.mul_left 4)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>by dsimp [F];positivity) hS]
    apply tsum_congr
    intro n
    rw [actualHomogeneousMassScale]
    unfold F
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal (hM n)]
  simp_rw [he]
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

theorem actualDegreeScalarMinusCutoffStrong (s:ℕ→ℕ→ℂ) (hs:∀i n,‖s i n‖≤1) (hslim:∀n,Tendsto (fun i=>s i n) atTop (𝓝 1))
    (p:ℕ→ℕ→UnitTorus2→ℝ) (hp:∀i n,Measurable (p i n)) (hb:∀i n z,0≤p i n z∧p i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1))
    (g:ℕ→Finset Site→ℂ) (hg:∀n,Summable fun B=>‖g n B‖^2) (hm:(∑'n,homogeneousSqMass n (g n))≠⊤):
    Tendsto (fun i=>∑'n,homogeneousSqMass n (fun B=>s i n*g n B-actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B)) atTop (𝓝 0):=by
  have h1:=actualDegreeScalarStrong s hs hslim g hm
  have h2:=actualGlobalDegreeBoundedCutoffStrong p hp hb hlim g hg hm
  have h:=h1.add h2
  have h':Tendsto (fun i=>2*((∑'n,homogeneousSqMass n (fun B=>(s i n-1)*g n B))+
      (∑'n,homogeneousSqMass n (fun B=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B-g n B)))) atTop (𝓝 0):=by
    simpa using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inl (by norm_num: (2:ℝ≥0∞)≠0)) h (Or.inr (by simp: (2:ℝ≥0∞)≠⊤))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _=>zero_le _)
  intro i
  dsimp only
  rw [←ENNReal.tsum_add,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have he:(fun B=>s i n*g n B-actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B)=
      (fun B=>(s i n-1)*g n B-(actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (g n) (hg n) B-g n B)):=by funext B;ring
  rw [he]
  exact homogeneousSqMass_sub n _ _

#print axioms actualDegreeScalarStrong
#print axioms actualDegreeScalarMinusCutoffStrong
end
end ASEPTwoPin
