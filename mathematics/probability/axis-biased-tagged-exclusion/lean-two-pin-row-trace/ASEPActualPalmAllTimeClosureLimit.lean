import ASEPActualPalmSmallTimeClosureLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCutoffCompositionLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (F:ℕ→ActualPalmBoundedObservable) (G H:ActualPalmBoundedObservable)
    (hF:Tendsto F atTop (𝓝 G))
    (hG:Tendsto (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G) atTop (𝓝 H)):
    Tendsto (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t (F n)) atTop (𝓝 H):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hF (ε/2) (by positivity)
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp hG (ε/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro n hn
  let T:=actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t
  change dist (T (F n)) H<ε
  have h1:dist (T (F n)) (T G)≤dist (F n) G:=actualPalmFiniteSemigroupDistanceContract p hp _ t ht _ _
  have h2:dist (F n) G<ε/2:=hN n ((le_max_left _ _).trans hn)
  have h3:dist (T G) H<ε/2:=hM n ((le_max_right _ _).trans hn)
  exact (dist_triangle _ (T G) _).trans_lt (by linarith)

theorem actualPalmSmallTimeClosurePowersLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1) (k:ℕ):
    ∃G:ActualPalmBoundedObservable,G∈actualPalmCylinderSupClosure∧
      Tendsto (fun n:ℕ=>((actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t)^k) F) atTop (𝓝 G):=by
  induction k with
  | zero=>exact ⟨F,hF,by simpa only [pow_zero,ContinuousLinearMap.one_apply] using tendsto_const_nhds⟩
  | succ k ih=>
    obtain ⟨G,hGc,hG⟩:=ih
    obtain ⟨H,hHc,hH⟩:=actualPalmSmallTimeClosureLimit ρ hρ hρ1 p hp G hGc t ht hsmall
    refine ⟨H,hHc,?_⟩
    simp only [pow_succ',ContinuousLinearMap.mul_apply]
    exact actualPalmCutoffCompositionLimit p hp t ht _ G H hG hH

theorem actualPalmBoundedFiniteSemigroupNatTime (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (t:ℝ) (k:ℕ):
    actualPalmBoundedFiniteSemigroup p hp S ((k:ℝ)*t)=(actualPalmBoundedFiniteSemigroup p hp S t)^k:=by
  induction k with
  | zero=>
    simp [actualPalmBoundedFiniteSemigroup]
    have he:(0:ℂ) • actualPalmBoundedArrow p hp S=0:=by ext F η;change 0*actualPalmBoundedArrow p hp S F η=0;simp
    rw [he,NormedSpace.exp_zero]
  | succ k ih=>
    rw [Nat.cast_succ,add_mul,one_mul,actualPalmBoundedFiniteSemigroupAdd,ih,pow_succ]

theorem actualPalmAllTimeClosureLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSupClosure)
    (t:ℝ) (ht:0≤t):
    ∃G:ActualPalmBoundedObservable,G∈actualPalmCylinderSupClosure∧
      Tendsto (fun n:ℕ=>actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F) atTop (𝓝 G):=by
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=by unfold C;exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  obtain ⟨k,hk⟩:=exists_nat_gt (C*t+1)
  have hkpos:0<(k:ℝ):=by nlinarith
  let u:=t/(k:ℝ)
  have hu:0≤u:=div_nonneg ht hkpos.le
  have hsmall:C*u<1:=by unfold u;rw [←mul_div_assoc,div_lt_one hkpos];linarith
  obtain ⟨G,hGc,hG⟩:=actualPalmSmallTimeClosurePowersLimit ρ hρ hρ1 p hp F hF u hu hsmall k
  refine ⟨G,hGc,?_⟩
  have he:∀n:ℕ,((actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) u)^k) F=
      actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F:=by
    intro n
    rw [←actualPalmBoundedFiniteSemigroupNatTime,show (k:ℝ)*u=t by unfold u;field_simp]
  simpa only [he] using hG

#print axioms actualPalmCutoffCompositionLimit
#print axioms actualPalmSmallTimeClosurePowersLimit
#print axioms actualPalmBoundedFiniteSemigroupNatTime
#print axioms actualPalmAllTimeClosureLimit
end
end ASEPTwoPin
