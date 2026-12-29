import ASEPActualPalmMarkedSmallTimeClosureLimit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmMarkedCutoffCompositionLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (F:ℕ→ActualPalmMarkedBoundedObservable) (G H:ActualPalmMarkedBoundedObservable)
    (hF:Tendsto F atTop (𝓝 G))
    (hG:Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G) atTop (𝓝 H)):
    Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t (F n)) atTop (𝓝 H):=by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hF (ε/2) (by positivity)
  obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp hG (ε/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro n hn
  let T:=actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t
  change dist (T (F n)) H<ε
  have h1:dist (T (F n)) (T G)≤dist (F n) G:=actualPalmMarkedFiniteSemigroupDistanceContract p hp _ t ht _ _
  have h2:dist (F n) G<ε/2:=hN n ((le_max_left _ _).trans hn)
  have h3:dist (T G) H<ε/2:=hM n ((le_max_right _ _).trans hn)
  exact (dist_triangle _ (T G) _).trans_lt (by linarith)

theorem actualPalmMarkedSmallTimeClosurePowersLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSupClosure)
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑i:Fin 4,p i))*t<1) (k:ℕ):
    ∃G:ActualPalmMarkedBoundedObservable,G∈actualPalmMarkedSupClosure∧
      Tendsto (fun n:ℕ=>((actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t)^k) F) atTop (𝓝 G):=by
  induction k with
  | zero=>exact ⟨F,hF,by simpa only [pow_zero,ContinuousLinearMap.one_apply] using tendsto_const_nhds⟩
  | succ k ih=>
    obtain ⟨G,hGc,hG⟩:=ih
    obtain ⟨H,hHc,hH⟩:=actualPalmMarkedSmallTimeClosureLimit p hp G hGc t ht hsmall
    refine ⟨H,hHc,?_⟩
    simp only [pow_succ',ContinuousLinearMap.mul_apply]
    exact actualPalmMarkedCutoffCompositionLimit p hp t ht _ G H hG hH

theorem actualPalmMarkedBoundedFiniteSemigroupNatTime (p:Fin 4→ℝ) (hp:∀i,0≤p i) (S:Fin 4→Finset Site) (t:ℝ) (k:ℕ):
    actualPalmMarkedBoundedFiniteSemigroup p hp S ((k:ℝ)*t)=(actualPalmMarkedBoundedFiniteSemigroup p hp S t)^k:=by
  induction k with
  | zero=>
    simp [actualPalmMarkedBoundedFiniteSemigroup]
    have he:(0:ℂ) • actualPalmMarkedBoundedArrow p hp S=0:=by ext F η;change 0*actualPalmMarkedBoundedArrow p hp S F η=0;simp
    rw [he,NormedSpace.exp_zero]
  | succ k ih=>
    rw [Nat.cast_succ,add_mul,one_mul,actualPalmMarkedBoundedFiniteSemigroupAdd,ih,pow_succ]

theorem actualPalmMarkedAllTimeClosureLimit (p:Fin 4→ℝ) (hp:∀i,0≤p i) (F:ActualPalmMarkedBoundedObservable) (hF:F∈actualPalmMarkedSupClosure)
    (t:ℝ) (ht:0≤t):
    ∃G:ActualPalmMarkedBoundedObservable,G∈actualPalmMarkedSupClosure∧
      Tendsto (fun n:ℕ=>actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F) atTop (𝓝 G):=by
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=by unfold C;exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  obtain ⟨k,hk⟩:=exists_nat_gt (C*t+1)
  have hkpos:0<(k:ℝ):=by nlinarith
  let u:=t/(k:ℝ)
  have hu:0≤u:=div_nonneg ht hkpos.le
  have hsmall:C*u<1:=by unfold u;rw [←mul_div_assoc,div_lt_one hkpos];linarith
  obtain ⟨G,hGc,hG⟩:=actualPalmMarkedSmallTimeClosurePowersLimit p hp F hF u hu hsmall k
  refine ⟨G,hGc,?_⟩
  have he:∀n:ℕ,((actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) u)^k) F=
      actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F:=by
    intro n
    rw [←actualPalmMarkedBoundedFiniteSemigroupNatTime,show (k:ℝ)*u=t by unfold u;field_simp]
  simpa only [he] using hG

#print axioms actualPalmMarkedCutoffCompositionLimit
#print axioms actualPalmMarkedSmallTimeClosurePowersLimit
#print axioms actualPalmMarkedBoundedFiniteSemigroupNatTime
#print axioms actualPalmMarkedAllTimeClosureLimit
end
end ASEPTwoPin
