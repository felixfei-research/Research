import ASEPActualPalmMarkedRealTimeDoubleCount
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRegularizedDoubleCountBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (s t:NNReal) (hst:s≤t) (hsmall:(8*(∑i:Fin 4,p i))*((t:ℝ)-(s:ℝ))≤1/2):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      {a|actualPalmCountTotal (actualPalmMarkedCountRegularization a s)+2≤actualPalmCountTotal (actualPalmMarkedCountRegularization a t)}≤
      ENNReal.ofReal (2*((8*(∑i:Fin 4,p i))*((t:ℝ)-(s:ℝ)))^2):=by
  have H:=actualPalmMarkedRealTimeDoubleCountBound ρ hρ hρ1 p hp s t hst hsmall
  apply le_trans _ H
  apply measure_mono_ae
  filter_upwards [actualPalmMarkedCountRegularizationModification ρ hρ hρ1 p hp s,actualPalmMarkedCountRegularizationModification ρ hρ hρ1 p hp t] with a hs ht
  intro ha
  change actualPalmCountTotal (actualPalmMarkedCountRegularization a s)+2≤actualPalmCountTotal (actualPalmMarkedCountRegularization a t) at ha
  rwa [hs,ht] at ha

def actualPalmMarkedMeshTime (n k:ℕ):NNReal:=(k:NNReal)/(n:NNReal)

theorem actualPalmMarkedMeshTimeStep (n k:ℕ) (hn:0<n):
    (actualPalmMarkedMeshTime n (k+1):ℝ)-(actualPalmMarkedMeshTime n k:ℝ)=1/(n:ℝ):=by
  unfold actualPalmMarkedMeshTime
  push_cast
  have h:(n:ℝ)≠0:=by positivity
  field_simp
  ring

theorem actualPalmMarkedMeshTimeMono (n:ℕ):Monotone (actualPalmMarkedMeshTime n):=by
  intro i j h
  unfold actualPalmMarkedMeshTime
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

def actualPalmMarkedDoubleMeshEvent (N n:ℕ):Set ActualPalmMarkedRealTimePath:=
  ⋃k:Fin (N*n),{a|actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n k))+2≤
    actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n (k+1)))}

theorem actualPalmMarkedDoubleMeshBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (N n:ℕ) (hn:0<n) (hsmall:(8*(∑i:Fin 4,p i))/(n:ℝ)≤1/2):
    actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp (actualPalmMarkedDoubleMeshEvent N n)≤
      ENNReal.ofReal (2*(N:ℝ)*(8*(∑i:Fin 4,p i))^2/(n:ℝ)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let C:=8*(∑i:Fin 4,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>hp _)
  unfold actualPalmMarkedDoubleMeshEvent
  calc
    _≤∑k:Fin (N*n), μ {a|actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n k))+2≤
      actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n (k+1)))}:=measure_iUnion_fintype_le μ _
    _≤∑_:Fin (N*n),ENNReal.ofReal (2*(C/(n:ℝ))^2):=by
      apply Finset.sum_le_sum
      intro k _
      have H:=actualPalmMarkedRegularizedDoubleCountBound ρ hρ hρ1 p hp (actualPalmMarkedMeshTime n k) (actualPalmMarkedMeshTime n (k+1))
        (actualPalmMarkedMeshTimeMono n (Nat.le_succ _))
      rw [actualPalmMarkedMeshTimeStep n k hn] at H
      have he:C*(1/(n:ℝ))=C/(n:ℝ):=by ring
      exact (H (by simpa [C,he] using hsmall)).trans_eq (by rw [←he])
    _=_:=by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      change (N:ℝ)*(n:ℝ)*(2*(C/(n:ℝ))^2)=2*(N:ℝ)*C^2/(n:ℝ)
      have h:(n:ℝ)≠0:=by positivity
      field_simp

#print axioms actualPalmMarkedRegularizedDoubleCountBound
#print axioms actualPalmMarkedMeshTimeStep
#print axioms actualPalmMarkedMeshTimeMono
#print axioms actualPalmMarkedDoubleMeshBound
end
end ASEPTwoPin
