import ASEPActualPalmGridWeightLastCollapse
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

def actualPalmGridLastWeight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞)
    (i:Fin (n+1)) (η:ActualPalmConfig):ℝ≥0∞:=
  f i.castSucc η*(if i=Fin.last n then actualPalmKernelWeight ρ hρ hρ1 p hp
    (τ (Fin.last (n+1))-τ (Fin.last n).castSucc) (sub_nonneg.mpr (hτ (Fin.le_last _))) (f (Fin.last (n+1))) η else 1)

def actualPalmGridFirstWeight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞)
    (i:Fin (n+1)) (η:ActualPalmConfig):ℝ≥0∞:=
  f i.succ η*(if i=0 then actualPalmKernelWeight ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
    (τ 1-τ 0) (sub_nonneg.mpr (hτ (Fin.zero_le _))) (f 0) η else 1)

theorem actualPalmGridLastWeightMeasurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)) (i:Fin (n+1)):
    Measurable (actualPalmGridLastWeight ρ hρ hρ1 p hp n τ hτ f i):=by
  unfold actualPalmGridLastWeight
  by_cases hi:i=Fin.last n
  · simp only [hi,if_true];exact (hf _).mul (actualPalmKernelWeightMeasurable _ _ _ _ _ _ _ _ (hf _))
  · simp only [hi,if_false,mul_one];exact hf _

theorem actualPalmGridFirstWeightMeasurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)) (i:Fin (n+1)):
    Measurable (actualPalmGridFirstWeight ρ hρ hρ1 p hp n τ hτ f i):=by
  unfold actualPalmGridFirstWeight
  by_cases hi:i=0
  · simp only [hi,if_true];exact (hf _).mul (actualPalmKernelWeightMeasurable _ _ _ _ _ _ _ _ (hf _))
  · simp only [hi,if_false,mul_one];exact hf _

theorem actualPalmGridWeightedFirstCollapse (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ)
    (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)):
    actualPalmGridWeightedIntegral ρ hρ hρ1 p hp (n+1) τ hτ f=
    actualPalmGridWeightedIntegral ρ hρ hρ1 p hp n (fun i=>τ i.succ) (fun i j h=>hτ (Fin.succ_le_succ_iff.mpr h))
      (actualPalmGridFirstWeight ρ hρ hρ1 p hp n τ hτ f):=by
  induction n with
  | zero=>
    rw [actualPalmGridWeightedLastCollapse _ _ _ _ _ _ _ _ _ hf]
    change actualPalmGridWeightedIntegral ρ hρ hρ1 p hp 0 (Fin.init τ) _ (actualPalmGridLastWeight ρ hρ hρ1 p hp 0 τ hτ f)=_
    rw [actualPalmGridWeightedZero _ _ _ _ _ _ _ _ (actualPalmGridLastWeightMeasurable _ _ _ _ _ _ _ _ _ hf),
      actualPalmGridWeightedZero _ _ _ _ _ _ _ _ (actualPalmGridFirstWeightMeasurable _ _ _ _ _ _ _ _ _ hf)]
    change (∫⁻η, f 0 η*actualPalmKernelWeight ρ hρ hρ1 p hp (τ 1-τ 0) _ (f 1) η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
      (∫⁻η,f 1 η*actualPalmKernelWeight ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) (τ 1-τ 0) _ (f 0) η ∂actualPalmBernoulliMeasure ρ hρ hρ1)
    exact actualPalmReflectedWeightPair ρ hρ hρ1 p hp hpos _ _ _ _ (hf _) (hf _)
  | succ n ih=>
    let L:=actualPalmGridLastWeight ρ hρ hρ1 p hp (n+1) τ hτ f
    let R:=actualPalmGridFirstWeight ρ hρ hρ1 p hp (n+1) τ hτ f
    have hL:∀i,Measurable (L i):=actualPalmGridLastWeightMeasurable _ _ _ _ _ _ _ _ _ hf
    have hR:∀i,Measurable (R i):=actualPalmGridFirstWeightMeasurable _ _ _ _ _ _ _ _ _ hf
    rw [actualPalmGridWeightedLastCollapse _ _ _ _ _ _ _ _ _ hf]
    change actualPalmGridWeightedIntegral ρ hρ hρ1 p hp (n+1) (Fin.init τ) _ L=
      actualPalmGridWeightedIntegral ρ hρ hρ1 p hp (n+1) (fun i=>τ i.succ) _ R
    rw [ih _ _ _ hL,actualPalmGridWeightedLastCollapse _ _ _ _ _ _ _ _ _ hR]
    congr 1
    funext i η
    unfold actualPalmGridFirstWeight L actualPalmGridLastWeight R actualPalmGridFirstWeight
    simp only [Fin.init, Fin.castSucc_succ]
    have h1:i.succ=Fin.last (n+1) ↔ i=Fin.last n:=by
      constructor <;> intro h <;> apply Fin.ext <;> have hval:=congrArg Fin.val h <;> simp at hval ⊢ <;> omega
    have h2:i.castSucc=0 ↔ i=0:=by
      constructor <;> intro h <;> apply Fin.ext <;> have hval:=congrArg Fin.val h <;> simpa using hval
    have h3:(0:Fin (n+2))≠Fin.last (n+1):=by intro h;have hv:=congrArg Fin.val h;simp at hv
    have h4:(Fin.last (n+1)).succ=Fin.last (n+2):=by apply Fin.ext;simp
    have h5:(Fin.last n).castSucc.succ=(Fin.last (n+1)).castSucc:=by apply Fin.ext;simp
    simp only [h1,h2,h3,Ne.symm h3,if_false,mul_one,h4,h5,Fin.castSucc_zero,Fin.castSucc_one]
    ac_rfl

#print axioms actualPalmGridLastWeightMeasurable
#print axioms actualPalmGridFirstWeightMeasurable
#print axioms actualPalmGridWeightedFirstCollapse
end
end ASEPTwoPin
