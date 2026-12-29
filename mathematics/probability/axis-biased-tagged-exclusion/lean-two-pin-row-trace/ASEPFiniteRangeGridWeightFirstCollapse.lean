import ASEPFiniteRangeGridWeightLastCollapse
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

def asepFiniteRangeGridLastWeight (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞)
    (i:Fin (n+1)) (η:ActualPalmConfig):ℝ≥0∞:=
  f i.castSucc η*(if i=Fin.last n then asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp
    (τ (Fin.last (n+1))-τ (Fin.last n).castSucc) (sub_nonneg.mpr (hτ (Fin.le_last _))) (f (Fin.last (n+1))) η else 1)

def asepFiniteRangeGridFirstWeight (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞)
    (i:Fin (n+1)) (η:ActualPalmConfig):ℝ≥0∞:=
  f i.succ η*(if i=0 then asepFiniteRangeKernelWeight D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
    (τ 1-τ 0) (sub_nonneg.mpr (hτ (Fin.zero_le _))) (f 0) η else 1)

theorem asepFiniteRangeGridLastWeightMeasurable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)) (i:Fin (n+1)):
    Measurable (asepFiniteRangeGridLastWeight D ρ hρ hρ1 p hp n τ hτ f i):=by
  unfold asepFiniteRangeGridLastWeight
  by_cases hi:i=Fin.last n
  · simp only [hi,if_true];exact (hf _).mul (asepFiniteRangeKernelWeightMeasurable _ _ _ _ _ _ _ _ _ (hf _))
  · simp only [hi,if_false,mul_one];exact hf _

theorem asepFiniteRangeGridFirstWeightMeasurable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ) (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)) (i:Fin (n+1)):
    Measurable (asepFiniteRangeGridFirstWeight D ρ hρ hρ1 p hp n τ hτ f i):=by
  unfold asepFiniteRangeGridFirstWeight
  by_cases hi:i=0
  · simp only [hi,if_true];exact (hf _).mul (asepFiniteRangeKernelWeightMeasurable _ _ _ _ _ _ _ _ _ (hf _))
  · simp only [hi,if_false,mul_one];exact hf _

theorem asepFiniteRangeGridWeightedFirstCollapse (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ)
    (f:Fin (n+2)→ActualPalmConfig→ℝ≥0∞) (hf:∀i,Measurable (f i)):
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp (n+1) τ hτ f=
    asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp n (fun i=>τ i.succ) (fun i j h=>hτ (Fin.succ_le_succ_iff.mpr h))
      (asepFiniteRangeGridFirstWeight D ρ hρ hρ1 p hp n τ hτ f):=by
  induction n with
  | zero=>
    rw [asepFiniteRangeGridWeightedLastCollapse _ _ _ _ _ _ _ _ _ _ hf]
    change asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp 0 (Fin.init τ) _ (asepFiniteRangeGridLastWeight D ρ hρ hρ1 p hp 0 τ hτ f)=_
    rw [asepFiniteRangeGridWeightedZero _ _ _ _ _ _ _ _ _ (asepFiniteRangeGridLastWeightMeasurable _ _ _ _ _ _ _ _ _ _ hf),
      asepFiniteRangeGridWeightedZero _ _ _ _ _ _ _ _ _ (asepFiniteRangeGridFirstWeightMeasurable _ _ _ _ _ _ _ _ _ _ hf)]
    change (∫⁻η, f 0 η*asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp (τ 1-τ 0) _ (f 1) η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
      (∫⁻η,f 1 η*asepFiniteRangeKernelWeight D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) (τ 1-τ 0) _ (f 0) η ∂actualPalmBernoulliMeasure ρ hρ hρ1)
    exact asepFiniteRangeReflectedWeightPair D hD hSym ρ hρ hρ1 p hp hpos _ _ _ _ (hf _) (hf _)
  | succ n ih=>
    let L:=asepFiniteRangeGridLastWeight D ρ hρ hρ1 p hp (n+1) τ hτ f
    let R:=asepFiniteRangeGridFirstWeight D ρ hρ hρ1 p hp (n+1) τ hτ f
    have hL:∀i,Measurable (L i):=asepFiniteRangeGridLastWeightMeasurable _ _ _ _ _ _ _ _ _ _ hf
    have hR:∀i,Measurable (R i):=asepFiniteRangeGridFirstWeightMeasurable _ _ _ _ _ _ _ _ _ _ hf
    rw [asepFiniteRangeGridWeightedLastCollapse _ _ _ _ _ _ _ _ _ _ hf]
    change asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp (n+1) (Fin.init τ) _ L=
      asepFiniteRangeGridWeightedIntegral D ρ hρ hρ1 p hp (n+1) (fun i=>τ i.succ) _ R
    rw [ih _ _ _ hL,asepFiniteRangeGridWeightedLastCollapse _ _ _ _ _ _ _ _ _ _ hR]
    congr 1
    funext i η
    unfold asepFiniteRangeGridFirstWeight L asepFiniteRangeGridLastWeight R asepFiniteRangeGridFirstWeight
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

#print axioms asepFiniteRangeGridLastWeightMeasurable
#print axioms asepFiniteRangeGridFirstWeightMeasurable
#print axioms asepFiniteRangeGridWeightedFirstCollapse
end
end ASEPTwoPin
