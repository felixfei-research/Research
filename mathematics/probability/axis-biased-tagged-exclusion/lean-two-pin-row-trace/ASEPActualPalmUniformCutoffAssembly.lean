import ASEPActualPalmOrdinaryCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def ActualDoubleUniformCutoffVanishing (D:ℕ→ℕ→ℕ→ℂ):Prop:=
  ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,∀I:Finset ℕ,(∑k∈I,‖D i j k‖)≤ε

theorem actualDoubleUniformCutoffAdd (D E:ℕ→ℕ→ℕ→ℂ) (hD:ActualDoubleUniformCutoffVanishing D) (hE:ActualDoubleUniformCutoffVanishing E):
    ActualDoubleUniformCutoffVanishing (fun i j k=>D i j k+E i j k):=by
  intro ε hε
  obtain ⟨N,hN⟩:=hD (ε/2) (by positivity)
  obtain ⟨M,hM⟩:=hE (ε/2) (by positivity)
  refine ⟨max N M,fun i hi j hj I=>?_⟩
  calc
    _≤∑k∈I,(‖D i j k‖+‖E i j k‖):=Finset.sum_le_sum fun _ _=>norm_add_le _ _
    _≤ε:=by rw [Finset.sum_add_distrib];linarith [hN i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj) I,hM i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj) I]

theorem actualDoubleUniformCutoffScale (c:ℂ) (D:ℕ→ℕ→ℕ→ℂ) (hD:ActualDoubleUniformCutoffVanishing D):
    ActualDoubleUniformCutoffVanishing (fun i j k=>c*D i j k):=by
  intro ε hε
  obtain ⟨N,hN⟩:=hD (ε/(‖c‖+1)) (by positivity)
  refine ⟨N,fun i hi j hj I=>?_⟩
  simp_rw [norm_mul]
  rw [←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (hN i hi j hj I) (norm_nonneg _)).trans
  have h:0<‖c‖+1:=by positivity
  rw [←mul_div_assoc,div_le_iff₀ h]
  nlinarith [norm_nonneg c]

theorem actualDoubleUniformCutoffOfEq (D E:ℕ→ℕ→ℕ→ℂ) (h:∀i j k,D i j k=E i j k)
    (hE:ActualDoubleUniformCutoffVanishing E):ActualDoubleUniformCutoffVanishing D:=by
  have he:D=E:=funext fun i=>funext fun j=>funext fun k=>h i j k
  rwa [he]

theorem actualDoubleUniformCutoffZero:ActualDoubleUniformCutoffVanishing (fun _ _ _=>0):=by
  intro ε hε;exact ⟨0,fun _ _ _ _ _=>by simpa using hε.le⟩

#print axioms actualDoubleUniformCutoffAdd
#print axioms actualDoubleUniformCutoffScale
#print axioms actualDoubleUniformCutoffOfEq
#print axioms actualDoubleUniformCutoffZero
end
end ASEPTwoPin
