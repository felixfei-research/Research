import IwaniecActualSlackPeriodicTest
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The genuine product probability Haar torus has no boundary term.
Exact coordinate FTC and product Fubini establish integration by parts
for the actual periodic directional test class. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}
local notation "d" => Fin (n+1)
local notation "μ" => actualTorusHaar d

theorem actualTorusFold_insert (j : d) (t : ℝ) (u : Fin n→ℝ) :
    actualTorusFold (j.insertNth t u)=j.insertNth (t:UnitAddCircle) (actualTorusFold u) := by
  funext k
  induction k using j.succAboveCases with
  | p i => simp [actualTorusFold,Fin.insertNth_apply_succAbove]
  | x => simp [actualTorusFold,Fin.insertNth_apply_same]

theorem actualTorus_real_slice_translation (j : d) (t s : ℝ) (u : Fin n→ℝ) :
    j.insertNth t u + s • (Pi.single (M:=fun _ : d=>ℝ) j 1)=j.insertNth (t+s) u := by
  funext k
  induction k using j.succAboveCases with
  | p i =>
    simp [Fin.insertNth_apply_succAbove,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]
  | x => simp [Fin.insertNth_apply_same]

theorem actualTorusSlice_derivative (φ : ActualTorusC1Test d ℝ) (j : d)
    (u : Fin n→ℝ) (t : ℝ) :
    HasDerivAt (fun s=>φ.value (actualTorusFold (j.insertNth s u)))
      (φ.jet j (actualTorusFold (j.insertNth t u))) t := by
  have h := φ.derivative (j.insertNth t u) j
  have h' : HasDerivAt (fun a : ℝ=>φ.value (actualTorusFold (j.insertNth t u +
    a • (Pi.single (M:=fun _ : d=>ℝ) j 1 : d→ℝ))))
    (φ.jet j (actualTorusFold (j.insertNth t u))) (t-t) := by simpa using h
  have h'' := h'.comp_sub_const t t
  convert h'' using 1
  funext s
  rw [actualTorus_real_slice_translation,show t+(s-t)=s by ring]

theorem actualTorusSlice_integral_derivative_zero (φ : ActualTorusC1Test d ℝ) (j : d)
    (v : ActualTorus (Fin n)) :
    (∫ t : UnitAddCircle,φ.jet j (j.insertNth t v))=0 := by
  obtain ⟨u,hu⟩ := actualTorusFold_surjective v
  subst v
  rw [←UnitAddCircle.intervalIntegral_preimage 0]
  have hG : (fun t : ℝ=>φ.jet j (actualTorusFold (j.insertNth t u))) =
      fun t : ℝ=>φ.jet j (j.insertNth (t:UnitAddCircle) (actualTorusFold u)) := by
    funext t; rw [actualTorusFold_insert]
  rw [←hG]
  have hslice : Continuous (fun t : ℝ=>(j.insertNth (α:=fun _ : d=>ℝ) t u : d→ℝ)) := by
    apply continuous_pi
    intro k
    induction k using j.succAboveCases with
    | p i => simpa [Fin.insertNth_apply_succAbove] using
        (continuous_const : Continuous (fun _ : ℝ=>u i))
    | x => simpa [Fin.insertNth_apply_same] using (continuous_id : Continuous (fun t : ℝ=>t))
  have hcont : Continuous (fun t=>φ.jet j (actualTorusFold (j.insertNth t u))) :=
    (φ.jet j).continuous.comp (actualTorusFold_continuous.comp hslice)
  rw [zero_add,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>actualTorusSlice_derivative φ j u t)
    (hcont.intervalIntegrable 0 1),actualTorusFold_insert,actualTorusFold_insert]
  have h1 : ((1:ℝ):UnitAddCircle)=0 := AddCircle.coe_period _
  have h0 : ((0:ℝ):UnitAddCircle)=0 := AddCircle.coe_zero 1
  rw [h1,h0,sub_self]

theorem actualTorus_integral_jet_zero (φ : ActualTorusC1Test d ℝ) (j : d) :
    (∫ q,φ.jet j q ∂μ)=0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : d=>UnitAddCircle) j).symm
  let ν := (volume:Measure UnitAddCircle).prod (actualTorusHaar (Fin n))
  have he : MeasurePreserving e ν μ := (measurePreserving_piFinSuccAbove (fun _ : d=>(volume:Measure UnitAddCircle)) j).symm _
  have hi : Integrable (φ.jet j) μ := (φ.jet j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomp : Integrable (fun p=>φ.jet j (e p)) ν :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  rw [←he.integral_comp' (φ.jet j),integral_prod_symm _ hcomp]
  have hz (v : ActualTorus (Fin n)) :
      (∫ t : UnitAddCircle,φ.jet j (e (t,v)))=0 := by
    simpa only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk] using
      actualTorusSlice_integral_derivative_zero φ j v
  simp_rw [hz,integral_zero]

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

def actualPeriodicPairTest (A : E→L[ℝ]U) (φ : ActualTorusC1Test d E) (ψ : ActualTorusC1Test d U) :
    ActualTorusC1Test d ℝ where
  value := ⟨fun q=>⟪A (φ.value q),ψ.value q⟫,(A.continuous.comp φ.value.continuous).inner ψ.value.continuous⟩
  jet j := ⟨fun q=>⟪A (φ.value q),ψ.jet j q⟫+⟪A (φ.jet j q),ψ.value q⟫,
    ((A.continuous.comp φ.value.continuous).inner (ψ.jet j).continuous).add
      ((A.continuous.comp (φ.jet j).continuous).inner ψ.value.continuous)⟩
  derivative x j := by
    have h := A.hasFDerivAt.comp_hasDerivAt 0 (φ.derivative x j)
    have hh := HasDerivAt.inner ℝ h (ψ.derivative x j)
    simpa using hh

theorem actual_periodic_IBP_coordinate (A : E→L[ℝ]U)
    (φ : ActualTorusC1Test d E) (ψ : ActualTorusC1Test d U) (j : d) :
    (∫ q,⟪A (φ.value q),ψ.jet j q⟫ ∂μ)=
      -(∫ q,⟪A (φ.jet j q),ψ.value q⟫ ∂μ) := by
  have h := actualTorus_integral_jet_zero (actualPeriodicPairTest A φ ψ) j
  change (∫ q,⟪A (φ.value q),ψ.jet j q⟫+⟪A (φ.jet j q),ψ.value q⟫ ∂μ)=0 at h
  have h1 : Integrable (fun q=>⟪A (φ.value q),ψ.jet j q⟫) μ :=
    ((A.continuous.comp φ.value.continuous).inner (ψ.jet j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun q=>⟪A (φ.jet j q),ψ.value q⟫) μ :=
    ((A.continuous.comp (φ.jet j).continuous).inner ψ.value.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add h1 h2] at h
  linarith

#print axioms IwaniecMartin.actualTorusFold_insert
#print axioms IwaniecMartin.actualTorusSlice_derivative
#print axioms IwaniecMartin.actualTorusSlice_integral_derivative_zero
#print axioms IwaniecMartin.actualTorus_integral_jet_zero
#print axioms IwaniecMartin.actual_periodic_IBP_coordinate
end IwaniecMartin

