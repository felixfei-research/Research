import IwaniecActualAnnularLpDensity
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped SchwartzMap FourierTransform BigOperators ENNReal
namespace IwaniecMartin
variable {n : ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)
variable (p:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)]
local notation "L" => Lp W (ENNReal.ofReal p) (volume : Measure V)

theorem actual_Hodge_Lp_upper_exists (hp:2<p) :
    ∃ T:L→L[ℂ]L,‖T‖≤p-1 ∧ ∀ g:actualAnnularSpectralCore (n:=n),
      T (actualAnnularPhysicalInput p g)=(actualAnnularCoreOutput g).toLp (ENNReal.ofReal p) volume := by
  let a:=actualAnnularPhysicalInput (n:=n) p
  let D:=LinearMap.range a
  let e:=LinearEquiv.ofInjective a (actual_annular_physical_input_injective p)
  have hd:DenseRange (D.subtypeL : D→L) := by
    have he:Set.range (D.subtypeL : D→L)=Set.range a := by
      ext x
      simp [D]
    simpa only [DenseRange,he] using actual_annular_physical_input_dense (n:=n) p hp.le
  let A:D→ₗ[ℂ]L := (SchwartzMap.toLpCLM ℂ W (ENNReal.ofReal p) volume).toLinearMap.comp
    (actualAnnularCoreLinear.comp e.symm.toLinearMap)
  have hA (x:D):‖A x‖≤(p-1)*‖x‖ := by
    let g:=e.symm x
    have hx:a g=(x:L) := congrArg Subtype.val (e.apply_symm_apply x)
    change ‖(actualAnnularCoreOutput g).toLp (ENNReal.ofReal p) volume‖ ≤ (p-1)*‖(x:L)‖
    rw [←hx]
    exact actual_annular_core_norm_upper g p hp
  let B:=A.mkContinuous (p-1) hA
  have hi:Isometry (D.subtypeL : D→L) := fun x y=>rfl
  let T:=B.extend D.subtypeL hd hi.isUniformInducing
  have hT (x:D):T x=A x := B.extend_eq D.subtypeL hd hi.isUniformInducing x
  refine ⟨T,ContinuousLinearMap.opNorm_le_bound T (by linarith) (fun x=>?_),?_⟩
  · apply hd.induction_on (p:=fun z=>‖T z‖≤(p-1)*‖z‖) x
      (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm))
    intro y
    change ‖T y‖≤(p-1)*‖(y:L)‖
    rw [hT]
    exact hA y
  · intro g
    change T ((e g:D):L)=_
    rw [hT]
    change (SchwartzMap.toLpCLM ℂ W (ENNReal.ofReal p) volume)
      (actualAnnularCoreLinear (e.symm (e g)))=_
    rw [e.symm_apply_apply]
    rfl

def actualHodgeLpUpper (hp:2<p) : L→L[ℂ]L := Classical.choose (actual_Hodge_Lp_upper_exists (n:=n) p hp)

theorem actual_Hodge_Lp_upper (hp:2<p) : ‖actualHodgeLpUpper (n:=n) p hp‖≤p-1 :=
  (Classical.choose_spec (actual_Hodge_Lp_upper_exists (n:=n) p hp)).1

theorem actual_Hodge_Lp_core_action (hp:2<p) (g:actualAnnularSpectralCore (n:=n)) :
    actualHodgeLpUpper p hp (actualAnnularPhysicalInput p g)=
      (actualAnnularCoreOutput g).toLp (ENNReal.ofReal p) volume :=
  (Classical.choose_spec (actual_Hodge_Lp_upper_exists (n:=n) p hp)).2 g

#print axioms IwaniecMartin.actual_Hodge_Lp_upper_exists
#print axioms IwaniecMartin.actualHodgeLpUpper
#print axioms IwaniecMartin.actual_Hodge_Lp_upper
#print axioms IwaniecMartin.actual_Hodge_Lp_core_action
end IwaniecMartin
