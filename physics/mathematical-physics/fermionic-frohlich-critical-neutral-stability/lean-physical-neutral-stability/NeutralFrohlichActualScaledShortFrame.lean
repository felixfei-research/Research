import NeutralFrohlichActualResidualProfileTrace

/-! Construct the complete finite short-field frame (supports and
actual trace constants) from fixed measurable square-integrable
unit h and radius-derivative profiles and true particle radii.
The algebraic CCR and Hilbert field itself remain physical inputs. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def shortHFrame (x : ι→PhysSpace) (c0 α : ℝ) (h : Fin 3→PhysSpace→ℝ) (i : ι) (l : Fin 3) :
    PhysSpace→ℝ :=
  let R:=localRadius c0 α (nearestSeparation x i)
  scaledShortProfile R R⁻¹ (h l) (x i)

def shortRFrame (x : ι→PhysSpace) (c0 α : ℝ) (a : ι→Fin 3→ℝ) (D : Fin 3→PhysSpace→ℝ) (i : ι) :
    PhysSpace→ℝ :=
  actualResidualProfile (localRadius c0 α (nearestSeparation x i)) (a i) D (x i)

def shortHUnitTrace (h : Fin 3→PhysSpace→ℝ) : ℝ :=
  ∑ l, ∫ y,‖h l y‖^2

def shortRUnitTrace (D : Fin 3→PhysSpace→ℝ) : ℝ :=
  (1/16)*∑ l,∫ y,‖D l y‖^2

theorem shortHUnitTrace_nonneg (h : Fin 3→PhysSpace→ℝ) : 0≤shortHUnitTrace h := by
  unfold shortHUnitTrace
  exact Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _

theorem shortRUnitTrace_nonneg (D : Fin 3→PhysSpace→ℝ) : 0≤shortRUnitTrace D := by
  unfold shortRUnitTrace
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _)

theorem actual_short_frame_radius_pos (x : ι→PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0:0<c0) (hα:0<α) (i : ι) :
    0<localRadius c0 α (nearestSeparation x i) :=
  lt_min (globalRadius_pos hc0 hα) (div_pos (nearestSeparation_pos x hx i) (by norm_num))

def actual_scaled_short_frame (x : ι→PhysSpace) (hx : Function.Injective x)
    (c0 α : ℝ) (hc0:0<c0) (hα:0<α)
    (h D : Fin 3→PhysSpace→ℝ)
    (hhs : ∀ l y,1≤‖y‖→h l y=0)
    (hDs : ∀ l y,1≤‖y‖→D l y=0)
    (hhm : ∀ l,Measurable (h l)) (hDm : ∀ l,Measurable (D l))
    (hhI : ∀ l,Integrable (fun y=>‖h l y‖^2) volume)
    (hDI : ∀ l,Integrable (fun y=>‖D l y‖^2) volume)
    (a : ι→Fin 3→ℝ) (ha : ∀ i,(∑ l,(a i l)^2)≤1/16)
    (ψ : E) (g : PhysSpace→E) (hg : MemLp g 2 volume)
    (p bd : ι→Fin 3→E)
    (hCCR : ∀ i l,‖bd i l‖^2=‖actualSmear volume (shortHFrame x c0 α h i l) g‖^2+
      (∫ y,‖shortHFrame x c0 α h i l y‖^2)*‖ψ‖^2) :
    ActualShortFieldFrame (E:=E) volume x c0 α (shortHUnitTrace h) (shortRUnitTrace D) where
  ψ:=ψ
  g:=g
  p:=p
  h:=shortHFrame x c0 α h
  r:=shortRFrame x c0 α a D
  bd:=bd
  hzero:=by
    intro i l y hy
    exact actual_scaled_profile_support _ _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      _ (hhs l) _ y hy
  rzero:=by
    intro i y hy
    exact actual_residual_profile_support _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (a i) D hDs _ y hy
  hh:=by
    intro i l
    have hm : Measurable (shortHFrame x c0 α h i l) := by
      unfold shortHFrame scaledShortProfile
      dsimp only
      exact ((hhm l).comp (by fun_prop)).const_mul _
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    exact actual_scaled_profile_sq_integrable _ _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      _ (hhI l) _
  hr:=by
    intro i
    have hm : Measurable (shortRFrame x c0 α a D i) := by
      unfold shortRFrame actualResidualProfile scaledShortProfile
      exact Finset.measurable_sum _ (fun l _=>(((hDm l).comp (by fun_prop)).const_mul _).const_mul _)
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    exact (actual_residual_profile_trace _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (a i) (ha i) D hDI _ hDm).1
  hg:=hg
  trace:=by
    intro i
    exact actual_h_trace_uniform_cap _ c0 α (actual_short_frame_radius_pos x hx c0 α hc0 hα i) (min_le_left _ _) h (x i)
  residualTrace:=by
    unfold shortRFrame frameRadiusCost shortRUnitTrace
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := (actual_residual_profile_trace _ (actual_short_frame_radius_pos x hx c0 α hc0 hα i)
      (a i) (ha i) D hDI (x i) hDm).2
    exact hi.trans_eq (by ring)
  CCR:=hCCR

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_short_frame_radius_pos
#print axioms NeutralFrohlichGram.actual_scaled_short_frame
