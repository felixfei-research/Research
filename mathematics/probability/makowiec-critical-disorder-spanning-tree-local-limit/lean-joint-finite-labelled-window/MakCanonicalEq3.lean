import MakPhysicalLawMeas
open MeasureTheory Filter
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer

structure CutEnv {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E] where
  N : Ω→Network V E
  o : Ω→V
  lo : ℕ→Ω→E→Prop
  inc : ℕ→Ω→V→Finset E
  inc_exact : ∀ R ω i e,e∈inc R ω i ↔ lo R ω e ∧ ((N ω).head e=i ∨ (N ω).tail e=i)
  lowBound : ∀ R ω e,lo R ω e → (N ω).conductance e≤1
  mLo : ∀ R e,MeasurableSet {ω | lo R ω e}
  mH : ∀ e i,MeasurableSet {ω | (N ω).head e=i}
  mT : ∀ e i,MeasurableSet {ω | (N ω).tail e=i}
  mO : ∀ i,MeasurableSet {ω | o ω=i}
  mC : ∀ e,Measurable (fun ω => (N ω).conductance e)

namespace CutEnv
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

def keep (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R D : ℕ) (ω : Ω) : E→Prop :=
  degreeKeep (X.N ω) (X.lo R ω) (fun i => (X.inc R ω i).card) D
noncomputable def lowStar (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R : ℕ) (ω : Ω) :
    FiniteStars (subNetwork (X.N ω) (X.lo R ω)) :=
  lowFiniteStars (X.N ω) (X.lo R ω) (X.inc R ω) (X.inc_exact R ω)
noncomputable def longCost (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R : ℕ) (ω : Ω) : ℝ≥0∞ :=
  incidentCost (X.N ω) (fun e => ¬X.lo R ω e ∧ (X.N ω).head e≠(X.N ω).tail e) (X.o ω)
def degree (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R : ℕ) (ω : Ω) : ℕ :=
  (X.inc R ω (X.o ω)).card
noncomputable def degreeMass (X : CutEnv (Ω := Ω) (V := V) (E := E))
    (R D : ℕ) (ω : Ω) (i j : V) : ℝ≥0∞ :=
  finiteStarsNeighborBadMass (fun ω => subNetwork (X.N ω) (X.lo R ω)) (X.lowStar R) D ω i j

variable [Countable V] [Countable E]
theorem measurable_keep (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R D : ℕ) (e : E) :
    MeasurableSet {ω | X.keep R D ω e} :=
  degree_mask_measurable X.N (X.lo R) (X.inc R) (X.inc_exact R) (X.mLo R) X.mH X.mT D e

theorem measurable_long (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R : ℕ) :
    Measurable (X.longCost R) := by
  apply incident_cost_measurable X.N _ X.o _ X.mH X.mT X.mO X.mC
  intro e
  refine ((X.mLo R e).compl).inter ?_
  have he : {ω | (X.N ω).head e=(X.N ω).tail e} =
      ⋃ i : V,{ω | (X.N ω).head e=i} ∩ {ω | (X.N ω).tail e=i} := by
    ext ω
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,h'⟩ => h.trans h'.symm⟩
  change MeasurableSet {ω | (X.N ω).head e=(X.N ω).tail e}ᶜ
  rw [he]
  exact (MeasurableSet.iUnion fun i => (X.mH e i).inter (X.mT e i)).compl

theorem measurable_degree (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R : ℕ) :
    Measurable (X.degree R) :=
  actual_star_degree_measurable X.N (X.lo R) (X.inc R) X.o (X.inc_exact R) (X.mLo R) X.mH X.mT X.mO

theorem measurable_cut_root (X : CutEnv (Ω := Ω) (V := V) (E := E)) (R D : ℕ)
    {ε : ℝ} (hε : 0<ε) :
    Measurable (fun ω => rootDiagonal (subNetwork (X.N ω) (X.keep R D ω)) ε (X.o ω)) :=
  masked_random_root_measurable X.N (X.keep R D) X.o (X.measurable_keep R D) X.mH X.mT X.mC X.mO hε

theorem measurable_uncut_root (X : CutEnv (Ω := Ω) (V := V) (E := E)) {ε : ℝ} (hε : 0<ε) :
    Measurable (fun ω => rootDiagonal (X.N ω) ε (X.o ω)) :=
  measurable_chosen_row _ X.o
    (fun v => resolvent_quadratic_measurable X.N X.mH X.mT X.mC hε (vertexDelta v)) X.mO

theorem physical_budget (X : CutEnv (Ω := Ω) (V := V) (E := E))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R D : ℕ) (hD : 0<D)
    (a : ℝ) (ha : 0≤a) (L A : ℝ) (hL : 0≤L) (hA : 0≤A)
    (hl : (∫⁻ ω,X.longCost R ω ∂μ) ≤ ENNReal.ofReal L)
    (hi : Integrable (fun ω => (X.degree R ω:ℝ)^2) μ)
    (hd : (∫ ω,(X.degree R ω:ℝ)^2 ∂μ)≤A)
    (hM : (∫⁻ ω,∑' j,X.degreeMass R D ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,X.degreeMass R D ω i (X.o ω) ∂μ) :
    (∫⁻ ω,∑' f : {f // ¬X.keep R D ω f},
        (if (X.N ω).head f.val=(X.N ω).tail f.val then 0 else
          ENNReal.ofReal (a*(X.N ω).conductance f.val)) *
          endpointShare ((X.N ω).head f.val) ((X.N ω).tail f.val) (X.o ω) ∂μ) ≤
      ENNReal.ofReal (a*(L+2*(A/(D:ℝ)))) :=
  actual_deleted_cost_moment_bound μ X.N (X.lo R) (X.inc R) (X.inc_exact R) X.o D hD a ha
    (X.lowBound R) (X.measurable_degree R) (X.measurable_long R) L A hL hA hl hi hd hM
end CutEnv

end MakWindow
