import CompactTreeRayKnight
import CompactTreeCoverBridge
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Set Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace CompactTreeLocalTimes
set_option maxHeartbeats 1000000

def hitAfter {X : Type*} (path : ℝ→X) (s : ℝ) (target : X) : ℝ :=
  sInf {t | s≤t ∧ path t=target}

def skeletonCoverTime {X : Type*} (path : ℝ→X) (S : Set X) : ℝ :=
  sInf {t | 0≤t ∧ S⊆path '' Icc 0 t}

def shiftedHitAfter {X : Type*} (path : ℝ→X) (s : ℝ) (shift : X→X) : ℝ :=
  hitAfter path s (shift (path s))

theorem hitAfter_strict_of_displacement {X : Type*} [MetricSpace X]
    (path : ℝ→X) (hp : Continuous path) (s : ℝ) (target : X)
    (hne : path s≠target) (hHit : ∃ t≥s,path t=target) :
    s<hitAfter path s target := by
  let U := path ⁻¹' ({target}ᶜ)
  have hU : IsOpen U := hp.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hsU : s∈U := hne
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU s hsU
  have hl : s+δ≤hitAfter path s target := by
    apply le_csInf hHit
    rintro t ⟨ht,htarget⟩
    by_contra! h
    have hh : t∈Metric.ball s δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)]
      linarith
    exact hball hh htarget
  linarith

/-- Cover/positivity with the original first-hit definitions, conditional on the
cited compact-tree Ray--Knight and shifted-hit approximation inputs. -/
theorem actual_cover_equals_positive_time {Ω X Driver E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Driver] [MeasurableSpace E]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X)
    (path : Ω→ℝ→X) (L : Ω→ℝ→X→ℝ)
    (occupies : ∀ᵐ ω ∂P,OccupationData μ (path ω) (L ω))
    (inverseRootTime : ℕ→Ω→ℝ)
    (hInv : ∀ᵐ ω ∂P,∀ n,0 ≤ inverseRootTime n ω)
    (hLm : ∀ n x,Measurable (fun ω=>L ω (inverseRootTime n ω) x))
    (G G' : Ω→X→ℝ)
    (hGc : ∀ x,Measurable (fun ω=>G ω x))
    (hGc' : ∀ x,Measurable (fun ω=>G' ω x))
    (tail tail' : ℕ→ℝ≥0∞) (hTail : (∑' n,(tail n + tail' n)) < ⊤)
    (tails : ∀ n : ℕ, P {ω | ∃ x, Real.sqrt n/4 < |G ω x|} ≤ tail n)
    (tails' : ∀ n : ℕ, P {ω | ∃ x, Real.sqrt n/4 < |G' ω x|} ≤ tail' n)
    (rayKnight : ∀ n (d : ℕ→X), Measure.map (fun ω j=> L ω (inverseRootTime n ω) (d j)+(G' ω (d j))^2/2) P =
      Measure.map (fun ω j=> ((G ω (d j))+Real.sqrt (2*(n:ℝ)))^2/2) P)
    (skeleton : ℕ→Set X) (ι : ℕ→Type*) (graft : ∀ n,ι n→GraftInTree X (skeleton n))
    (graftDisjoint : ∀ n,(univ : Set (ι n)).PairwiseDisjoint (fun i=>(graft n i).inside))
    (graftNonempty : ∀ n i,(graft n i).inside.Nonempty)
    (insideCover : ∀ n x,x∉skeleton n→∃ i,x∈(graft n i).inside)
    (shift : ℕ→X→X)
    (hGeom : ∀ᵐ ω ∂P,∀ k, let s := coverTime (path ω)
      path ω s≠shift k (path ω s) ∧ ∃ t≥s, path ω t=shift k (path ω s))
    (hShiftNonneg : ∀ᵐ ω ∂P,∀ k n,
      0≤shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k))
    (hLocalPos : ∀ k n,∀ᵐ ω ∂P,∀ x∈skeleton n,
      0<L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k)) x)
    (desc : ∀ k n i,GraftFieldDescription (Driver:=Driver) (E:=E) (graft n i) P
      (fun ω=>L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k))))
    (skeleton_approx : ∀ k,TendstoInMeasure P
      (fun n ω=>shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k)) atTop
      (fun ω=>shiftedHitAfter (path ω) (coverTime (path ω)) (shift k)))
    (shift_approx : ∀ᵐ ω ∂P,Tendsto (fun k=>shiftedHitAfter (path ω) (coverTime (path ω)) (shift k))
      atTop (𝓝 (coverTime (path ω)))) :
    ∀ᵐ ω ∂P,
      coverTime (path ω)=positiveTime (L ω) ∧ (∃ t,PositiveAt (L ω) t) ∧
        (∃ t,CoveredBy (path ω) t) := by
  have hGrow := ray_knight_uniform_growth P (fun n ω=>L ω (inverseRootTime n ω)) G G'
    hLm hGc hGc' ((occupies.and hInv).mono fun ω hω n=>
      hω.1.local_continuous _ (hω.2 n)) tail tail' hTail tails tails' rayKnight
  have hD (k n : ℕ) : ∀ᵐ ω ∂P,
    (∀ x,0<L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k)) x) ∨
    HasZeroBall (L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k))) := by
    haveI : Countable (ι n) := Set.countable_univ_iff.mp
      ((graftDisjoint n).countable_of_isOpen
        (fun i _=>(graft n i).open_inside) (fun i _=>graftNonempty n i))
    exact a_s_skeleton_dichotomy P
      (fun ω=>L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k)))
      (skeleton n) (graft n) (insideCover n) (hLocalPos k n) (desc k n)
  have hDD : ∀ᵐ ω ∂P,∀ k n,
    (∀ x,0<L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k)) x) ∨
    HasZeroBall (L ω (shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton n)) (shift k))) :=
      ae_all_iff.mpr fun k=>ae_all_iff.mpr (hD k)
  choose ns hnmono hns using fun k=>(skeleton_approx k).exists_seq_tendsto_ae
  filter_upwards [hGrow,hInv,occupies,hDD,hGeom,hShiftNonneg,ae_all_iff.mpr hns,shift_approx]
    with ω hGrowω hInvω hOcc hDω hGeomω hNonneg hApprox hLim
  have hF : ∃ t,PositiveAt (L ω) t := by
    obtain ⟨n,hpos,hn⟩ := (hGrowω.and (eventually_ge_atTop (1:ℕ))).exists
    refine ⟨inverseRootTime n ω,hInvω n,fun x=>?_⟩
    apply lt_of_lt_of_le _ (hpos x)
    have hnR : (1:ℝ)≤n := by exact_mod_cast hn
    positivity
  have hStrict (k : ℕ) : coverTime (path ω)<shiftedHitAfter (path ω) (coverTime (path ω)) (shift k) :=
    hitAfter_strict_of_displacement _ hOcc.path_continuous _ _ (hGeomω k).1 (hGeomω k).2
  exact ⟨cover_time_from_shifted_dichotomy μ (path ω) (L ω) hOcc hF
    (fun k n=>shiftedHitAfter (path ω) (skeletonCoverTime (path ω) (skeleton (ns k n))) (shift k))
    (fun k=>shiftedHitAfter (path ω) (coverTime (path ω)) (shift k))
    (fun k n=>⟨hNonneg k (ns k n),hDω k (ns k n)⟩) hApprox hStrict hLim,hF,by
      obtain ⟨t,ht⟩ := hF
      exact ⟨t,covered_of_positive μ (path ω) (L ω) hOcc ht⟩⟩

#print axioms actual_cover_equals_positive_time
end CompactTreeLocalTimes
