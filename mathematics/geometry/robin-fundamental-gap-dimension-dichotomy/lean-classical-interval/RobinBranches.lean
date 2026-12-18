import RobinRoots
import Mathlib.Analysis.Calculus.Deriv.Inverse

open Real Set Filter Function
open scoped Topology
noncomputable section
namespace RobinInterval

def evenRoot (η : ℝ) : ℝ :=
  if h : 0<η then (evenRoot_exists h).exists.choose else 0

def oddRoot (η : ℝ) : ℝ :=
  if h : 0<η then (oddRoot_exists h).exists.choose else π/2

theorem evenRoot_pos_spec {η : ℝ} (h : 0<η) :
    evenRoot η ∈ Ioo 0 (π/2) ∧ evenCurve (evenRoot η)=η := by
  rw [evenRoot,dif_pos h]; exact (evenRoot_exists h).exists.choose_spec

theorem oddRoot_pos_spec {η : ℝ} (h : 0<η) :
    oddRoot η ∈ Ioo (π/2) π ∧ oddCurve (oddRoot η)=η := by
  rw [oddRoot,dif_pos h]; exact (oddRoot_exists h).exists.choose_spec

theorem evenRoot_zero : evenRoot 0 = 0 := by simp [evenRoot]
theorem oddRoot_zero : oddRoot 0 = π/2 := by simp [oddRoot]
theorem evenCurve_zero : evenCurve 0 = 0 := by simp [evenCurve]
theorem oddCurve_half_pi : oddCurve (π/2) = 0 := by simp [oddCurve]

theorem branch_continuousAt {f g : ℝ → ℝ} {a b η : ℝ} (hη : 0<η)
    (hf : StrictMonoOn f (Ico a b))
    (hg : ∀ x>0, g x∈Ioo a b ∧ f (g x)=x) : ContinuousAt g η := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨hI,hE⟩ := hg η hη
  let d := min (ε/2) (min ((g η-a)/2) ((b-g η)/2))
  have hd : 0<d := lt_min (by linarith) (lt_min (by linarith [hI.1]) (by linarith [hI.2]))
  have hde : d≤ε/2 := min_le_left _ _
  have hdA : d≤(g η-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdB : d≤(b-g η)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have gx : g η ∈ Ico a b := ⟨hI.1.le,hI.2⟩
  have hL : g η-d ∈ Ico a b := ⟨by linarith [hI.1],by linarith [hI.2]⟩
  have hR : g η+d ∈ Ico a b := ⟨by linarith [hI.1],by linarith [hI.2]⟩
  have hFL : f (g η-d)<η := (hf hL gx (by linarith : g η-d<g η)).trans_eq hE
  have hFR : η<f (g η+d) := hE.symm.trans_lt (hf gx hR (by linarith : g η<g η+d))
  let δ := min (η/2) (min (η-f (g η-d)) (f (g η+d)-η))
  have hδ : 0<δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  refine ⟨δ,hδ,fun x hx => ?_⟩
  simp only [Real.dist_eq,abs_lt] at hx ⊢
  have hδη : δ≤η/2 := min_le_left _ _
  have hδL : δ≤η-f (g η-d) := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ≤f (g η+d)-η := (min_le_right _ _).trans (min_le_right _ _)
  have hpx : 0<x := by linarith [hx.1]
  obtain ⟨hIx,hEx⟩ := hg x hpx
  have gx' : g x ∈ Ico a b := ⟨hIx.1.le,hIx.2⟩
  have L : g η-d<g x := by
    by_contra! h
    have hh := hf.monotoneOn gx' hL h
    rw [hEx] at hh
    linarith [hx.1]
  have R : g x<g η+d := by
    by_contra! h
    have hh := hf.monotoneOn hR gx' h
    rw [hEx] at hh
    linarith [hx.2]
  constructor <;> linarith

theorem branch_continuousAt_zero {f g : ℝ → ℝ} {a b : ℝ} (hab : a<b)
    (hf : StrictMonoOn f (Ico a b)) (hf0 : f a=0)
    (hg : ∀ x>0, g x∈Ioo a b ∧ f (g x)=x) (g0 : ∀ x≤0, g x=a) :
    ContinuousAt g 0 := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let d := min (ε/2) ((b-a)/2)
  have hd : 0<d := lt_min (by linarith) (by linarith)
  have hde : d≤ε/2 := min_le_left _ _
  have hdb : d≤(b-a)/2 := min_le_right _ _
  have hA : a∈ Ico a b := ⟨le_rfl,hab⟩
  have hB : a+d ∈ Ico a b := ⟨by linarith,by linarith⟩
  have hfB : 0<f (a+d) := hf0 ▸ hf hA hB (by linarith : a<a+d)
  refine ⟨f (a+d),hfB,fun x hx => ?_⟩
  rw [g0 0 le_rfl]
  by_cases hh : 0<x
  · obtain ⟨hgx,he⟩ := hg x hh
    have hL : g x < a+d := by
      by_contra! H
      have h := hf.monotoneOn hB ⟨hgx.1.le,hgx.2⟩ H
      rw [he] at h
      rw [Real.dist_eq,sub_zero,abs_of_pos hh] at hx
      exact (not_lt_of_ge h) hx
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hgx.1)]
    linarith
  · rw [g0 x (le_of_not_gt hh),dist_self]
    exact hε

theorem evenRoot_continuousAt (η : ℝ) (h : 0<η) : ContinuousAt evenRoot η :=
  branch_continuousAt h evenCurve_strictMono (fun _ hx => evenRoot_pos_spec hx)

theorem oddRoot_continuousAt (η : ℝ) (h : 0<η) : ContinuousAt oddRoot η :=
  branch_continuousAt h oddCurve_strictMono (fun _ hx => oddRoot_pos_spec hx)

theorem evenRoot_continuousAt_zero : ContinuousAt evenRoot 0 :=
  branch_continuousAt_zero (by positivity) evenCurve_strictMono evenCurve_zero
    (fun _ hx => evenRoot_pos_spec hx) (fun x hx => dif_neg (not_lt_of_ge hx))

theorem oddRoot_continuousAt_zero : ContinuousAt oddRoot 0 :=
  branch_continuousAt_zero (by linarith [Real.pi_pos]) oddCurve_strictMono oddCurve_half_pi
    (fun _ hx => oddRoot_pos_spec hx) (fun x hx => dif_neg (not_lt_of_ge hx))

#print axioms evenRoot_continuousAt_zero
#print axioms oddRoot_continuousAt_zero
end RobinInterval
