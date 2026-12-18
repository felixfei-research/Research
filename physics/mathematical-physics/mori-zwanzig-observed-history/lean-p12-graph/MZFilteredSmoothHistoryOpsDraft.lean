import MZFilteredWeightedGraphEnergyDraft
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open MeasureTheory Set Matrix
open scoped ENNReal BoundedContinuousFunction SchwartzMap
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

structure SmoothFilteredHistory (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H) (ρ : ℝ) (f : ℝ → E) where
  q : ℝ → H
  r : ℝ → E
  qSmooth : Differentiable ℝ q
  rCont : Continuous r
  zero : ∀ t≤0,q t=0 ∧ r t=0
  orth : ∀ t,J.toContinuousLinearMap.adjoint (q t)=0
  graph : ∀ t, InGeneratorGraph U (primitive (fun s => q s+J (r s)) t)
        (q t+J ((ρ:ℂ) • primitive r t-primitive f t))

theorem primitive_continuous_sub {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {v w : ℝ → A} (hv : Continuous v) (hw : Continuous w) (t : ℝ) :
    primitive (fun s => v s-w s) t=primitive v t-primitive w t := by
  exact intervalIntegral.integral_sub (hv.intervalIntegrable 0 t) (hw.intervalIntegrable 0 t)

def SmoothFilteredHistory.sub {U : ℝ → H →L[ℂ] H} {J : E →ₗᵢ[ℂ] H} {ρ : ℝ} {f g : ℝ → E}
    (x : SmoothFilteredHistory U J ρ f) (y : SmoothFilteredHistory U J ρ g)
    (hf : Continuous f) (hg : Continuous g) :
    SmoothFilteredHistory U J ρ (fun t => f t-g t) where
  q := fun t => x.q t-y.q t
  r := fun t => x.r t-y.r t
  qSmooth := x.qSmooth.sub y.qSmooth
  rCont := x.rCont.sub y.rCont
  zero := fun t ht => by simp [(x.zero t ht).1,(x.zero t ht).2,(y.zero t ht).1,(y.zero t ht).2]
  orth := fun t => by rw [map_sub,x.orth,y.orth,sub_zero]
  graph := fun t => by
    have h := (x.graph t).sub (y.graph t)
    unfold InGeneratorGraph at h ⊢
    have hx : (fun s => x.q s-y.q s+J (x.r s-y.r s))=
        (fun s => (x.q s+J (x.r s))-(y.q s+J (y.r s))) := by
      funext s
      rw [map_sub]
      abel
    rw [hx,primitive_continuous_sub (v:=fun s=>x.q s+J (x.r s)) (w:=fun s=>y.q s+J (y.r s)) (x.qSmooth.continuous.add (J.continuous.comp x.rCont))
      (y.qSmooth.continuous.add (J.continuous.comp y.rCont)),
      primitive_continuous_sub x.rCont y.rCont,primitive_continuous_sub hf hg]
    convert h using 1
    · ext s
      simp only [map_sub,Pi.sub_apply]
    · rw [smul_sub,show (ρ:ℂ) • primitive x.r t-(ρ:ℂ) • primitive y.r t-(primitive f t-primitive g t)
        = ((ρ:ℂ) • primitive x.r t-primitive f t)-((ρ:ℂ) • primitive y.r t-primitive g t) by abel,
        map_sub]
      abel

def smoothHistoryWeightedQ (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a ρ : ℝ) (ha : 0≤a) (hρ : 0<ρ)
    (g : ℝ → E) (hg : Continuous g) (hp : MemLp g 2 volume)
    (x : SmoothFilteredHistory U J ρ (unweight a g)) : ℝ →ᵇ H :=
  BoundedContinuousFunction.ofNormedAddCommGroup (unweight (-a) x.q)
    (((continuous_const.mul continuous_id).rexp).smul x.qSmooth.continuous)
    ((Real.sqrt ρ⁻¹)*‖hp.toLp g‖)
    (weighted_smooth_graph_q_bound U J hU hc hu h0 a ρ ha hρ x.q x.r g
      x.qSmooth x.rCont hg hp (fun t ht=>(x.zero t ht).1) x.orth x.graph)

theorem weighted_Q_difference_bound (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (a ρ : ℝ) (ha : 0≤a) (hρ : 0<ρ)
    (g k : ℝ → E) (hg : Continuous g) (hk : Continuous k)
    (hp : MemLp g 2 volume) (hp' : MemLp k 2 volume)
    (x : SmoothFilteredHistory U J ρ (unweight a g))
    (y : SmoothFilteredHistory U J ρ (unweight a k)) :
    ‖smoothHistoryWeightedQ U J hU hc hu h0 a ρ ha hρ g hg hp x -
      smoothHistoryWeightedQ U J hU hc hu h0 a ρ ha hρ k hk hp' y‖ ≤
      Real.sqrt ρ⁻¹*‖hp.toLp g-hp'.toLp k‖ := by
  have he : (fun s => unweight a g s-unweight a k s) = unweight a (g-k) := by
    funext t
    change _ = Real.exp (a*t) • (g t-k t)
    rw [smul_sub]
    rfl
  let w := x.sub y (((continuous_const.mul continuous_id).rexp).smul hg)
      (((continuous_const.mul continuous_id).rexp).smul hk)
  let v : SmoothFilteredHistory U J ρ (unweight a (g-k)) :=
    { q := w.q, r := w.r, qSmooth := w.qSmooth, rCont := w.rCont, zero := w.zero,
      orth := w.orth, graph := fun t => by rw [← he]; exact w.graph t }
  have hv (t : ℝ) : v.q t=x.q t-y.q t := rfl
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  change ‖unweight (-a) x.q t-unweight (-a) y.q t‖≤_
  rw [show unweight (-a) x.q t-unweight (-a) y.q t=unweight (-a) v.q t by
    change Real.exp (-a*t) • x.q t-Real.exp (-a*t) • y.q t=Real.exp (-a*t) • v.q t
    rw [hv,smul_sub]]
  rw [← MemLp.toLp_sub hp hp']
  exact weighted_smooth_graph_q_bound U J hU hc hu h0 a ρ ha hρ v.q v.r (g-k)
    v.qSmooth v.rCont (hg.sub hk) (hp.sub hp') (fun t ht=>(v.zero t ht).1) v.orth v.graph t

#print axioms weighted_Q_difference_bound
end MZResidue
