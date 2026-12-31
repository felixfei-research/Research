import VBPositiveReach
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCollapse

theorem vb_shifted_lift_zero (a b : SmoothLift) : ∃ b' : SmoothLift,
    circleEndpoint b'=circleEndpoint b ∧ smoothBaseDistance (1/2) a b'=0 := by
  let D (x : ℝ) := b.f x-a.f x
  have hDp : Periodic D turn := by
    intro x
    unfold D
    rw [a.equivariant,b.equivariant]
    ring
  obtain ⟨C,hC,hB⟩ := vb_periodic_bound (b.smooth.continuous.sub a.smooth.continuous) hDp
  have hturn : 0<turn := by unfold turn; positivity
  obtain ⟨n,hn⟩ := exists_int_gt (C/turn)
  have hn' := (div_lt_iff₀ hturn).mp hn
  let b' := (vbRotation ((n:ℝ)*turn)).rightComp b
  have hshift (x : ℝ) : b'.f x=b.f x+(n:ℝ)*turn := rfl
  let g := b'.rightComp (VirasoroCritical.SmoothLift.inverse a)
  have hg : ∀ x,0<vbDisp g x := by
    intro x
    change 0<b'.f (a.inv x)-x
    rw [hshift]
    have H := (neg_abs_le (D (a.inv x))).trans' (neg_le_neg (hB (a.inv x)))
    dsimp [D] at H
    have hh := a.rightInv x
    linarith only [H,hn',hh]
  have hz := vb_right_zero (1/2) g a (vb_positive_reach g hg)
  have hcomp : g.rightComp a=b' := by
    apply SmoothLift.ext_f
    funext x
    change b'.f (a.inv (a.f x))=b'.f x
    rw [a.leftInv]
  rw [hcomp] at hz
  refine ⟨b',?_,hz⟩
  apply Quotient.sound
  refine ⟨n,fun x=>?_⟩
  rw [hshift,zsmul_eq_mul]

theorem vb_all_base_critical (φ ψ : CircleEndpoint) : smoothCycleBaseDistance (1/2) φ ψ=0 := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep φ
  obtain ⟨b,rfl⟩ := Quotient.exists_rep ψ
  obtain ⟨b',hb,hz⟩ := vb_shifted_lift_zero a b
  apply le_antisymm _ bot_le
  unfold smoothCycleBaseDistance
  have ha := iInf_le (fun aa : {a' : SmoothLift // circleEndpoint a'=circleEndpoint a} => ⨅ bb : {b' : SmoothLift // circleEndpoint b'=circleEndpoint b}, smoothBaseDistance (1/2) aa.val bb.val) ⟨a,rfl⟩
  have hbb := iInf_le (fun bb : {b' : SmoothLift // circleEndpoint b'=circleEndpoint b}=>smoothBaseDistance (1/2) a bb.val) ⟨b',hb⟩
  exact (ha.trans hbb).trans_eq hz

theorem vb_leg_length_mono (p : BaseLeg) {s t : ℝ} (hst : s≤t) :
    p.length s≤p.length t := by
  unfold BaseLeg.length
  apply lintegral_mono
  intro r
  unfold BaseLeg.baseSpeed
  have H := vb_norm_mono hst (p.euler r)
  by_cases ht : normSq t (p.euler r)=⊤
  · simp [ht]
  · have hs : normSq s (p.euler r)≠⊤ := ne_top_of_le_ne_top ht H
    simp only [ht,hs,if_false]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (ENNReal.toReal_mono ht H))

theorem vb_path_length_mono {a b : SmoothLift} (p : BasePath a b) {s t : ℝ} (hst : s≤t) :
    p.length s≤p.length t := by
  induction p with
  | nil=>rfl
  | step l p ih=>exact add_le_add (vb_leg_length_mono l hst) ih

theorem vb_all_base_low (φ ψ : CircleEndpoint) {s : ℝ} (hs : s≤1/2) :
    smoothCycleBaseDistance s φ ψ=0 := by
  apply le_antisymm _ bot_le
  change smoothCycleBaseDistance s φ ψ≤0
  rw [←vb_all_base_critical φ ψ]
  unfold smoothCycleBaseDistance smoothBaseDistance
  exact iInf_mono (fun a=>iInf_mono (fun b=>iInf_mono (fun p=>vb_path_length_mono p.val hs)))

#print axioms vb_all_base_critical
#print axioms vb_all_base_low
end VirasoroFull
