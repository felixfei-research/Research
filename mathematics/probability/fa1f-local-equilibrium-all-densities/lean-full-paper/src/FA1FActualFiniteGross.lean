import FA1FActualFiniteSpectral
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace FA1FLine
attribute [local instance] Classical.propDecidable

theorem actual_finite_gross_positive {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {q α : ℝ} (hq : 0<q) (hQ : q<1) (hα : 0<α)
    (S : (V→Bool)→Prop) (G : V→(V→Bool)→Prop) (U : ProposalRule V (V→Bool))
    (hS : ∃ x,S x)
    (hb : ∀ i x,conditionedBernWeight q S x*allowedFlipRate q S G i x =
      conditionedBernWeight q S (toggle i x)*allowedFlipRate q S G i (toggle i x))
    (HG : ∀ g x,proposalGeneratorMap q U g x=
      ∑ i,allowedFlipRate q S G i x*(g (toggle i x)-g x))
    (hLS : ∀ f,finEntropy (conditionedBernWeight q S) (fun x=>f x^2)≤α*gatedDirichlet q S G f)
    (f : (V→Bool)→ℝ) {c : ℝ} (hc : 0<c) (hf : ∀ x,c≤f x) (t : ℝ) (ht : 0≤t) :
    (∑ x,conditionedBernWeight q S x*(proposalP q t U f x)^(grossExponent α t)) ≤
      (∑ x,conditionedBernWeight q S x*f x^2)^(grossExponent α t/2) := by
  let π := conditionedBernWeight q S
  let r := allowedFlipRate q S G
  let e (i : V) (x : V→Bool) := π x*r i x
  let h (t : ℝ) := proposalP q t U f
  let dh (t : ℝ) := proposalGeneratorMap q U (h t)
  let p := grossExponent α
  let v (t : ℝ) (x : V→Bool) := h t x^(p t/2)
  let energy (t : ℝ) := gatedDirichlet q S G (v t)
  have hπ : ∀ x,0≤π x := conditioned_nonnegative hq.le hQ.le S
  have Hπ := conditionedBernWeight_normalized hq hQ S hS
  have he (i : V) (x : V→Bool) : 0≤e i x := by
    apply mul_nonneg (hπ x)
    unfold r allowedFlipRate;split
    · exact spinWeight_nonneg hq.le hQ.le _
    · norm_num
  have hpos (s : ℝ) (hs : 0≤s) (x : V→Bool) : 0<h s x :=
    hc.trans_le (proposalP_lower_bound hq.le hQ.le hs U f hf x)
  have vp (s : ℝ) (hs : 0≤s) (x : V→Bool) : v s x^2=h s x^(p s) := by
    dsimp [v];rw [←Real.rpow_two,←Real.rpow_mul (hpos s hs x).le];congr 1;ring
  have HEnt (s : ℝ) (hs : 0≤s) :
      (∑ x,π x*((h s x)^(p s)*Real.log ((h s x)^(p s)))) -
        grossMoment π h p s*Real.log (grossMoment π h p s)≤α*energy s := by
    have K := hLS (v s)
    change weightedEntropy π (fun x=>v s x^2)≤α*energy s at K
    simp_rw [vp s hs] at K
    exact K
  have HD (s : ℝ) (hs : 0≤s) :
      grossEnergyMoment π h p s (dh s) ≤ -(4*(p s-1)/(p s)^2)*energy s := by
    have K := proposal_weighted_ibp q U π r (fun i x=>(hb i x).symm) HG
      (fun x=>h s x^(p s-1)) (h s)
    have L := reversibleBilinear_power_bound e toggle he (h s) (fun x=>(hpos s hs x).le)
      (grossExponent_ge_two hα hs)
    change (4*(p s-1)/(p s)^2)*reversibleBilinear e toggle (v s) (v s) ≤
      reversibleBilinear e toggle (fun x=>h s x^(p s-1)) (h s) at L
    rw [show reversibleBilinear e toggle (v s) (v s)=energy s from gated_bilinear_diag q S G (v s)] at L
    have K' : grossEnergyMoment π h p s (dh s)=
      -reversibleBilinear e toggle (fun x=>h s x^(p s-1)) (h s) := K
    rw [K']; linarith
  have B := gross_positive_flow_bound π h dh energy hα hπ Hπ hpos
    (fun s _ x=>proposalP_state_hasDerivAt q U f x s) HEnt HD t ht
  have E0 : grossMoment π h p 0=∑ x,π x*f x^2 := by
    simp [grossMoment,h,p,grossExponent,proposalP_zero_apply,Real.rpow_two]
    <;> norm_num [Real.rpow_two]
  rw [E0] at B
  exact B

theorem actual_finite_gross_signed {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {q α : ℝ} (hq : 0<q) (hQ : q<1) (hα : 0<α)
    (S : (V→Bool)→Prop) (G : V→(V→Bool)→Prop) (U : ProposalRule V (V→Bool))
    (hS : ∃ x,S x)
    (hb : ∀ i x,conditionedBernWeight q S x*allowedFlipRate q S G i x =
      conditionedBernWeight q S (toggle i x)*allowedFlipRate q S G i (toggle i x))
    (HG : ∀ g x,proposalGeneratorMap q U g x=
      ∑ i,allowedFlipRate q S G i x*(g (toggle i x)-g x))
    (hLS : ∀ f,finEntropy (conditionedBernWeight q S) (fun x=>f x^2)≤α*gatedDirichlet q S G f)
    (t : ℝ) (ht : 0≤t) (f : (V→Bool)→ℝ) :
    finAbsMoment (conditionedBernWeight q S) (1+Real.exp (4*t/α)) (proposalP q t U f) ≤
      (finAbsMoment (conditionedBernWeight q S) 2 f)^((1+Real.exp (4*t/α))/2) := by
  let π := conditionedBernWeight q S
  let p := grossExponent α t
  have hp : 0≤p := le_trans (by norm_num) (grossExponent_ge_two hα ht)
  let fε (ε : ℝ) (x : V→Bool) := |f x|+ε
  let R (ε : ℝ) := (∑ x,π x*(fε ε x)^2)^(p/2)
  let L := finAbsMoment π p (proposalP q t U f)
  have K (ε : ℝ) (hε : 0<ε) : L≤R ε := by
    have H := actual_finite_gross_positive hq hQ hα S G U hS hb HG hLS (fε ε) hε
      (fun x=>by dsimp [fε];linarith [abs_nonneg (f x)]) t ht
    refine le_trans ?_ H
    unfold L finAbsMoment finMean
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (conditioned_nonnegative hq.le hQ.le S x)
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp
    exact (proposalP_abs_le hq.le hQ.le ht U f x).trans
      (proposalP_mono hq.le hQ.le ht U (fun x=>|f x|) (fε ε) (fun x=>by dsimp [fε];linarith) x)
  have HC : Continuous R := by
    unfold R
    exact (Real.continuous_rpow_const (by positivity : 0≤p/2)).comp
      (continuous_finset_sum _ (fun x _=>by unfold fε;fun_prop))
  have T : L≤R 0 := by
    haveI : NeBot (nhdsWithin (0:ℝ) (Ioi 0)) := by infer_instance
    exact ge_of_tendsto (x:=nhdsWithin (0:ℝ) (Ioi 0)) (f:=R) (HC.continuousAt.continuousWithinAt) (eventually_nhdsWithin_iff.mpr
      (Eventually.of_forall fun ε hε=>K ε hε))
  simpa [L,R,fε,p,grossExponent,π,finAbsMoment_two_eq,weightedMean,sq_abs] using T

theorem namedFiniteSpectralGross_proved : NamedFiniteSpectralGross := by
  intro V inst nonempty dec q hq hQ S G U hS hpres hb HG γ α hγ hα hP hLS
  constructor
  · intro t ht f
    exact actual_finite_spectral_decay hq hQ hγ S G U hS hb HG hP t ht f
  · intro t ht f
    exact actual_finite_gross_signed hq hQ hα S G U hS hb HG hLS t ht f

#print axioms actual_finite_gross_positive
#print axioms actual_finite_gross_signed
#print axioms namedFiniteSpectralGross_proved
end FA1FLine
