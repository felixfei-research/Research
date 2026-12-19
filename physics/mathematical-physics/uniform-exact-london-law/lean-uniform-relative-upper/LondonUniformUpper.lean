import LondonLocalModel
import LondonCrossModel
import LondonDisjointAntisymmetry
open MeasureTheory Set Filter Finset Metric
open scoped BigOperators Topology InnerProductSpace
namespace LondonUniform
noncomputable section

variable {I : Type*} [LinearOrder I]
abbrev GroupKey := ℤ × (Fin 3→ℤ)

structure RawUpperTrial
    (F : Finset I) (x : I→E3) (G : I→GroupKey) (R C ε J L K c A : ℝ)
    (s : I→ℝ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (E : V→ℝ) (Good : V→Prop)
    (H : (Finset I)→Type*) [∀ B,NormedAddCommGroup (H B)] [∀ B,InnerProductSpace ℝ (H B)]
    (X : (Finset I)→Type*) [∀ B,MeasurableSpace (X B)] where
  model : ∀ k : GroupKey, let B := F.filter (fun i=>G i=k)
    RawLocalModel B x R C (ε/16) (ε/16) (ε/16) J (H B) (X B)
  site : ∀ i,RawSiteMarginal F x G i L
  direction : I×I→E3
  directionEq : ∀ e∈(edges F).filter (fun e=>G e.1≠G e.2),
    dist (x e.1) (x e.2) • direction e=x e.2-x e.1
  taylor : ∀ e∈(edges F).filter (fun e=>G e.1≠G e.2),RawTaylorPair
    (site e.1).signed (site e.2).signed (dist (x e.1) (x e.2)) (direction e) K
  atomicEnergy : I→ℝ
  cutoffEstimate : ∀ i∈F,atomicEnergy i+1/2≤A*Real.exp (-c*s i)
  orbit : Finset ℕ
  orbitNonempty : orbit.Nonempty
  copy : ℕ→V
  sign : ℕ→ℝ
  signSq : ∀ p∈orbit,(sign p)^2=1
  copyNorm : ∀ p∈orbit,‖copy p‖=1
  disjointNorm : ∀ p∈orbit,∀ r∈orbit,p≠r → ⟪copy p,copy r⟫_ℝ=0
  fullForm : Form V
  disjointLocalForm : ∀ p∈orbit,∀ r∈orbit,p≠r → fullForm (copy p) (copy r)=0
  copyTensorEnergy : ∀ p∈orbit, fullForm (copy p) (copy p) =
    (∑ k∈F.image G,(model k).trialEnergy) + (∑ i∈F,atomicEnergy i) +
    (∑ e∈(edges F).filter (fun e=>G e.1≠G e.2),
        crossIntegral (site e.1).signed (site e.2).signed (x e.2-x e.1))
  sectorMembership : Good ((Real.sqrt (orbit.card:ℝ))⁻¹ • (∑ p∈orbit,sign p • copy p))
  energyIsForm : ∀ v, Good v → E v = fullForm v v

variable {F : Finset I} {x : I→E3} {G : I→GroupKey} {R C ε J L K c A : ℝ}
    {s : I→ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {E : V→ℝ} {Good : V→Prop}
    {H : (Finset I)→Type*} [∀ B,NormedAddCommGroup (H B)] [∀ B,InnerProductSpace ℝ (H B)]
    {X : (Finset I)→Type*} [∀ B,MeasurableSpace (X B)]

def RawUpperTrial.state (m : RawUpperTrial F x G R C ε J L K c A s V E Good H X) : V :=
  (Real.sqrt (m.orbit.card:ℝ))⁻¹ • (∑ p∈m.orbit,m.sign p • m.copy p)

theorem RawUpperTrial.sectorState (m : RawUpperTrial F x G R C ε J L K c A s V E Good H X) :
    Good m.state := m.sectorMembership

theorem RawUpperTrial.exact_sector_trial (m : RawUpperTrial F x G R C ε J L K c A s V E Good H X) :
    ‖m.state‖=1 ∧ E m.state =
    (∑ k∈F.image G,(m.model k).trialEnergy) + (∑ i∈F,m.atomicEnergy i) +
    (∑ e∈(edges F).filter (fun e=>G e.1≠G e.2),
        crossIntegral (m.site e.1).signed (m.site e.2).signed (x e.2-x e.1)) := by
  rw [m.energyIsForm _ m.sectorState]
  exact signed_disjoint_orbit_preserves_norm_and_energy m.orbit m.orbitNonempty m.copy m.sign
    m.fullForm _ m.signSq m.copyNorm m.disjointNorm m.disjointLocalForm m.copyTensorEnergy

/-- Uniform relative upper inequality from local physical readouts. The
provider consists of raw pair data, Newton cross model, and a single-copy tensor energy
readout with continuum disjoint-support locality and sector admissibility, not a local or global upper estimate. -/
theorem uniform_relative_london_upper
    (H : (Finset I)→Type*) [∀ B,NormedAddCommGroup (H B)] [∀ B,InnerProductSpace ℝ (H B)]
    (X : (Finset I)→Type*) [∀ B,MeasurableSpace (X B)]
    (V Spin : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E : Finset I→(I→E3)→Spin→V→ℝ) (Good : Finset I→(I→E3)→Spin→V→Prop)
    (Allowed : Finset I→Spin→Prop)
    (groundEnergy : Finset I→(I→E3)→Spin→ℝ)
    (trialPrinciple : ∀ F x spin v,Good F x spin v → groundEnergy F x spin≤E F x spin v)
    (C : ℝ) (hC : 0≤C)
    (provide : ∀ (ε M : ℝ),0<ε → 0≤M →
      ∃ Rb J L K c A : ℝ, 0<Rb ∧ 0≤J ∧ 0≤L ∧ 0≤K ∧ 0<c ∧ 0≤A ∧
        ∀ (F : Finset I) (x : I→E3) (G : I→GroupKey) (R : ℝ) (s : I→ℝ),
        Rb≤R → 2≤F.card →
        (∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j)) →
        (∀ k,((F.filter (fun i=>G i=k)).card:ℝ)≤M) →
        (∀ i,0<s i) → (∀ i∈F,R≤s i) →
        (∀ i∈F,∀ j∈F,i≠j → s i≤dist (x i) (x j)) →
        ∀ spin, Allowed F spin →
          Nonempty (RawUpperTrial F x G R C ε J L K c A s V (E F x spin) (Good F x spin) H X)) :
    ∀ ε>0,∃ R₀>0,∀ (F : Finset I) (x : I→E3) (R : ℝ), R₀≤R → 2≤F.card →
      (∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j)) →
      ∀ spin, Allowed F spin →
        groundEnergy F x spin+(F.card:ℝ)/2 ≤ -(C-ε)*W6 F x := by
  intro ε hε
  let δ := ε/(4*(1+C))
  have hδ : 0<δ := by unfold δ; positivity
  have hδ' : C*δ≤ε/4 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M,hM⟩ := bounded_grouping_retains_actual_W6 (I:=I) δ hδ
  let M' := max M 0
  have hm : 0≤M' := le_max_right .. 
  obtain ⟨Rb,J,L,K,c,A,hRb,hJ,hL,hK,hc,hA,hProvide⟩ := provide ε M' hε hm
  obtain ⟨Re,hRe,hExp⟩ := atomic_cutoff_error_is_relative c A (ε/4) hc hA (by positivity) (I:=I)
  let D := 5*M'^2*J+C*J*M'^2+K*L^2*125000
  have hD : 0≤D := by unfold D; positivity
  let S : ℝ := max 1 (4*D/ε)
  let R₀ := max (max Re Rb) S
  have hS1 : 1≤S := le_max_left .. 
  have hS : 0<S := zero_lt_one.trans_le hS1
  refine ⟨R₀,hS.trans_le (le_max_right ..),?_⟩
  intro F x R hR₀ hN hSep spin hSpin
  have hSR := (le_max_right (max Re Rb) S).trans hR₀
  have hR1 := hS1.trans hSR
  have hR : 0<R := hS.trans_le hSR
  obtain ⟨G,hG,hRetain⟩ := hM F x R hR hN hSep
  have hM' k : ((F.filter (fun i=>G i=k)).card:ℝ)≤M' := (hG k).trans (le_max_left ..)
  obtain ⟨s,hs,hsR,hNear,hsSum⟩ := nearest_site_distances F x R hR hN hSep
  obtain ⟨m⟩ := hProvide F x G R s (((le_max_right Re Rb).trans (le_max_left _ _)).trans hR₀)
    hN hSep hM' hs hsR hNear spin hSpin
  let B k := F.filter (fun i=>G i=k)
  let η := ε/4+(5*M'^2*J+C*J*M'^2)/R
  let ζ := ε/4+(K*L^2*125000)/R
  have hη : 0≤η := by unfold η; positivity
  have hR6 : R≤R^6 := by
    calc
      R = R^1 := (pow_one _).symm
      _ ≤ R^6 := pow_le_pow_right₀ hR1 (by decide)
  have hR11 : R≤R^11 := by
    calc
      R = R^1 := (pow_one _).symm
      _ ≤ R^11 := pow_le_pow_right₀ hR1 (by decide)
  have hLoc k (hk : k∈F.image G) : (m.model k).trialEnergy ≤ -(C-η)*W6 (B k) x := by
    have hSep' : ∀ i∈B k,∀ j∈B k,i≠j → R≤dist (x i) (x j) :=
      fun i hi j hj hne => hSep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hne
    let Q : ℝ := ((edges (B k)).image pairLabel).card
    have hQ : Q≤M'^2 := by
      have hcard : ((edges (B k)).image pairLabel).card ≤ (B k).card^2 :=
        card_image_le.trans ((card_le_card (filter_subset (fun e : I×I=>e.1<e.2) ((B k).product (B k)))).trans_eq
          (by change ((B k) ×ˢ (B k)).card = _; rw [card_product,pow_two]))
      have hcast : (((edges (B k)).image pairLabel).card:ℝ)≤((B k).card:ℝ)^2 := by
        exact_mod_cast hcard
      exact hcast.trans
        (pow_le_pow_left₀ (by positivity) (hM' k) _)
    have hUpper := (local_model_trial_upper (m.model k) hR hSep' hC
      (by positivity) (by positivity) (by positivity) hJ).2
    have hOne : 5*Q*J/R ≤ 5*M'^2*J/R := by
      gcongr
    have hTwo : C*J*Q/R^6 ≤ C*J*M'^2/R := by
      calc
        _ ≤ C*J*M'^2/R^6 := by gcongr
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hR hR6
    have hCoef : -(C-ε/16-ε/16-2*(ε/16)-5*Q*J/R-C*J*Q/R^6)≤-(C-η) := by
      dsimp only [η]
      rw [add_div]
      linarith only [hOne,hTwo]
    exact hUpper.trans (mul_le_mul_of_nonneg_right hCoef (W6_nonnegative _ _))
  let cross := ∑ e∈(edges F).filter (fun e=>G e.1≠G e.2),
    crossIntegral (m.site e.1).signed (m.site e.2).signed (x e.2-x e.1)
  let cutoff := ∑ i∈F,(m.atomicEnergy i+1/2)
  have hcross₀ := cross_model_row_sum F x G R K L hR hK hL hSep m.site
    m.direction m.directionEq m.taylor
  have hcross : cross ≤ ((K*L^2*125000)/R)*W6 F x := by
    apply hcross₀.trans
    apply mul_le_mul_of_nonneg_right _ (W6_nonnegative _ _)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity : 0≤K*L^2*125000) hR hR11
  have hcut : cutoff≤(ε/4)*W6 F x :=
    (sum_le_sum m.cutoffEstimate).trans
      (hExp F x s (fun i hi => (((le_max_left Re Rb).trans (le_max_left _ _)).trans hR₀).trans (hsR i hi)) hsSum)
  have hZ : cross+cutoff≤ζ*W6 F x := by
    unfold ζ
    rw [add_mul]
    linarith only [hcross,hcut]
  have hEnergy : groundEnergy F x spin+(F.card:ℝ)/2≤
      (∑ k∈F.image G,(m.model k).trialEnergy)+cross+cutoff := by
    have hV := trialPrinciple F x spin m.state m.sectorState
    rw [m.exact_sector_trial.2] at hV
    dsimp only [cutoff,cross]
    rw [sum_add_distrib]
    simp only [sum_const,nsmul_eq_mul]
    linarith only [hV]
  have hF := actual_weighted_energy_assembly F x G C δ η ζ _ cross cutoff hC hη
    (fun k => (m.model k).trialEnergy) hRetain hLoc hEnergy hZ
  have hD' : D/R≤ε/4 := by
    rw [div_le_iff₀ hR]
    have hSR' : 4*D/ε ≤ R := (le_max_right 1 _).trans hSR
    rw [div_le_iff₀ hε] at hSR'
    nlinarith only [hSR']
  have hsmall : C*δ+η+ζ≤ε := by
    unfold η ζ
    have hd : (5*M'^2*J+C*J*M'^2)/R + (K*L^2*125000)/R=D/R := by unfold D; ring
    linarith only [hδ',hD',hd]
  exact hF.trans (mul_le_mul_of_nonneg_right (by linarith) (W6_nonnegative _ _))

#print axioms RawUpperTrial.exact_sector_trial
#print axioms uniform_relative_london_upper
end
end LondonUniform
