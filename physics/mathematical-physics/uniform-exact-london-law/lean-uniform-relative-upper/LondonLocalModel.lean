import LondonGroupTrialUpper
import LondonLabels
import LondonCalibration
open MeasureTheory Set Filter Finset Metric
open scoped BigOperators Topology InnerProductSpace
namespace LondonUniform
noncomputable section

variable {I : Type*} [LinearOrder I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MeasurableSpace X]

structure RawPairCalibration (C ε cost dipole : ℝ) where
  PairSpace : Type
  additive : AddCommGroup PairSpace
  module : Module ℝ PairSpace
  atomic : @Form PairSpace additive module
  source : PairSpace → ℝ
  inverseTrial : PairSpace
  compactTrial : PairSpace
  atomicSymm : ∀ u v,atomic u v=atomic v u
  inverseIdentity : ∀ v,atomic inverseTrial v=source v
  exactCoefficient : source inverseTrial=C
  diagonalReadout : atomic compactTrial compactTrial=cost
  dipoleReadout : source compactTrial=dipole
  formAccuracy : @LE.le ℝ _ (atomic (@Sub.sub PairSpace _ inverseTrial compactTrial)
    (@Sub.sub PairSpace _ inverseTrial compactTrial)) ε

theorem RawPairCalibration.inequality {C ε cost dipole : ℝ}
    (m : RawPairCalibration C ε cost dipole) : C-ε≤2*dipole-cost := by
  letI := m.additive
  letI := m.module
  have h : m.atomic (m.inverseTrial-m.compactTrial) (m.inverseTrial-m.compactTrial) =
      C-2*dipole+cost := by
    calc
      _ = m.atomic m.inverseTrial m.inverseTrial - m.atomic m.inverseTrial m.compactTrial -
          m.atomic m.compactTrial m.inverseTrial + m.atomic m.compactTrial m.compactTrial := by
        simp only [map_sub,LinearMap.sub_apply]
        ring
      _ = _ := by
        rw [m.atomicSymm m.compactTrial m.inverseTrial, m.inverseIdentity, m.inverseIdentity,
          m.exactCoefficient, m.dipoleReadout, m.diagonalReadout]
        ring
  have hε : m.atomic (m.inverseTrial-m.compactTrial) (m.inverseTrial-m.compactTrial) ≤ ε :=
    m.formAccuracy
  linarith only [hε,h]

structure RawLocalModel (B : Finset I) (x : I→E3) (R C ε α β J : ℝ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  ev : H →ₗ[ℝ] (X→ℝ)
  coord : X→I→E3
  parity : I → H ≃ₗᵢ[ℝ] H
  left : Finset I → I
  right : Finset I → I
  labelMatches : ∀ e ∈ (edges B).image pairLabel, e={left e,right e} ∧ left e<right e
  dir : Finset I→E3
  dirPhys : ∀ e∈(edges B).image pairLabel, dist (x (left e)) (x (right e)) • dir e =
    x (right e) - x (left e)
  ground : H
  ψ : Finset I→H
  atomic : Form H
  pair : Finset I→Form H
  groundParity : parityVec ∅ parity ground
  excitedParity : ∀ e∈(edges B).image pairLabel,parityVec e parity (ψ e)
  groundNorm : ‖ground‖ = 1
  atomicSymm : ∀ u v,atomic u v=atomic v u
  pairSymm : ∀ e∈(edges B).image pairLabel,∀ u v,pair e u v=pair e v u
  atomicBaseline : atomic ground ground = 0
  atomicInv : ∀ i u v,atomic (parity i u) (parity i v)=atomic u v
  pairInv : ∀ e i,i∉e → ∀ u v,pair e (parity i u) (parity i v)=pair e u v
  newtonMean : ∀ e∈(edges B).image pairLabel,pair e ground ground=0
  cost : Finset I→ℝ
  dipole : Finset I→ℝ
  diagonalCost : ∀ e∈(edges B).image pairLabel,atomic (ψ e) (ψ e)≤cost e+α
  mixedTaylor : ∀ e∈(edges B).image pairLabel,
    (dist (x (left e)) (x (right e))^3)⁻¹*(dipole e-β)≤pair e ground (ψ e)
  calibration : ∀ e∈(edges B).image pairLabel,RawPairCalibration C ε (cost e) (dipole e)
  pairNorm : ∀ e∈(edges B).image pairLabel,‖ψ e‖^2≤J
  excitation : H
  excitationDef : excitation =
    ∑ e∈(edges B).image pairLabel,(dist (x (left e)) (x (right e))^3)⁻¹ • ψ e
  squareIntegrable : Integrable (fun z => (ev excitation z)^2) μ
  squareNorm : (∫ z,(ev excitation z)^2 ∂μ)=‖excitation‖^2
  supports : ∀ e∈(edges B).image pairLabel,∀ᵐ z ∂μ, ev excitation z ≠ 0 →
    ‖coord z (left e)‖≤dist (x (left e)) (x (right e))/10 ∧
    ‖coord z (right e)‖≤dist (x (left e)) (x (right e))/10
  quadraticIntegral : ∀ e∈(edges B).image pairLabel,pair e excitation excitation =
    ∫ z,neutralPairPotential (dist (x (left e)) (x (right e))) (dir e)
      (coord z (left e)) (coord z (right e))*(ev excitation z)^2 ∂μ
  quadraticIntegrable : ∀ e∈(edges B).image pairLabel,
    Integrable (fun z=>neutralPairPotential (dist (x (left e)) (x (right e))) (dir e)
      (coord z (left e)) (coord z (right e))*(ev excitation z)^2) μ

def RawLocalModel.trial {B : Finset I} {x : I→E3} {R C ε α β J : ℝ}
    (m : RawLocalModel B x R C ε α β J H X) : H :=
  (Real.sqrt (1+‖m.excitation‖^2))⁻¹ • (m.ground-m.excitation)

def RawLocalModel.trialEnergy {B : Finset I} {x : I→E3} {R C ε α β J : ℝ}
    (m : RawLocalModel B x R C ε α β J H X) : ℝ :=
  (m.atomic+∑ e∈(edges B).image pairLabel,m.pair e) m.trial m.trial

theorem local_model_trial_upper {B : Finset I} {x : I→E3} {R C ε α β J : ℝ}
    (m : RawLocalModel B x R C ε α β J H X)
    (hR : 0<R) (hSep : ∀ i∈B,∀ j∈B,i≠j → R≤dist (x i) (x j))
    (hC : 0≤C) (hε : 0≤ε) (hα : 0≤α) (hβ : 0≤β) (hJ : 0≤J) :
    let Q : ℝ := ((edges B).image pairLabel).card
    ‖m.trial‖=1 ∧ m.trialEnergy ≤ -(C-ε-α-2*β-5*Q*J/R-C*J*Q/R^6)*W6 B x := by
  classical
  let s := (edges B).image pairLabel
  have hEnds (e : I×I) (he : e∈edges B) :
      m.left (pairLabel e)=e.1 ∧ m.right (pairLabel e)=e.2 := by
    obtain ⟨hm,hlt⟩ := m.labelMatches _ (mem_image_of_mem _ he)
    have hef : pairLabel (m.left (pairLabel e), m.right (pairLabel e))=pairLabel e := hm.symm
    have hc : (m.left (pairLabel e),m.right (pairLabel e))∈edges B := by
      obtain ⟨hi,hj,_⟩ := edge_mem.1 he
      have hh : pairLabel e ⊆ B := by
        intro a ha
        simp only [pairLabel,Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl
        · exact hi
        · exact hj
      have hp : ({m.left (pairLabel e), m.right (pairLabel e)} : Finset I) ⊆ B := by
        rw [← hm]
        exact hh
      exact edge_mem.2 ⟨hp (mem_insert_self _ _),hp (mem_insert_of_mem (mem_singleton_self _)),hlt⟩
    have heq := pairLabel_injOn _ hc he hef
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
  let r e := dist (x (m.left e)) (x (m.right e))
  have hR' (e) (he : e∈s) : R≤r e := by
    obtain ⟨f,hf,rfl⟩ := mem_image.1 he
    obtain ⟨hl,hr⟩ := hEnds f hf
    obtain ⟨hi,hj,hij⟩ := edge_mem.1 hf
    simpa only [r,hl,hr] using hSep f.1 hi f.2 hj hij.ne
  have hSet e (he : e∈s) : e.card=2 := by
    obtain ⟨h,hlt⟩ := m.labelMatches e he
    rw [h,card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hlt.ne),Finset.card_singleton]
  have hDir e (he : e∈s) : ‖m.dir e‖=1 := by
    have h := congrArg norm (m.dirPhys e he)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hR.trans_le (hR' e he)), ← dist_eq_norm,dist_comm] at h
    exact (mul_right_inj' (hR.trans_le (hR' e he)).ne').1 (by simpa [r] using h)
  have hW : (∑ e∈s,(r e^6)⁻¹)=W6 B x := by
    rw [show s=(edges B).image pairLabel from rfl,sum_image (pairLabel_injOn B)]
    exact sum_congr rfl fun e he => by
      obtain ⟨hl,hr⟩ := hEnds e he
      simp only [r,wPair,hl,hr]
  have ht := physical_group_upper_calibrated m.μ m.ev m.coord m.parity s m.left m.right r m.dir R hR
    m.ground m.ψ m.atomic m.pair hSet hR' hDir m.groundParity m.excitedParity m.groundNorm
    m.atomicSymm m.pairSymm m.atomicBaseline m.atomicInv m.pairInv m.newtonMean C ε α β J
    hC hε hα hβ hJ m.cost m.dipole m.diagonalCost m.mixedTaylor (fun e he => (m.calibration e he).inequality) m.pairNorm
    (a := fun e => (r e^3)⁻¹) (ha := fun _=>rfl) (Ξ := m.excitation) (hΞ := m.excitationDef) m.squareIntegrable m.squareNorm m.supports
    m.quadraticIntegral m.quadraticIntegrable
  dsimp only at ht
  rw [hW] at ht
  exact ht

#print axioms RawPairCalibration.inequality
#print axioms local_model_trial_upper
end
end LondonUniform
