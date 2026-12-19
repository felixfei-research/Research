import LondonLabels

import LondonCrossTaylor
import LondonAssembly
open MeasureTheory Set Filter Finset Metric
open scoped BigOperators Topology
namespace LondonUniform
noncomputable section
variable {I C : Type*} [LinearOrder I] [DecidableEq C]

def partnerSet (F : Finset I) (G : I→C) (i : I) :=
  (F.erase i).filter (fun j => G i=G j)

structure RawSiteMarginal (F : Finset I) (x : I→E3) (G : I→C) (i : I) (L : ℝ) where
  b : ℝ
  bNonneg : 0≤b
  correction : I→E3→ℝ
  integrable : ∀ j∈partnerSet F G i,Integrable (correction j) volume
  secondIntegrable : ∀ j∈partnerSet F G i,Integrable (fun z=>‖z‖^2*|correction j z|) volume
  even : ∀ j∈partnerSet F G i,∀ z,correction j (-z)=correction j z
  massZero : ∀ j∈partnerSet F G i,∫ z,correction j z=0
  secondMoment : ∀ j∈partnerSet F G i,∫ z,‖z‖^2*|correction j z|≤L

def RawSiteMarginal.signed {F : Finset I} {x : I→E3} {G : I→C} {i : I} {L : ℝ}
    (m : RawSiteMarginal F x G i L) (z : E3) :=
  (1+m.b)⁻¹ * (∑ j∈partnerSet F G i, ((dist (x i) (x j)^3)⁻¹)^2*m.correction j z)

theorem actual_site_marginal_moments {F : Finset I} {x : I→E3} {G : I→C} {i : I} {L : ℝ}
    (m : RawSiteMarginal F x G i L) (hL : 0≤L) :
    Integrable m.signed volume ∧ (∫ z,m.signed z)=0 ∧ (∀ z,m.signed (-z)=m.signed z) ∧
      (∀ j : Fin 3,(∫ z,z j*m.signed z)=0) ∧
      Integrable (fun z=>‖z‖^2*|m.signed z|) volume ∧
      (∫ z,‖z‖^2*|m.signed z|)≤L*partnerWeight F x G i := by
  have h := normalized_marginal_moments (partnerSet F G i)
    (fun j => (dist (x i) (x j)^3)⁻¹) m.correction m.b L m.bNonneg hL m.integrable
    m.secondIntegrable m.even m.massZero m.secondMoment
  have hW : (∑ j∈partnerSet F G i, ((dist (x i) (x j)^3)⁻¹)^2) = partnerWeight F x G i := by
    unfold partnerSet partnerWeight
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    congr 1
    rw [inv_pow,← pow_mul]
    rfl
  dsimp only at h
  rw [hW] at h
  exact h

structure RawTaylorPair (τ σ : E3→ℝ) (r : ℝ) (dir : E3) (K : ℝ) where
  zOnly : E3→ℝ
  xOnly : E3→ℝ
  xLinear : Fin 3→E3→ℝ
  zLinear : Fin 3→E3→ℝ
  rem : E3×E3→ℝ
  zIntegrable : Integrable (fun z=>zOnly z*σ z) volume
  xIntegrable : Integrable (fun x=>xOnly x*τ x) volume
  xlIntegrable : ∀ j,Integrable (fun z=>xLinear j z*σ z) volume
  zlIntegrable : ∀ j,Integrable (fun x=>zLinear j x*τ x) volume
  xMomIntegrable : ∀ j : Fin 3,Integrable (fun x=>x j*τ x) volume
  zMomIntegrable : ∀ j : Fin 3,Integrable (fun z=>z j*σ z) volume
  expansion : ∀ᵐ p ∂volumePair, τ p.1 ≠ 0 → σ p.2 ≠ 0 →
    ‖r • dir+p.2-p.1‖⁻¹ = zOnly p.2+xOnly p.1+
      (∑ j,p.1 j*xLinear j p.2)+(∑ j,zLinear j p.1*p.2 j)+rem p
  fourthOrder : ∀ᵐ p ∂volumePair, τ p.1 ≠ 0 → σ p.2 ≠ 0 →
    |rem p|≤K/r^5*‖p.1‖^2*‖p.2‖^2
  remIntegrable : Integrable (fun p=>rem p*τ p.1*σ p.2) volumePair

def crossIntegral (τ σ : E3→ℝ) (shift : E3) : ℝ :=
  ∫ p, ‖shift+p.2-p.1‖⁻¹*τ p.1*σ p.2 ∂volumePair

theorem cross_model_row_sum
    (F : Finset I) (x : I→E3) (G : I→C) (R K L : ℝ) (hR : 0<R) (hK : 0≤K) (hL : 0≤L)
    (hSep : ∀ i∈F,∀ j∈F,i≠j → R≤dist (x i) (x j))
    (m : ∀ i,RawSiteMarginal F x G i L) (dir : I×I→E3)
    (hd : ∀ e∈(edges F).filter (fun e=>G e.1≠G e.2),dist (x e.1) (x e.2) • dir e=x e.2-x e.1)
    (taylor : ∀ e∈(edges F).filter (fun e=>G e.1≠G e.2),RawTaylorPair
      (m e.1).signed (m e.2).signed (dist (x e.1) (x e.2)) (dir e) K) :
    (∑ e∈(edges F).filter (fun e=>G e.1≠G e.2),
      crossIntegral (m e.1).signed (m e.2).signed (x e.2-x e.1)) ≤
      (K*L^2*(125000/R^11))*W6 F x := by
  let E := (edges F).filter (fun e=>G e.1≠G e.2)
  let a := partnerWeight F x G
  have hA := (partner_weight_row_and_total F x G R hR hSep).1
  have h (e) (he : e∈E) :
      crossIntegral (m e.1).signed (m e.2).signed (x e.2-x e.1) ≤
        (K*L^2)*(wPair x 5 e*a e.1*a e.2) := by
    let r := dist (x e.1) (x e.2)
    let T := taylor e he
    obtain ⟨hi,hj,hij⟩ : e.1∈F ∧ e.2∈F ∧ e.1<e.2 :=
      edge_mem.1 (mem_filter.1 he).1
    have hr : 0<r := hR.trans_le (hSep _ hi _ hj hij.ne)
    obtain ⟨h1,h2,h3,_,h5,h6⟩ := actual_site_marginal_moments (m e.1) hL
    obtain ⟨g1,g2,g3,_,g5,g6⟩ := actual_site_marginal_moments (m e.2) hL
    have H := actual_cross_coulomb_cancellation_and_weighted_bound
      (m e.1).signed (m e.2).signed r (dir e) T.zOnly T.xOnly T.xLinear T.zLinear
      T.rem K hK hr h2 g2 h3 g3 h1 g1 h5 g5 T.zIntegrable T.xIntegrable
      T.xlIntegrable T.zlIntegrable T.xMomIntegrable T.zMomIntegrable
      T.expansion T.fourthOrder T.remIntegrable
    have hN i : 0 ≤ ∫ z,‖z‖^2*|(m i).signed z| :=
      integral_nonneg fun z=>by positivity
    unfold crossIntegral
    rw [show x e.2-x e.1=r • dir e from (hd e he).symm]
    refine (le_abs_self _).trans (H.trans ?_)
    calc
      _ ≤ K/r^5*(L*a e.1)*(L*a e.2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h6 (by positivity)) g6
          (hN e.2) (mul_nonneg (by positivity) (mul_nonneg hL (hA _)))
      _ = _ := by unfold wPair a r; ring
  calc
    _ ≤ ∑ e∈E,(K*L^2)*(wPair x 5 e*a e.1*a e.2) := sum_le_sum h
    _ = (K*L^2)*(∑ e∈E,wPair x 5 e*a e.1*a e.2) := (mul_sum ..).symm
    _ ≤ (K*L^2)*((125000/R^11)*W6 F x) :=
      mul_le_mul_of_nonneg_left (cross_group_error_uniform_row_sum F x G R hR hSep) (by positivity)
    _ = _ := by ring

#print axioms cross_model_row_sum
end
end LondonUniform
