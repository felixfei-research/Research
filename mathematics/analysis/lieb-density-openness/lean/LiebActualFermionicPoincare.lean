import LiebActualFullParticleReflection

/-! Pass the actual coordinate-reflection estimate to the strong Sobolev
graph, without requiring the compact-C1 approximants themselves to be
antisymmetric. Oddness is used only at the actual endpoint. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (n+2)→E)
local notation "J" => Fin (d+1)
local notation "I" => (Fin (n+2)×Fin (d+1))

def actualFirstParticleExchange (x : X) : X := fun i=>x (Equiv.swap (0:Fin (n+2)) 1 i)

theorem actual_local_energy_strong (ell : ℝ) (f : ℕ→X→H) (g : X→H)
    (hf : ∀ k,MemLp (f k) 2) (hg : MemLp g 2)
    (h : Tendsto (fun k=>∫ x,‖f k x-g x‖^2) atTop (𝓝 0)) :
    Tendsto (fun k=>actualLocalTubeEnergy ell (f k)) atTop (𝓝 (actualLocalTubeEnergy ell g)) := by
  let M : X→ℝ := tubeWeight actualPhysicalConfigRadius ell
  have hM : AEStronglyMeasurable M volume :=
    (measurable_const.ite (measurableSet_le actual_physical_radius_measurable measurable_const) measurable_const).aestronglyMeasurable
  have hMn x : 0≤M x := by dsimp [M]; unfold tubeWeight; split_ifs <;> norm_num
  have hMB x : ‖M x‖≤1 := by dsimp [M]; unfold tubeWeight; split_ifs <;> norm_num
  let v k x := M x • f k x
  let w x := M x • g x
  have hv k : MemLp (v k) 2 := actual_Hilbert_multiplier_memLp M _ hM (hf k) 1 hMB
  have hw : MemLp w 2 := actual_Hilbert_multiplier_memLp M _ hM hg 1 hMB
  have hL := actual_Hilbert_multiplier_strong M f g hM hf hg 1 (by norm_num) hMB h
  have hV := actual_toLp_strong_from_squared_integral volume v w hv hw hL
  have hQ := hV.norm.pow 2
  have he (u : X→H) (hu : MemLp u 2) : ‖hu.toLp u‖^2=∫ x,‖u x‖^2 := by
    have hz : MemLp (0:X→H) 2 := MemLp.zero
    have he := actual_toLp_squared_difference volume u (0:X→H) hu hz
    rw [MemLp.toLp_zero,sub_zero] at he
    simpa only [Pi.zero_apply,sub_zero] using he
  simp_rw [he] at hQ
  simpa only [actualLocalTubeEnergy,v,w,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hMn _)] using hQ

theorem actual_first_particle_exchange_memLp (F : ActualPhysicalConfigApprox (n+1) d H) (ell : ℝ) (hℓ : 0<ell) :
    ∃ e : X≃ᵐ X,MeasurePreserving e volume volume ∧ ∀ x,e x=actualFirstParticleExchange x := by
  obtain ⟨e,he,hr,ha,hE⟩ := actual_coordinate_subset_exchange F 0 ell hℓ (Finset.univ : Finset J)
  exact ⟨e,he,fun x=>by ext i j; rw [ha,if_pos (Finset.mem_univ j)]; rfl⟩

theorem actual_graph_particle_exchange_estimate (F : ActualPhysicalConfigApprox (n+1) d H)
    (ell : ℝ) (hℓ : 0<ell) :
    let T := ∑ j : J,(actualLocalTubeEnergy ell (F.jet (0,j))+actualLocalTubeEnergy ell (F.jet (1,j)))
    actualLocalTubeEnergy ell (fun x=>F.value x-F.value (actualFirstParticleExchange x))≤
      64*ell^2*((2:ℝ)^(d+1)-1)*T := by
  obtain ⟨e,he,hE⟩ := actual_first_particle_exchange_memLp F ell hℓ
  have hf k : MemLp (F.approx k) 2 := (F.approxContinuous k).memLp_of_hasCompactSupport (F.approxCompact k)
  have hJ k i : MemLp (F.approxJet k i) 2 := (F.approxJetContinuous k i).memLp_of_hasCompactSupport (F.approxJetCompact k i)
  let g k x := F.approx k x-F.approx k (e x)
  let g0 x := F.value x-F.value (e x)
  have hg k : MemLp (g k) 2 := (hf k).sub ((hf k).comp_measurePreserving he)
  have hg0 : MemLp g0 2 := F.valueMem.sub (F.valueMem.comp_measurePreserving he)
  have hS : Tendsto (fun k=>∫ x,‖F.approx k (e x)-F.value (e x)‖^2) atTop (𝓝 0) := by
    apply F.approxStrong.congr'
    filter_upwards [] with k
    exact (he.integral_comp e.measurableEmbedding (fun x=>‖F.approx k x-F.value x‖^2)).symm
  have hG := actual_memLp_add_strong F.approx (fun k x=> -F.approx k (e x)) F.value (fun x=> -F.value (e x)) hf
    (fun k=>((hf k).comp_measurePreserving he).neg) F.valueMem (F.valueMem.comp_measurePreserving he).neg
    F.approxStrong (by simpa only [neg_sub_neg,norm_sub_rev] using hS)
  have hgS : Tendsto (fun k=>∫ x,‖g k x-g0 x‖^2) atTop (𝓝 0) := by
    simpa only [g,g0,sub_eq_add_neg] using hG
  have hL := actual_local_energy_strong ell g g0 hg hg0 hgS
  have hT₁ (j : J) := actual_local_energy_strong ell (fun k=>F.approxJet k (0,j)) (F.jet (0,j))
    (fun k=>hJ k _) (F.jetMem _) (F.approxJetStrong _)
  have hT₂ (j : J) := actual_local_energy_strong ell (fun k=>F.approxJet k (1,j)) (F.jet (1,j))
    (fun k=>hJ k _) (F.jetMem _) (F.approxJetStrong _)
  have hT := tendsto_finset_sum (Finset.univ : Finset J) (fun j _=>(hT₁ j).add (hT₂ j))
  have hT' := hT.const_mul (64*ell^2*((2:ℝ)^(d+1)-1))
  have hA k := actual_full_particle_exchange_estimate F k ell hℓ
  change actualLocalTubeEnergy ell (fun x=>F.value x-F.value (actualFirstParticleExchange x))≤_
  simp_rw [←hE]
  change actualLocalTubeEnergy ell g0≤_
  refine le_of_tendsto_of_tendsto hL hT' ?_
  filter_upwards [] with k
  change actualLocalTubeEnergy ell (g k)≤_
  simpa only [g,hE,actualFirstParticleExchange] using hA k

theorem actual_fermionic_relative_tube_poincare (F : ActualPhysicalConfigApprox (n+1) d H)
    (ell : ℝ) (hℓ : 0<ell) (hOdd : ∀ᵐ x : X ∂volume,F.value (actualFirstParticleExchange x)= -F.value x) :
    actualLocalTubeEnergy ell F.value≤
      16*ell^2*((2:ℝ)^(d+1)-1)*
        ∑ j : J,(actualLocalTubeEnergy ell (F.jet (0,j))+actualLocalTubeEnergy ell (F.jet (1,j))) := by
  have h := actual_graph_particle_exchange_estimate F ell hℓ
  have he : actualLocalTubeEnergy ell (fun x=>F.value x-F.value (actualFirstParticleExchange x))=
      4*actualLocalTubeEnergy ell F.value := by
    unfold actualLocalTubeEnergy
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hOdd] with x hx
    rw [hx,sub_neg_eq_add,←two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    ring
  rw [he] at h
  linarith only [h]
#print axioms actual_local_energy_strong
#print axioms actual_first_particle_exchange_memLp
#print axioms actual_graph_particle_exchange_estimate
#print axioms actual_fermionic_relative_tube_poincare
end LiebFiniteSpinSewing
