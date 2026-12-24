import LiebActualHarrimanPhysicalDensity

/-! Actual countable signed filler density is recovered from the
genuine physical head partial trace. Finite component density identity
and the true square partition yield tailwise summability by Tonelli,
and the actual chamber sign is unimodular almost everywhere.
No statistical mixture or additional spin label is introduced. -/
set_option maxHeartbeats 3400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing
variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Y" => (Fin N→E)
local notation "Z" => (Fin d→ℝ)

def actualPhysicalScalarDensity (V : X→ℝ) (x : E) :=
  ((N+1:ℕ):ℝ)*(∫ y : Y,(V (Fin.cons x y))^2)

theorem actual_countable_physical_signed_density
    (v : ℕ→X→ℝ) (η : ℕ→E→ℝ) (w : E→ℝ)
    (hv : ∀ k,Integrable (fun x=>(v k x)^2))
    (hMarg : ∀ k,∀ᵐ x ∂volume,actualPhysicalScalarDensity (v k) x=(η k x*w x)^2)
    (hPart : ∀ᵐ x ∂volume,Summable (fun k=>(η k x)^2) ∧ (∑' k,(η k x)^2)=1) :
    let V (x : X) := actualParticleChamberSign N d x*actualCountableRoot v x
    ∀ᵐ x ∂volume,actualPhysicalScalarDensity V x=(w x)^2 := by
  let e := actualPhysicalConsSplit N d
  have he (p : E×Y) : e p=Fin.cons p.1 p.2 := by
    rcases p with ⟨x,y⟩; exact actual_physical_cons_split_apply x y
  have hmp := actual_physical_cons_split_measure N d
  have hI (k) : Integrable (fun p : E×Y=>(v k (Fin.cons p.1 p.2))^2)
      ((volume : Measure E).prod (volume : Measure Y)) := by
    have h := (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hv k)
    change Integrable (fun p : E×Y=>(v k (e p))^2) _ at h
    simp_rw [he] at h
    exact h
  have hIA : ∀ᵐ x ∂volume,∀ k,Integrable (fun y : Y=>(v k (Fin.cons x y))^2) := by
    exact ae_all_iff.mpr (fun k=>(hI k).prod_right_ae)
  have hMA := ae_all_iff.mpr hMarg
  have hSg : ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure Y),
      (actualParticleChamberSign N d (Fin.cons p.1 p.2))^2=1 := by
    have h := hmp.quasiMeasurePreserving.ae (actual_particle_chamber_sign_sq_ae (N:=N) (d:=d))
    change ∀ᵐ p ∂(volume : Measure E).prod (volume : Measure Y),(actualParticleChamberSign N d (e p))^2=1 at h
    simpa only [he] using h
  have hSA := Measure.ae_ae_of_ae_prod hSg
  dsimp only
  filter_upwards [hIA,hMA,hPart,hSA] with x hIx hMx hp hs
  let A (k : ℕ) := ∫ y : Y,(v k (Fin.cons x y))^2
  have hN : (0:ℝ)<((N+1:ℕ):ℝ) := by positivity
  have hA (k) : A k=(η k x)^2*((w x)^2/((N+1:ℕ):ℝ)) := by
    have h := hMx k
    change ((N+1:ℕ):ℝ)*A k=(η k x*w x)^2 at h
    rw [mul_pow] at h
    field_simp [hN.ne']; nlinarith only [h]
  have hAe : A=(fun k=>(η k x)^2*((w x)^2/((N+1:ℕ):ℝ))) := funext hA
  have hSum : Summable A := by rw [hAe]; exact hp.1.mul_right _
  have h := actual_countable_square_summable_ae (volume : Measure Y) (fun k y=>v k (Fin.cons x y)) hIx hSum
  have hEq : (fun y : Y=>(actualParticleChamberSign N d (Fin.cons x y)*actualCountableRoot v (Fin.cons x y))^2)=ᵐ[volume]
      fun y=>∑' k,(v k (Fin.cons x y))^2 := by
    filter_upwards [hs] with y hy
    rw [mul_pow,hy,one_mul,actualCountableRoot,Real.sq_sqrt (tsum_nonneg fun _=>sq_nonneg _)]
  unfold actualPhysicalScalarDensity
  rw [integral_congr_ae hEq,h.2.2]
  change ((N+1:ℕ):ℝ)*(∑' k,A k)=_
  simp_rw [hA]
  rw [tsum_mul_right,hp.2,one_mul]
  field_simp [hN.ne']

def actualOptionalHarrimanRoot (H : Option (ActualHarrimanPhysicalInput d)) : E→ℝ :=
  match H with
  | none=>0
  | some A=>A.f

theorem actual_optional_harriman_component_density (H : Option (ActualHarrimanPhysicalInput d))
    (hMarg : ∀ A : ActualHarrimanPhysicalInput d,H=some A→
      ∀ᵐ t ∂volume,(∫ y : Z,(A.f ((0:Fin (d+1)).insertNth t y))^2)=(A.a t)^2) (x : E) :
    actualPhysicalScalarDensity (actualHarrimanPhysicalConfigOption N H).value x=(actualOptionalHarrimanRoot H x)^2 := by
  cases H with
  | none => simp [actualOptionalHarrimanRoot,actualHarrimanPhysicalConfigOption,actualZeroPhysicalConfig,actualPhysicalScalarDensity]
  | some A => exact actual_harriman_physical_component_density A (hMarg A rfl) x

theorem actual_countable_Harriman_signed_filler_exact_density
    (H : ℕ→Option (ActualHarrimanPhysicalInput d)) (η : ℕ→E→ℝ) (w : E→ℝ)
    (hMarg : ∀ k (A : ActualHarrimanPhysicalInput d),H k=some A→
      ∀ᵐ t ∂volume,(∫ y : Z,(A.f ((0:Fin (d+1)).insertNth t y))^2)=(A.a t)^2)
    (hLocal : ∀ k,∀ᵐ x ∂volume,actualOptionalHarrimanRoot (H k) x=η k x*w x)
    (hPart : ∀ᵐ x ∂volume,Summable (fun k=>(η k x)^2) ∧ (∑' k,(η k x)^2)=1) :
    let V (x : X) := actualParticleChamberSign N d x*
      actualCountableRoot (fun k=>(actualHarrimanPhysicalConfigOption N (H k)).value) x
    ∀ᵐ x ∂volume,actualPhysicalScalarDensity V x=(w x)^2 := by
  let F (k : ℕ) := actualHarrimanPhysicalConfigOption N (H k)
  apply actual_countable_physical_signed_density (fun k=>(F k).value) η w
  · intro k
    exact (memLp_two_iff_integrable_sq (F k).valueMem.aestronglyMeasurable).mp (F k).valueMem
  · intro k
    filter_upwards [hLocal k] with x hx
    rw [actual_optional_harriman_component_density (H k) (hMarg k),hx]
  · exact hPart

#print axioms actual_countable_physical_signed_density
#print axioms actual_optional_harriman_component_density
#print axioms actual_countable_Harriman_signed_filler_exact_density
end LiebFiniteSpinSewing
