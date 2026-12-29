import ASEPFiniteRangeGridTimeReversalMeasure
import ASEPFiniteRangeMarkedFiniteGridEnvironment
import ASEPFiniteRangeMarkedRealTimeOrderedGrid
import ASEPFiniteRangeMarkedEnvironmentModification
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

theorem asepFiniteRangeFiniteGridTranslate (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ) (r:ℝ):
    asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (fun i=>r+τ i) (fun i j h=>add_le_add_left (hτ h) r)=
      asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [asepFiniteRangeEnvFiniteGridLaw,asepFiniteRangeEnvFiniteGridLaw]
    have H:=ih (Fin.init τ) (fun i j h=>hτ h)
    change asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init (fun i=>r+τ i)) _=asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ) _ at H
    rw [H]
    congr 1
    ring

theorem asepFiniteRangeMarkedEnvRegularizedFiniteGrid (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedEnvRegularization D a (τ i))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ.monotone h):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let F:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>fun i:Fin (n+1)=>asepFiniteRangeMarkedPathState D a (τ i)
  have hF:Measurable F:=measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedPathStateMeasurable D (τ i)
  have H:Measure.map (fun a:ASEPFiniteRangeMarkedRealTimePath D=>fun i=>asepFiniteRangeMarkedEnvRegularization D a (τ i)) μ=
      Measure.map (asepFiniteRangeMarkedGridEnv D n ∘ F) μ:=by
    apply Measure.map_congr
    have hAll:∀ᵐa ∂μ,∀i:Fin (n+1),asepFiniteRangeMarkedEnvRegularization D a (τ i)=(asepFiniteRangeMarkedPathState D a (τ i)).1:=by
      rw [ae_all_iff]
      exact fun i=>asepFiniteRangeMarkedEnvModification D ρ hρ hρ1 p hp (τ i)
    filter_upwards [hAll] with a ha
    funext i
    exact ha i
  rw [H,←Measure.map_map (asepFiniteRangeMarkedGridEnvMeasurable D n) hF]
  unfold F μ
  rw [asepFiniteRangeMarkedRealTimeOrderedGrid D ρ hρ hρ1 p hp n τ hτ]
  exact asepFiniteRangeMarkedGridEnvironment D hD ρ hρ hρ1 p hp n τ hτ.monotone

theorem asepFiniteRangeMarkedEnvRegularizedReversedFiniteGrid (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:StrictMono τ) (r:NNReal) (hr:∀i,τ i≤r):
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedEnvRegularization D a (r-τ i))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    Measure.map (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun i=>asepFiniteRangeMarkedEnvRegularization D a (τ i))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)):=by
  let σ:=fun (i:Fin (n+1))=>r-τ i.rev
  have hσ:StrictMono σ:=by
    intro i j hij
    have H:τ j.rev<τ i.rev:=hτ (Fin.rev_lt_rev.mpr hij)
    change r-τ i.rev<r-τ j.rev
    exact tsub_lt_tsub_left_of_le (hr _) H
  let rev:=fun a:Fin (n+1)→ActualPalmConfig=>fun (i:Fin (n+1))=>a i.rev
  have hrev:Measurable rev:=measurable_pi_lambda _ fun i=>measurable_pi_apply i.rev
  let F:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun (i:Fin (n+1))=>asepFiniteRangeMarkedEnvRegularization D a (σ i)
  have hF:Measurable F:=measurable_pi_lambda _ fun i=>asepFiniteRangeMarkedEnvRegularizationMeasurable D (σ i)
  have he:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun (i:Fin (n+1))=>asepFiniteRangeMarkedEnvRegularization D a (r-τ i))=rev∘F:=by
    funext a i
    simp [rev,F,σ]
  rw [he,←Measure.map_map hrev hF]
  unfold F
  rw [asepFiniteRangeMarkedEnvRegularizedFiniteGrid D hD ρ hρ hρ1 p hp hpos n σ hσ]
  unfold rev
  rw [asepFiniteRangeFiniteGridTimeReversal D hD hSym ρ hρ hρ1 p hp hpos]
  rw [asepFiniteRangeMarkedEnvRegularizedFiniteGrid D hD ρ hρ hρ1 _ _ (by
    have hImage:D.image (fun z=>-z)=D:=by
      ext z
      constructor
      · rintro hz; obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz; exact (hSym x).2 hx
      · intro hz; exact Finset.mem_image.mpr ⟨-z,(hSym z).2 hz,neg_neg z⟩
    have HH:∑z∈D,p (-z)=∑z∈D,p z:=by
      calc
        _=∑z∈D.image (fun z=>-z),p z:=by rw [Finset.sum_image (fun a _ b _ he=>neg_injective he)]
        _=_:=by rw [hImage]
    simpa only [HH] using hpos) n τ hτ]
  have he':(fun i:Fin (n+1)=> -((σ i.rev:NNReal):ℝ))=(fun i=>(-(r:ℝ))+(τ i:ℝ)):=by
    funext i
    simp [σ,NNReal.coe_sub (hr i)]
    ring
  calc
    _=asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) n (fun i=>(-(r:ℝ))+(τ i:ℝ)) (fun i j h=>add_le_add_left (by exact_mod_cast hτ.monotone h) _) := by congr 1
    _=_:=asepFiniteRangeFiniteGridTranslate _ _ _ _ _ _ n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ.monotone h) (-(r:ℝ))

#print axioms asepFiniteRangeFiniteGridTranslate
#print axioms asepFiniteRangeMarkedEnvRegularizedFiniteGrid
#print axioms asepFiniteRangeMarkedEnvRegularizedReversedFiniteGrid
end
end ASEPTwoPin
