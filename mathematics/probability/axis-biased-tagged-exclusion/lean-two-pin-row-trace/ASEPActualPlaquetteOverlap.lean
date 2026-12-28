import ASEPActualPlaquetteCloudGeometry
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section
open ASEPPlaquette
abbrev Patch := ℕ×Finset Site
abbrev PatchTerm := Σ _ : Patch, Σ _ : State, Fin 4

def patchTerms (n:ℕ) (D:Finset Patch) : Finset PatchTerm := D.sigma (fun p=>(sector (n-p.2.card)).sigma (fun _=>Finset.univ))

def patchToRow (e:PatchTerm) : (Site×Site)×Finset Site :=
  (orientedPlaquetteEdge (e.1.1,e.2.2),liftCloud e.1.1 e.1.2 e.2.1)

theorem patchToRow_inj (n:ℕ) (D:Finset Patch) (hD:∀ p∈D,Disjoint p.2 (qVertices p.1)) :
    Set.InjOn patchToRow ↑(patchTerms n D) := by
  intro e he e' he' hh
  have h₁:=congrArg (fun p:(Site×Site)×Finset Site=>p.1) hh
  have hdir:=orientedPlaquetteEdge_inj h₁
  have hj:=congrArg Prod.fst hdir
  have hi:=congrArg Prod.snd hdir
  have hc:=congrArg (fun p:(Site×Site)×Finset Site=>p.2) hh
  have hd:=hD e.1 (Finset.mem_sigma.mp he).1
  have hd':=hD e'.1 (Finset.mem_sigma.mp he').1
  rcases e with ⟨⟨j,A⟩,B,i⟩;rcases e' with ⟨⟨k,A'⟩,B',i'⟩
  change j=k at hj;change i=i' at hi;subst k;subst i'
  change liftCloud j A B=liftCloud j A' B' at hc
  have hh':(A,B)=(A',B'):=lift_injective j (x₁:=(A,B)) (x₂:=(A',B')) hd hd' hc
  have ha:=congrArg Prod.fst hh';have hb:=congrArg Prod.snd hh'
  simp only at ha hb;subst A';subst B';rfl

def patchEnergySum (n:ℕ) (f:Finset Site→ℂ) (D:Finset Patch) : ℝ :=
  ∑ p∈D,localEnergy (n-p.2.card) (fun B=>f (liftCloud p.1 p.2 B))

theorem patchEnergy_nonneg (n:ℕ) (f:Finset Site→ℂ) (D:Finset Patch) : 0≤patchEnergySum n f D:=Finset.sum_nonneg fun _ _=>localEnergy_nonneg _ _

/-- Oriented edges of adjacent plaquettes do not overlap; actual exterior spectator decomposition preserves degree. -/
theorem actualPatchEnergyOverlap (n:ℕ) (f:Finset Site→ℂ) (D:Finset Patch)
    (hD:∀ p∈D,Disjoint p.2 (qVertices p.1)) (hcard:∀ p∈D,p.2.card≤n) :
    ENNReal.ofReal (patchEnergySum n f D)≤conveyorRowsEnergy n f := by
  classical
  unfold patchEnergySum localEnergy
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  unfold conveyorRowsEnergy
  let E:=patchTerms n D
  let G : (Site×Site)×Finset Site→ℝ≥0∞:=fun e=>if rowBond e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal (‖f e.2-f (swapSet e.1.1 e.1.2 e.2)‖^2) else 0
  apply le_trans _ (ENNReal.sum_le_tsum (E.image patchToRow) (f:=G))
  rw [Finset.sum_image (patchToRow_inj n D hD)]
  simp only [E,patchTerms,Finset.sum_sigma]
  apply Finset.sum_le_sum;intro p hp
  apply Finset.sum_le_sum;intro B hB
  apply Finset.sum_le_sum;intro i hi
  have hrow:=qEdge_rowBond p.1 i
  have hc:B.card=n-p.2.card:=by simpa [sector] using hB
  have hcl:(liftCloud p.1 p.2 B).card=n:=by
    have hh:=hcard p hp
    rw [lift_card _ _ _ (hD p hp),hc];omega
  change ENNReal.ofReal (‖f (liftCloud p.1 p.2 (lswap i B))-f (liftCloud p.1 p.2 B)‖^2)≤ if rowBond (qSite p.1 i) (qSite p.1 (next i)) ∧ (liftCloud p.1 p.2 B).card=n then ENNReal.ofReal (‖f (liftCloud p.1 p.2 B)-f (swapSet (qSite p.1 i) (qSite p.1 (next i)) (liftCloud p.1 p.2 B))‖^2) else 0
  rw [if_pos ⟨hrow,hcl⟩,swap_liftCloud p.1 p.2 B (hD p hp) i,norm_sub_rev]

def patchSkewSum (n:ℕ) (f g:Finset Site→ℂ) (D:Finset Patch) : ℂ :=
  ∑ p∈D,localSkew (n-p.2.card) (fun B=>f (liftCloud p.1 p.2 B)) (fun B=>g (liftCloud p.1 p.2 B))

theorem patchSkew_norm (n:ℕ) (f g:Finset Site→ℂ) (D:Finset Patch) :
    ‖patchSkewSum n f g D‖≤4608*Real.sqrt (patchEnergySum n g D)*Real.sqrt (patchEnergySum n f D) := by
  unfold patchSkewSum
  apply (norm_sum_le _ _).trans
  have hsum := Finset.sum_le_sum (s:=D) (fun p hp=>actualPlaquetteSector (n-p.2.card) (fun B=>f (liftCloud p.1 p.2 B)) (fun B=>g (liftCloud p.1 p.2 B)))
  apply hsum.trans
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq D (fun p=>Real.sqrt (localEnergy (n-p.2.card) (fun B=>g (liftCloud p.1 p.2 B)))) (fun p=>Real.sqrt (localEnergy (n-p.2.card) (fun B=>f (liftCloud p.1 p.2 B))))
  simp_rw [Real.sq_sqrt (localEnergy_nonneg _ _)] at hcs
  have hnon:0≤(∑ p∈D,Real.sqrt (localEnergy (n-p.2.card) (fun B=>g (liftCloud p.1 p.2 B)))*Real.sqrt (localEnergy (n-p.2.card) (fun B=>f (liftCloud p.1 p.2 B)))):=Finset.sum_nonneg fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc:0≤Real.sqrt (patchEnergySum n g D)*Real.sqrt (patchEnergySum n f D):=mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he: (∑ p∈D,Real.sqrt (localEnergy (n-p.2.card) (fun B=>g (liftCloud p.1 p.2 B)))*Real.sqrt (localEnergy (n-p.2.card) (fun B=>f (liftCloud p.1 p.2 B))))≤Real.sqrt (patchEnergySum n g D)*Real.sqrt (patchEnergySum n f D) := by
    apply (sq_le_sq₀ hnon hc).mp
    rw [mul_pow,Real.sq_sqrt (patchEnergy_nonneg _ _ _),Real.sq_sqrt (patchEnergy_nonneg _ _ _)]
    exact hcs
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem actualGlobalPlaquetteSector (n:ℕ) (f g:Finset Site→ℂ) (D:Finset Patch)
    (hD:∀ p∈D,Disjoint p.2 (qVertices p.1)) (hcard:∀ p∈D,p.2.card≤n) :
    ENNReal.ofReal (‖patchSkewSum n f g D‖^2)≤(4608:ℝ≥0∞)^2*conveyorRowsEnergy n g*conveyorRowsEnergy n f := by
  have h:=ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (patchSkew_norm n f g D))
  have hnon:0≤(4608:ℝ)^2*patchEnergySum n g D:=mul_nonneg (sq_nonneg _) (patchEnergy_nonneg _ _ _)
  rw [mul_pow,mul_pow,Real.sq_sqrt (patchEnergy_nonneg _ _ _),Real.sq_sqrt (patchEnergy_nonneg _ _ _),ENNReal.ofReal_mul hnon,ENNReal.ofReal_mul (sq_nonneg _)] at h
  norm_num at h ⊢
  apply h.trans
  gcongr
  · exact actualPatchEnergyOverlap n g D hD hcard
  · exact actualPatchEnergyOverlap n f D hD hcard

#print axioms patchToRow_inj
#print axioms actualPatchEnergyOverlap
#print axioms actualGlobalPlaquetteSector
end
end ASEPTwoPin
