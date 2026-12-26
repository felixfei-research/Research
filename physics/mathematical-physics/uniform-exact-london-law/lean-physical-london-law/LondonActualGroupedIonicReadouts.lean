import LondonActualSubgroupExterior
import LondonActualLiteralDefectDecomposition
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T I P:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype I][DecidableEq I][Fintype P][DecidableEq P]

def londonDefectAssignedPosition (Y:P→E)(home:T→Option P)(q:(S⊕T)→E)(t:T):E:=
  (home t).elim 0 Y+q (Sum.inr t)

def londonIonicAttractionDensity (Y:P→E)(home:T→Option P)(i:P)(q:(S⊕T)→E):ℝ:=
  ∑t:T,if home t=some i then londonCoulombKernel (Y i) (londonDefectAssignedPosition Y home q t) else 0

def londonDefectShellDensity (home:T→Option P)(k:Option P)(W:E→ℝ)(q:(S⊕T)→E):ℝ:=
  ∑j:Subtype (londonDefectSelection (S:=S) home k),W (q j.1)

lemma london_selected_fiber_sum (home:T→Option P)(k:Option P)(f:(S⊕T)→ℝ):
    (∑j:Subtype (londonDefectSelection (S:=S) home k),f j.1)=∑t:T,if home t=k then f (Sum.inr t) else 0:=by
  calc
    _=∑t:{t:T//home t=k},f (Sum.inr t.1):=(londonDefectSelectedEquiv (S:=S) home k).sum_comp (fun j=>f j.1) |>.symm
    _=∑t∈Finset.univ.filter (fun t:T=>home t=k),f (Sum.inr t):=by rw [←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
    _=_:=Finset.sum_filter _ _

lemma london_selected_ionic_attraction (Y:P→E)(home:T→Option P)(i:P)(q:(S⊕T)→E):
    (∑j:Subtype (londonDefectSelection (S:=S) home (some i)),‖q j.1‖⁻¹)=londonIonicAttractionDensity Y home i q:=by
  rw [london_selected_fiber_sum home (some i) (fun j=>‖q j‖⁻¹)]
  unfold londonIonicAttractionDensity
  apply Finset.sum_congr rfl;intro t _
  by_cases h:home t=some i
  · simp only [h,if_true,londonDefectAssignedPosition,Option.elim_some,londonCoulombKernel]
    rw [show Y i-(Y i+q (Sum.inr t))= -q (Sum.inr t) by abel,norm_neg]
  · simp [h]

lemma london_selected_ionic_reserve (Y:P→E)(home:T→Option P)(i:P)(q:(S⊕T)→E):
    (1/4:ℝ)*(∑j:Subtype (londonDefectSelection (S:=S) home (some i)),
      ∑k:Subtype (londonDefectSelection (S:=S) home (some i)),‖q j.1-q k.1‖⁻¹)=
      londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i:=by
  rw [london_defect_reserve_full]
  congr 1
  have H(L:S⊕T):
      (∑k:Subtype (londonDefectSelection (S:=S) home (some i)),‖q L-q k.1‖⁻¹)=
        ∑t:T,if home t=some i then ‖q L-q (Sum.inr t)‖⁻¹ else 0:=london_selected_fiber_sum home (some i) (fun k : S⊕T=>‖q L-q k‖⁻¹)
  simp_rw [H]
  rw [london_selected_fiber_sum home (some i) (fun L=>∑t:T,if home t=some i then ‖q L-q (Sum.inr t)‖⁻¹ else 0)]
  apply Finset.sum_congr rfl;intro t _
  by_cases ht:home t=some i
  · simp only [ht,if_true,true_and]
    apply Finset.sum_congr rfl;intro k _
    by_cases hk:home k=some i
    · simp only [ht,hk,if_true,londonCoulombKernel,londonDefectAssignedPosition,Option.elim_some]
      rw [show Y i+q (Sum.inr t)-(Y i+q (Sum.inr k))=q (Sum.inr t)-q (Sum.inr k) by abel]
    · simp [hk]
  · simp [ht]

lemma london_selected_ionic_card (home:T→Option P)(i:P):
    Fintype.card (Subtype (londonDefectSelection (S:=S) home (some i)))=londonIonicElectronCount home i:=by
  rw [london_defect_selected_card,Fintype.card_subtype];rfl

def londonIonicGroupForm (b:I→E)(Y:P→E)(home:T→Option P)(W:P→E→ℝ)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)(i:P):ℝ:=
  londonSpinKineticSub μ b Ψ (Subtype.val:Subtype (londonDefectSelection (S:=S) home (some i))→S⊕T)+
    ((londonIonicElectronCount home i:ℝ)/2)*londonSpinfulMass μ Ψ-
    londonSpinWeighted μ Ψ (londonIonicAttractionDensity Y home i)+
    londonSpinWeighted μ Ψ (fun q=>londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i)-
    londonSpinWeighted μ Ψ (londonDefectShellDensity home (some i) (W i))

def londonExteriorGroupForm (b:I→E)(home:T→Option P)(W:E→ℝ)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ):ℝ:=
  londonSpinKineticSub μ b Ψ (Subtype.val:Subtype (londonDefectSelection (S:=S) home none)→S⊕T)+
    ((Fintype.card {t:T//home t=none}:ℝ)/2)*londonSpinfulMass μ Ψ-
    londonSpinWeighted μ Ψ (londonDefectShellDensity home none W)

/-- The actual group lower estimates hold directly on the global
relabelled wave, in the same local potentials and reserved repulsion
that occur in the full Coulomb decomposition. -/
theorem actual_london_grouped_ionic_lower (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃θ c:ℝ,0<θ ∧ θ<1/2 ∧ 0<c ∧
    ∀(S T P:Type v)[Fintype S][DecidableEq S][Fintype T][DecidableEq T][Fintype P][DecidableEq P],
    ∀(Y:P→E)(home:T→Option P)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ),
    (∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))→(∀σ,HasCompactSupport (fun q=>Ψ q σ))→
    (∀t k:T,t≠k→home t=home k→∀q σ,Ψ (fun a=>q (Equiv.swap (Sum.inr t) (Sum.inr k) a))
      (fun a=>σ (Equiv.swap (Sum.inr t) (Sum.inr k) a))= -Ψ q σ)→
    ∀W:P→E→ℝ,(∀i,Continuous (W i))→∀d:P→ℝ,(∀i,0≤d i ∧ d i≤c/8)→(∀i x,0≤W i x ∧ W i x≤d i)→
    ∀e:P→ℝ,(∀i,|e i|≤c/4)→(∀i,londonIonicElectronCount home i≠1)→
    (∀i,(e i+θ*((londonIonicElectronCount home i:ℝ)-1)+(c/2)*|((londonIonicElectronCount home i:ℝ)-1)|)*londonSpinfulMass μ Ψ≤
      londonIonicGroupForm μ b Y home W Ψ i):=by
  obtain ⟨θ,c,hθ,hθ1,hc,hI⟩:=actual_london_general_subgroup_ionic μ hDim b
  refine ⟨θ,c,hθ,hθ1,hc,?_⟩
  intro S T P _ _ _ _ _ _ Y home Ψ hΨ hΨS hAnti W hW d hd hB e he hn i
  let p:=londonDefectSelection (S:=S) home (some i)
  have hA(j k:Subtype p)(hjk:j≠k)(q:(S⊕T)→E)(σ:(S⊕T)→Fin 2):
      Ψ (fun a=>q (Equiv.swap j.1 k.1 a)) (fun a=>σ (Equiv.swap j.1 k.1 a))= -Ψ q σ:=by
    obtain ⟨j,hj⟩:=j;obtain ⟨k,hk⟩:=k
    cases j with
    | inl a=>exact False.elim hj
    | inr t=>
      cases k with
      | inl a=>exact False.elim hk
      | inr l=>
        have ht:home t=some i:=hj
        have hl:home l=some i:=hk
        exact hAnti t l (fun H=>hjk (Subtype.ext (congrArg Sum.inr H))) (ht.trans hl.symm) q σ
  have hCard:Fintype.card (Subtype p)=londonIonicElectronCount home i:=london_selected_ionic_card home i
  have H:=hI (S⊕T) p (hCard.symm ▸ hn i) Ψ hΨ hΨS hA (W i) (hW i) (d i) (hd i).1 (hd i).2 (hB i) (e i) (he i)
  unfold londonIonicGroupForm
  change _≤londonSpinKineticSub μ b Ψ (Subtype.val:Subtype p→S⊕T)+_ -_+_ -_
  rw [hCard] at H
  simp_rw [show (fun q:(S⊕T)→E=>∑j:Subtype p,‖q j.1‖⁻¹)=londonIonicAttractionDensity Y home i from funext (london_selected_ionic_attraction Y home i),
    show (fun q:(S⊕T)→E=>(1/4:ℝ)*(∑j:Subtype p,∑k:Subtype p,‖q j.1-q k.1‖⁻¹))=(fun q=>londonIonicReservedRepulsion (londonDefectAssignedPosition Y home q) home i) from funext (london_selected_ionic_reserve Y home i)] at H
  exact H

lemma actual_london_grouped_exterior_lower (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (home:T→Option P)(Ψ:((S⊕T)→E)→((S⊕T)→Fin 2)→ℂ)
    (hΨ:∀σ,ContDiff ℝ 1 (fun q=>Ψ q σ))(hΨS:∀σ,HasCompactSupport (fun q=>Ψ q σ))
    (W:E→ℝ)(hW:Continuous W){d:ℝ}(hd:0≤d)(hB:∀x,0≤W x ∧ W x≤d):
    ((1/2:ℝ)-d)*(Fintype.card {t:T//home t=none}:ℝ)*londonSpinfulMass μ Ψ≤londonExteriorGroupForm μ b home W Ψ:=by
  have H:=actual_london_general_subgroup_exterior μ hDim b (londonDefectSelection (S:=S) home none) Ψ hΨ hΨS W hW hd hB
  rw [london_defect_selected_card] at H
  exact H

#print axioms actual_london_grouped_ionic_lower
#print axioms actual_london_grouped_exterior_lower
end
end LondonLower
