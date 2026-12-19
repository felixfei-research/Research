import MakTrueFiniteCutFiber
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

theorem true_pwit_fiber_cut_entry (μ : Measure Ω) (g : Ω→PWVertex→ℕ→ℝ) (b : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b*pwCost (g ω) (v,k))))
    (hb : 0≤b) (hX : ∀ ω f,0≤pwCost (g ω) f)
    (hg : ∀ v k,Measurable (fun ω => g ω v k))
    (S : ℝ) (r Rmin : ℕ) (hS : S≤Rmin) (Q : BondShape) (ω : Ω)
    (R D : ℕ) {ε : ℝ} (hε : 0<ε) (i j : FiberIndex Q) :
    let W := pwitPhysicalFiber μ g b arr hs hb hX hg S r Rmin hS Q
    let T := canonicalPWITCut (g ω) b R D (hs ω) (arr ω) hb (hX ω)
    let N := physicalDegreeCut (pwNetwork (g ω) b (hs ω)) (fun f => pwCost (g ω) f≤R)
      (pwitInc (g ω) b R (hs ω) (arr ω)) D
    let f := realPWITBond i.val
    let f' := realPWITBond j.val
    ω∈W.active →
    W.cut ε R D ω i j = alignSign (pwHead f) i.val.1 *
      (if pwTail f∈T.nbr (pwHead f) ∧ pwTail f'∈T.nbr (pwHead f') then
       ⟪pwitOrientedBond (g ω) b f,vertexResolvent N ε (pwitOrientedBond (g ω) b f')⟫_ℝ else 0) *
      alignSign (pwHead f') j.val.1 := by
  classical
  dsimp only
  let W := pwitPhysicalFiber μ g b arr hs hb hX hg S r Rmin hS Q
  let N := pwNetwork (g ω) b (hs ω)
  let P := degreeKeep N (fun f => pwCost (g ω) f≤R)
    (fun u => (pwitInc (g ω) b R (hs ω) (arr ω) u).card) D
  let T := canonicalPWITCut (g ω) b R D (hs ω) (arr ω) hb (hX ω)
  intro hA
  have hA' : ω∈W.active := hA
  have hslot (k : FiberIndex Q) : W.slot ω k=realPWITBond k.val := by
    have hh : chartBondPairs (pwitCostPatch (g ω) (arr ω) S r []) (Function.Embedding.refl _)=Q := hA'
    simp [W,pwitPhysicalFiber,hh]
  have hsign (k : FiberIndex Q) : W.sign ω k=alignSign (pwHead (realPWITBond k.val)) k.val.1 := by
    change alignSign (pwHead (W.slot ω k)) k.val.1=_
    rw [hslot]
  change censorOrient W.active W.sign (fun ω => retainedCutMatrix _ _ ε _) ω i j = _
  simp only [censorOrient,if_pos hA',hsign,hslot]
  have hNbr (f : PWEdge) : pwTail f∈T.nbr (pwHead f) ↔ P f := by
    have hj : joins N (pwHead f) (pwTail f) f := Or.inl ⟨rfl,rfl⟩
    have hu (z : PWEdge) (h : joins N (pwHead f) (pwTail f) z) : z=f :=
      pw_edge_unique _ _ _ _ h hj
    rw [T.mem_nbr_iff]
    exact ⟨fun ⟨z,hz⟩ => hu z hz ▸ z.property,fun hp => ⟨⟨f,hp⟩,hj⟩⟩
  change _ = alignSign (pwHead (realPWITBond i.val)) i.val.1 *
    (if pwTail (realPWITBond i.val)∈T.nbr (pwHead (realPWITBond i.val)) ∧
        pwTail (realPWITBond j.val)∈T.nbr (pwHead (realPWITBond j.val)) then
      ⟪pwitOrientedBond (g ω) b (realPWITBond i.val),vertexResolvent (subNetwork N P) ε
        (pwitOrientedBond (g ω) b (realPWITBond j.val))⟫_ℝ else 0) *
    alignSign (pwHead (realPWITBond j.val)) j.val.1
  simp only [hNbr]
  have hEq : retainedCutMatrix N P ε (fun k : FiberIndex Q => realPWITBond k.val) i j =
      if P (realPWITBond i.val) ∧ P (realPWITBond j.val) then
        ⟪pwitOrientedBond (g ω) b (realPWITBond i.val),vertexResolvent (subNetwork N P) ε
          (pwitOrientedBond (g ω) b (realPWITBond j.val))⟫_ℝ else 0 := by
    by_cases h : P (realPWITBond i.val) ∧ P (realPWITBond j.val)
    · simp only [retainedCutMatrix,dif_pos h,if_pos h,regularized_kernel_is_transfer_current _ hε]
      rfl
    · simp [retainedCutMatrix,h]
  change alignSign (pwHead (realPWITBond i.val)) i.val.1 * retainedCutMatrix N P ε (W.slot ω) i j *
    alignSign (pwHead (realPWITBond j.val)) j.val.1 = _
  rw [funext hslot,hEq]

end MakWindow
