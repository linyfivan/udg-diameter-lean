module

public import ArcChildAggregateBudgetAudit
public import PaddedEnvelopeBridgeAudit

namespace BaselineAudit

open Set

public theorem representsLowerHeight_center_unique {R : ℝ} {f : ℝ → ℝ} {c c' : ℝ × ℝ} {x y : ℝ}
    (xy : x < y)
    (hx : representsLowerHeight R f c x) (hy : representsLowerHeight R f c y)
    (hx' : representsLowerHeight R f c' x) (hy' : representsLowerHeight R f c' y) : c = c' := by
  obtain ⟨gx, ex⟩ := hx
  obtain ⟨gy, ey⟩ := hy
  obtain ⟨gx', ex'⟩ := hx'
  obtain ⟨gy', ey'⟩ := hy'
  rcases lt_trichotomy c.1 c'.1 with lt | eq | gt
  · exact absurd (lowerCircularArc_crossing_unique lt gx gx' gy gy' (ex.trans ex'.symm)
      (ey.trans ey'.symm)) xy.ne
  · have same := lowerCircularArc_sameAbscissa R c.1 c.2 c'.2 x
    rw [ex] at same
    rw [eq, ex'] at same
    exact Prod.ext eq (by linarith)
  · exact absurd (lowerCircularArc_crossing_unique gt gx' gx gy' gy (ex'.trans ex.symm)
      (ey'.trans ey.symm)) xy.ne

public theorem arcChain_length_le {R : ℝ} {f g : ℝ → ℝ} :
    ∀ (D C : List (ℝ × (ℝ × ℝ))) (lo hi : ℝ),
      (∀ x ∈ Icc lo hi, f x = g x) →
      arcEndListValid (representsLowerHeight R f) lo hi C →
      C.IsChain (fun a b ↦ a.2 ≠ b.2) →
      arcEndListValid (representsLowerHeight R g) lo hi D →
      C.length ≤ D.length
  | [], C, lo, hi, _, vC, _, vD => by
    cases C with
    | nil => exact le_rfl
    | cons c C' =>
      have eq : lo = hi := vD
      have h1 := vC.1
      have h2 := vC.2.1
      rw [eq] at h1
      exact absurd h1 (not_lt.mpr h2)
  | d :: D', C, lo, hi, agree, vC, chain, vD => by
    cases C with
    | nil => exact Nat.zero_le _
    | cons c C' =>
      obtain ⟨cPos, cTop, cRep, cTail⟩ := vC
      obtain ⟨dPos, dTop, dRep, dTail⟩ := vD
      have dRepF : ∀ x ∈ Icc lo d.1, representsLowerHeight R f d.2 x := fun x hx ↦
        ⟨(dRep x hx).1, (dRep x hx).2.trans (agree x ⟨hx.1, hx.2.trans dTop⟩).symm⟩
      rcases lt_trichotomy d.1 c.1 with early | same | late
      · have trimmed : arcEndListValid (representsLowerHeight R f) d.1 hi (c :: C') :=
          ⟨early, cTop, fun x hx ↦ cRep x ⟨dPos.le.trans hx.1, hx.2⟩, cTail⟩
        have ih := arcChain_length_le D' (c :: C') d.1 hi
          (fun x hx ↦ agree x ⟨dPos.le.trans hx.1, hx.2⟩) trimmed chain dTail
        exact ih.trans (Nat.le_succ _)
      · have tailChain : C'.IsChain (fun a b ↦ a.2 ≠ b.2) := (List.isChain_cons.mp chain).2
        have ih := arcChain_length_le D' C' c.1 hi
          (fun x hx ↦ agree x ⟨cPos.le.trans hx.1, hx.2⟩) cTail tailChain (same ▸ dTail)
        simpa using ih
      · exfalso
        cases C' with
        | nil =>
          have top : c.1 = hi := cTail
          rw [top] at late
          exact absurd late (not_lt.mpr dTop)
        | cons c2 C'' =>
          obtain ⟨c2Pos, _, c2Rep, _⟩ := cTail
          have differ : c.2 ≠ c2.2 := (List.isChain_cons.mp chain).1 c2 (by simp)
          have m : c.1 < min c2.1 d.1 := lt_min c2Pos late
          have left : c.2 = d.2 :=
            representsLowerHeight_center_unique (lt_min cPos dPos)
              (cRep lo ⟨le_rfl, cPos.le⟩) (cRep _ ⟨(lt_min cPos dPos).le, min_le_left _ _⟩)
              (dRepF lo ⟨le_rfl, dPos.le⟩) (dRepF _ ⟨(lt_min cPos dPos).le, min_le_right _ _⟩)
          have right : c2.2 = d.2 :=
            representsLowerHeight_center_unique m
              (c2Rep c.1 ⟨le_rfl, c2Pos.le⟩) (c2Rep _ ⟨m.le, min_le_left _ _⟩)
              (dRepF c.1 ⟨cPos.le, late.le⟩) (dRepF _ ⟨cPos.le.trans m.le, min_le_right _ _⟩)
          exact differ (left.trans right.symm)

#print axioms representsLowerHeight_center_unique
#print axioms arcChain_length_le

public theorem coalescedAggregate_length_le {I : Type*} (wantMin : Bool) (R lo hi : ℝ) (positive : lo < hi)
    (children : Finset I) (nonempty : children.Nonempty)
    (pieces : I → List (ℝ × (ℝ × ℝ))) (value : I → ℝ → ℝ)
    (continuous : ∀ i ∈ children, Continuous (value i))
    (valid : ∀ i ∈ children, arcEndListValid (representsLowerHeight R (value i)) lo hi (pieces i))
    (acc : List (ℝ × (ℝ × ℝ)))
    (accValid : arcEndListValid
      (representsLowerHeight R (finiteArcFamilyHeight wantMin children nonempty value)) lo hi acc)
    (accChain : acc.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    acc.length ≤ arcChainSizeBound (∑ i ∈ children, (pieces i).length) := by
  obtain ⟨outValid, outSize⟩ := finiteArcChainEnvelope_spec wantMin R lo hi positive children nonempty
    pieces value continuous valid
  exact (arcChain_length_le _ acc lo hi (fun _ _ ↦ rfl) accValid accChain outValid).trans outSize

#print axioms coalescedAggregate_length_le

public theorem arcFieldPieceCount_le_of_same_target {R lo hi : ℝ}
    {m c : Option (List (ℝ × (ℝ × ℝ)))} {target : ℝ → WithTop ℝ}
    (mv : arcFieldRepresents R lo hi m target) (cv : arcFieldRepresents R lo hi c target)
    (normal : ∀ pieces, m = some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    arcFieldPieceCount m ≤ arcFieldPieceCount c := by
  cases m with
  | none => simp [arcFieldPieceCount]
  | some ms =>
    cases c with
    | none =>
      obtain ⟨h, _, _, eq⟩ := mv
      have top : target lo = ⊤ := cv lo
      rw [eq lo] at top
      exact absurd top WithTop.coe_ne_top
    | some cs =>
      obtain ⟨f, _, fv, feq⟩ := mv
      obtain ⟨g, _, gv, geq⟩ := cv
      have agree : ∀ x ∈ Icc lo hi, f x = g x := fun x _ ↦
        WithTop.coe_injective ((feq x).symm.trans (geq x))
      exact arcChain_length_le cs ms lo hi agree fv (normal ms rfl) gv

#print axioms arcFieldPieceCount_le_of_same_target

private theorem coalesceArcEndsFrom_headChain {A : Type*} [DecidableEq A]
    (pending : ℝ × A) (tail : List (ℝ × A)) :
    ∃ head rest, coalesceArcEndsFrom pending tail = head :: rest ∧ head.2 = pending.2 ∧
      (head :: rest).IsChain (fun a b ↦ a.2 ≠ b.2) := by
  induction tail generalizing pending with
  | nil => exact ⟨pending, [], rfl, rfl, by simp⟩
  | cons next rest ih =>
    obtain ⟨head, rest, eq, payload, chain⟩ := ih next
    simp only [coalesceArcEndsFrom]
    by_cases same : pending.2 = next.2
    · rw [ite_eq_left same]
      exact ⟨head, rest, eq, payload.trans same.symm, chain⟩
    · rw [ite_eq_right same, eq]
      refine ⟨pending, head :: rest, rfl, rfl, List.isChain_cons.mpr ⟨?_, chain⟩⟩
      intro z mem
      have eq : head = z := by simpa using mem
      rw [← eq, payload]
      exact same

public theorem coalesceArcEnds_isChain {A : Type*} [DecidableEq A] (pieces : List (ℝ × A)) :
    (coalesceArcEnds pieces).IsChain (fun a b ↦ a.2 ≠ b.2) := by
  cases pieces with
  | nil => simp [coalesceArcEnds]
  | cons first rest =>
    obtain ⟨head, suffix, eq, _, chain⟩ := coalesceArcEndsFrom_headChain first rest
    rw [coalesceArcEnds, eq]
    exact chain

public theorem coalesceMergeLowerEnvelopeLists_isChain (wantMin : Bool) (R lo : ℝ)
    (left right : List (ℝ × (ℝ × ℝ))) :
    (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo left right)).IsChain
      (fun a b ↦ a.2 ≠ b.2) :=
  coalesceArcEnds_isChain _

public theorem coalesceMergeLowerEnvelopeLists_spec (wantMin : Bool) (R lo hi : ℝ) (f g : ℝ → ℝ)
    (left right : List (ℝ × (ℝ × ℝ)))
    (lv : arcEndListValid (representsLowerHeight R f) lo hi left)
    (rv : arcEndListValid (representsLowerHeight R g) lo hi right) :
    let out := coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo left right)
    arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi out ∧
      out.IsChain (fun a b ↦ a.2 ≠ b.2) ∧ out.length ≤ 2 * (left.length + right.length) := by
  obtain ⟨valid, count⟩ := mergeLowerEnvelopeLists_spec wantMin R lo hi f g left right lv rv
  obtain ⟨coalesced, sub, chain⟩ := coalesceArcEnds_spec _ lo hi _ valid
  exact ⟨coalesced, chain, sub.length_le.trans count⟩

public theorem LowerEnvelopeMergeTree.envelope_isChain (t : LowerEnvelopeMergeTree)
    (wantMin : Bool) (R lo hi : ℝ) :
    (t.envelope wantMin R lo hi).IsChain (fun a b ↦ a.2 ≠ b.2) := by
  cases t with
  | leaf p => simp [LowerEnvelopeMergeTree.envelope]
  | join l r => exact coalesceArcEnds_isChain _

public theorem pairMergeEnvelopes_isChain (wantMin : Bool) (R lo : ℝ) :
    ∀ envs : List (List (ℝ × (ℝ × ℝ))), (∀ e ∈ envs, e.IsChain (fun a b ↦ a.2 ≠ b.2)) →
      ∀ e ∈ pairMergeEnvelopes wantMin R lo envs, e.IsChain (fun a b ↦ a.2 ≠ b.2)
  | [], chains => chains
  | [_], chains => chains
  | a :: b :: rest, chains => by
    intro e mem
    simp only [pairMergeEnvelopes, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact coalesceArcEnds_isChain _
    · exact pairMergeEnvelopes_isChain wantMin R lo rest
        (fun e he ↦ chains e (by simp [he])) e mem

public theorem pairMergeEnvelopes_iterate_isChain (wantMin : Bool) (R lo : ℝ) (k : ℕ) :
    ∀ envs : List (List (ℝ × (ℝ × ℝ))), (∀ e ∈ envs, e.IsChain (fun a b ↦ a.2 ≠ b.2)) →
      ∀ e ∈ (pairMergeEnvelopes wantMin R lo)^[k] envs, e.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  induction k with
  | zero => intro envs chains; simpa using chains
  | succ k ih =>
    intro envs chains
    rw [Function.iterate_succ_apply']
    exact pairMergeEnvelopes_isChain wantMin R lo _ (ih envs chains)

public theorem paddedEnvelopeRounds_isChain (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) :
    ∀ pieces ∈ ((pairMergeEnvelopes wantMin R lo)^[Nat.clog 2 centers.length]
        ((padCenters centers).map fun p ↦ [(hi, p)])).head?,
      pieces.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  intro pieces mem
  refine pairMergeEnvelopes_iterate_isChain wantMin R lo _ _ ?_ pieces (List.mem_of_mem_head? mem)
  intro e he
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
  simp

public theorem envelopePlan_isChain (wantMin : Bool) (R lo hi : ℝ)
    (plan : Option LowerEnvelopeMergeTree) :
    ∀ pieces, plan.map (fun t ↦ t.envelope wantMin R lo hi) = some pieces →
      pieces.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  intro pieces eq
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp eq
  exact t.envelope_isChain wantMin R lo hi

public theorem paddedLowerEnvelopePlan_isChain (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) :
    ∀ pieces, (paddedLowerEnvelopePlan centers).map (fun t ↦ t.envelope wantMin R lo hi) =
      some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2) :=
  envelopePlan_isChain wantMin R lo hi _

public theorem bottomUpLowerEnvelopeTree_isChain (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) :
    ∀ pieces, (bottomUpLowerEnvelopeTree centers).map (fun t ↦ t.envelope wantMin R lo hi) =
      some pieces → pieces.IsChain (fun a b ↦ a.2 ≠ b.2) :=
  envelopePlan_isChain wantMin R lo hi _

public theorem buildOwnArcFieldPadded_isChain {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) :
    ∀ pieces, buildOwnArcFieldPadded records center R lo hi = some pieces →
      pieces.IsChain (fun a b ↦ a.2 ≠ b.2) :=
  envelopePlan_isChain true R lo hi _

public theorem buildOwnArcField_isChain {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) :
    ∀ pieces, buildOwnArcField records center R lo hi = some pieces →
      pieces.IsChain (fun a b ↦ a.2 ≠ b.2) :=
  envelopePlan_isChain true R lo hi _

#print axioms coalesceArcEnds_isChain
#print axioms coalesceMergeLowerEnvelopeLists_isChain
#print axioms coalesceMergeLowerEnvelopeLists_spec
#print axioms LowerEnvelopeMergeTree.envelope_isChain
#print axioms pairMergeEnvelopes_isChain
#print axioms pairMergeEnvelopes_iterate_isChain
#print axioms paddedEnvelopeRounds_isChain
#print axioms envelopePlan_isChain
#print axioms paddedLowerEnvelopePlan_isChain
#print axioms bottomUpLowerEnvelopeTree_isChain
#print axioms buildOwnArcFieldPadded_isChain
#print axioms buildOwnArcField_isChain

end BaselineAudit
