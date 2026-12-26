module

public import LowerEnvelopeMergeAudit
public import ArcSpanRecordMemoryAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public noncomputable def scanLowerEnvelopes (wantMin : Bool) (R : ℝ) :
    ℝ → List (ℝ × (ℝ × ℝ)) → List (ℝ × (ℝ × ℝ)) → List (ℝ × (ℝ × ℝ))
  | lo, l :: ls, r :: rs =>
    mergeLowerArcSpan wantMin R lo (min l.1 r.1) l.2 r.2 ++
      (if l.1 < r.1 then scanLowerEnvelopes wantMin R (min l.1 r.1) ls (r :: rs)
       else if r.1 < l.1 then scanLowerEnvelopes wantMin R (min l.1 r.1) (l :: ls) rs
       else scanLowerEnvelopes wantMin R (min l.1 r.1) ls rs)
  | _, _, _ => []
termination_by _ ls rs => ls.length + rs.length

public theorem scanLowerEnvelopes_nil_left (wantMin : Bool) (R lo : ℝ) (rs : List (ℝ × (ℝ × ℝ))) :
    scanLowerEnvelopes wantMin R lo [] rs = [] := by
  rw [scanLowerEnvelopes]; simp

public theorem scanLowerEnvelopes_nil_right (wantMin : Bool) (R lo : ℝ) (ls : List (ℝ × (ℝ × ℝ))) :
    scanLowerEnvelopes wantMin R lo ls [] = [] := by
  cases ls <;> rw [scanLowerEnvelopes] <;> simp

@[expose] public noncomputable def scanAdvance (l r : ℝ × (ℝ × ℝ)) (ls rs : List (ℝ × (ℝ × ℝ))) :
    List (ℝ × (ℝ × ℝ)) × List (ℝ × (ℝ × ℝ)) := by
  classical
  exact if l.1 < r.1 then (ls, r :: rs) else if r.1 < l.1 then (l :: ls, rs) else (ls, rs)

public theorem scanLowerEnvelopes_cons (wantMin : Bool) (R lo : ℝ) (l r : ℝ × (ℝ × ℝ))
    (ls rs : List (ℝ × (ℝ × ℝ))) :
    scanLowerEnvelopes wantMin R lo (l :: ls) (r :: rs) =
      mergeLowerArcSpan wantMin R lo (min l.1 r.1) l.2 r.2 ++
        scanLowerEnvelopes wantMin R (min l.1 r.1) (scanAdvance l r ls rs).1 (scanAdvance l r ls rs).2 := by
  rw [scanLowerEnvelopes]
  by_cases a : l.1 < r.1
  · simp [scanAdvance, a]
  · by_cases b : r.1 < l.1 <;> simp [scanAdvance, a, b]

public theorem scanAdvance_length (l r : ℝ × (ℝ × ℝ)) (ls rs : List (ℝ × (ℝ × ℝ))) :
    (scanAdvance l r ls rs).1.length + (scanAdvance l r ls rs).2.length + 1 ≤
      (l :: ls).length + (r :: rs).length := by
  unfold scanAdvance
  split_ifs <;> simp; omega

public theorem scanLowerEnvelopes_eq_resolve (wantMin : Bool) (R : ℝ) (fuel : ℕ) :
    ∀ (lo : ℝ) (left right : List (ℝ × (ℝ × ℝ))), left.length + right.length ≤ fuel →
      scanLowerEnvelopes wantMin R lo left right =
        resolveAlignedLowerArcs wantMin R lo (alignArcEnds fuel left right) := by
  induction fuel with
  | zero =>
    intro lo left right enough
    have l0 : left = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l0
    simp [scanLowerEnvelopes_nil_left, alignArcEnds, resolveAlignedLowerArcs]
  | succ fuel ih =>
    intro lo left right enough
    cases left with
    | nil => simp [scanLowerEnvelopes_nil_left, alignArcEnds, resolveAlignedLowerArcs]
    | cons l ls =>
      cases right with
      | nil => simp [scanLowerEnvelopes_nil_right, alignArcEnds, resolveAlignedLowerArcs]
      | cons r rs =>
        simp only [List.length_cons] at enough
        rw [scanLowerEnvelopes]
        simp only [alignArcEnds, resolveAlignedLowerArcs]
        by_cases a : l.1 < r.1
        · simp only [a, ite_true]
          rw [ih _ _ _ (by simp; omega)]
        · by_cases b : r.1 < l.1
          · simp only [a, b, ite_true, ite_false]
            rw [ih _ _ _ (by simp; omega)]
          · simp only [a, b, ite_false]
            rw [ih _ _ _ (by omega)]

public theorem mergeLowerEnvelopeLists_eq_scan (wantMin : Bool) (R lo : ℝ)
    (left right : List (ℝ × (ℝ × ℝ))) :
    mergeLowerEnvelopeLists wantMin R lo left right = scanLowerEnvelopes wantMin R lo left right :=
  (scanLowerEnvelopes_eq_resolve wantMin R _ lo left right le_rfl).symm

@[expose] public def ArcRecordWords {w : ℕ} (memory : BitVec w → Option (Value w)) :
    ℕ → ℕ → List (ℝ × (ℝ × ℝ)) → Prop
  | _, _, [] => True
  | endpoint, center, (stop, a, b) :: tail =>
    memory (BitVec.ofNat w endpoint) = some (.real stop) ∧
    memory (BitVec.ofNat w center) = some (.real a) ∧
    memory (BitVec.ofNat w (center + 1)) = some (.real b) ∧
    ArcRecordWords memory (endpoint + 1) (center + 2) tail

public theorem ArcRecordWords.congr {w : ℕ} {before after : BitVec w → Option (Value w)}
    {endpoint center : ℕ} {records : List (ℝ × (ℝ × ℝ))}
    (same : ∀ s, (s ∈ Ico endpoint (endpoint + records.length) ∨
      s ∈ Ico center (center + 2 * records.length)) →
        after (BitVec.ofNat w s) = before (BitVec.ofNat w s))
    (words : ArcRecordWords before endpoint center records) :
    ArcRecordWords after endpoint center records := by
  induction records generalizing endpoint center with
  | nil => trivial
  | cons head tail ih =>
    rcases head with ⟨stop, a, b⟩
    obtain ⟨e, c, d, rest⟩ := words
    simp only [List.length_cons] at same
    refine ⟨(same _ (Or.inl ⟨le_rfl, by omega⟩)).trans e,
      (same _ (Or.inr ⟨le_rfl, by omega⟩)).trans c,
      (same _ (Or.inr ⟨by omega, by omega⟩)).trans d, ih ?_ rest⟩
    intro s hs
    apply same
    rcases hs with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

public theorem ArcRecordWords.head {w : ℕ} {memory : BitVec w → Option (Value w)}
    {endpoint center : ℕ} {l : ℝ × (ℝ × ℝ)} {tail : List (ℝ × (ℝ × ℝ))}
    (words : ArcRecordWords memory endpoint center (l :: tail)) :
    memory (BitVec.ofNat w endpoint) = some (.real l.1) ∧
    memory (BitVec.ofNat w center) = some (.real l.2.1) ∧
    memory (BitVec.ofNat w (center + 1)) = some (.real l.2.2) ∧
    ArcRecordWords memory (endpoint + 1) (center + 2) tail := by
  rcases l with ⟨stop, a, b⟩
  exact words

public theorem arcRecordWords_append {w : ℕ} {memory : BitVec w → Option (Value w)}
    {endpoint center : ℕ} {first second : List (ℝ × (ℝ × ℝ))}
    (a : ArcRecordWords memory endpoint center first)
    (b : ArcRecordWords memory (endpoint + first.length) (center + 2 * first.length) second) :
    ArcRecordWords memory endpoint center (first ++ second) := by
  induction first generalizing endpoint center with
  | nil => simpa using b
  | cons head tail ih =>
    rcases head with ⟨stop, x, y⟩
    obtain ⟨e, c, d, rest⟩ := a
    refine ⟨e, c, d, ih rest ?_⟩
    simp only [List.length_cons] at b
    have h1 : endpoint + 1 + tail.length = endpoint + (tail.length + 1) := by omega
    have h2 : center + 2 + 2 * tail.length = center + 2 * (tail.length + 1) := by omega
    rw [h1, h2]
    exact b

public theorem writeArcSpanRecords_words {w endpoint center : ℕ}
    {memory : BitVec w → Option (Value w)} (pieces : List (ℝ × (ℝ × ℝ)))
    (endFits : endpoint + pieces.length ≤ 2 ^ w) (centerFits : center + 2 * pieces.length ≤ 2 ^ w)
    (separate : Disjoint (Ico endpoint (endpoint + pieces.length)) (Ico center (center + 2 * pieces.length))) :
    ArcRecordWords (writeArcSpanRecords endpoint center memory pieces) endpoint center pieces := by
  have get := writeArcSpanRecords_get (memory := memory) pieces endFits centerFits separate
  suffices ∀ (i : ℕ) (rest : List (ℝ × (ℝ × ℝ))) (total : i + rest.length = pieces.length),
      (∀ j (h : j < rest.length), rest[j] = pieces[i + j]'(by omega)) →
      ArcRecordWords (writeArcSpanRecords endpoint center memory pieces) (endpoint + i) (center + 2 * i) rest by
    simpa using this 0 pieces (by simp) (by simp)
  intro i rest
  induction rest generalizing i with
  | nil => intros; trivial
  | cons head tail ih =>
    intro total agree
    simp only [List.length_cons] at total
    have first := agree 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at first
    obtain ⟨e, c, d⟩ := get i (by omega)
    rcases head with ⟨stop, a, b⟩
    simp only [← first] at e c d
    refine ⟨e, c, d, ?_⟩
    have := ih (i + 1) (by omega) (fun j h ↦ by
      have := agree (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    simpa [Nat.mul_add, Nat.add_assoc] using this

#print axioms scanLowerEnvelopes_cons
#print axioms scanLowerEnvelopes_eq_resolve
#print axioms mergeLowerEnvelopeLists_eq_scan
#print axioms writeArcSpanRecords_words

end BaselineAudit
