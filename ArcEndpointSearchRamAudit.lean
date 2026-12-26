module

public import ArcAtomSearchAudit
public import ArcEndLookupAudit
public import RealCutSearchRamAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem arcAtomSearch_microspan_steps {w first last count arrayBase : ℕ}
    {cut : ℕ → ℝ} {a b : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RealCutMemory (fun i ↦ cut (i + 1)) arrayBase count σ.memory)
    (regs : RealCutRegisters σ first (last - first) ((a + b) / 2) arrayBase)
    (sorted : Monotone cut) (indices : first < last) (lastIn : last ≤ count)
    (lastFit : last < 2 ^ w) (twoFit : 2 < 2 ^ w)
    (positive : a < b) (left : cut first ≤ a) (right : b ≤ cut last)
    (noCut : ∀ i, first ≤ i → i ≤ last → cut i ∉ Ioo a b) :
    let sample := (a + b) / 2
    let atom := (arcAtomSearch cut first last sample).1
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep realCutSearch.toProgram) tape (σ.at 0) cursor k
        (out.at realCutSearch.size) cursor ∧
      RealCutRegisters out atom 0 sample arrayBase ∧
      first ≤ atom ∧ atom < last ∧ cut atom ≤ a ∧ b ≤ cut (atom + 1) ∧
      out.memory = σ.memory ∧ k ≤ 13 * Nat.clog 2 (last - first + 1) + 1 := by
  let sample := (a + b) / 2
  have sampleIn : sample ∈ Ioo a b := by
    constructor <;> dsimp [sample] <;> linarith
  have upper : first + (last - first) = last := by omega
  have digits : last - first < 2 ^ Nat.clog 2 (last - first + 1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨k, out, run, result, _, memory, cost⟩ :=
    realCutSearch_steps (tape := tape) (cursor := cursor) array regs
      (upper.trans_le lastIn) (upper.trans_lt lastFit) twoFit digits
  obtain ⟨lowerRank, upperRank, before, after, _⟩ :=
    arcAtomSearch_microspan cut sorted indices left right sampleIn noCut
  exact ⟨k, out, run, result, lowerRank, upperRank, before, after, memory, cost⟩

@[expose] public noncomputable def arcSavedEndpoint {A : Type*}
    (pieces : List (ℝ × A)) (i : ℕ) : ℝ :=
  ((pieces[i]?).map Prod.fst).getD 0

private theorem arcEndListValid_stop_gt {A : Type*} {meaning : A → ℝ → Prop}
    {lo hi : ℝ} {pieces : List (ℝ × A)} (valid : arcEndListValid meaning lo hi pieces)
    (p : ℝ × A) (member : p ∈ pieces) : lo < p.1 := by
  induction pieces generalizing lo with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact valid.1
    · exact valid.1.trans (ih valid.2.2.2 later)

private theorem arcEndLookup_index {A : Type*} (meaning : A → ℝ → Prop) {lo hi x : ℝ}
    (pieces : List (ℝ × A)) (valid : arcEndListValid meaning lo hi pieces)
    (positive : lo < hi) (point : x ∈ Icc lo hi) :
    ∃ (rank : ℕ) (p : ℝ × A), rank < pieces.length ∧ pieces[rank]? = some p ∧
      arcEndLookup x pieces = some p ∧ x ≤ p.1 ∧
      ∀ i < pieces.length, arcSavedEndpoint pieces i < x ↔ i < rank := by
  induction pieces generalizing lo with
  | nil => exact False.elim (positive.ne valid)
  | cons head tail ih =>
    by_cases before : x ≤ head.1
    · refine ⟨0, head, by simp, by simp, by simp [arcEndLookup, before], before, ?_⟩
      intro i fit
      cases i with
      | zero => simp [arcSavedEndpoint, not_lt_of_ge before]
      | succ i =>
        have tailFit : i < tail.length := by simpa using fit
        have later := arcEndListValid_stop_gt valid.2.2.2 tail[i] (List.getElem_mem tailFit)
        simp [arcSavedEndpoint, getElem?_pos tail i tailFit, not_lt_of_ge (before.trans later.le)]
    · have after : head.1 < x := lt_of_not_ge before
      obtain ⟨rank, p, fit, atRank, found, bounds, comparison⟩ :=
        ih valid.2.2.2 (after.trans_le point.2) ⟨after.le, point.2⟩
      refine ⟨rank + 1, p, by simpa using fit, by simpa using atRank,
        by simpa [arcEndLookup, before] using found, bounds, ?_⟩
      intro i fit
      cases i with
      | zero => simp [arcSavedEndpoint, after]
      | succ i =>
        have tailFit : i < tail.length := by simpa using fit
        simpa [arcSavedEndpoint] using comparison i tailFit

public theorem arcEndLookup_steps {A : Type*} (meaning : A → ℝ → Prop)
    {w base : ℕ} {lo hi x : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (pieces : List (ℝ × A)) (valid : arcEndListValid meaning lo hi pieces)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (array : RealCutMemory (arcSavedEndpoint pieces) base pieces.length σ.memory)
    (regs : RealCutRegisters σ 0 pieces.length x base)
    (lengthFit : pieces.length < 2 ^ w) (twoFit : 2 < 2 ^ w) :
    ∃ (k rank : ℕ) (p : ℝ × A) (out : Store w),
      Steps (machineStep realCutSearch.toProgram) tape (σ.at 0) cursor k
        (out.at realCutSearch.size) cursor ∧
      RealCutRegisters out rank 0 x base ∧ rank < pieces.length ∧ pieces[rank]? = some p ∧
      arcEndLookup x pieces = some p ∧ meaning p.2 x ∧
      x ≤ p.1 ∧ (∀ i < rank, arcSavedEndpoint pieces i < x) ∧
      out.memory = σ.memory ∧ k ≤ 13 * Nat.clog 2 (pieces.length + 1) + 1 := by
  obtain ⟨rank, p, rankFit, atRank, found, bounds, comparison⟩ :=
    arcEndLookup_index meaning pieces valid positive point
  obtain ⟨q, _, lookup, correct⟩ := arcEndLookup_spec meaning pieces valid positive point
  rw [found] at lookup
  obtain rfl := Option.some.inj lookup
  have cutEq : (prefixCut (fun i ↦ decide (arcSavedEndpoint pieces i < x)) 0 pieces.length).1 = rank :=
    prefixCut_eq _ 0 pieces.length rank (Nat.zero_le _) (by simpa using rankFit.le)
      (fun i _ hi ↦ by
        rw [decide_eq_decide]
        exact comparison i (by simpa using hi))
  have digits : pieces.length < 2 ^ Nat.clog 2 (pieces.length + 1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨k, out, run, result, _, memory, cost⟩ :=
    realCutSearch_steps (tape := tape) (cursor := cursor) array regs
      (by simp) (by simpa using lengthFit) twoFit digits
  rw [cutEq] at result
  exact ⟨k, rank, p, out, run, result, rankFit, atRank, found, correct, bounds,
    fun i earlier ↦ (comparison i (earlier.trans rankFit)).2 earlier, memory, cost⟩

#print axioms arcAtomSearch_microspan_steps
#print axioms arcEndLookup_steps

end BaselineAudit
