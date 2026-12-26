module

public import Layout74Audit
public import Section74RefinementEntryAudit
import all IntervalRowRamAudit

namespace BaselineAudit
open UDG.Ram

public theorem refineMembershipRows_nil {n : ℕ} (old : Fin n → ℕ) :
    refineMembershipRows old [] = old := rfl

public theorem refineMembershipRows_append {n : ℕ} (old : Fin n → ℕ)
    (xs ys : List (Fin n → Bool)) :
    refineMembershipRows old (xs ++ ys) =
      refineMembershipRows (refineMembershipRows old xs) ys := by
  unfold refineMembershipRows
  rw [List.foldl_append]

public theorem refineMembershipRows_lt {n : ℕ} {old : Fin n → ℕ} (fit : ∀ x, old x < n)
    (rows : List (Fin n → Bool)) : ∀ x, refineMembershipRows old rows x < n := by
  induction rows generalizing old with
  | nil => exact fit
  | cons r rest ih => exact ih (numberRefinementKeys_spec _).1

public theorem refineMembershipRows_take_succ {n : ℕ} (old : Fin n → ℕ)
    (blocks : List (List (Fin n → Bool))) {k : ℕ} (h : k < blocks.length) :
    refineMembershipRows old (blocks.take (k + 1)).flatten =
      refineMembershipRows (refineMembershipRows old (blocks.take k).flatten) blocks[k] := by
  rw [← refineMembershipRows_append, List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil]

public theorem view74_cost_sum {n : ℕ} (blocks : List (List (Fin n → Bool))) (A : ℕ) :
    (blocks.map (fun r ↦ A * r.length + 33)).sum =
      A * blocks.flatten.length + 33 * blocks.length := by
  induction blocks with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
      List.length_cons, ih]
    ring

@[expose] public def view74Block : Stmt := .seq (loadRankArcControl 0 7 23) sampledRefinementLoop

@[expose] public def view74BlockBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 4) 0 22)
  (.seq (derefWordCell (C + 4) 1 23)
  (.seq view74Block
  (.seq (addConstCell (C + 4) (C + 4) 2) (subConstCell (C + 3) (C + 3) 1))))

@[expose] public def view74Loop (C : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 3))
  (.seq (copyWordCell (C + 1) (C + 4)) (whileCell (C + 3) (view74BlockBody C)))

@[expose] public def view74Copy (C : ℕ) : Stmt :=
  .seq (copyWordCell 18 (C + 3))
  (.seq (copyWordCell 21 (C + 4))
  (.seq (copyWordCell (C + 2) (C + 5)) (moveWordsUp (C + 3))))

@[expose] public def view74LabelsProgram (C : ℕ) : Stmt :=
  .seq initializeSampledLabels (.seq (view74Loop C) (view74Copy C))

public theorem view74Init_spec {w n a : ℕ} {m : Mem w} (fit : a + n < 2 ^ w)
    (headerFit : 21 < 2 ^ w)
    (size : m (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)))
    (base : m (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w a))) :
    MemSpec initializeSampledLabels m fun k m' ↦ k = 5 * n + 7 ∧
      PositionWords a ((List.finRange n).map (fun _ ↦ 0)) m' ∧ Keeps 0 a (a + n) m m' := by
  intro tape cursor σ hσ
  subst hσ
  let s := (σ.writeWord 7 (BitVec.ofNat w 18)).writeWord 0 (BitVec.ofNat w n)
  let t := (s.writeWord 7 (BitVec.ofNat w 21)).writeWord 1 (BitVec.ofNat w a)
  let u := t.writeWord 5 1
  let ready := u.writeWord 6 0
  have first : Exec tape (loadRowWord 0 18) σ cursor 2 (.normal s cursor) :=
    loadRowWord_exec 0 (by omega) size
  have second : Exec tape (loadRowWord 1 21) s cursor 2 (.normal t cursor) :=
    loadRowWord_exec 1 headerFit base
  have third : Exec tape (.prim (.wordConst 5 1)) t cursor 1 (.normal u cursor) :=
    Exec.wordConst 5 (by omega)
  have fourth : Exec tape (.prim (.wordConst 6 0)) u cursor 1 (.normal ready cursor) :=
    Exec.wordConst 6 (by omega)
  obtain ⟨out, clear, _, _, _, _, words, frame⟩ :=
    clearDenseLabelTable_steps (tape := tape) (cursor := cursor) (σ := ready)
      (by simp [ready, u, t, s, Store.writeWord]) (by simp [ready, u, t, Store.writeWord])
      (by simp [ready]) (by simp [ready, u, Store.writeWord]) fit
  refine ⟨_, out, Exec.seqNormal first (Exec.seqNormal second (Exec.seqNormal third
    (Exec.seqNormal fourth clear))), by omega, ?_, ?_⟩
  · intro j hj
    have lt : j < n := by simpa using hj
    simpa [DenseLabelState.empty, denseLabelWord] using words j lt
  · intro i fi _ wi
    exact frame _ (by unfold OutsidePositions; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fi]; omega)

public theorem view74_header {w n raw table old next bits rem : ℕ} {m : Mem w}
    (h16 : m (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w (2 * n))))
    (h17 : m (BitVec.ofNat w 17) = some (.word (BitVec.ofNat w table)))
    (h18 : m (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)))
    (h19 : m (BitVec.ofNat w 19) = some (.word (BitVec.ofNat w raw)))
    (h20 : m (BitVec.ofNat w 20) = some (.word (BitVec.ofNat w next)))
    (h21 : m (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w old)))
    (h22 : m (BitVec.ofNat w 22) = some (.word (BitVec.ofNat w bits)))
    (h23 : m (BitVec.ofNat w 23) = some (.word (BitVec.ofNat w rem))) :
    SampledRefinementHeader n raw table old next bits rem m :=
  ⟨h16, h17, h18, h19, h20, h21, h22, h23⟩

public theorem view74Block_spec {w n raw table a b bits : ℕ} {m : Mem w}
    (rows : List (Fin n → Bool)) (old : Fin n → ℕ)
    (state : SampledRefinementHeader n raw table a b bits rows.length m)
    (oldFit : ∀ x, old x < n)
    (oldWords : PositionWords a ((List.finRange n).map old) m)
    (bitWords : SampledMembershipWords m bits rows)
    (header : 24 ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table)
    (bitAfter : table + 2 * n ≤ bits) (bitFit : bits + n * rows.length < 2 ^ w)
    (countFit : rows.length < 2 ^ w) :
    MemSpec view74Block m fun k m' ↦
      SampledRefinementHeader n raw table (if rows.length % 2 = 0 then a else b)
        (if rows.length % 2 = 0 then b else a) (bits + n * rows.length) 0 m' ∧
      PositionWords (if rows.length % 2 = 0 then a else b)
        ((List.finRange n).map (refineMembershipRows old rows)) m' ∧
      k ≤ (35 * n + 50) * rows.length + 3 ∧
      ∀ i, i < 2 ^ w → (i < 20 ∨ 24 ≤ i) → (i < raw ∨ table + 2 * n ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) (slot := 23) 0 7 (by omega) state.count
  obtain ⟨out, cost, loop, -, -, finalState, words, bound, frame⟩ :=
    sampledRefinementLoop_steps (σ := s1) (tape := tape) (cursor := cursor) rows old
      (by rw [m1]; exact state) r0 oldFit (by rw [m1]; exact oldWords)
      (by rw [m1]; exact bitWords) header rawA rawB afterA afterB bitAfter bitFit countFit
  refine ⟨2 + cost, out, Exec.seqNormal e1 loop, finalState, words, by omega, ?_⟩
  intro i fi side win
  have natural : (BitVec.ofNat w i).toNat = i := by simp [Nat.mod_eq_of_lt fi]
  have apart (j : ℕ) (hj : j < 2 ^ w) (ne : i ≠ j) : BitVec.ofNat w i ≠ BitVec.ofNat w j := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [natural, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at h
    exact ne h
  rw [frame _ (apart 20 (by omega) (by omega)) (apart 21 (by omega) (by omega))
    (apart 22 (by omega) (by omega)) (apart 23 (by omega) (by omega))
    (by unfold OutsidePositions; rw [natural]; omega)
    (by unfold OutsidePositions; rw [natural]; omega)
    (by unfold OutsidePositions; rw [natural]; omega)
    (by unfold OutsidePositions; rw [natural]; omega), m1]

public theorem view74Loop_spec {w n C raw table a b D : ℕ}
    {blocks : List (List (Fin n → Bool))} {base : ℕ → ℕ} {m : Mem w}
    (low : 24 ≤ C) (ctrl : C + 7 ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table)
    (descAbove : table + 2 * n ≤ D) (descFit : D + 2 * blocks.length < 2 ^ w)
    (rowsAbove : ∀ i, i < blocks.length → table + 2 * n ≤ base i)
    (rowsFit : ∀ i (h : i < blocks.length), base i + n * blocks[i].length < 2 ^ w)
    (countFit : ∀ i (h : i < blocks.length), blocks[i].length < 2 ^ w)
    (capCell : m (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w (2 * n))))
    (tableCell : m (BitVec.ofNat w 17) = some (.word (BitVec.ofNat w table)))
    (nCell : m (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)))
    (rawCell : m (BitVec.ofNat w 19) = some (.word (BitVec.ofNat w raw)))
    (nextCell : m (BitVec.ofNat w 20) = some (.word (BitVec.ofNat w b)))
    (oldCell : m (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w a)))
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w blocks.length)))
    (descCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w D)))
    (descBase : ∀ i, i < blocks.length →
      m (BitVec.ofNat w (D + 2 * i)) = some (.word (BitVec.ofNat w (base i))))
    (descCount : ∀ i (h : i < blocks.length),
      m (BitVec.ofNat w (D + 2 * i + 1)) = some (.word (BitVec.ofNat w blocks[i].length)))
    (rowWords : ∀ i (h : i < blocks.length), SampledMembershipWords m (base i) blocks[i])
    (zeros : PositionWords a ((List.finRange n).map (fun _ ↦ 0)) m) :
    MemSpec (view74Loop C) m fun k m' ↦
      (∃ old, (old = a ∨ old = b) ∧
        m' (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w old)) ∧
        PositionWords old
          ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) blocks.flatten)) m') ∧
      Same 0 20 m m' ∧ Same 24 (C + 3) m m' ∧ Keeps (C + 7) raw (table + 2 * n) m m' ∧
      k ≤ (35 * n + 50) * blocks.flatten.length + 33 * blocks.length + 11 := by
  have tableFit : table + 2 * n < 2 ^ w := by omega
  unfold view74Loop
  mstep copyWordCell_spec countCell
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun k m' ↦ k ≤ blocks.length ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (blocks.length - k))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (D + 2 * k))) ∧
      (∃ old next, ((old = a ∧ next = b) ∨ (old = b ∧ next = a)) ∧
        m' (BitVec.ofNat w 20) = some (.word (BitVec.ofNat w next)) ∧
        m' (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w old)) ∧
        PositionWords old ((List.finRange n).map
          (refineMembershipRows (fun _ ↦ 0) (blocks.take k).flatten)) m') ∧
      Same 0 20 m m' ∧ Same 24 (C + 3) m m' ∧ Keeps (C + 7) raw (table + 2 * n) m m')
    (fun k ↦ blocks.length - k)
    (fun k ↦ ((blocks.drop k).map (fun r ↦ (35 * n + 50) * r.length + 33)).sum)
    (by omega) ?guard ?step (g := 0) ?start) ?post
  case guard =>
    rintro k m' ⟨-, cnt, -⟩
    exact ⟨_, cnt⟩
  case step =>
    rintro k m₁ v ⟨kle, cnt, ptr, ⟨old, next, pair, nextC, oldC, words⟩, s₁, s₂, keep⟩ hv nz
    have kB : k < blocks.length := by
      by_contra h
      apply nz
      have e := Value.word.inj (Option.some.inj (cnt.symm.trans hv))
      rw [show blocks.length - k = 0 by omega] at e
      rw [← e]
      rfl
    have hTab := rowsAbove k kB
    have hFit := rowsFit k kB
    have hCnt := countFit k kB
    have ab : raw + n ≤ old ∧ old + n ≤ table ∧ raw + n ≤ next ∧ next + n ≤ table := by
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    unfold view74BlockBody
    mstep derefWordCell_spec (p := D + 2 * k) ptr
      (by rw [Nat.add_zero, keep.read (by omega) (by omega) (Or.inr (by omega))]
          exact descBase k kB)
    mstep derefWordCell_spec (p := D + 2 * k) (by cell_read)
      (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
            keep.read (by omega) (by omega) (Or.inr (by omega))]
          exact descCount k kB)

    have st : SampledRefinementHeader n raw table old next (base k) blocks[k].length
        (cellUpdate (cellUpdate m₁ 22 (.word (BitVec.ofNat w (base k)))) 23
          (.word (BitVec.ofNat w blocks[k].length))) := by
      have r16 : m₁ (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w (2 * n))) := by
        rw [s₁.read (by omega) (by omega) (by omega)]; exact capCell
      have r17 : m₁ (BitVec.ofNat w 17) = some (.word (BitVec.ofNat w table)) := by
        rw [s₁.read (by omega) (by omega) (by omega)]; exact tableCell
      have r18 : m₁ (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)) := by
        rw [s₁.read (by omega) (by omega) (by omega)]; exact nCell
      have r19 : m₁ (BitVec.ofNat w 19) = some (.word (BitVec.ofNat w raw)) := by
        rw [s₁.read (by omega) (by omega) (by omega)]; exact rawCell
      exact view74_header (by cell_read) (by cell_read) (by cell_read) (by cell_read)
        (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    have oldWords : PositionWords old ((List.finRange n).map
        (refineMembershipRows (fun _ ↦ 0) (blocks.take k).flatten))
        (cellUpdate (cellUpdate m₁ 22 (.word (BitVec.ofNat w (base k)))) 23
          (.word (BitVec.ofNat w blocks[k].length))) := by
      intro j hj
      have hj' : j < n := by simpa using hj
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact words j hj
    have bitWords : SampledMembershipWords
        (cellUpdate (cellUpdate m₁ 22 (.word (BitVec.ofNat w (base k)))) 23
          (.word (BitVec.ofNat w blocks[k].length))) (base k) blocks[k] := by
      apply sampledMembershipWords_frame (rowWords k kB)
      intro i lo hi
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega),
        keep.read (by omega) (by omega) (Or.inr (by omega))]
    refine MemSpec.bind (view74Block_spec blocks[k] _ st
      (refineMembershipRows_lt (fun x ↦ x.isLt.pos) _) oldWords bitWords (by omega) ab.1 ab.2.2.1
      ab.2.1 ab.2.2.2 hTab hFit hCnt) ?_
    rintro c₂ m₂ ⟨hdr, words₂, cost₂, frame₂⟩
    have c4 : m₂ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (D + 2 * k))) := by
      rw [frame₂ _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
      cell_read
    mstep addConstCell_spec c4
    have c3 : cellUpdate m₂ (C + 4) (.word (BitVec.ofNat w (D + 2 * k + 2)))
        (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (blocks.length - k))) := by
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        frame₂ _ (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
      cell_read
    mlast subConstCell_spec c3

    have fr : ∀ i, i < 2 ^ w → (i < 20 ∨ 24 ≤ i) → (i < C + 3 ∨ C + 5 ≤ i) →
        (i < raw ∨ table + 2 * n ≤ i) →
        cellUpdate (cellUpdate m₂ (C + 4) (.word (BitVec.ofNat w (D + 2 * k + 2)))) (C + 3)
          (.word (BitVec.ofNat w (blocks.length - k - 1))) (BitVec.ofNat w i) =
          m₁ (BitVec.ofNat w i) := by
      intro i fi side ctrlSide win
      rw [cellUpdate_other _ _ fi (by omega) (by omega),
        cellUpdate_other _ _ fi (by omega) (by omega), frame₂ i fi side win,
        cellUpdate_other _ _ fi (by omega) (by omega),
        cellUpdate_other _ _ fi (by omega) (by omega)]
    have h20 : m₂ (BitVec.ofNat w 20) = some (.word (BitVec.ofNat w
        (if blocks[k].length % 2 = 0 then next else old))) := hdr.nextBase
    have h21 : m₂ (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w
        (if blocks[k].length % 2 = 0 then old else next))) := hdr.oldBase
    have hΦ : ((blocks.drop k).map (fun r ↦ (35 * n + 50) * r.length + 33)).sum =
        (35 * n + 50) * blocks[k].length + 33 +
          ((blocks.drop (k + 1)).map (fun r ↦ (35 * n + 50) * r.length + 33)).sum := by
      rw [List.drop_eq_getElem_cons kB, List.map_cons, List.sum_cons]
    refine ⟨k + 1, ⟨by omega, ?_, ?_, ⟨if blocks[k].length % 2 = 0 then old else next,
      if blocks[k].length % 2 = 0 then next else old, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, by omega, ?_⟩
    · rw [show blocks.length - (k + 1) = blocks.length - k - 1 by omega]
      cell_read
    · rw [show D + 2 * (k + 1) = D + 2 * k + 2 by omega]
      cell_read
    · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> simp
    · cell_read
    · cell_read
    · rw [refineMembershipRows_take_succ _ _ kB]
      intro j hj
      have hj' : j < n := by simpa using hj
      have fin : (if blocks[k].length % 2 = 0 then old else next) + j < 2 ^ w := by
        split <;> omega
      have pos : C + 5 ≤ (if blocks[k].length % 2 = 0 then old else next) + j := by
        split <;> omega
      rw [cellUpdate_other _ _ fin (by omega) (by omega),
        cellUpdate_other _ _ fin (by omega) (by omega)]
      exact words₂ j hj
    · exact s₁.trans fun i fi li ui ↦ fr i fi (Or.inl ui) (Or.inl (by omega)) (Or.inl (by omega))
    · exact s₂.trans fun i fi li ui ↦ fr i fi (Or.inr li) (Or.inl ui) (Or.inl (by omega))
    · exact keep.trans fun i fi ci wi ↦ fr i fi (Or.inr (by omega)) (Or.inr (by omega)) wi
    · rw [hΦ]
      omega
  case start =>
    refine ⟨Nat.zero_le _, by cell_read [Nat.sub_zero], by cell_read [Nat.mul_zero, Nat.add_zero],
      ⟨a, b, Or.inl ⟨rfl, rfl⟩, by cell_read, by cell_read, ?_⟩, ?_, ?_, ?_⟩
    · intro j hj
      have hj' : j < n := by simpa using hj
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      simpa [refineMembershipRows_nil] using zeros j (by simpa using hj')
    · exact ((Same.refl _ _ m).update (by omega) (Or.inr (by omega))).update (by omega)
        (Or.inr (by omega))
    · exact ((Same.refl _ _ m).update (by omega) (Or.inr (by omega))).update (by omega)
        (Or.inr (by omega))
    · exact ((Keeps.refl _ _ _ m).update (by omega) (Or.inl (by omega))).update (by omega)
        (Or.inl (by omega))
  case post =>
    rintro k m' ⟨g, ⟨gle, cnt, -, ⟨old, next, pair, -, oldC, words⟩, s₁, s₂, keep⟩, zero, cost⟩
    have gB : g = blocks.length := by
      by_contra ne
      rw [cnt] at zero
      exact ofNat_word_ne_zero (by omega : 0 < blocks.length - g) (by omega)
        (Value.word.inj (Option.some.inj zero))
    subst gB
    rw [List.take_length] at words
    refine ⟨⟨old, by rcases pair with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp, oldC, words⟩, s₁, s₂, keep, ?_⟩
    have sum := view74_cost_sum blocks (35 * n + 50)
    simp only [List.drop_zero] at cost
    omega

public theorem view74Copy_spec {w n C old dest : ℕ} {xs : List ℕ} {m : Mem w}
    (low : 24 ≤ C) (ctrl : C + 7 ≤ old) (up : old ≤ dest) (fit : dest + n < 2 ^ w)
    (len : xs.length = n)
    (nCell : m (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)))
    (oldCell : m (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w old)))
    (destCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dest)))
    (words : PositionWords old xs m) :
    MemSpec (view74Copy C) m fun k m' ↦
      PositionWords dest xs m' ∧ Keeps (C + 7) dest (dest + n) m m' ∧ Same 0 (C + 3) m m' ∧
      k ≤ 36 * n + 31 := by
  unfold view74Copy
  mstep copyWordCell_spec nCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (moveWordsUp_spec (C := C + 3) (src := old) (dst := dest) (len := n)
    (v := fun j ↦ BitVec.ofNat w (xs.getD j 0)) (by omega) up fit (by cell_read)
    (by rw [show C + 3 + 1 = C + 4 by omega]; cell_read)
    (by rw [show C + 3 + 2 = C + 5 by omega]; cell_read) ?_) ?_
  · intro j hj
    rw [List.getD_eq_getElem _ _ (by omega)]
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact words j (by omega)
  · rintro k m' ⟨out, keep, same, cost⟩
    refine ⟨?_, ?_, ?_, by omega⟩
    · intro j hj
      have h := out j (by omega)
      rwa [List.getD_eq_getElem _ _ hj] at h
    · refine Keeps.trans ?_ (keep.mono (by omega) le_rfl le_rfl)
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      exact Keeps.refl _ _ _ m
    · refine Same.trans ?_ same
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact Same.refl _ _ m

public theorem view74Labels_spec {w n C raw table a b D dest : ℕ}
    {blocks : List (List (Fin n → Bool))} {base : ℕ → ℕ} {m : Mem w}
    (low : 24 ≤ C) (ctrl : C + 7 ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table)
    (descAbove : table + 2 * n ≤ D) (destAbove : table + 2 * n ≤ dest)
    (descFit : D + 2 * blocks.length < 2 ^ w) (destFit : dest + n < 2 ^ w)
    (rowsAbove : ∀ i, i < blocks.length → table + 2 * n ≤ base i)
    (rowsFit : ∀ i (h : i < blocks.length), base i + n * blocks[i].length < 2 ^ w)
    (countFit : ∀ i (h : i < blocks.length), blocks[i].length < 2 ^ w)
    (capCell : m (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w (2 * n))))
    (tableCell : m (BitVec.ofNat w 17) = some (.word (BitVec.ofNat w table)))
    (nCell : m (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)))
    (rawCell : m (BitVec.ofNat w 19) = some (.word (BitVec.ofNat w raw)))
    (nextCell : m (BitVec.ofNat w 20) = some (.word (BitVec.ofNat w b)))
    (oldCell : m (BitVec.ofNat w 21) = some (.word (BitVec.ofNat w a)))
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w blocks.length)))
    (descCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w D)))
    (destCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dest)))
    (descBase : ∀ i, i < blocks.length →
      m (BitVec.ofNat w (D + 2 * i)) = some (.word (BitVec.ofNat w (base i))))
    (descCount : ∀ i (h : i < blocks.length),
      m (BitVec.ofNat w (D + 2 * i + 1)) = some (.word (BitVec.ofNat w blocks[i].length)))
    (rowWords : ∀ i (h : i < blocks.length), SampledMembershipWords m (base i) blocks[i]) :
    MemSpec (view74LabelsProgram C) m fun k m' ↦
      PositionWords dest
        ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) blocks.flatten)) m' ∧
      Same 0 20 m m' ∧ Same 24 (C + 3) m m' ∧ Keeps (C + 7) raw (dest + n) m m' ∧
      Same (table + 2 * n) dest m m' ∧
      k ≤ (35 * n + 50) * blocks.flatten.length + 33 * blocks.length + 41 * n + 49 := by
  have tableFit : table + 2 * n < 2 ^ w := by omega
  unfold view74LabelsProgram
  refine MemSpec.bind (view74Init_spec (n := n) (a := a) (by omega) (by omega) nCell oldCell) ?_
  rintro c₁ m₁ ⟨cost₁, zeros, init⟩
  have rd (i : ℕ) (fi : i < 2 ^ w) (wi : i < a ∨ a + n ≤ i) :
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := init.read fi (Nat.zero_le _) wi
  refine MemSpec.bind (view74Loop_spec (blocks := blocks) (base := base) low ctrl rawA rawB
    afterA afterB descAbove descFit rowsAbove rowsFit countFit
    ((rd 16 (by omega) (Or.inl (by omega))).trans capCell)
    ((rd 17 (by omega) (Or.inl (by omega))).trans tableCell)
    ((rd 18 (by omega) (Or.inl (by omega))).trans nCell)
    ((rd 19 (by omega) (Or.inl (by omega))).trans rawCell)
    ((rd 20 (by omega) (Or.inl (by omega))).trans nextCell)
    ((rd 21 (by omega) (Or.inl (by omega))).trans oldCell)
    ((rd C (by omega) (Or.inl (by omega))).trans countCell)
    ((rd (C + 1) (by omega) (Or.inl (by omega))).trans descCell)
    (fun i h ↦ (rd _ (by omega) (Or.inr (by have := rowsAbove i h; omega))).trans
      (descBase i h))
    (fun i h ↦ (rd _ (by omega) (Or.inr (by omega))).trans (descCount i h))
    (fun i h ↦ sampledMembershipWords_frame (rowWords i h) fun j lo hi ↦
      rd j (by have := rowsFit i h; omega) (Or.inr (by have := rowsAbove i h; omega)))
    zeros) ?_
  rintro c₂ m₂ ⟨⟨old, which, oldC, words⟩, s₁, s₂, keep, cost₂⟩
  have oldLow : raw + n ≤ old ∧ old + n ≤ table := by rcases which with rfl | rfl <;> omega
  refine MemSpec.mono (view74Copy_spec (dest := dest) low (by omega) (by omega) destFit
    (by simp) ((s₁.read (by omega) (by omega) (by omega)).trans
      ((rd 18 (by omega) (Or.inl (by omega))).trans nCell)) oldC
    ((s₂.read (by omega) (by omega) (by omega)).trans
      ((rd (C + 2) (by omega) (Or.inl (by omega))).trans destCell)) words) ?_
  rintro c₃ m₃ ⟨out, keep₃, same₃, cost₃⟩
  refine ⟨out, ?_, ?_, ?_, ?_, by omega⟩
  · exact ((init.same (Nat.zero_le _) (Or.inl (by omega))).trans s₁).trans
      (same₃.mono (Nat.zero_le _) (by omega))
  · exact ((init.same (Nat.zero_le _) (Or.inl (by omega))).trans s₂).trans
      (same₃.mono (Nat.zero_le _) le_rfl)
  · exact ((init.mono (Nat.zero_le _) (by omega) (by omega)).trans
      (keep.mono le_rfl le_rfl (by omega))).trans (keep₃.mono le_rfl (by omega) le_rfl)
  · exact ((init.same (Nat.zero_le _) (Or.inr (by omega))).trans
      (keep.same (by omega) (Or.inr le_rfl))).trans (keep₃.same (by omega) (Or.inl le_rfl))

public theorem view74Labels_viewsRegion {n w C D dest : ℕ}
    {blocks : List (List (Fin n → Bool))} {base : ℕ → ℕ} {m : Mem w}
    (hw : w = wordWidth 96 n) (low : 24 ≤ C) (ctrl : C + 7 ≤ low74Dir)
    (descIn : regionBase n .rows ≤ D)
    (descEnd : D + 2 * blocks.length ≤ regionBase n .rows + seg n)
    (rowsIn : ∀ i, i < blocks.length → regionBase n .rows ≤ base i)
    (rowsEnd : ∀ i (h : i < blocks.length),
      base i + n * blocks[i].length ≤ regionBase n .rows + seg n)
    (counts : ∀ i (h : i < blocks.length), blocks[i].length ≤ seg n)
    (destIn : regionBase n .views ≤ dest) (destEnd : dest + n ≤ regionBase n .views + seg n)
    (capCell : m (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w (2 * n))))
    (tableCell : m (BitVec.ofNat w 17) =
      some (.word (BitVec.ofNat w (regionBase n .labels + 3 * n))))
    (nCell : m (BitVec.ofNat w 18) = some (.word (BitVec.ofNat w n)))
    (rawCell : m (BitVec.ofNat w 19) = some (.word (BitVec.ofNat w (regionBase n .labels))))
    (nextCell : m (BitVec.ofNat w 20) =
      some (.word (BitVec.ofNat w (regionBase n .labels + 2 * n))))
    (oldCell : m (BitVec.ofNat w 21) =
      some (.word (BitVec.ofNat w (regionBase n .labels + n))))
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w blocks.length)))
    (descCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w D)))
    (destCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dest)))
    (descBase : ∀ i, i < blocks.length →
      m (BitVec.ofNat w (D + 2 * i)) = some (.word (BitVec.ofNat w (base i))))
    (descCount : ∀ i (h : i < blocks.length),
      m (BitVec.ofNat w (D + 2 * i + 1)) = some (.word (BitVec.ofNat w blocks[i].length)))
    (rowWords : ∀ i (h : i < blocks.length), SampledMembershipWords m (base i) blocks[i]) :
    MemSpec (view74LabelsProgram C) m fun k m' ↦
      PositionWords dest
        ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) blocks.flatten)) m' ∧
      Same 0 20 m m' ∧ Same 24 (C + 3) m m' ∧
      Keeps (C + 7) (regionBase n .labels) (dest + n) m m' ∧
      Same (regionBase n .labels + seg n) dest m m' ∧
      k ≤ (35 * n + 50) * blocks.flatten.length + 33 * blocks.length + 41 * n + 49 := by
  subst hw
  have cap : 5 * n ≤ seg n := by
    have := quadratic_le_seg n
    nlinarith
  have lowL : regionBase n .lowStack + seg n ≤ regionBase n .labels := regionBase_le (by decide)
  have lr : regionBase n .labels + seg n ≤ regionBase n .rows := regionBase_le (by decide)
  have rs : regionBase n .rows + seg n ≤ regionBase n .sort := regionBase_le (by decide)
  have rv : regionBase n .rows + seg n ≤ regionBase n .views := regionBase_le (by decide)
  have vp : regionBase n .views + seg n ≤ regionBase n .persist := regionBase_le (by decide)
  have sortLt := regionBase_lt n .sort
  have persistLt := regionBase_lt n .persist
  have segLow := low_le_seg n
  have segLt := seg_lt n
  unfold low74Dir at ctrl
  refine MemSpec.mono (view74Labels_spec (raw := regionBase n .labels)
    (a := regionBase n .labels + n) (b := regionBase n .labels + 2 * n)
    (table := regionBase n .labels + 3 * n) (base := base) low (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i h ↦ by have := rowsIn i h; omega) (fun i h ↦ by have := rowsEnd i h; omega)
    (fun i h ↦ by have := counts i h; omega) capCell tableCell nCell rawCell nextCell oldCell
    countCell descCell destCell descBase descCount rowWords) ?_
  rintro k m' ⟨out, s₁, s₂, keep, same, cost⟩
  exact ⟨out, s₁, s₂, keep, same.mono (by omega) le_rfl, cost⟩

#print axioms refineMembershipRows_nil
#print axioms refineMembershipRows_append
#print axioms refineMembershipRows_lt
#print axioms refineMembershipRows_take_succ
#print axioms view74_cost_sum
#print axioms view74Init_spec
#print axioms view74_header
#print axioms view74Block_spec
#print axioms view74Loop_spec
#print axioms view74Copy_spec
#print axioms view74Labels_spec
#print axioms view74Labels_viewsRegion

end BaselineAudit
