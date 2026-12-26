module

public import Bfs74SpecAudit
public import Bfs74BatchLogicAudit
public import Query74RecordsProjectAudit
import all GeometryAudit

namespace BaselineAudit
open UDG.Ram Set

public theorem bq74_e2_layout {n M : ℕ} (hM : M ≤ n) :
    91 ≤ 106 ∧ 106 + 22 ≤ bfsPrivate74 n + bp74Lens n ∧
    bfsPrivate74 n + bp74Lens n + (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M ≤
      bfsPrivate74 n + bp74OwnBase n ∧
    bfsPrivate74 n + bp74OwnBase n + Nat.clog 2 M * (9 * 2 ^ Nat.clog 2 M) +
      3 * 2 ^ Nat.clog 2 M ≤ bfsPrivate74 n + bp74Src n ∧
    bfsPrivate74 n + bp74Src n + 2 * M ≤ bfsPrivate74 n + bp74Desc n ∧
    bfsPrivate74 n + bp74Desc n + 3 ≤ bfsPrivate74 n + bp74Pieces n ∧
    bfsPrivate74 n + bp74Pieces n + 3 * M < 2 ^ wordWidth 96 n ∧
    0 + 1 < 2 ^ wordWidth 96 n ∧ (3 : ℕ) ≠ 0 + 1 ∧ 0 + 1 < bfsPrivate74 n + bp74Pieces n ∧
    113 < 2 ^ wordWidth 96 n ∧ 20 < 91 ∧ 91 ≤ 113 ∧ 113 < 106 + 9 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := bp74_own_fits hM
  have hc : bp74Cells n = bp74Pieces n + 3 * (n + 1) := rfl
  refine ⟨by norm_num, a, b, c, d, e, by omega, by omega, by decide, by omega, by omega,
    by decide, by decide, by decide⟩

@[expose] public def bq74EqCells (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary .eq 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem bq74_beq_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a == BitVec.ofNat w b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have ne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [h, ne]

public theorem bq74EqCells_spec {w dst aSlot bSlot a b : ℕ} {m : Mem w}
    (aCell : Holds m aSlot a) (bCell : Holds m bSlot b) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (bq74EqCells dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (comparisonWord w (decide (a = b))))) :=
  .of_exec fun tape cursor σ hσ ↦ by
    subst hσ
    obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
      (cursor := cursor) 0 7 aFits aCell
    obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot)
      (tape := tape) (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
    let v : BitVec w := if decide (a = b) then 1 else 0
    let s3 := s2.writeWord 0 v
    have e3 : Exec tape (.prim (.wordBinary .eq 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
      Exec.wordBinary .eq 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w b)
        (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
        (by simp only [evalWordBinary, comparisonWord, bq74_beq_ofNat ha hb, v])
    obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
      (cursor := cursor) (value := v) 0 7 (by decide) dstFits (by simp [s3])
    refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
    rw [m4]
    funext x
    simp [cellUpdate, s3, m2, m1, comparisonWord, v]

@[expose] public def bq74Query (H xS yS pS bS : ℕ) : Stmt :=
  .seq (loadRankArcControl 4 7 pS)
    (.seq (queryArcFieldAtDescriptor H xS yS) (storeRankArcControl 6 7 bS))

public theorem bq74Query_spec {w H xS yS pS bS p e : ℕ} {R lo hi x y : ℝ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (packed : RankArcPackedFieldMemory p e (e + arcFieldPieceCount field) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (point : x ∈ Icc lo hi) (pCell : Holds m pS p)
    (xCell : m (BitVec.ofNat w xS) = some (.real x))
    (yCell : m (BitVec.ofNat w yS) = some (.real y))
    (rCell : m (BitVec.ofNat w H) = some (.real R))
    (yFresh : yS ≠ H + 1) (dataAbove : H + 1 < e)
    (headerFits : H + 1 < 2 ^ w) (xFits : xS < 2 ^ w) (yFits : yS < 2 ^ w)
    (pFits : pS < 2 ^ w) (bFits : bS < 2 ^ w) :
    MemSpec (bq74Query H xS yS pS bS) m fun k m' ↦
      m' = cellUpdate (cellUpdate m (H + 1)
          (.word (BitVec.ofNat w (e + arcFieldPieceCount field))))
        bS (comparisonWord w (decide (target x ≤ (y : WithTop ℝ)))) ∧
      k ≤ 13 * Nat.clog 2 (arcFieldPieceCount field + 1) + 44 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨s1, e1, r4, m1, -⟩ := loadRankArcControl_exec (σ := σ) (slot := pS) (tape := tape)
    (cursor := cursor) 4 7 pFits pCell
  obtain ⟨steps, s2, e2, -, r6, m2, bound⟩ := queryArcFieldAtDescriptor_steps (σ := s1)
    (tape := tape) (cursor := cursor) field represents positive point
    (by rw [m1]; exact packed.descriptorCells) r4 headerFits xFits yFits
    (by rw [m1]; exact xCell) (by rw [m1]; exact yCell) (by rw [m1]; exact rCell) yFresh
    (by simp only [Set.mem_Ico]; omega) (by simp only [Set.mem_Ico]; omega)
    (by rw [m1]; cases field <;> exact packed.arrays)
  obtain ⟨s3, e3, m3, -⟩ := storeRankArcControl_exec (σ := s2) (slot := bS) (tape := tape)
    (cursor := cursor) (value := if decide (target x ≤ (y : WithTop ℝ)) then 1 else 0) 6 7
    (by decide) bFits (by rw [r6]; rfl)
  refine ⟨2 + (steps + 2), s3, Exec.seqNormal e1 (Exec.seqNormal e2 e3), ?_, by omega⟩
  rw [m3, m2, m1]
  rfl

public theorem bq74_iteCmp {w slot : ℕ} {P : Prop} [Decidable P] {x y : Stmt} {m : Mem w}
    {Q : ℕ → Mem w → Prop}
    (cell : m (BitVec.ofNat w slot) = some (comparisonWord w (decide P))) (one : 1 < 2 ^ w)
    (fits : slot < 2 ^ w)
    (hx : ¬ P → MemSpec x m (fun k m' ↦ Q (k + 4) m'))
    (hy : P → MemSpec y m (fun k m' ↦ Q (k + 3) m')) :
    MemSpec (iteCell slot x y) m Q := by
  by_cases h : P
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) ?_
      (ofNat_word_ne_zero (by norm_num) one) (hy h) fits
    rw [cell, decide_eq_true h]
    rfl
  · refine MemSpec.iteCell_zero ?_ (hx h) fits
    rw [cell, decide_eq_false h]
    rfl

public theorem MemSpec.bq74_with {w : ℕ} {st : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (F : Mem w → Prop) (hF : F m) (h : F m → MemSpec st m Q) : MemSpec st m Q :=
  h hF

public theorem bq74_coords {w n inB : ℕ} {m : Mem w} {point : Fin n → ℝ × ℝ}
    (h : InputAt m inB point) (v : Fin n) :
    m (BitVec.ofNat w (inB + 2 * v + 1)) = some (.real (point v).1) ∧
    m (BitVec.ofNat w (inB + 2 * v + 2)) = some (.real (point v).2) := by
  have hv := v.isLt
  have a := h.coords (2 * v) (by omega)
  have b := h.coords (2 * v + 1) (by omega)
  rw [show inB + 1 + 2 * (v : ℕ) = inB + 2 * v + 1 by ring] at a
  rw [show inB + 1 + (2 * (v : ℕ) + 1) = inB + 2 * v + 2 by ring] at b
  have x1 : inputCoord point (2 * (v : ℕ)) = (point v).1 := by
    unfold inputCoord
    rw [dif_pos (by omega), if_pos (by omega)]
    congr 2
    apply Fin.ext
    show 2 * (v : ℕ) / 2 = v
    omega
  have x2 : inputCoord point (2 * (v : ℕ) + 1) = (point v).2 := by
    unfold inputCoord
    rw [dif_pos (by omega), if_neg (by omega)]
    congr 2
    apply Fin.ext
    show (2 * (v : ℕ) + 1) / 2 = v
    omega
  rw [x1] at a
  rw [x2] at b
  exact ⟨a, b⟩

public theorem bq74_srcCenters {w : ℕ} {m : Mem w} : ∀ (cs : List (ℝ × ℝ)) (S : ℕ),
    (∀ k (h : k < cs.length), m (BitVec.ofNat w (S + 2 * k)) = some (.real cs[k].1) ∧
      m (BitVec.ofNat w (S + 2 * k + 1)) = some (.real cs[k].2)) → SrcCenters m S 2 cs
  | [], _, _ => trivial
  | c :: cs, S, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at h0
    show m _ = _ ∧ m _ = _ ∧ SrcCenters m (S + 2) 2 cs
    refine ⟨h0.1, h0.2, bq74_srcCenters cs (S + 2) fun k hk ↦ ?_⟩
    have := h (k + 1) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_succ] at this
    rw [show S + 2 + 2 * k = S + 2 * (k + 1) by ring]
    exact this

public theorem bq74_card_step {n : ℕ} (blue : List (Fin n)) (nodup : blue.Nodup) {d : ℕ}
    (hd : d < blue.length) (cond : Fin n → Prop) [DecidablePred cond] :
    (Finset.univ.filter fun v ↦ v ∈ blue.take (d + 1) ∧ cond v).card =
      (Finset.univ.filter fun v ↦ v ∈ blue.take d ∧ cond v).card +
        if cond blue[d] then 1 else 0 := by
  have ts : blue.take (d + 1) = blue.take d ++ [blue[d]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hd]
    rfl
  have notIn : blue[d] ∉ blue.take d := by
    have nd : (blue.take (d + 1)).Nodup := nodup.sublist (List.take_sublist _ _)
    rw [ts] at nd
    have nd' := List.nodup_append_comm.mp nd
    exact (List.nodup_cons.mp nd').1
  by_cases hc : cond blue[d]
  · rw [if_pos hc]
    have e : (Finset.univ.filter fun v ↦ v ∈ blue.take (d + 1) ∧ cond v) =
        insert blue[d] (Finset.univ.filter fun v ↦ v ∈ blue.take d ∧ cond v) := by
      ext v
      simp only [ts, List.mem_append, List.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, c⟩
        · exact Or.inr ⟨h, c⟩
        · exact Or.inl h
      · rintro (h | ⟨h, c⟩)
        · exact ⟨Or.inr h, h ▸ hc⟩
        · exact ⟨Or.inl h, c⟩
    rw [e, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    exact fun h ↦ absurd h notIn
  · rw [if_neg hc, Nat.add_zero]
    have e : (Finset.univ.filter fun v ↦ v ∈ blue.take (d + 1) ∧ cond v) =
        (Finset.univ.filter fun v ↦ v ∈ blue.take d ∧ cond v) := by
      ext v
      simp only [ts, List.mem_append, List.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h | h, c⟩
        · exact ⟨h, c⟩
        · exact absurd (h ▸ c) hc
      · rintro ⟨h, c⟩
        exact ⟨Or.inl h, c⟩
    rw [e]
    omega

public theorem bq74_not_mem_take {n : ℕ} {blue : List (Fin n)} (nodup : blue.Nodup) {d : ℕ}
    (hd : d < blue.length) : blue[d] ∉ blue.take d := by
  have nd : (blue.take (d + 1)).Nodup := nodup.sublist (List.take_sublist _ _)
  rw [List.take_add_one, List.getElem?_eq_getElem hd] at nd
  have nd' := List.nodup_append_comm.mp nd
  exact (List.nodup_cons.mp nd').1

@[expose] public def bq74Hit : Stmt := .seq (storeWordDeref 96 15 0) (addConstCell 4 4 1)

@[expose] public def bq74Ask : Stmt :=
  .seq (bumpCell 18 99 10 2)
  (.seq (derefRealCell 18 1 2)
  (.seq (derefRealCell 18 2 3)
  (.seq (proj74Project 2 3 94 95 19)
  (.seq (bq74Query 0 2 3 113 20)
    (iteCell 20 (storeConstCell 0 21) bq74Hit)))))

@[expose] public def bq74Check : Stmt :=
  .seq (bumpCell 15 101 10 1)
  (.seq (derefWordCell 15 0 16)
  (.seq (bq74EqCells 17 16 102)
    (iteCell 17 (storeConstCell 0 21) bq74Ask)))

@[expose] public def bq74ScanBody : Stmt :=
  .seq (derefWordCell 6 0 10)
  (.seq (bumpCell 11 100 10 1)
  (.seq (derefWordCell 11 0 12)
  (.seq (storeConstCell 2 13)
  (.seq (bq74EqCells 14 12 13)
  (.seq (iteCell 14 bq74Check (storeConstCell 0 21))
  (.seq (addConstCell 6 6 1) (subConstCell 5 5 1)))))))

public theorem bq74Ask_spec {w inB dB u h p e lv K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {pt : ℝ × ℝ}
    {hit : Prop} [Decidable hit] {m : Mem w}
    (low : 128 ≤ inB) (inD : inB + 2 * u + 2 < dB) (dP : dB + u < p) (pE : p + 3 ≤ e)
    (fits : e + 3 * K < 2 ^ w) (hK : arcFieldPieceCount field = K)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (inSlab : cellTransverse i j pt ∈ Icc lo hi)
    (hitIff : target (cellTransverse i j pt) ≤ ((cellForward i j pt : ℝ) : WithTop ℝ) ↔ hit)
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c4 : Holds m 4 h) (c10 : Holds m 10 u)
    (c15 : Holds m 15 (dB + u))
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c113 : Holds m 113 p) :
    MemSpec bq74Ask m fun k m' ↦
      Holds m' 4 (h + if hit then 1 else 0) ∧ (hit → Holds m' (dB + u) lv) ∧
      (¬ hit → m' (BitVec.ofNat w (dB + u)) = m (BitVec.ofNat w (dB + u))) ∧
      Keeps 22 (dB + u) (dB + u + 1) m m' ∧ Same 0 1 m m' ∧ Same 5 7 m m' ∧
      k ≤ 13 * Nat.clog 2 (K + 1) + 106 := by
  subst hK
  unfold bq74Ask
  mstep bumpCell_spec (mult := 2) c99 c10
  mstep derefRealCell_spec (p := inB + 2 * u) (x := pt.1) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := inB + 2 * u) (x := pt.2) (by cell_read) (by cell_read)
  mstep proj74Project_spec (p := pt) (i := i) (j := j) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)
  refine MemSpec.bind (bq74Query_spec (p := p) (e := e) (x := cellTransverse i j pt)
    (y := cellForward i j pt) (packed.of_same (by pj_same) (by pj_same) (by pj_same))
    represents positive inSlab (by hold_read) (by cell_read) (by cell_read) (by cell_read)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro k5 m5 ⟨rfl, c5⟩
  refine bq74_iteCmp (P := target (cellTransverse i j pt) ≤ ((cellForward i j pt : ℝ) : WithTop ℝ))
    (by cell_read) (by omega) (by omega) ?_ ?_
  · intro miss
    have nh : ¬ hit := fun hh ↦ miss (hitIff.mpr hh)
    mlast storeConstCell_spec (k := 0) (dst := 21)
    refine ⟨?_, fun hh ↦ absurd hh nh, fun _ ↦ by cell_read, by pj_keeps, by pj_same, by pj_same,
      by omega⟩
    rw [if_neg nh, Nat.add_zero]
    hold_read
  · intro yes
    have hh : hit := hitIff.mp yes
    unfold bq74Hit
    mstep storeWordDeref_spec (p := dB + u) (v := BitVec.ofNat w lv) (by cell_read) (by cell_read)
    mlast addConstCell_spec (a := h) (by cell_read)
    refine ⟨?_, fun _ ↦ by hold_read, fun nh ↦ absurd hh nh, by pj_keeps, by pj_same, by pj_same,
      by omega⟩
    rw [if_pos hh]
    hold_read

public theorem bq74Check_spec {w n inB dB u d h p e lv K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {pt : ℝ × ℝ}
    {hit : Prop} [Decidable hit] {m : Mem w}
    (low : 128 ≤ inB) (inD : inB + 2 * u + 2 < dB) (dP : dB + u < p) (pE : p + 3 ≤ e)
    (fits : e + 3 * K < 2 ^ w) (hK : arcFieldPieceCount field = K) (nFit : n < 2 ^ w)
    (dLe : d ≤ n)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (inSlab : cellTransverse i j pt ∈ Icc lo hi)
    (hitIff : target (cellTransverse i j pt) ≤ ((cellForward i j pt : ℝ) : WithTop ℝ) ↔ hit)
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (dC : Holds m (dB + u) d)
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c4 : Holds m 4 h) (c10 : Holds m 10 u)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c101 : Holds m 101 dB) (c102 : Holds m 102 n)
    (c113 : Holds m 113 p) :
    MemSpec bq74Check m fun k m' ↦
      Holds m' 4 (h + if (d = n ∧ hit) then 1 else 0) ∧ ((d = n ∧ hit) → Holds m' (dB + u) lv) ∧
      (¬ (d = n ∧ hit) → m' (BitVec.ofNat w (dB + u)) = m (BitVec.ofNat w (dB + u))) ∧
      Keeps 22 (dB + u) (dB + u + 1) m m' ∧ Same 0 1 m m' ∧ Same 5 7 m m' ∧
      k ≤ 13 * Nat.clog 2 (K + 1) + 135 := by
  unfold bq74Check
  mstep bumpCell_spec (mult := 1) c101 c10
  mstep derefWordCell_spec (p := dB + u) (v := BitVec.ofNat w d) (by cell_read) (by cell_read)
  mstep bq74EqCells_spec (a := d) (b := n) (by hold_read) (by hold_read) (by omega) nFit
  refine MemSpec.bq74_with (fun m1 ↦ Keeps 22 0 0 m m1 ∧ Same 0 1 m m1 ∧ Same 5 7 m m1 ∧
    Holds m1 15 (dB + u) ∧ Holds m1 10 u)
    ⟨by pj_keeps, by pj_same, by pj_same, by hold_read, by hold_read⟩ ?_
  rintro ⟨k3, s01, s57, h15, h10⟩
  refine bq74_iteCmp (P := d = n) (by cell_read) (by omega) (by omega) ?_ ?_
  · intro ne
    mlast storeConstCell_spec (k := 0) (dst := 21)
    refine ⟨?_, fun hc ↦ absurd hc.1 ne, fun _ ↦ by cell_read, by pj_keeps, by pj_same, by pj_same,
      by omega⟩
    rw [if_neg (fun hc ↦ ne hc.1), Nat.add_zero]
    hold_read
  · intro eq
    refine MemSpec.mono (bq74Ask_spec (h := h) low inD dP pE fits hK
      (packed.of_same (by pj_same) (by pj_same) (by pj_same)) represents positive inSlab hitIff
      (by cell_read) (by cell_read) (by cell_read) (by hold_read) h10 h15 (by cell_read)
      (by cell_read) (by hold_read) (by hold_read) (by hold_read)) ?_
    rintro k m' ⟨a4, ahit, amiss, akeep, as0, as57, acost⟩
    refine ⟨?_, fun hc ↦ ahit hc.2, fun hc ↦ ?_, ?_, s01.trans as0, s57.trans as57, by omega⟩
    · by_cases hh : hit
      · rw [if_pos ⟨eq, hh⟩]
        rw [if_pos hh] at a4
        exact a4
      · rw [if_neg (fun hc ↦ hh hc.2)]
        rw [if_neg hh] at a4
        exact a4
    · rw [amiss (fun hh ↦ hc ⟨eq, hh⟩)]
      exact k3.read (by omega) (by omega) (Or.inr (Nat.zero_le _))
    · exact fun x fx cx wx ↦ (akeep x fx cx wx).trans (k3 x fx cx (Or.inr (Nat.zero_le _)))

public theorem bq74ScanBody_spec {w n inB sB dB a u c mk d h p e lv K : ℕ} {R lo hi : ℝ}
    {i j : ℤ} {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))} {pt : ℝ × ℝ}
    {hit : Prop} [Decidable hit] {m : Mem w}
    (low : 128 ≤ inB) (inS : inB + 2 * u + 2 < sB) (sD : sB + u < dB) (dP : dB + u < p)
    (pE : p + 3 ≤ e) (fits : e + 3 * K < 2 ^ w) (hK : arcFieldPieceCount field = K)
    (nFit : n < 2 ^ w) (aLow : 22 ≤ a) (aFit : a < 2 ^ w) (mkLe : mk ≤ 2) (dLe : d ≤ n)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (inSlab : cellTransverse i j pt ∈ Icc lo hi)
    (hitIff : target (cellTransverse i j pt) ≤ ((cellForward i j pt : ℝ) : WithTop ℝ) ↔ hit)
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2))
    (mC : Holds m (sB + u) mk) (dC : Holds m (dB + u) d) (vC : Holds m a u)
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c4 : Holds m 4 h) (c5 : Holds m 5 (c + 1))
    (c6 : Holds m 6 a)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c100 : Holds m 100 sB) (c101 : Holds m 101 dB)
    (c102 : Holds m 102 n) (c113 : Holds m 113 p) :
    MemSpec bq74ScanBody m fun k m' ↦
      Holds m' 5 c ∧ Holds m' 6 (a + 1) ∧
      Holds m' 4 (h + if (mk ≠ 2 ∧ (d = n ∧ hit)) then 1 else 0) ∧
      ((mk ≠ 2 ∧ (d = n ∧ hit)) → Holds m' (dB + u) lv) ∧
      (¬ (mk ≠ 2 ∧ (d = n ∧ hit)) → m' (BitVec.ofNat w (dB + u)) = m (BitVec.ofNat w (dB + u))) ∧
      Keeps 22 (dB + u) (dB + u + 1) m m' ∧ Same 0 1 m m' ∧
      k ≤ 13 * Nat.clog 2 (K + 1) + 185 := by
  unfold bq74ScanBody
  mstep derefWordCell_spec (p := a) (v := BitVec.ofNat w u) c6 (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := sB) (b := u) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := sB + u) (v := BitVec.ofNat w mk) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 2) (dst := 13)
  mstep bq74EqCells_spec (a := mk) (b := 2) (by hold_read) (by hold_read) (by omega) (by omega)
  refine MemSpec.bq74_with (fun m1 ↦ Keeps 22 0 0 m m1 ∧ Same 0 1 m m1 ∧ Same 5 7 m m1 ∧
    Holds m1 10 u) ⟨by pj_keeps, by pj_same, by pj_same, by hold_read⟩ ?_
  rintro ⟨k5, s01, s57, h10⟩
  refine MemSpec.bind (Q₁ := fun k m' ↦
      Holds m' 4 (h + if (mk ≠ 2 ∧ (d = n ∧ hit)) then 1 else 0) ∧
      ((mk ≠ 2 ∧ (d = n ∧ hit)) → Holds m' (dB + u) lv) ∧
      (¬ (mk ≠ 2 ∧ (d = n ∧ hit)) →
        m' (BitVec.ofNat w (dB + u)) = m (BitVec.ofNat w (dB + u))) ∧
      Keeps 22 (dB + u) (dB + u + 1) m m' ∧ Same 0 1 m m' ∧ Same 5 7 m m' ∧
      k ≤ 13 * Nat.clog 2 (K + 1) + 140) ?_ ?_
  · refine bq74_iteCmp (P := mk = 2) (by cell_read) (by omega) (by omega) ?_ ?_
    · intro live
      refine MemSpec.mono (bq74Check_spec (h := h) low (by omega) dP pE fits hK nFit dLe
        (packed.of_same (by pj_same) (by pj_same) (by pj_same)) represents positive inSlab hitIff
        (by cell_read) (by cell_read) (by hold_read) (by cell_read) (by hold_read) h10
        (by cell_read) (by cell_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read)
        (by hold_read)) ?_
      rintro k m' ⟨a4, ahit, amiss, akeep, as0, as57, acost⟩
      refine ⟨?_, fun hc ↦ ahit hc.2, fun hc ↦ ?_, ?_, s01.trans as0, s57.trans as57, by omega⟩
      · by_cases hh : d = n ∧ hit
        · rw [if_pos ⟨live, hh⟩]
          rw [if_pos hh] at a4
          exact a4
        · rw [if_neg (fun hc ↦ hh hc.2)]
          rw [if_neg hh] at a4
          exact a4
      · rw [amiss (fun hh ↦ hc ⟨live, hh⟩)]
        exact k5.read (by omega) (by omega) (Or.inr (Nat.zero_le _))
      · exact fun x fx cx wx ↦ (akeep x fx cx wx).trans (k5 x fx cx (Or.inr (Nat.zero_le _)))
    · intro del
      mlast storeConstCell_spec (k := 0) (dst := 21)
      refine ⟨?_, fun hc ↦ absurd del hc.1, fun _ ↦ by cell_read, by pj_keeps, by pj_same,
        by pj_same, by omega⟩
      rw [if_neg (fun hc ↦ hc.1 del), Nat.add_zero]
      hold_read
  · rintro k1 m6 ⟨q4, qhit, qmiss, qkeep, q01, q57, qcost⟩
    mstep addConstCell_spec (a := a) (by cell_read [q57.read])
    mlast subConstCell_spec (a := c + 1) (by cell_read [q57.read])
    refine ⟨by hold_read [Nat.add_sub_cancel], by hold_read, by hold_read, fun hc ↦ ?_,
      fun hc ↦ ?_, by pj_keeps, by pj_same, by omega⟩
    · have := qhit hc
      hold_read
    · rw [← qmiss hc]
      cell_read

public theorem bq74Scan_spec {w n T inB sB dB vb p e lv K : ℕ} {R lo hi : ℝ} {i j : ℤ}
    {target : ℝ → WithTop ℝ} {field : Option (List (ℝ × (ℝ × ℝ)))}
    {point : Fin n → ℝ × ℝ} {mask dist : Fin n → ℕ} {hit : Fin n → Prop} [DecidablePred hit]
    {blue : List (Fin n)} {m : Mem w}
    (len : blue.length = T) (nodup : blue.Nodup)
    (low : 128 ≤ inB) (inS : inB + 2 * n + 2 < sB) (sD : sB + n ≤ dB) (dV : dB + n ≤ vb)
    (vP : vb + T ≤ p) (pE : p + 3 ≤ e) (fits : e + 3 * K < 2 ^ w)
    (hK : arcFieldPieceCount field = K)
    (packed : RankArcPackedFieldMemory p e (e + K) field m)
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi)
    (query : ∀ u ∈ blue, cellTransverse i j (point u) ∈ Icc lo hi ∧
      (target (cellTransverse i j (point u)) ≤ ((cellForward i j (point u) : ℝ) : WithTop ℝ) ↔
        hit u))
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (marks : ∀ u : Fin n, Holds m (sB + u) (mask u)) (markLe : ∀ u, mask u ≤ 2)
    (dists : ∀ u : Fin n, Holds m (dB + u) (dist u)) (distLe : ∀ u, dist u ≤ n)
    (verts : ∀ k (h : k < blue.length), Holds m (vb + k) blue[k])
    (c0 : m (BitVec.ofNat w 0) = some (.real R)) (c4 : Holds m 4 0) (c5 : Holds m 5 T)
    (c6 : Holds m 6 vb)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c100 : Holds m 100 sB) (c101 : Holds m 101 dB)
    (c102 : Holds m 102 n) (c113 : Holds m 113 p) :
    MemSpec (whileCell 5 bq74ScanBody) m fun k m' ↦
      Holds m' 4 (Finset.univ.filter fun v ↦ v ∈ blue ∧ (mask v ≠ 2 ∧ (dist v = n ∧ hit v))).card ∧
      (∀ v : Fin n, v ∈ blue → (mask v ≠ 2 ∧ (dist v = n ∧ hit v)) → Holds m' (dB + v) lv) ∧
      (∀ v : Fin n, ¬ (v ∈ blue ∧ (mask v ≠ 2 ∧ (dist v = n ∧ hit v))) →
        m' (BitVec.ofNat w (dB + v)) = m (BitVec.ofNat w (dB + v))) ∧
      Keeps 22 dB (dB + n) m m' ∧ k ≤ (13 * Nat.clog 2 (K + 1) + 189) * T + 3 := by
  have nFit : n < 2 ^ w := by omega
  subst len
  refine MemSpec.mono (MemSpec.countdown_const (c := 13 * Nat.clog 2 (K + 1) + 185)
    (fun r m' ↦ r ≤ blue.length ∧ Holds m' 5 r ∧ Holds m' 6 (vb + (blue.length - r)) ∧
      Holds m' 4 (Finset.univ.filter fun v ↦ v ∈ blue.take (blue.length - r) ∧
        (mask v ≠ 2 ∧ (dist v = n ∧ hit v))).card ∧
      (∀ v : Fin n, v ∈ blue.take (blue.length - r) → (mask v ≠ 2 ∧ (dist v = n ∧ hit v)) →
        Holds m' (dB + v) lv) ∧
      (∀ v : Fin n, ¬ (v ∈ blue.take (blue.length - r) ∧ (mask v ≠ 2 ∧ (dist v = n ∧ hit v))) →
        m' (BitVec.ofNat w (dB + v)) = m (BitVec.ofNat w (dB + v))) ∧
      Keeps 22 dB (dB + n) m m' ∧ Same 0 1 m m')
    (by omega) ?_ ?_ (N := blue.length) ?_) ?_
  · rintro r m' ⟨hr, h5, -⟩
    exact ⟨by omega, h5⟩
  · rintro r m₁ ⟨hr, h5, h6, h4, done, todo, keep, same⟩
    generalize hd : blue.length - (r + 1) = d at h6 h4 done todo
    have hdT : d < blue.length := by omega
    have uLt := (blue[d]).isLt
    obtain ⟨xu, yu⟩ := coords blue[d]
    obtain ⟨slab, iff⟩ := query blue[d] (List.getElem_mem hdT)
    have uNot := bq74_not_mem_take nodup hdT
    have rd : ∀ a x, a < 2 ^ w → 22 ≤ a → (a < dB ∨ dB + n ≤ a) →
        m (BitVec.ofNat w a) = x → m₁ (BitVec.ofNat w a) = x :=
      fun a x fa la wa h ↦ (keep.read fa la wa).trans h
    have ts : blue.take (d + 1) = blue.take d ++ [blue[d]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hdT]
      rfl
    refine MemSpec.mono (bq74ScanBody_spec (c := r) (a := vb + d) (u := blue[d])
      (mk := mask blue[d]) (d := dist blue[d]) (hit := hit blue[d]) (pt := point blue[d])
      low (by omega) (by omega) (by omega) pE fits hK nFit (by omega) (by omega) (markLe _)
      (distLe _) (packed.of_same (keep.same (by omega) (Or.inr (by omega)))
        (keep.same (by omega) (Or.inr (by omega))) (keep.same (by omega) (Or.inr (by omega))))
      represents positive slab iff
      (rd _ _ (by omega) (by omega) (by omega) xu) (rd _ _ (by omega) (by omega) (by omega) yu)
      (rd _ _ (by omega) (by omega) (by omega) (marks _))
      ((todo _ (fun hc ↦ uNot hc.1)).trans (dists _))
      (rd _ _ (by omega) (by omega) (by omega) (verts d hdT))
      ((same.read (by omega) (by omega) (by omega)).trans c0) h4 h5 h6
      (rd _ _ (by omega) (by omega) (by omega) c94) (rd _ _ (by omega) (by omega) (by omega) c95)
      (rd _ _ (by omega) (by omega) (by omega) c96) (rd _ _ (by omega) (by omega) (by omega) c99)
      (rd _ _ (by omega) (by omega) (by omega) c100)
      (rd _ _ (by omega) (by omega) (by omega) c101)
      (rd _ _ (by omega) (by omega) (by omega) c102)
      (rd _ _ (by omega) (by omega) (by omega) c113)) ?_
    rintro k m₂ ⟨d5, d6, d4, dhit, dmiss, dkeep, dsame, dcost⟩
    have Tr : blue.length - r = d + 1 := by omega
    refine ⟨⟨by omega, d5, ?_, ?_, ?_, ?_, ?_, same.trans dsame⟩, by omega⟩
    · rw [Tr, ← Nat.add_assoc]
      exact d6
    · rw [Tr, bq74_card_step blue nodup hdT]
      exact d4
    · intro v hv hc
      rw [Tr, ts] at hv
      rcases List.mem_append.mp hv with hv | hv
      · have ne : (v : ℕ) ≠ (blue[d] : ℕ) := fun e ↦ uNot (Fin.ext e ▸ hv)
        exact (dkeep.read (by omega) (by omega) (by omega)).trans (done v hv hc)
      · rw [List.mem_singleton] at hv
        subst hv
        exact dhit hc
    · intro v hv
      rw [Tr, ts] at hv
      by_cases hvu : v = blue[d]
      · subst hvu
        rw [dmiss (fun hc ↦ hv ⟨List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)), hc⟩)]
        exact todo _ (fun hc ↦ uNot hc.1)
      · have ne : (v : ℕ) ≠ (blue[d] : ℕ) := fun e ↦ hvu (Fin.ext e)
        rw [dkeep.read (by omega) (by omega) (by omega)]
        exact todo v (fun hc ↦ hv ⟨List.mem_append.mpr (Or.inl hc.1), hc.2⟩)
    · exact keep.trans (dkeep.mono le_rfl (by omega) (by omega))
  · refine ⟨le_rfl, c5, by simpa using c6, by simpa using c4, ?_, fun v _ ↦ rfl,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩
    intro v hv
    simp at hv
  · rintro k m' ⟨⟨-, -, -, h4, done, todo, keep, -⟩, cost⟩
    rw [Nat.sub_zero, List.take_length] at h4 done todo
    rw [show 13 * Nat.clog 2 (K + 1) + 185 + 4 = 13 * Nat.clog 2 (K + 1) + 189 by omega] at cost
    exact ⟨h4, done, todo, keep, cost⟩

@[expose] public def bq74ProjBody : Stmt :=
  .seq (derefWordCell 65 0 67)
  (.seq (bumpCell 68 99 67 2)
  (.seq (derefRealCell 68 1 69)
  (.seq (derefRealCell 68 2 70)
  (.seq (proj74Project 69 70 94 95 71)
  (.seq (proj74StoreReal 69 66 0)
  (.seq (proj74StoreReal 70 66 1)
  (.seq (addConstCell 65 65 1)
  (.seq (addConstCell 66 66 2) (subConstCell 64 64 1)))))))))

public theorem bq74ProjBody_spec {w inB q a u c : ℕ} {pt : ℝ × ℝ} {i j : ℤ} {m : Mem w}
    (wBig : 256 < 2 ^ w) (qLow : 72 ≤ q) (qFit : q + 2 < 2 ^ w) (inLow : 72 ≤ inB)
    (inFit : inB + 2 * u + 2 < 2 ^ w)
    (c64 : Holds m 64 (c + 1)) (c65 : Holds m 65 a) (c66 : Holds m 66 q) (ca : Holds m a u)
    (c99 : Holds m 99 inB)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (xC : m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real pt.1))
    (yC : m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real pt.2)) :
    MemSpec bq74ProjBody m fun k m' ↦
      Holds m' 64 c ∧ Holds m' 65 (a + 1) ∧ Holds m' 66 (q + 2) ∧
      m' (BitVec.ofNat w q) = some (.real (cellTransverse i j pt)) ∧
      m' (BitVec.ofNat w (q + 1)) = some (.real (cellForward i j pt)) ∧
      Keeps 72 q (q + 2) m m' ∧ Same 0 64 m m' ∧ k = 85 := by
  unfold bq74ProjBody
  mstep derefWordCell_spec (p := a) (v := BitVec.ofNat w u) c65 (by cell_read)
  mstep bumpCell_spec (mult := 2) (a := inB) (b := u) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := inB + 2 * u) (x := pt.1) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := inB + 2 * u) (x := pt.2) (by cell_read) (by cell_read)
  mstep proj74Project_spec (p := pt) (i := i) (j := j) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)
  mstep proj74StoreReal_spec (p := q) (x := cellTransverse i j pt) (by cell_read) (by cell_read)
  mstep proj74StoreReal_spec (p := q) (x := cellForward i j pt) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := a) (by cell_read)
  mstep addConstCell_spec (a := q) (by cell_read)
  mlast subConstCell_spec (a := c + 1) (by cell_read)
  refine ⟨by hold_read [Nat.add_sub_cancel], by hold_read, by hold_read, by cell_read,
    by cell_read, ?_, ?_, rfl⟩
  · pj_keeps
  · pj_same

public theorem bq74ProjLoop_spec {w n inB rb S M : ℕ} {point : Fin n → ℝ × ℝ}
    {reds : List (Fin n)} {i j : ℤ} {m : Mem w}
    (wBig : 256 < 2 ^ w) (len : reds.length = M) (inLow : 128 ≤ inB) (inS : inB + 2 * n + 2 ≤ S)
    (rbLow : 72 ≤ rb)
    (rbS : rb + M ≤ S) (fit : S + 2 * M < 2 ^ w)
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (redsAt : ∀ k (h : k < reds.length), Holds m (rb + k) reds[k])
    (c64 : Holds m 64 M) (c65 : Holds m 65 rb) (c66 : Holds m 66 S)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ))) (c99 : Holds m 99 inB) :
    MemSpec (whileCell 64 bq74ProjBody) m fun k m' ↦
      SrcCenters m' S 2
        (reds.map fun r ↦ (cellTransverse i j (point r), cellForward i j (point r))) ∧
      Keeps 72 S (S + 2 * M) m m' ∧ Same 0 64 m m' ∧ k ≤ 89 * M + 3 := by
  subst len
  refine MemSpec.mono (MemSpec.countdown_const (c := 85)
    (fun r m' ↦ r ≤ reds.length ∧ Holds m' 64 r ∧ Holds m' 65 (rb + (reds.length - r)) ∧
      Holds m' 66 (S + 2 * (reds.length - r)) ∧
      (∀ k (h : k < reds.length), k < reds.length - r →
        m' (BitVec.ofNat w (S + 2 * k)) = some (.real (cellTransverse i j (point reds[k]))) ∧
        m' (BitVec.ofNat w (S + 2 * k + 1)) = some (.real (cellForward i j (point reds[k])))) ∧
      Keeps 72 S (S + 2 * reds.length) m m' ∧ Same 0 64 m m')
    (by omega) ?_ ?_ (N := reds.length) ?_) ?_
  · rintro r m' ⟨hr, h64, -⟩
    exact ⟨by omega, h64⟩
  · rintro r m₁ ⟨hr, h64, h65, h66, done, keep, same⟩
    generalize hd : reds.length - (r + 1) = d at h65 h66 done
    have hdT : d < reds.length := by omega
    have uLt := (reds[d]).isLt
    obtain ⟨xu, yu⟩ := coords reds[d]
    have rd : ∀ a x, a < 2 ^ w → 72 ≤ a → (a < S ∨ S + 2 * reds.length ≤ a) →
        m (BitVec.ofNat w a) = x → m₁ (BitVec.ofNat w a) = x :=
      fun a x fa la wa h ↦ (keep.read fa la wa).trans h
    refine MemSpec.mono (bq74ProjBody_spec (c := r) (a := rb + d) (q := S + 2 * d) (u := reds[d])
      (pt := point reds[d]) (i := i) (j := j) wBig (by omega) (by omega) (by omega) (by omega)
      h64 h65 h66 (rd _ _ (by omega) (by omega) (by omega) (redsAt d hdT))
      (rd _ _ (by omega) (by omega) (by omega) c99) (rd _ _ (by omega) (by omega) (by omega) c94)
      (rd _ _ (by omega) (by omega) (by omega) c95) (rd _ _ (by omega) (by omega) (by omega) xu)
      (rd _ _ (by omega) (by omega) (by omega) yu)) ?_
    rintro k m₂ ⟨e64, e65, e66, eq0, eq1, ekeep, esame, rfl⟩
    have Tr : reds.length - r = d + 1 := by omega
    refine ⟨⟨by omega, e64, ?_, ?_, ?_, keep.trans (ekeep.mono le_rfl (by omega) (by omega)),
      same.trans esame⟩, le_rfl⟩
    · rw [Tr, show rb + (d + 1) = rb + d + 1 by ring]
      exact e65
    · rw [Tr, show S + 2 * (d + 1) = S + 2 * d + 2 by ring]
      exact e66
    · intro k hk hkd
      rw [Tr] at hkd
      by_cases hkd' : k = d
      · subst hkd'
        exact ⟨eq0, eq1⟩
      · obtain ⟨a0, a1⟩ := done k hk (by omega)
        exact ⟨(ekeep.read (by omega) (by omega) (by omega)).trans a0,
          (ekeep.read (by omega) (by omega) (by omega)).trans a1⟩
  · refine ⟨le_rfl, c64, by simpa using c65, by simpa using c66, fun k hk hk' ↦ by omega,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, keep, same⟩, cost⟩
    refine ⟨bq74_srcCenters _ S fun k hk ↦ ?_, keep, same, by omega⟩
    simp only [List.length_map] at hk
    simp only [List.getElem_map]
    exact done k hk (by omega)

@[expose] public def bq74SetupA : Stmt :=
  .seq (copyWordCell 193 102)
  (.seq (copyWordCell 225 99)
  (.seq (addConstCell 100 228 16)
  (.seq (bumpCell 101 100 102 1)
  (.seq (addConstCell 101 101 1)
  (.seq (bumpCell 98 101 102 1)
  (.seq (addConstCell 98 98 1)
  (.seq (derefWordCell 98 2 80)
  (.seq (bumpCell 80 80 93 1)
  (.seq (derefWordCell 80 0 81)
  (.seq (derefWordCell 98 3 80)
  (.seq (bumpCell 80 80 93 1)
  (.seq (derefWordCell 80 0 104)
  (.seq (derefWordCell 98 4 80)
  (.seq (bumpCell 103 80 81 1) (derefWordCell 103 0 82)))))))))))))))

public theorem bq74SetupA_spec {w n R4 inB sB dB P t st sz vt cs csz q0 : ℕ} {m : Mem w}
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (low : 256 ≤ R4) (fit : P + st + sz + vt + t + cs + 16 < 2 ^ w)
    (hN : Holds m 193 n) (hI : Holds m 225 inB) (hR : Holds m 228 R4) (hT : Holds m 93 t)
    (hSt : Holds m (P + 2) (P + st)) (hSz : Holds m (P + 3) (P + sz))
    (hVt : Holds m (P + 4) (P + vt)) (hCs : Holds m (P + st + t) cs)
    (hCz : Holds m (P + sz + t) csz) (hQ : Holds m (P + vt + cs) q0) :
    MemSpec bq74SetupA m fun k m' ↦
      Holds m' 98 P ∧ Holds m' 99 inB ∧ Holds m' 100 sB ∧ Holds m' 101 dB ∧ Holds m' 102 n ∧
      Holds m' 103 (P + vt + cs) ∧ Holds m' 104 csz ∧ Holds m' 82 q0 ∧
      Same 83 98 m m' ∧ Keeps 105 0 0 m m' ∧ k = 108 := by
  subst hp hd hs
  unfold bq74SetupA
  mstep copyWordCell_spec (v := BitVec.ofNat w n) hN
  mstep copyWordCell_spec (v := BitVec.ofNat w inB) (by cell_read)
  mstep addConstCell_spec (a := R4) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := R4 + 16) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := R4 + 16 + n) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := R4 + 16 + n + 1) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := R4 + 16 + n + 1 + n) (by cell_read)
  mstep derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1)
    (v := BitVec.ofNat w (R4 + 16 + n + 1 + n + 1 + st)) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := R4 + 16 + n + 1 + n + 1 + st) (b := t) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1 + st + t) (v := BitVec.ofNat w cs)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1)
    (v := BitVec.ofNat w (R4 + 16 + n + 1 + n + 1 + sz)) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := R4 + 16 + n + 1 + n + 1 + sz) (b := t) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1 + sz + t) (v := BitVec.ofNat w csz)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1)
    (v := BitVec.ofNat w (R4 + 16 + n + 1 + n + 1 + vt)) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := R4 + 16 + n + 1 + n + 1 + vt) (b := cs) (by cell_read)
    (by cell_read)
  mlast derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1 + vt + cs) (v := BitVec.ofNat w q0)
    (by cell_read) (by cell_read)
  refine ⟨by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by hold_read,
    by hold_read, by hold_read, by pj_same, by pj_keeps, rfl⟩

@[expose] public def bq74SetupB : Stmt :=
  .seq (bumpCell 83 99 82 2)
  (.seq (derefRealCell 83 1 84)
  (.seq (derefRealCell 83 2 85)
  (.seq (proj74Cell 84 85)
  (.seq (proj74RealConst 86 (1 / 2))
  (.seq (proj74RealOp .mul 84 84 86)
  (.seq (proj74RealOp .mul 85 85 86)
  (.seq (proj74RealConst 86 (1 / 4))
  (.seq (proj74RealOp .add 84 84 86)
  (.seq (proj74RealOp .add 85 85 86)
  (.seq (proj74Project 84 85 94 95 111)
  (.seq (proj74RealOp .mul 87 94 94)
  (.seq (proj74RealUnary .sqrt 87 87)
  (.seq (proj74RealOp .mul 88 95 95)
  (.seq (proj74RealUnary .sqrt 88 88)
  (.seq (proj74RealOp .add 87 87 88)
  (.seq (proj74RealOp .mul 87 87 86)
  (.seq (proj74RealOp .sub 110 84 87) (proj74RealOp .add 112 84 87))))))))))))))))))

public theorem bq74SetupB_spec {w sv inB : ℕ} {m : Mem w} {p : ℝ × ℝ} {i j : ℤ}
    (fits : 256 < 2 ^ w) (inLow : 128 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (sCell : Holds m 82 sv) (inCell : Holds m 99 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 95) = some (.real (j : ℝ))) :
    MemSpec bq74SetupB m fun k m' ↦
      m' (BitVec.ofNat w 110) = some (.real (cellTransverseSlab i j (halfUnitCell p)).1) ∧
      m' (BitVec.ofNat w 111) = some (.real ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) ∧
      m' (BitVec.ofNat w 112) = some (.real (cellTransverseSlab i j (halfUnitCell p)).2) ∧
      Same 0 83 m m' ∧ Same 89 110 m m' ∧ Keeps 113 0 0 m m' ∧ k = 145 := by
  obtain ⟨cx, hcx⟩ : ∃ cx : ℝ, cx =
      ((halfUnitCell p).1 : ℝ) * ((1 / 2 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : ℝ, cy =
      ((halfUnitCell p).2 : ℝ) * ((1 / 2 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨wd, hwd⟩ : ∃ wd : ℝ, wd = (Real.sqrt ((i : ℝ) * (i : ℝ)) +
      Real.sqrt ((j : ℝ) * (j : ℝ))) * ((1 / 4 : ℚ) : ℝ) := ⟨_, rfl⟩
  have center : halfUnitCellCenter (halfUnitCell p) = (cx, cy) := by
    rw [hcx, hcy]
    simp only [halfUnitCellCenter, Prod.mk.injEq]
    refine ⟨by push_cast; ring, by push_cast; ring⟩
  have width : cellTransverseHalfWidth i j = wd := by
    rw [hwd, Real.sqrt_mul_self_eq_abs, Real.sqrt_mul_self_eq_abs]
    unfold cellTransverseHalfWidth
    push_cast
    ring
  have hl : (cellTransverseSlab i j (halfUnitCell p)).1 = cellTransverse i j (cx, cy) - wd := by
    simp only [cellTransverseSlab, center, width]
  have hr : (cellTransverseSlab i j (halfUnitCell p)).2 = cellTransverse i j (cx, cy) + wd := by
    simp only [cellTransverseSlab, center, width]
  rw [hl, hr]
  unfold bq74SetupB
  mstep bumpCell_spec (mult := 2) inCell sCell
  mstep derefRealCell_spec (p := inB + 2 * sv) (x := p.1) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := inB + 2 * sv) (x := p.2) (by cell_read) (by cell_read)
  mstep proj74Cell_spec (p := p) (by cell_read) (by cell_read)
  mstep proj74RealConst_spec (dst := 86) (q := 1 / 2)
  mstep proj74RealOp_spec (op := .mul) (x := ((halfUnitCell p).1 : ℝ))
    (y := ((1 / 2 : ℚ) : ℝ)) (z := ((halfUnitCell p).1 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealOp_spec (op := .mul) (x := ((halfUnitCell p).2 : ℝ))
    (y := ((1 / 2 : ℚ) : ℝ)) (z := ((halfUnitCell p).2 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealConst_spec (dst := 86) (q := 1 / 4)
  mstep proj74RealOp_spec (op := .add) (x := ((halfUnitCell p).1 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (y := ((1 / 4 : ℚ) : ℝ)) (z := cx) (by cell_read) (by cell_read) (by rw [hcx]; rfl)
  mstep proj74RealOp_spec (op := .add) (x := ((halfUnitCell p).2 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (y := ((1 / 4 : ℚ) : ℝ)) (z := cy) (by cell_read) (by cell_read) (by rw [hcy]; rfl)
  mstep proj74Project_spec (p := (cx, cy)) (i := i) (j := j) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)
  mstep proj74RealOp_spec (op := .mul) (x := (i : ℝ)) (y := (i : ℝ)) (z := (i : ℝ) * (i : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealUnary_spec (op := .sqrt) (x := (i : ℝ) * (i : ℝ))
    (z := Real.sqrt ((i : ℝ) * (i : ℝ))) (by cell_read)
    (by simp [evalRealUnary, mul_self_nonneg])
  mstep proj74RealOp_spec (op := .mul) (x := (j : ℝ)) (y := (j : ℝ)) (z := (j : ℝ) * (j : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealUnary_spec (op := .sqrt) (x := (j : ℝ) * (j : ℝ))
    (z := Real.sqrt ((j : ℝ) * (j : ℝ))) (by cell_read)
    (by simp [evalRealUnary, mul_self_nonneg])
  mstep proj74RealOp_spec (op := .add) (x := Real.sqrt ((i : ℝ) * (i : ℝ)))
    (y := Real.sqrt ((j : ℝ) * (j : ℝ)))
    (z := Real.sqrt ((i : ℝ) * (i : ℝ)) + Real.sqrt ((j : ℝ) * (j : ℝ)))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealOp_spec (op := .mul)
    (x := Real.sqrt ((i : ℝ) * (i : ℝ)) + Real.sqrt ((j : ℝ) * (j : ℝ)))
    (y := ((1 / 4 : ℚ) : ℝ)) (z := wd) (by cell_read) (by cell_read) (by rw [hwd]; rfl)
  mstep proj74RealOp_spec (op := .sub) (x := cellTransverse i j (cx, cy)) (y := wd)
    (z := cellTransverse i j (cx, cy) - wd) (by cell_read) (by cell_read) rfl
  mlast proj74RealOp_spec (op := .add) (x := cellTransverse i j (cx, cy)) (y := wd)
    (z := cellTransverse i j (cx, cy) + wd) (by cell_read) (by cell_read) rfl
  refine ⟨by cell_read, by cell_read, by cell_read, by pj_same, by pj_same, by pj_keeps, rfl⟩

@[expose] public def bq74SetupC : Stmt :=
  .seq (copyWordCell 91 106)
  (.seq (derefWordCell 98 13 107)
  (.seq (derefWordCell 98 11 108)
  (.seq (derefWordCell 98 12 109)
  (.seq (derefWordCell 98 14 113) (derefWordCell 98 15 114)))))

public theorem bq74SetupC_spec {w M P S Lbase base p dE : ℕ} {m : Mem w}
    (low : 128 ≤ P) (fit : P + 15 < 2 ^ w)
    (c91 : Holds m 91 M) (c98 : Holds m 98 P)
    (hL : Holds m (P + 11) Lbase) (hB : Holds m (P + 12) base) (hS : Holds m (P + 13) S)
    (hp : Holds m (P + 14) p) (hE : Holds m (P + 15) dE) :
    MemSpec bq74SetupC m fun k m' ↦
      Holds m' 106 M ∧ Holds m' 107 S ∧ Holds m' 108 Lbase ∧ Holds m' 109 base ∧
      Holds m' 113 p ∧ Holds m' 114 dE ∧ Same 0 106 m m' ∧ Same 110 113 m m' ∧
      Keeps 115 0 0 m m' ∧ k = 39 := by
  unfold bq74SetupC
  mstep copyWordCell_spec (v := BitVec.ofNat w M) c91
  mstep derefWordCell_spec (p := P) (v := BitVec.ofNat w S) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P) (v := BitVec.ofNat w Lbase) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P) (v := BitVec.ofNat w base) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P) (v := BitVec.ofNat w p) (by cell_read) (by cell_read)
  mlast derefWordCell_spec (p := P) (v := BitVec.ofNat w dE) (by cell_read) (by cell_read)
  refine ⟨by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by hold_read,
    by pj_same, by pj_same, by pj_keeps, rfl⟩

@[expose] public def bq74Front : Stmt :=
  .seq bq74SetupA (.seq bq74SetupB (.seq bq74SetupC
  (.seq (copyWordCell 91 64) (.seq (copyWordCell 92 65) (.seq (copyWordCell 107 66)
    (whileCell 64 bq74ProjBody))))))

public theorem bq74Front_spec {w n R4 inB sB dB P st sz vt t cs csz M rb S Lbase base p dE : ℕ}
    {q0 : Fin n} {cell : ℤ × ℤ} {point : Fin n → ℝ × ℝ} {reds : List (Fin n)} {i j : ℤ}
    {m : Mem w}
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (hcell : halfUnitCell (point q0) = cell) (len : reds.length = M)
    (inLow : 256 ≤ inB) (inR : inB + 2 * n + 3 ≤ R4)
    (fitA : P + st + sz + vt + t + cs + 16 < 2 ^ w)
    (rbLow : 128 ≤ rb) (rbS : rb + M ≤ S) (inS : inB + 2 * n + 2 ≤ S) (fit : S + 2 * M < 2 ^ w)
    (hN : Holds m 193 n) (hI : Holds m 225 inB) (hR : Holds m 228 R4) (hT : Holds m 93 t)
    (hSt : Holds m (P + 2) (P + st)) (hSz : Holds m (P + 3) (P + sz))
    (hVt : Holds m (P + 4) (P + vt)) (hCs : Holds m (P + st + t) cs)
    (hCz : Holds m (P + sz + t) csz) (hQ : Holds m (P + vt + cs) q0)
    (hL : Holds m (P + 11) Lbase) (hB : Holds m (P + 12) base) (hS : Holds m (P + 13) S)
    (hpp : Holds m (P + 14) p) (hE : Holds m (P + 15) dE)
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (redsAt : ∀ k (h : k < reds.length), Holds m (rb + k) reds[k])
    (c91 : Holds m 91 M) (c92 : Holds m 92 rb)
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ))) :
    MemSpec bq74Front m fun k m' ↦
      OwnCells m' 106 M S Lbase base p dE (cellTransverseSlab i j cell).1
        ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) (cellTransverseSlab i j cell).2 ∧
      SrcCenters m' S 2
        (reds.map fun r ↦ (cellTransverse i j (point r), cellForward i j (point r))) ∧
      Holds m' 99 inB ∧ Holds m' 100 sB ∧ Holds m' 101 dB ∧ Holds m' 102 n ∧
      Holds m' 103 (P + vt + cs) ∧ Holds m' 104 csz ∧
      Keeps 128 S (S + 2 * M) m m' ∧ Same 91 98 m m' ∧ k ≤ 89 * M + 307 := by
  subst hcell len
  have hw : 256 < 2 ^ w := by omega
  have hq := q0.isLt
  unfold bq74Front
  refine MemSpec.bind (bq74SetupA_spec hs hd hp (by omega) fitA hN hI hR hT hSt hSz hVt hCs hCz
    hQ) ?_
  rintro k1 m1 ⟨a98, a99, a100, a101, a102, a103, a104, a82, aSame, aKeep, rfl⟩
  obtain ⟨xq, yq⟩ := coords q0
  refine MemSpec.bind (bq74SetupB_spec (i := i) (j := j) hw (by omega) (by omega) a82 a99
    ((aKeep.read (by omega) (by omega) (by omega)).trans xq)
    ((aKeep.read (by omega) (by omega) (by omega)).trans yq)
    ((aSame.read (by omega) (by omega) (by omega)).trans c94)
    ((aSame.read (by omega) (by omega) (by omega)).trans c95)) ?_
  rintro k2 m2 ⟨b110, b111, b112, bS0, bS89, bKeep, rfl⟩
  have tr2 : ∀ a x, a < 2 ^ w → 115 ≤ a → m (BitVec.ofNat w a) = x →
      m2 (BitVec.ofNat w a) = x := fun a x fa la h ↦
    (bKeep.read fa (by omega) (by omega)).trans ((aKeep.read fa (by omega) (by omega)).trans h)
  refine MemSpec.bind (bq74SetupC_spec (M := reds.length) (by omega) (by omega)
    ((bS89.read (by omega) (by omega) (by omega)).trans
      ((aSame.read (by omega) (by omega) (by omega)).trans c91))
    ((bS89.read (by omega) (by omega) (by omega)).trans a98)
    (tr2 _ _ (by omega) (by omega) hL) (tr2 _ _ (by omega) (by omega) hB)
    (tr2 _ _ (by omega) (by omega) hS) (tr2 _ _ (by omega) (by omega) hpp)
    (tr2 _ _ (by omega) (by omega) hE)) ?_
  rintro k3 m3 ⟨c106, c107, c108, c109, c113, c114, cS0, cS110, cKeep, rfl⟩
  have tr3 : ∀ a x, a < 2 ^ w → 115 ≤ a → m (BitVec.ofNat w a) = x →
      m3 (BitVec.ofNat w a) = x := fun a x fa la h ↦
    (cKeep.read fa (by omega) (by omega)).trans (tr2 a x fa la h)
  have lowA : ∀ a x, a < 2 ^ w → 91 ≤ a → a < 98 → m (BitVec.ofNat w a) = x →
      m3 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (cS0.read fa (by omega) (by omega)).trans ((bS89.read fa (by omega) (by omega)).trans
      ((aSame.read fa (by omega) (by omega)).trans h))
  have midA : ∀ a x, a < 2 ^ w → 98 ≤ a → a < 106 → m1 (BitVec.ofNat w a) = x →
      m3 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (cS0.read fa (by omega) (by omega)).trans ((bS89.read fa (by omega) (by omega)).trans h)
  have d91 := lowA _ _ (by omega) (by omega) (by omega) c91
  have d92 := lowA _ _ (by omega) (by omega) (by omega) c92
  have d94 := lowA _ _ (by omega) (by omega) (by omega) c94
  have d95 := lowA _ _ (by omega) (by omega) (by omega) c95
  have d99 := midA _ _ (by omega) (by omega) (by omega) a99
  have d100 := midA _ _ (by omega) (by omega) (by omega) a100
  have d101 := midA _ _ (by omega) (by omega) (by omega) a101
  have d102 := midA _ _ (by omega) (by omega) (by omega) a102
  have d103 := midA _ _ (by omega) (by omega) (by omega) a103
  have d104 := midA _ _ (by omega) (by omega) (by omega) a104
  have d110 := (cS110.read (by omega) (by omega) (by omega)).trans b110
  have d111 := (cS110.read (by omega) (by omega) (by omega)).trans b111
  have d112 := (cS110.read (by omega) (by omega) (by omega)).trans b112
  have co3 : ∀ u : Fin n, m3 (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m3 (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2) := fun u ↦ by
    have := u.isLt
    exact ⟨tr3 _ _ (by omega) (by omega) (coords u).1, tr3 _ _ (by omega) (by omega) (coords u).2⟩
  have rd3 : ∀ k (h : k < reds.length), Holds m3 (rb + k) reds[k] := fun k h ↦
    tr3 _ _ (by omega) (by omega) (redsAt k h)
  mstep copyWordCell_spec (v := BitVec.ofNat w reds.length) d91
  mstep copyWordCell_spec (v := BitVec.ofNat w rb) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w S) (by cell_read)
  refine MemSpec.mono (bq74ProjLoop_spec (reds := reds) (point := point) (i := i) (j := j)
    (S := S) (rb := rb) (inB := inB) hw rfl (by omega) inS (by omega) rbS fit
    (fun u ↦ by
      have := u.isLt
      obtain ⟨x1, x2⟩ := co3 u
      exact ⟨by cell_read, by cell_read⟩)
    (fun k h ↦ by
      have := rd3 k h
      hold_read)
    (by hold_read) (by hold_read) (by hold_read) (by cell_read) (by cell_read) (by hold_read)) ?_
  rintro k5 m5 ⟨src, keep5, same5, cost5⟩
  have up : ∀ a x, a < 2 ^ w → 72 ≤ a → a < S → m3 (BitVec.ofNat w a) = x →
      m5 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (keep5.read fa la (Or.inl ua)).trans (by cell_read)
  refine ⟨⟨up _ _ (by omega) (by omega) (by omega) c106, up _ _ (by omega) (by omega) (by omega) c107,
    up _ _ (by omega) (by omega) (by omega) c108, up _ _ (by omega) (by omega) (by omega) c109,
    up _ _ (by omega) (by omega) (by omega) d110, up _ _ (by omega) (by omega) (by omega) d111,
    up _ _ (by omega) (by omega) (by omega) d112, up _ _ (by omega) (by omega) (by omega) c113,
    up _ _ (by omega) (by omega) (by omega) c114⟩, src,
    up _ _ (by omega) (by omega) (by omega) d99, up _ _ (by omega) (by omega) (by omega) d100,
    up _ _ (by omega) (by omega) (by omega) d101, up _ _ (by omega) (by omega) (by omega) d102,
    up _ _ (by omega) (by omega) (by omega) d103, up _ _ (by omega) (by omega) (by omega) d104,
    ?_, ?_, by omega⟩
  · intro a fa ca wa
    rw [keep5.read fa (by omega) wa]
    cell_read [cKeep.read, bKeep.read, aKeep.read]
  · intro a fa la ua
    rw [keep5.read fa (by omega) (Or.inl (by omega))]
    cell_read [cS0.read, bS89.read, aSame.read]

@[expose] public def bq74Back : Stmt :=
  .seq (cacheOwn74 106)
  (.seq (copyRealCell 111 0) (.seq (storeConstCell 0 4) (.seq (copyWordCell 104 5)
    (.seq (copyWordCell 103 6) (whileCell 5 bq74ScanBody)))))

public theorem bq74Back_spec {w n M T inB sB dB vb S Lbase base p dE lv D N : ℕ} {lo R hi : ℝ}
    {i j : ℤ} {centers : List (ℝ × ℝ)} {target : ℝ → WithTop ℝ}
    {point : Fin n → ℝ × ℝ} {mask dist : Fin n → ℕ} {hit : Fin n → Prop} [DecidablePred hit]
    {blue : List (Fin n)} {m : Mem w}
    (hlen : centers.length = M) (hD : Nat.clog 2 M = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (represents : arcFieldRepresents R lo hi (ownArcFieldList centers R lo hi) target)
    (inLow : 128 ≤ inB) (inS : inB + 2 * n + 2 < sB) (sD : sB + n ≤ dB) (dV : dB + n ≤ vb)
    (vL : vb + T ≤ Lbase) (lensLow : 128 ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (srcAbove : base + D * (9 * N) + 3 * N ≤ S)
    (srcBelow : S + 2 * M ≤ p) (descBelow : p + 3 ≤ dE) (fits : dE + 3 * M < 2 ^ w)
    (cells : OwnCells m 106 M S Lbase base p dE lo R hi) (source : SrcCenters m S 2 centers)
    (len : blue.length = T) (nodup : blue.Nodup)
    (query : ∀ u ∈ blue, cellTransverse i j (point u) ∈ Icc lo hi ∧
      (target (cellTransverse i j (point u)) ≤ ((cellForward i j (point u) : ℝ) : WithTop ℝ) ↔
        hit u))
    (coords : ∀ u : Fin n, m (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2))
    (marks : ∀ u : Fin n, Holds m (sB + u) (mask u)) (markLe : ∀ u, mask u ≤ 2)
    (dists : ∀ u : Fin n, Holds m (dB + u) (dist u)) (distLe : ∀ u, dist u ≤ n)
    (verts : ∀ k (h : k < blue.length), Holds m (vb + k) blue[k])
    (c94 : m (BitVec.ofNat w 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat w 95) = some (.real (j : ℝ)))
    (c96 : Holds m 96 lv) (c99 : Holds m 99 inB) (c100 : Holds m 100 sB) (c101 : Holds m 101 dB)
    (c102 : Holds m 102 n) (c103 : Holds m 103 vb) (c104 : Holds m 104 T) :
    MemSpec bq74Back m fun k m' ↦
      Holds m' 4 (Finset.univ.filter fun v ↦ v ∈ blue ∧ (mask v ≠ 2 ∧ (dist v = n ∧ hit v))).card ∧
      (∀ v : Fin n, v ∈ blue → (mask v ≠ 2 ∧ (dist v = n ∧ hit v)) → Holds m' (dB + v) lv) ∧
      (∀ v : Fin n, ¬ (v ∈ blue ∧ (mask v ≠ 2 ∧ (dist v = n ∧ hit v))) →
        Holds m' (dB + v) (dist v)) ∧
      Same 91 98 m m' ∧ Same 128 dB m m' ∧ Same (dB + n) Lbase m m' ∧
      Same (dE + 3 * M) (2 ^ w) m m' ∧
      k ≤ 750 * ((M + 1) * (D + 1)) + 15 + (13 * Nat.clog 2 (M + 1) + 189) * T + 3 := by
  subst hlen
  unfold bq74Back
  refine MemSpec.bind (cacheOwn74_spec hD hN positive full (by norm_num) (by omega) lensBelow
    srcAbove srcBelow descBelow fits cells source) ?_
  rintro k1 m1 ⟨packed, -, pieceLe, keep1, same1, -, -, cost1⟩
  obtain ⟨K, hK⟩ : ∃ K, arcFieldPieceCount (ownArcFieldList centers R lo hi) = K := ⟨_, rfl⟩
  rw [hK] at packed pieceLe keep1
  have sm : ∀ a x, a < 2 ^ w → 91 ≤ a → a < 115 → m (BitVec.ofNat w a) = x →
      m1 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦ (same1.read fa la (by omega)).trans h
  have kp : ∀ a x, a < 2 ^ w → 128 ≤ a → a < Lbase → m (BitVec.ofNat w a) = x →
      m1 (BitVec.ofNat w a) = x := fun a x fa la ua h ↦
    (keep1.read fa (by omega) (Or.inl ua)).trans h
  have e111 : m1 (BitVec.ofNat w 111) = some (.real R) :=
    sm _ _ (by omega) (by omega) (by omega) cells.radiusCell
  have e113 : Holds m1 113 p := sm _ _ (by omega) (by omega) (by omega) cells.descCell
  have e94 := sm _ _ (by omega) (by omega) (by omega) c94
  have e95 := sm _ _ (by omega) (by omega) (by omega) c95
  have e96 := sm _ _ (by omega) (by omega) (by omega) c96
  have e99 := sm _ _ (by omega) (by omega) (by omega) c99
  have e100 := sm _ _ (by omega) (by omega) (by omega) c100
  have e101 := sm _ _ (by omega) (by omega) (by omega) c101
  have e102 := sm _ _ (by omega) (by omega) (by omega) c102
  have e103 := sm _ _ (by omega) (by omega) (by omega) c103
  have e104 := sm _ _ (by omega) (by omega) (by omega) c104
  have co1 : ∀ u : Fin n, m1 (BitVec.ofNat w (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m1 (BitVec.ofNat w (inB + 2 * u + 2)) = some (.real (point u).2) := fun u ↦ by
    have := u.isLt
    exact ⟨kp _ _ (by omega) (by omega) (by omega) (coords u).1,
      kp _ _ (by omega) (by omega) (by omega) (coords u).2⟩
  have mk1 : ∀ u : Fin n, Holds m1 (sB + u) (mask u) := fun u ↦ by
    have := u.isLt
    exact kp _ _ (by omega) (by omega) (by omega) (marks u)
  have ds1 : ∀ u : Fin n, Holds m1 (dB + u) (dist u) := fun u ↦ by
    have := u.isLt
    exact kp _ _ (by omega) (by omega) (by omega) (dists u)
  have vs1 : ∀ k (h : k < blue.length), Holds m1 (vb + k) blue[k] := fun k h ↦
    kp _ _ (by omega) (by omega) (by omega) (verts k h)
  mstep copyRealCell_spec (x := R) e111
  mstep storeConstCell_spec (k := 0) (dst := 4)
  mstep copyWordCell_spec (v := BitVec.ofNat w T) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w vb) (by cell_read)
  refine MemSpec.mono (bq74Scan_spec (K := K) (field := ownArcFieldList centers R lo hi)
    (target := target) (hit := hit) (blue := blue) (point := point) (mask := mask) (dist := dist)
    (i := i) (j := j) (R := R) (lo := lo) (hi := hi) (lv := lv) (p := p) (e := dE)
    len nodup inLow inS sD dV (by omega) descBelow (by omega) hK
    (packed.of_same (by pj_same) (by pj_same) (by pj_same)) represents positive query
    (fun u ↦ by
      have := u.isLt
      obtain ⟨x1, x2⟩ := co1 u
      exact ⟨by cell_read, by cell_read⟩)
    (fun u ↦ by
      have := u.isLt
      have := mk1 u
      hold_read) markLe
    (fun u ↦ by
      have := u.isLt
      have := ds1 u
      hold_read) distLe
    (fun k h ↦ by
      have := vs1 k h
      hold_read)
    (by cell_read) (by hold_read) (by hold_read) (by hold_read) (by cell_read) (by cell_read)
    (by hold_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read)) ?_
  rintro k4 m' ⟨s4, shit, smiss, skeep, scost⟩
  have cm : Nat.clog 2 (K + 1) ≤ Nat.clog 2 (centers.length + 1) :=
    Nat.clog_mono_right 2 (by omega)
  have cT : (13 * Nat.clog 2 (K + 1) + 189) * T ≤
      (13 * Nat.clog 2 (centers.length + 1) + 189) * T := Nat.mul_le_mul_right _ (by omega)
  refine ⟨s4, shit, fun v hv ↦ ?_, ?_, ?_, ?_, ?_, by omega⟩
  · have := v.isLt
    have := ds1 v
    exact (smiss v hv).trans (by hold_read)
  · intro a fa la ua
    rw [skeep.read fa (by omega) (by omega)]
    cell_read [same1.read]
  · intro a fa la ua
    rw [skeep.read fa (by omega) (by omega)]
    cell_read [keep1.read]
  · intro a fa la ua
    rw [skeep.read fa (by omega) (by omega)]
    cell_read [keep1.read]
  · intro a fa la ua
    rw [skeep.read fa (by omega) (by omega)]
    cell_read [keep1.read]

@[expose] public def bfsBatch74 : Stmt := .seq bq74Front bq74Back

@[expose] public def bq74Blue {n : ℕ} (D : CellDict74 n) (t : Fin D.C) : List (Fin n) :=
  List.ofFn fun k : Fin (D.cellSize t) ↦
    D.vert ⟨D.cellStart t + k, by
      have := k.isLt
      have := D.cellStart_add_cellSize_le t
      omega⟩

public theorem bq74Blue_length {n : ℕ} (D : CellDict74 n) (t : Fin D.C) :
    (bq74Blue D t).length = D.cellSize t := by
  unfold bq74Blue
  exact List.length_ofFn

public theorem bq74Blue_nodup {n : ℕ} (D : CellDict74 n) (t : Fin D.C) : (bq74Blue D t).Nodup := by
  unfold bq74Blue
  refine List.nodup_ofFn.mpr fun a b h ↦ ?_
  apply Fin.ext
  have := congrArg Fin.val (D.vert.injective h)
  simp only [Fin.val_mk] at this
  omega

public theorem bq74Blue_mem {n : ℕ} {D : CellDict74 n} {point : Fin n → ℝ × ℝ}
    (valid : D.Valid point) (t : Fin D.C) (v : Fin n) : v ∈ bq74Blue D t ↔ D.cellOf v = t := by
  unfold bq74Blue
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    have := k.isLt
    exact (valid.vert_cellOf_eq_iff t _).mpr
      ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
  · intro hv
    have hpos := (valid.vert_cellOf_eq_iff t (D.vert.symm v)).mp
      (by rw [Equiv.apply_symm_apply]; exact hv)
    refine ⟨⟨(D.vert.symm v : ℕ) - D.cellStart t, by omega⟩, ?_⟩
    convert D.vert.apply_symm_apply v using 2
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

public theorem bq74Blue_getElem {n : ℕ} (D : CellDict74 n) (t : Fin D.C) (k : ℕ)
    (h : k < (bq74Blue D t).length) :
    (bq74Blue D t)[k] = D.vert ⟨D.cellStart t + k, by
      have := bq74Blue_length D t
      have := D.cellStart_add_cellSize_le t
      omega⟩ := by
  simp only [bq74Blue, List.getElem_ofFn]

public theorem bq74_header {n : ℕ} {m : Mem (wordWidth 96 n)} {D : CellDict74 n}
    (h : BfsDictAt m D) :
    Holds m (bfsPrivate74 n + 2) (bfsPrivate74 n + bp74Start n) ∧
    Holds m (bfsPrivate74 n + 3) (bfsPrivate74 n + bp74Size n) ∧
    Holds m (bfsPrivate74 n + 4) (bfsPrivate74 n + bp74Vert n) ∧
    Holds m (bfsPrivate74 n + 11) (bfsPrivate74 n + bp74Lens n) ∧
    Holds m (bfsPrivate74 n + 12) (bfsPrivate74 n + bp74OwnBase n) ∧
    Holds m (bfsPrivate74 n + 13) (bfsPrivate74 n + bp74Src n) ∧
    Holds m (bfsPrivate74 n + 14) (bfsPrivate74 n + bp74Desc n) ∧
    Holds m (bfsPrivate74 n + 15) (bfsPrivate74 n + bp74Pieces n) := by
  have g : ∀ k : Fin 15, Holds m (bfsPrivate74 n + ((k : ℕ) + 1)) (bfsPrivate74 n + bp74Sub n k) := by
    intro k
    have := h.header k
    rwa [show bfsPrivate74 n + bp74Hdr + 1 + (k : ℕ) = bfsPrivate74 n + ((k : ℕ) + 1) by
      unfold bp74Hdr; omega] at this
  exact ⟨g 1, g 2, g 3, g 10, g 11, g 12, g 13, g 14⟩

public theorem bq74_dict_of_same {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {m m' : Mem (wordWidth 96 n)} (valid : D.Valid point) (at_ : BfsDictAt m D)
    (s : Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m') : BfsDictAt m' D := by
  have cN := valid.C_le
  have st := bp74Static_eq n
  have sc := bp74Static_le_cells n
  have tr : ∀ a v, a < bp74Static n → Holds m (bfsPrivate74 n + a) v →
      Holds m' (bfsPrivate74 n + a) v := fun a v ha hv ↦
    hv.of_same s (bfs74_private_lt (by omega)) (by omega) (by omega)
  refine ⟨tr _ _ (by unfold bp74Hdr; omega) at_.count, fun k ↦ ?_, fun v ↦ ?_,
    fun c ↦ ?_, fun c ↦ ?_, fun i ↦ ?_, fun c o ↦ ?_⟩
  · have := k.isLt
    have e : bfsPrivate74 n + bp74Hdr + 1 + k = bfsPrivate74 n + (1 + k) := by
      unfold bp74Hdr; omega
    have h := at_.header k
    rw [e] at h ⊢
    exact tr _ _ (by omega) h
  · have := v.isLt
    have h := at_.cellOf v
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74CellOf; omega) h
  · have := c.isLt
    have h := at_.start c
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74Start bp74CellOf; omega) h
  · have := c.isLt
    have h := at_.size c
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74Size bp74Start bp74CellOf; omega) h
  · have := i.isLt
    have h := at_.vert i
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74Vert bp74Size bp74Start bp74CellOf; omega) h
  · have := c.isLt
    have := o.isLt
    have h := at_.nbr c o
    have e : bfsPrivate74 n + bp74Nbr n + 25 * (c : ℕ) + o =
        bfsPrivate74 n + (bp74Nbr n + 25 * (c : ℕ) + o) := by omega
    rw [e] at h ⊢
    exact tr _ _ (by unfold bp74Nbr bp74Vert bp74Size bp74Start bp74CellOf; omega) h

public theorem bq74_masked_adj_iff {n : ℕ} {point : Fin n → ℝ × ℝ} {mask : Fin n → ℕ}
    {reds : List (Fin n)} {cell : ℤ × ℤ} {i j : ℤ} (distinct : i ≠ 0 ∨ j ≠ 0)
    (offset : ∀ r ∈ reds, halfUnitCell (point r) = (cell.1 + i, cell.2 + j))
    (redLive : ∀ r ∈ reds, mask r ≠ 2) {v : Fin n} (hv : halfUnitCell (point v) = cell) :
    (mask v ≠ 2 ∧ ∃ r ∈ reds, squaredSeparation (point r) (point v) ≤ 1) ↔
      ∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v := by
  constructor
  · rintro ⟨mv, r, hr, sq⟩
    refine ⟨r, hr, ⟨fun e ↦ ?_, sq⟩, redLive r hr, mv⟩
    subst e
    have := (offset r hr).symm.trans hv
    have h1 : cell.1 + i = cell.1 := congrArg Prod.fst this
    have h2 : cell.2 + j = cell.2 := congrArg Prod.snd this
    rcases distinct with h | h <;> omega
  · rintro ⟨r, hr, ⟨-, sq⟩, -, mv⟩
    exact ⟨mv, r, hr, sq⟩

open Classical in

public theorem bfsBatch74_spec {n Δ rb lv : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {t : Fin D.C} {i j : ℤ} {mask dist : Fin n → ℕ} {reds : List (Fin n)}
    {m : Mem (wordWidth 96 n)}
    (distinct : i ≠ 0 ∨ j ≠ 0) (valid : D.Valid point) (dict : BfsDictAt m D)
    (dir : Dir74 m n Δ) (input : InputAt m (regionBase n .input) point)
    (marks : ∀ v : Fin n, Holds m (bfsSeed74 n + v) (mask v)) (markLe : ∀ v, mask v ≤ 2)
    (dists : ∀ v : Fin n, Holds m (bfsDist74 n + v) (dist v)) (distLe : ∀ v, dist v ≤ n)
    (redLen : reds.length ≤ n)
    (redsAt : ∀ k (h : k < reds.length), Holds m (rb + k) reds[k])
    (rbLow : bfsPrivate74 n + bp74Static n ≤ rb)
    (rbHigh : rb + reds.length ≤ bfsPrivate74 n + bp74Lens n)
    (offset : ∀ r ∈ reds, halfUnitCell (point r) = ((D.cellAt t).1 + i, (D.cellAt t).2 + j))
    (redLive : ∀ r ∈ reds, mask r ≠ 2)
    (c91 : Holds m 91 reds.length) (c92 : Holds m 92 rb) (c93 : Holds m 93 t)
    (c94 : m (BitVec.ofNat (wordWidth 96 n) 94) = some (.real (i : ℝ)))
    (c95 : m (BitVec.ofNat (wordWidth 96 n) 95) = some (.real (j : ℝ))) (c96 : Holds m 96 lv) :
    MemSpec bfsBatch74 m fun c m' ↦
      (∀ v : Fin n, D.cellOf v = t → dist v = n →
        (∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v) →
        Holds m' (bfsDist74 n + v) lv) ∧
      (∀ v : Fin n, ¬ (D.cellOf v = t ∧ dist v = n ∧
          ∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v) →
        Holds m' (bfsDist74 n + v) (dist v)) ∧
      Holds m' 4 (Finset.univ.filter fun v ↦ D.cellOf v = t ∧ dist v = n ∧
          ∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v).card ∧
      Same 91 97 m m' ∧ Same 128 (bfsDist74 n) m m' ∧
      Same (bfsDist74 n + n) (bfsPrivate74 n + bp74Lens n) m m' ∧
      Same (bfsPrivate74 n + bp74Cells n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsBatchCost74 400 150 reds.length (D.cellSize t) reds.length := by

  obtain ⟨R4, hR4⟩ : ∃ R4, regionBase n .bfsWork = R4 := ⟨_, rfl⟩
  obtain ⟨inB, hinB⟩ : ∃ x, regionBase n .input = x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, bfsPrivate74 n = P := ⟨_, rfl⟩
  have seedE : bfsSeed74 n = R4 + 16 := by rw [← hR4]; rfl
  have distE : bfsDist74 n = R4 + 16 + n + 1 := by rw [← hR4]; unfold bfsDist74; ring
  have privE : R4 + 16 + n + 1 + n + 1 = P := by rw [← hP, ← hR4]; unfold bfsPrivate74; ring
  obtain ⟨bIn, -, -, bBfs, -⟩ := static74_bases n
  rw [hinB] at bIn
  rw [hR4] at bBfs
  have q := quadratic_le_seg n
  have seg2 : 2 * n + 3 ≤ seg n := by nlinarith
  have lowS := low_le_seg n
  have fitP := bfs74_private_fits n
  have sfit := static74_fits n
  rw [hP, hR4] at fitP
  rw [hR4] at sfit
  have hc := bp74Cells_eq n
  have hSt : bp74Start n = 33 + n := by unfold bp74Start bp74CellOf; ring
  have hSz : bp74Size n = 34 + 2 * n := by unfold bp74Size bp74Start bp74CellOf; ring
  have hVt : bp74Vert n = 35 + 3 * n := by unfold bp74Vert bp74Size bp74Start bp74CellOf; ring
  have hStat := bp74Static_eq n
  have hLens : bp74Lens n = bp74Static n + 7 * (n + 1) + 128 := by
    unfold bp74Lens bp74Frame bp74Spare bp74ListB bp74ListA bp74Stamp
    ring
  have hCells : bp74Cells n = bp74Pieces n + 3 * (n + 1) := rfl
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := bp74_own_fits redLen
  rw [hP] at o1 o2 o3 o4 o5 o6 o7 rbLow rbHigh

  have csLe := D.cellStart_add_cellSize_le t
  have szPos := valid.cellSize_pos t
  have tC := t.isLt
  have CN := valid.C_le
  have q0lt : D.cellStart t < n := by omega
  obtain ⟨q0, hq0⟩ : ∃ q : Fin n, D.vert ⟨D.cellStart t, q0lt⟩ = q := ⟨_, rfl⟩
  have q0cell : D.cellOf q0 = t := by
    rw [← hq0]
    exact (valid.vert_cellOf_eq_iff t ⟨D.cellStart t, q0lt⟩).mpr
      ⟨le_rfl, by show D.cellStart t < D.cellStart t + D.cellSize t; omega⟩
  have hq0cell : halfUnitCell (point q0) = D.cellAt t := by
    rw [← valid.cellAt_cellOf q0, q0cell]

  have hN : Holds m 193 n := dir.1
  have hI : Holds m 225 inB := by
    have := dir.2.2.2.2 .input
    rw [hinB] at this
    exact this
  have hR : Holds m 228 R4 := by
    have := dir.2.2.2.2 .bfsWork
    rw [hR4] at this
    exact this
  obtain ⟨h2, h3, h4, h11, h12, h13, h14, h15⟩ := bq74_header dict
  rw [hP] at h2 h3 h4 h11 h12 h13 h14 h15
  have hStart : Holds m (P + bp74Start n + t) (D.cellStart t) := by
    have := dict.start t
    rw [hP] at this
    exact this
  have hSize : Holds m (P + bp74Size n + t) (D.cellSize t) := by
    have := dict.size t
    rw [hP] at this
    exact this
  have hQ : Holds m (P + bp74Vert n + D.cellStart t) q0 := by
    have := dict.vert ⟨D.cellStart t, q0lt⟩
    rw [hP, hq0] at this
    exact this
  have coords : ∀ u : Fin n,
      m (BitVec.ofNat _ (inB + 2 * u + 1)) = some (.real (point u).1) ∧
      m (BitVec.ofNat _ (inB + 2 * u + 2)) = some (.real (point u).2) := fun u ↦ by
    have := bq74_coords input u
    rw [hinB] at this
    exact this

  have offsetF : ∀ r ∈ reds.toFinset,
      halfUnitCell (point r) = ((D.cellAt t).1 + i, (D.cellAt t).2 + j) :=
    fun r hr ↦ offset r (List.mem_toFinset.mp hr)
  obtain ⟨rep, -, blueHit⟩ := bfsBatchField_hit reds reds.toFinset
    (fun r ↦ List.mem_toFinset.symm) point (D.cellAt t) distinct offsetF
  obtain ⟨positive, fullF⟩ := bfsBatch_full reds.toFinset point (D.cellAt t) distinct offsetF
  have full : ∀ c ∈ reds.map (fun r ↦ (cellTransverse i j (point r), cellForward i j (point r))),
      ∀ x ∈ Icc (cellTransverseSlab i j (D.cellAt t)).1 (cellTransverseSlab i j (D.cellAt t)).2,
        0 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (x - c.1) ^ 2 := by
    intro c hc x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    exact fullF r (List.mem_toFinset.mpr hr) x hx
  have query : ∀ u ∈ bq74Blue D t,
      cellTransverse i j (point u) ∈
        Icc (cellTransverseSlab i j (D.cellAt t)).1 (cellTransverseSlab i j (D.cellAt t)).2 ∧
      (attachedArcThreshold reds.toFinset (fun r ↦ lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
          (cellTransverse i j (point r)) (cellForward i j (point r))
          (cellTransverse i j (point u))) ≤ ((cellForward i j (point u) : ℝ) : WithTop ℝ) ↔
        ∃ r ∈ reds, squaredSeparation (point r) (point u) ≤ 1) := by
    intro u hu
    have hc : halfUnitCell (point u) = D.cellAt t := by
      rw [← valid.cellAt_cellOf u, (bq74Blue_mem valid t u).mp hu]
    obtain ⟨s, iff⟩ := blueHit (point u) hc
    refine ⟨s, iff.trans ?_⟩
    simp only [List.mem_toFinset]

  unfold bfsBatch74
  refine MemSpec.bind (bq74Front_spec (R4 := R4) (inB := inB) (sB := R4 + 16)
    (dB := R4 + 16 + n + 1) (P := P) (st := bp74Start n) (sz := bp74Size n) (vt := bp74Vert n)
    (t := t) (cs := D.cellStart t) (csz := D.cellSize t) (M := reds.length) (rb := rb)
    (S := P + bp74Src n) (Lbase := P + bp74Lens n) (base := P + bp74OwnBase n)
    (p := P + bp74Desc n) (dE := P + bp74Pieces n) (q0 := q0) (cell := D.cellAt t)
    (point := point) (reds := reds) (i := i) (j := j)
    rfl rfl privE hq0cell rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hN hI hR c93 h2 h3 h4 hStart hSize hQ h11 h12 h13 h14 h15 coords redsAt c91 c92
    c94 c95) ?_
  rintro k1 m1 ⟨own1, src1, f99, f100, f101, f102, f103, f104, fKeep, fSame, fcost⟩
  have kf : ∀ a x, a < 2 ^ wordWidth 96 n → 128 ≤ a → a < P + bp74Src n →
      m (BitVec.ofNat _ a) = x → m1 (BitVec.ofNat _ a) = x := fun a x fa la ua h ↦
    (fKeep.read fa la (Or.inl ua)).trans h
  have lowF : ∀ a x, a < 2 ^ wordWidth 96 n → 91 ≤ a → a < 98 →
      m (BitVec.ofNat _ a) = x → m1 (BitVec.ofNat _ a) = x := fun a x fa la ua h ↦
    (fSame.read fa la ua).trans h
  refine MemSpec.mono (bq74Back_spec (M := reds.length) (T := D.cellSize t) (inB := inB)
    (sB := R4 + 16) (dB := R4 + 16 + n + 1) (vb := P + bp74Vert n + D.cellStart t)
    (S := P + bp74Src n) (Lbase := P + bp74Lens n) (base := P + bp74OwnBase n)
    (p := P + bp74Desc n) (dE := P + bp74Pieces n) (lv := lv) (D := Nat.clog 2 reds.length)
    (N := 2 ^ Nat.clog 2 reds.length)
    (centers := reds.map fun r ↦ (cellTransverse i j (point r), cellForward i j (point r)))
    (target := fun x ↦ attachedArcThreshold reds.toFinset (fun r ↦
      lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) (cellTransverse i j (point r))
        (cellForward i j (point r)) x))
    (hit := fun u ↦ ∃ r ∈ reds, squaredSeparation (point r) (point u) ≤ 1)
    (blue := bq74Blue D t) (point := point) (mask := mask) (dist := dist) (i := i) (j := j)
    (List.length_map _) rfl rfl positive full rep (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) o2 o3 o4 o5 (by omega) own1 src1 (bq74Blue_length D t)
    (bq74Blue_nodup D t) query
    (fun u ↦ by
      have := u.isLt
      exact ⟨kf _ _ (by omega) (by omega) (by omega) (coords u).1,
        kf _ _ (by omega) (by omega) (by omega) (coords u).2⟩)
    (fun u ↦ by
      have := u.isLt
      have := marks u
      rw [seedE] at this
      exact kf _ _ (by omega) (by omega) (by omega) this) markLe
    (fun u ↦ by
      have := u.isLt
      have := dists u
      rw [distE] at this
      exact kf _ _ (by omega) (by omega) (by omega) this) distLe
    (fun k h ↦ by
      have hk := bq74Blue_length D t
      have := dict.vert ⟨D.cellStart t + k, by omega⟩
      rw [hP, show P + bp74Vert n + ((⟨D.cellStart t + k, by omega⟩ : Fin n) : ℕ) =
        P + bp74Vert n + D.cellStart t + k by simp only [Fin.val_mk]; omega] at this
      rw [bq74Blue_getElem D t k h]
      exact kf _ _ (by omega) (by omega) (by omega) this)
    (lowF _ _ (by omega) (by omega) (by omega) c94) (lowF _ _ (by omega) (by omega) (by omega) c95)
    (lowF _ _ (by omega) (by omega) (by omega) c96) f99 f100 f101 f102 f103 f104) ?_
  rintro k2 m2 ⟨b4, bhit, bmiss, bS91, bS128, bSdn, bStop, bcost⟩
  have adj : ∀ v : Fin n, D.cellOf v = t →
      ((mask v ≠ 2 ∧ ∃ r ∈ reds, squaredSeparation (point r) (point v) ≤ 1) ↔
        ∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v) := fun v hv ↦
    bq74_masked_adj_iff distinct offset redLive (by rw [← valid.cellAt_cellOf v, hv])
  have condIff : ∀ v : Fin n, (v ∈ bq74Blue D t ∧ (mask v ≠ 2 ∧ (dist v = n ∧
        ∃ r ∈ reds, squaredSeparation (point r) (point v) ≤ 1))) ↔
      (D.cellOf v = t ∧ dist v = n ∧
        ∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v) := by
    intro v
    rw [bq74Blue_mem valid t v]
    constructor
    · rintro ⟨hv, mv, dv, h⟩
      exact ⟨hv, dv, (adj v hv).mp ⟨mv, h⟩⟩
    · rintro ⟨hv, dv, h⟩
      obtain ⟨mv, h'⟩ := (adj v hv).mpr h
      exact ⟨hv, mv, dv, h'⟩
  have cardEq : (Finset.univ.filter fun v ↦ D.cellOf v = t ∧ dist v = n ∧
        ∃ r ∈ reds, (maskedGraph (thresholdGraph point 1) mask).Adj r v).card =
      (Finset.univ.filter fun v ↦ v ∈ bq74Blue D t ∧ (mask v ≠ 2 ∧ (dist v = n ∧
        ∃ r ∈ reds, squaredSeparation (point r) (point v) ≤ 1))).card := by
    apply Finset.card_bij (fun v _ ↦ v)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (condIff v).mpr hv
    · intro a _ b _ h
      exact h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (condIff v).mp hv,
        rfl⟩
  have eCost : (13 * Nat.clog 2 (reds.length + 1) + 189) * D.cellSize t ≤
      D.cellSize t * (150 + (13 * Nat.clog 2 (reds.length + 1) + 40)) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨fun v hv dv h ↦ ?_, fun v hv ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨mv, h'⟩ := (adj v hv).mpr h
    rw [distE]
    exact bhit v ((bq74Blue_mem valid t v).mpr hv) ⟨mv, dv, h'⟩
  · rw [distE]
    exact bmiss v (fun hc ↦ hv ((condIff v).mp hc))
  · rw [cardEq]
    exact b4
  · exact (fSame.trans bS91).mono le_rfl (by omega)
  · rw [distE]
    exact (fKeep.same le_rfl (Or.inl (by omega))).trans bS128
  · rw [distE, hP]
    exact (fKeep.same (by omega) (Or.inl (by omega))).trans bSdn
  · rw [hP]
    exact (fKeep.same (by omega) (Or.inr (by omega))).trans (bStop.mono (by omega) le_rfl)
  · unfold bfsBatchCost74
    omega

#print axioms bq74_e2_layout
#print axioms bq74_beq_ofNat
#print axioms bq74EqCells_spec
#print axioms bq74Query_spec
#print axioms bq74_iteCmp
#print axioms MemSpec.bq74_with
#print axioms bq74_coords
#print axioms bq74_srcCenters
#print axioms bq74_card_step
#print axioms bq74_not_mem_take
#print axioms bq74Ask_spec
#print axioms bq74Check_spec
#print axioms bq74ScanBody_spec
#print axioms bq74Scan_spec
#print axioms bq74ProjBody_spec
#print axioms bq74ProjLoop_spec
#print axioms bq74SetupA_spec
#print axioms bq74SetupB_spec
#print axioms bq74SetupC_spec
#print axioms bq74Front_spec
#print axioms bq74Back_spec
#print axioms bq74Blue_length
#print axioms bq74Blue_nodup
#print axioms bq74Blue_mem
#print axioms bq74Blue_getElem
#print axioms bq74_header
#print axioms bq74_dict_of_same
#print axioms bq74_masked_adj_iff
#print axioms bfsBatch74_spec

end BaselineAudit
