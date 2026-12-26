module

public import RowList74Audit
public import Boundary74LogicAudit
public import Piece74GroundAudit

namespace BaselineAudit
open UDG.Ram

macro "sb_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "sb_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

private theorem MemSpec.named {w : ℕ} {st : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (h : ∀ m', m' = m → MemSpec st m' Q) : MemSpec st m Q :=
  h m rfl

section logic
variable {n : ℕ}

@[expose] public def startRow74 (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (E Δ : ℕ)
    (s : Fin n) : List (ℕ × ℕ) :=
  if E < 4 * Δ ∧ s ∈ ground then [(localRank order ground s, localRank order ground s + 1)]
  else []

public theorem startRow74_localRuns (order : Fin n ≃ Fin n) (d : Fin n → ℕ) (eP E Δ : ℕ)
    (s : Fin n) :
    LocalRuns order (relevantFinset d eP Δ) (startTable d eP E Δ s : Set (Fin n))
      (startRow74 order (relevantFinset d eP Δ) E Δ s) := by
  have mem : s ∈ relevantFinset d eP Δ ↔ (eP : ℤ) - 2 * Δ ≤ d s := by
    simp [relevantFinset]
  unfold LocalRuns startRow74
  rw [startTable_eq_ite]
  by_cases hc : E < 4 * Δ ∧ s ∈ relevantFinset d eP Δ
  · have hc' : (E : ℤ) - 4 * Δ < 0 ∧ (eP : ℤ) - 2 * Δ ≤ d s := ⟨by omega, mem.mp hc.2⟩
    rw [ite_eq_left hc', ite_eq_left hc]
    ext x
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_inter_iff, Finset.mem_coe,
      Set.mem_preimage, runSet, List.mem_singleton, Set.mem_ofPred_eq, exists_eq_left]
    constructor
    · rintro rfl
      exact ⟨hc.2, le_rfl, Nat.lt_succ_self _⟩
    · rintro ⟨hx, h1, h2⟩
      exact localRank_injOn order _ (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hc.2) (by omega)
  · have hc' : ¬ ((E : ℤ) - 4 * Δ < 0 ∧ (eP : ℤ) - 2 * Δ ≤ d s) := fun h ↦
      hc ⟨by omega, mem.mpr h.2⟩
    rw [ite_eq_right hc', ite_eq_right hc]
    ext x
    simp [runSet]

public theorem startRow74_round0 (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (order : Fin n ≃ Fin n) (s : Fin n) :
    LocalRuns order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
      (pieceRows ctx.graph ctx.kind ctx.σ
        (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
        ctx.r0 (fun s ↦ (startTable (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.E ctx.Δ s :
          Set (Fin n))) 0 s)
      (startRow74 order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
        ctx.E ctx.Δ s) :=
  startRow74_localRuns order _ _ _ _ s

public theorem startRow74_previousFull {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (p : Fin L.count)
    (ret : L.Retained ctx.graph ctx.Δ p) (order : Fin n ≃ Fin n) {s : Fin n}
    (hs : s ∈ L.piece p) :
    LocalRuns order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
      (roundBallRow ctx.graph ctx.kind (ctx.radius 0) .previousFull s ∩
        relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ)
      (startRow74 order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
        ctx.E ctx.Δ s) := by
  rw [← (h.piece_rows p ret 0 s (Finset.mem_coe.mpr hs)).1]
  exact startRow74_round0 ctx L p order s

public theorem startRow74_shape (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (E Δ : ℕ)
    (s : Fin n) :
    CanonicalRuns (startRow74 order ground E Δ s) ∧ (startRow74 order ground E Δ s).length ≤ 1 ∧
      ∀ x ∈ startRow74 order ground E Δ s, x.2 ≤ ground.card := by
  unfold startRow74
  split_ifs with hc
  · have := localRank_lt_card order ground hc.2
    refine ⟨⟨by simp, by simp⟩, by simp, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    omega
  · simp [CanonicalRuns]

end logic

section rows

private theorem runsBefore_range_le {row : ℕ → List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ i < t, (row i).length ≤ 1) : runsBefore ((List.range t).map row) t ≤ t := by
  induction t with
  | zero => simp [runsBefore]
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    have e := runsBefore_append_last ((List.range t).map row) (row t)
    simp only [List.length_map, List.length_range] at e
    rw [e]
    have := ih fun i hi ↦ h i (by omega)
    have := h t (by omega)
    omega

private theorem range_map_succ (row : ℕ → List (ℕ × ℕ)) (t : ℕ) :
    (List.range (t + 1)).map row = (List.range t).map row ++ [row t] := by
  rw [List.range_succ, List.map_append, List.map_singleton]

end rows

@[expose] public def start74Body (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 16) 0 (C + 18))
  (.seq (order74OpCells .add (C + 19) (C + 13) (C + 18))
  (.seq (derefWordCell (C + 19) 0 (C + 19))
  (.seq (order74OpCells .mul (C + 8) (C + 19) (C + 17))
  (.seq (order74OpCells .add (C + 19) (C + 14) (C + 18))
  (.seq (derefWordCell (C + 19) 0 (C + 20))
  (.seq (addConstCell (C + 21) (C + 20) 1)
  (.seq (rowListAppend C)
  (.seq (addConstCell (C + 16) (C + 16) 1) (subConstCell (C + 15) (C + 15) 1)))))))))

public theorem start74Loop_spec {w C b k ptr memBase rankBase fl : ℕ} {vt bt rt : ℕ → ℕ}
    {row : ℕ → List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 32 ≤ ptr) (ptrBelow : ptr + k ≤ b) (memLo : b + 4 * k + 1 ≤ memBase)
    (rankLo : b + 4 * k + 1 ≤ rankBase) (top : b + 4 * k + 1 < 2 ^ w)
    (memFit : ∀ t < k, memBase + vt t < 2 ^ w) (rankFit : ∀ t < k, rankBase + vt t < 2 ^ w)
    (rtFit : ∀ t < k, rt t + 1 < 2 ^ w) (flLe : fl ≤ 1) (btLe : ∀ t < k, bt t ≤ 1)
    (rowEq : ∀ t < k, row t = if bt t * fl = 0 then [] else [(rt t, rt t + 1)])
    (vals : ∀ t < k, Holds m (ptr + t) (vt t) ∧ Holds m (memBase + vt t) (bt t) ∧
      Holds m (rankBase + vt t) (rt t))
    (cntCell : Holds m (C + 15) k) (ptrCell : Holds m (C + 16) ptr)
    (memCell : Holds m (C + 13) memBase) (rankCell : Holds m (C + 14) rankBase)
    (flCell : Holds m (C + 17) fl) (bCell : Holds m (C + 4) b) (kCell : Holds m (C + 5) k)
    (iCell : Holds m (C + 6) 0) (sCell : Holds m (C + 7) (C + 20))
    (list : RowListBuild74 m b k []) :
    MemSpec (whileCell (C + 15) (start74Body C)) m fun c m' ↦
      RowListBuild74 m' b k ((List.range k).map row) ∧
      Keeps (C + 32) b (b + k + 1 + 3 * runsBefore ((List.range k).map row) k) m m' ∧
      Same 0 C m m' ∧ c ≤ 185 * k + 3 := by
  have lenLe : ∀ t < k, (row t).length ≤ 1 := by
    intro t ht
    rw [rowEq t ht]
    split_ifs <;> simp
  have lenEq : ∀ t < k, (row t).length = bt t * fl := by
    intro t ht
    rw [rowEq t ht]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (btLe t ht) with e | e <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp flLe with f | f <;> simp [e, f]
  refine MemSpec.mono (MemSpec.countdown_const (c := 181)
    (fun j m' ↦ j ≤ k ∧ Holds m' (C + 15) j ∧ Holds m' (C + 16) (ptr + (k - j)) ∧
      Holds m' (C + 13) memBase ∧ Holds m' (C + 14) rankBase ∧ Holds m' (C + 17) fl ∧
      Holds m' (C + 4) b ∧ Holds m' (C + 5) k ∧ Holds m' (C + 6) (k - j) ∧
      Holds m' (C + 7) (C + 20) ∧
      RowListBuild74 m' b k ((List.range (k - j)).map row) ∧
      Keeps (C + 32) b (b + k + 1 + 3 * runsBefore ((List.range (k - j)).map row) (k - j))
        m m' ∧
      Same 0 C m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hptr, hmem, hrank, hfl, hb, hk, hi, hs, lst, f, same⟩
    have tk : k - (j + 1) < k := by omega
    generalize ht : k - (j + 1) = t at hptr hi lst f tk
    obtain ⟨v0, v1, v2⟩ := vals t tk
    have mf := memFit t tk
    have rf := rankFit t tk
    have rtf := rtFit t tk
    have l1 := lenLe t tk
    have le := lenEq t tk
    have rb := runsBefore_range_le (row := row) (t := t) fun i hi ↦ lenLe i (by omega)
    have r0 : Holds m₁ (ptr + t) (vt t) := by
      rw [Holds, f.read (by omega) (by omega) (Or.inl (by omega))]; exact v0
    have r1 : Holds m₁ (memBase + vt t) (bt t) := by
      rw [Holds, f.read (by omega) (by omega) (Or.inr (by omega))]; exact v1
    have r2 : Holds m₁ (rankBase + vt t) (rt t) := by
      rw [Holds, f.read (by omega) (by omega) (Or.inr (by omega))]; exact v2
    unfold start74Body
    mstep derefWordCell_spec (p := ptr + t) hptr (by cell_read)
    mstep order74AddCells_spec (dst := C + 19) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := memBase + vt t) (dst := C + 19) (by cell_read) (by cell_read)
    mstep order74MulCells_spec (dst := C + 8) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (dst := C + 19) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := rankBase + vt t) (dst := C + 20) (by cell_read) (by cell_read)
    mstep addConstCell_spec (dst := C + 21) (k := 1) (by cell_read)
    refine MemSpec.named fun m₂ hm₂ ↦ ?_
    have k12 : Keeps (C + 32) b (b + k + 1 + 3 * runsBefore ((List.range t).map row) t) m₁ m₂ := by
      rw [hm₂]; sb_keeps
    have s12 : Same 0 C m₁ m₂ := by rw [hm₂]; sb_same
    have c4 : Holds m₂ (C + 4) b := by unfold Holds; rw [hm₂]; cell_read
    have c5 : Holds m₂ (C + 5) k := by unfold Holds; rw [hm₂]; cell_read
    have c6 : Holds m₂ (C + 6) ((List.range t).map row).length := by
      rw [List.length_map, List.length_range]; unfold Holds; rw [hm₂]; cell_read
    have c7 : Holds m₂ (C + 7) (C + 20) := by unfold Holds; rw [hm₂]; cell_read
    have c8 : Holds m₂ (C + 8) (row t).length := by rw [le]; unfold Holds; rw [hm₂]; cell_read
    have c13 : Holds m₂ (C + 13) memBase := by unfold Holds; rw [hm₂]; cell_read
    have c14 : Holds m₂ (C + 14) rankBase := by unfold Holds; rw [hm₂]; cell_read
    have c15 : Holds m₂ (C + 15) (j + 1) := by unfold Holds; rw [hm₂]; cell_read
    have c16 : Holds m₂ (C + 16) (ptr + t) := by unfold Holds; rw [hm₂]; cell_read
    have c17 : Holds m₂ (C + 17) fl := by unfold Holds; rw [hm₂]; cell_read
    have lst₂ : RowListBuild74 m₂ b k ((List.range t).map row) := by
      refine lst.of_same ?_
      rw [hm₂, List.length_map, List.length_range]
      sb_same
    have src : RunPairWords m₂ (C + 20) (row t) := by
      rw [rowEq t tk]
      split_ifs
      · simp [RunPairWords]
      · simp only [RunPairWords]
        refine ⟨by omega, by omega, ?_, ?_, trivial⟩
        · rw [hm₂]; cell_read
        · rw [hm₂]; cell_read
    have lenT : ((List.range t).map row).length = t := by simp
    refine MemSpec.bind (rowListAppend_spec_below (s := C + 20) (by omega) (by omega)
      (by omega) (by rw [lenT]; omega) lst₂ src c4 c5 c6 c7 c8) ?_
    rintro c₁ m₃ ⟨lst₃, -, d4, d5, d6, d7, -, keep, same₃, hc₁⟩
    rw [lenT] at d6 keep
    have g : ∀ a v, C + 12 ≤ a → a < b → Holds m₂ a v → Holds m₃ a v := fun a v h1 h2 hv ↦
      (keep.read (by omega) h1 (Or.inl (by omega))).trans hv
    have e13 := g _ _ (by omega) (by omega) c13
    have e14 := g _ _ (by omega) (by omega) c14
    have e15 := g _ _ (by omega) (by omega) c15
    have e16 := g _ _ (by omega) (by omega) c16
    have e17 := g _ _ (by omega) (by omega) c17
    have appLast := runsBefore_append_last ((List.range t).map row) (row t)
    rw [lenT] at appLast
    rw [← range_map_succ] at lst₃ appLast
    mstep addConstCell_spec (dst := C + 16) (k := 1) e16
    mlast subConstCell_spec (dst := C + 15) (k := 1) (by cell_read)
    have tj : k - j = t + 1 := by omega
    rw [tj]
    refine ⟨⟨by omega, by unfold Holds; cell_read,
      by unfold Holds; cell_read [show ptr + t + 1 = ptr + (t + 1) by omega],
      by unfold Holds; cell_read, by unfold Holds; cell_read, by unfold Holds; cell_read,
      by unfold Holds; cell_read, by unfold Holds; cell_read, by unfold Holds; cell_read,
      by unfold Holds; cell_read, ?_, ?_, ?_⟩, by omega⟩
    · refine lst₃.of_same ?_
      rw [List.length_map, List.length_range]
      sb_same
    · have kAll : Keeps (C + 32) b (b + k + 1 + 3 * runsBefore ((List.range (t + 1)).map row)
          (t + 1)) m m₃ := by
        refine ((f.mono le_rfl le_rfl (by omega)).trans
          (k12.mono le_rfl le_rfl (by omega))).trans ?_
        exact keep.mono (by omega) (by omega) (by omega)
      sb_keeps
    · exact (same.trans s12).trans (same₃.trans (by sb_same))
  · refine ⟨le_rfl, cntCell, by simpa using ptrCell, memCell, rankCell, flCell, bCell, kCell,
      by simpa using iCell, sCell, by simpa using list, ?_, Same.refl _ _ _⟩
    simp only [Nat.sub_self, List.range_zero, List.map_nil]
    exact Keeps.refl _ _ _ _
  · rintro c m' ⟨⟨-, -, -, -, -, -, -, -, -, -, lst, f, same⟩, hc⟩
    simp only [Nat.sub_zero] at lst f
    exact ⟨lst, f, same, by omega⟩

@[expose] public def start74Setup (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 15))
  (.seq (addConstCell (C + 16) (C + 15) 1)
  (.seq (addConstCell (C + 18) (dir74Base .staticData) 16)
  (.seq (bumpCell (C + 19) (C + 18) (C + 16) 8)
  (.seq (order74OpCells .add (C + 19) (C + 19) (C + 12))
  (.seq (derefWordCell (C + 19) 0 (C + 5))
  (.seq (bumpCell (C + 19) (C + 18) (C + 16) 7)
  (.seq (order74OpCells .add (C + 19) (C + 19) (C + 12))
  (.seq (derefWordCell (C + 19) 0 (C + 20))
  (.seq (bumpCell (C + 16) (C + 18) (C + 16) 3)
  (.seq (order74OpCells .add (C + 16) (C + 16) (C + 20))
  (.seq (copyWordCell (C + 5) (C + 15))
  (.seq (order74OpCells .add (C + 17) dir74Delta dir74Delta)
  (.seq (order74OpCells .add (C + 17) (C + 17) (C + 17))
  (.seq (addConstCell (C + 18) dir74E 1)
    (order74OpCells .le (C + 17) (C + 18) (C + 17))))))))))))))))

public theorem start74Setup_spec {w C n S p K P0 Δ E : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ 192) (above : C + 32 ≤ S) (fit : S + 16 + 8 * (n + 1) + p < 2 ^ w)
    (low : 256 < 2 ^ w) (eFit : E + 1 < 2 ^ w) (dFit : 4 * Δ < 2 ^ w)
    (dN : Holds m 193 n) (dS : Holds m 227 S) (dD : Holds m 196 Δ) (dE : Holds m 201 E)
    (pCell : Holds m (C + 12) p) (r7 : Holds m (S + 16 + 7 * (n + 1) + p) P0)
    (r8 : Holds m (S + 16 + 8 * (n + 1) + p) K) :
    MemSpec (start74Setup C) m fun k m' ↦
      Holds m' (C + 5) K ∧ Holds m' (C + 15) K ∧ Holds m' (C + 16) (S + 16 + 3 * (n + 1) + P0) ∧
      Holds m' (C + 17) (if E < 4 * Δ then 1 else 0) ∧
      Keeps (C + 32) 0 0 m m' ∧ Same 0 (C + 5) m m' ∧ Same (C + 6) (C + 15) m m' ∧
      k = 121 := by
  have flag : (if E + 1 ≤ Δ + Δ + (Δ + Δ) then 1 else 0) = (if E < 4 * Δ then 1 else 0) := by
    split_ifs <;> omega
  unfold start74Setup
  rw [show dir74N = 193 from rfl, show dir74Delta = 196 from rfl, show dir74E = 201 from rfl,
    show dir74Base .staticData = 227 from rfl]
  mstep copyWordCell_spec (dst := C + 15) dN
  mstep addConstCell_spec (dst := C + 16) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := C + 18) (k := 16) (by cell_read)
  mstep bumpCell_spec (dst := C + 19) (mult := 8) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := C + 19) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (dst := C + 5) (p := S + 16 + 8 * (n + 1) + p) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := C + 19) (mult := 7) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := C + 19) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (dst := C + 20) (p := S + 16 + 7 * (n + 1) + p) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := C + 16) (mult := 3) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := C + 16) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := C + 15) (by cell_read)
  mstep order74AddCells_spec (dst := C + 17) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := C + 17) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 18) (k := 1) (by cell_read)
  mlast piece74LeCells_spec (dst := C + 17) (by cell_read) (by cell_read)
  refine ⟨by unfold Holds; cell_read, by unfold Holds; cell_read, by unfold Holds; cell_read,
    by unfold Holds; cell_read [flag], by sb_keeps, by sb_same, by sb_same, rfl⟩

@[expose] public def start74Table (C : ℕ) : Stmt :=
  .seq (start74Setup C)
  (.seq (rowListInit C)
  (.seq (addConstCell (C + 7) (C + 6) (C + 20)) (whileCell (C + 15) (start74Body C))))

private theorem static74_E_lt {w n : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) (npos : 0 < n) : ctx.E < n := by
  rw [h.E_eq]
  have conn : ctx.graph.Connected := h.valid.connected
  have bot : (⊥ : ℕ) < n := by rw [Nat.bot_eq_zero]; exact npos
  unfold StaticData74.E
  refine (Finset.sup_lt_iff bot).mpr fun v _ ↦ ?_
  unfold StaticData74.ecc
  exact (Finset.sup_lt_iff bot).mpr fun t _ ↦ piece74_dist_lt conn v t

@[expose] public def start74Vertex {n : ℕ} (L : StaticData74 n) (p : Fin L.count) (i : ℕ) :
    ℕ :=
  if hi : L.pieceStart p + i < n then (L.member ⟨L.pieceStart p + i, hi⟩ : ℕ) else 0

public theorem start74Table_spec {w C b memBase rankBase n : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem w} (h : Static74 m ctx L) (p : Fin L.count)
    (order : Fin n ≃ Fin n)
    (ctrl : C + 32 ≤ low74Dir) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (hlo : regionBase n .bfsWork ≤ b) (memLo : b + 4 * n + 1 ≤ memBase)
    (rankLo : b + 4 * n + 1 ≤ rankBase) (memFit : memBase + n < 2 ^ w)
    (rankFit : rankBase + n < 2 ^ w) (hΔ : 4 * ctx.Δ + n < 2 ^ w)
    (bCell : Holds m (C + 4) b) (pCell : Holds m (C + 12) p)
    (memCell : Holds m (C + 13) memBase) (rankCell : Holds m (C + 14) rankBase)
    (memWords : ∀ x : Fin n, Holds m (memBase + x)
      (if x ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (rankBase + x)
      (localRank order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) x)) :
    MemSpec (start74Table C) m fun k m' ↦
      RowList74 m' b (L.pieceRows74 p (startRow74 order
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) ctx.E ctx.Δ)) ∧
      Keeps (C + 32) b (b + rowListCells (L.pieceRows74 p (startRow74 order
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) ctx.E ctx.Δ)))
        m m' ∧
      Same 0 C m m' ∧ Static74 m' ctx L ∧ k ≤ 185 * (L.piece p).card + 148 := by
  generalize hR : relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ = R
    at memWords rankWords ⊢
  have npos : 0 < n := (L.rep p).pos
  have Elt := static74_E_lt h npos
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have lw := low_le_seg n
  have ctrl' := ctrl
  unfold low74Dir at ctrl'
  have cN := h.valid.count_le
  have pc : (p : ℕ) < L.count := p.isLt
  have Kle : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have PK : L.pieceStart p + (L.piece p).card ≤ n := L.pieceStart_add_card_le p
  have a8 := static74_cell_lt (stVec_lt (n := n) (k := 8) (by norm_num)
    (show (p : ℕ) ≤ n by omega))
  have a3 := static74_cell_lt (stVec_lt (n := n) (k := 3) (by norm_num) (show n ≤ n from le_rfl))
  unfold stVec at a8 a3
  generalize hS : regionBase n .staticData = S at a8 a3 bS
  have r7 : Holds m (S + 16 + 7 * (n + 1) + p) (L.pieceStart p) := by
    have := h.pStart p
    unfold stVec at this
    rwa [hS, show S + (16 + 7 * (n + 1)) + (p : ℕ) = S + 16 + 7 * (n + 1) + p by omega] at this
  have r8 : Holds m (S + 16 + 8 * (n + 1) + p) (L.piece p).card := by
    have := h.pSize p
    unfold stVec at this
    rwa [hS, show S + (16 + 8 * (n + 1)) + (p : ℕ) = S + 16 + 8 * (n + 1) + p by omega] at this
  have mem3 : ∀ t < (L.piece p).card,
      Holds m (S + 16 + 3 * (n + 1) + L.pieceStart p + t) (start74Vertex L p t) := by
    intro t ht
    have ht' : L.pieceStart p + t < n := by omega
    have := h.member ⟨L.pieceStart p + t, ht'⟩
    unfold stVec at this
    simp only [start74Vertex, ht', ↓reduceDIte]
    rwa [hS, show S + (16 + 3 * (n + 1)) + (L.pieceStart p + t) =
      S + 16 + 3 * (n + 1) + L.pieceStart p + t by omega] at this
  obtain ⟨dN, -, -, dD, dB⟩ := h.dirs.dir
  have dS : Holds m 227 S := hS ▸ dB .staticData
  refine MemSpec.bind (start74Setup_spec (C := C) (n := n) (S := S) (p := p)
    (K := (L.piece p).card) (P0 := L.pieceStart p) (Δ := ctx.Δ) (E := ctx.E)
    ctrl' (by omega) (by omega) (by omega) (by omega) (by omega) dN dS dD h.dirs.E pCell r7 r8) ?_
  rintro c₀ m₀ ⟨e5, e15, e16, e17, k0, s0, s6, hc₀⟩
  have e4 : Holds m₀ (C + 4) b := (s0.read (by omega) (by omega) (by omega)).trans bCell
  have e13 : Holds m₀ (C + 13) memBase := (s6.read (by omega) (by omega) (by omega)).trans memCell
  have e14 : Holds m₀ (C + 14) rankBase :=
    (s6.read (by omega) (by omega) (by omega)).trans rankCell
  refine MemSpec.bind (rowListInit_spec (b := b) (k := (L.piece p).card) (by omega) (by omega)
    e4 e5) ?_
  rintro c₁ m₁ ⟨lst₁, f4, f5, f6, keep₁, same₁, hc₁⟩
  have g : ∀ a v, C + 12 ≤ a → a < b → Holds m₀ a v → Holds m₁ a v := fun a v h1 h2 hv ↦
    (keep₁.read (by omega) h1 (Or.inl (by omega))).trans hv
  have f13 := g _ _ (by omega) (by omega) e13
  have f14 := g _ _ (by omega) (by omega) e14
  have f15 := g _ _ (by omega) (by omega) e15
  have f16 := g _ _ (by omega) (by omega) e16
  have f17 := g _ _ (by omega) (by omega) e17
  mstep addConstCell_spec (dst := C + 7) (k := C + 20) f6
  refine MemSpec.named fun m₂ hm₂ ↦ ?_
  have k02 : Keeps (C + 32) b (b + 1) m m₂ := by
    refine (k0.of_empty.trans (keep₁.mono (by omega) le_rfl le_rfl)).trans ?_
    rw [hm₂]; sb_keeps
  have s02 : Same 0 C m m₂ := by
    refine ((s0.mono le_rfl (by omega)).trans same₁).trans ?_
    rw [hm₂]; sb_same
  have rd : ∀ a v, C + 32 ≤ a → (a < b ∨ b + 1 ≤ a) → a < 2 ^ w → Holds m a v → Holds m₂ a v :=
    fun a v h1 h2 h3 hv ↦ (k02.read h3 h1 h2).trans hv
  have rowsEq : L.pieceRows74 p (startRow74 order R ctx.E ctx.Δ) =
      (List.range (L.piece p).card).map fun t ↦
        if ht : L.pieceStart p + t < n then
          startRow74 order R ctx.E ctx.Δ (L.member ⟨L.pieceStart p + t, ht⟩) else [] := rfl
  refine MemSpec.mono (start74Loop_spec (C := C) (b := b) (k := (L.piece p).card)
    (ptr := S + 16 + 3 * (n + 1) + L.pieceStart p) (memBase := memBase) (rankBase := rankBase)
    (fl := if ctx.E < 4 * ctx.Δ then 1 else 0) (vt := start74Vertex L p)
    (bt := fun t ↦ if ht : L.pieceStart p + t < n then
      (if L.member ⟨L.pieceStart p + t, ht⟩ ∈ R then 1 else 0) else 0)
    (rt := fun t ↦ if ht : L.pieceStart p + t < n then
      localRank order R (L.member ⟨L.pieceStart p + t, ht⟩) else 0)
    (row := fun t ↦ if ht : L.pieceStart p + t < n then
      startRow74 order R ctx.E ctx.Δ (L.member ⟨L.pieceStart p + t, ht⟩) else [])
    (m := m₂) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by unfold Holds; rw [hm₂]; cell_read) (by unfold Holds; rw [hm₂]; cell_read)
    (by unfold Holds; rw [hm₂]; cell_read) (by unfold Holds; rw [hm₂]; cell_read)
    (by unfold Holds; rw [hm₂]; cell_read) (by unfold Holds; rw [hm₂]; cell_read)
    (by unfold Holds; rw [hm₂]; cell_read) (by unfold Holds; rw [hm₂]; cell_read)
    (by unfold Holds; rw [hm₂]; cell_read [Nat.zero_add]) ?_) ?_
  · intro t ht
    have : start74Vertex L p t < n := by
      unfold start74Vertex; split_ifs
      · exact Fin.isLt _
      · exact npos
    omega
  · intro t ht
    have : start74Vertex L p t < n := by
      unfold start74Vertex; split_ifs
      · exact Fin.isLt _
      · exact npos
    omega
  · intro t ht
    split_ifs
    · have := rankPrefix_length_le order R (order (L.member ⟨L.pieceStart p + t, by omega⟩)).val
      unfold localRank
      omega
    · omega
  · split_ifs <;> omega
  · intro t ht
    split_ifs <;> omega
  · intro t ht
    have ht' : L.pieceStart p + t < n := by omega
    simp only [ht', ↓reduceDIte, startRow74]
    by_cases hv : L.member ⟨L.pieceStart p + t, ht'⟩ ∈ R <;> by_cases hE : ctx.E < 4 * ctx.Δ <;>
      simp [hv, hE]
  · intro t ht
    have ht' : L.pieceStart p + t < n := by omega
    have v0 := mem3 t ht
    have vEq : start74Vertex L p t = (L.member ⟨L.pieceStart p + t, ht'⟩ : ℕ) := by
      simp only [start74Vertex, ht', ↓reduceDIte]
    have vLt := (L.member ⟨L.pieceStart p + t, ht'⟩).isLt
    simp only [ht', ↓reduceDIte]
    rw [vEq] at v0 ⊢
    exact ⟨rd _ _ (by omega) (Or.inl (by omega)) (by omega) v0,
      rd _ _ (by omega) (Or.inr (by omega)) (by omega) (memWords _),
      rd _ _ (by omega) (Or.inr (by omega)) (by omega) (rankWords _)⟩
  · refine lst₁.of_same ?_
    rw [hm₂]
    simp only [List.length_nil, runsBefore_zero]
    sb_same
  · rintro c m' ⟨lst, f, same, hc⟩
    rw [← rowsEq] at lst f
    have len : (L.pieceRows74 p (startRow74 order R ctx.E ctx.Δ)).length = (L.piece p).card :=
      L.pieceRows74_length p _
    have kAll : Keeps (C + 32) b (b + rowListCells (L.pieceRows74 p
        (startRow74 order R ctx.E ctx.Δ))) m m' := by
      unfold rowListCells
      rw [len]
      rw [show ∀ x, b + ((L.piece p).card + 1 + 3 * x) = b + (L.piece p).card + 1 + 3 * x from
        fun x ↦ by omega]
      exact (k02.mono le_rfl le_rfl (by omega)).trans f
    refine ⟨?_, kAll, s02.trans same, h.of_keeps_above fits kAll ctrl hlo, by omega⟩
    show RowListBuild74 m' b _ _
    rw [len]
    exact lst

public theorem start74Table_persistRegion {n a memBase rankBase : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count)
    (order : Fin n ≃ Fin n) (hΔ : ctx.Δ ≤ n) (listFit : a + 4 * n + 1 ≤ seg n)
    (memIn : regionBase n .piece ≤ memBase) (memEnd : memBase + n < regionBase n .piece + seg n)
    (rankIn : regionBase n .piece ≤ rankBase)
    (rankEnd : rankBase + n < regionBase n .piece + seg n)
    (bCell : Holds m (128 + 4) (regionBase n .persist + a)) (pCell : Holds m (128 + 12) p)
    (memCell : Holds m (128 + 13) memBase) (rankCell : Holds m (128 + 14) rankBase)
    (memWords : ∀ x : Fin n, Holds m (memBase + x)
      (if x ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (rankBase + x)
      (localRank order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) x)) :
    MemSpec (start74Table 128) m fun k m' ↦
      RowList74 m' (regionBase n .persist + a) (L.pieceRows74 p (startRow74 order
        (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) ctx.E ctx.Δ)) ∧
      Keeps 160 (regionBase n .persist + a) (regionBase n .persist + a +
        rowListCells (L.pieceRows74 p (startRow74 order
          (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ) ctx.E ctx.Δ)))
        m m' ∧
      Same 0 128 m m' ∧ Same 160 256 m m' ∧ Static74 m' ctx L ∧
      k ≤ 185 * (L.piece p).card + 148 := by
  have lw := low_le_seg n
  have q := quadratic_le_seg n
  have five : 5 * n < seg n := by nlinarith
  have fit := static74_fits n
  have bp : regionBase n .bfsWork + seg n ≤ regionBase n .persist :=
    regionBase_le (by decide)
  have pp : regionBase n .persist + seg n ≤ regionBase n .piece :=
    regionBase_le (by decide)
  have memTop := regionBase_add_lt (n := n) .piece (a := memBase + n - regionBase n .piece)
    (by omega)
  have rankTop := regionBase_add_lt (n := n) .piece (a := rankBase + n - regionBase n .piece)
    (by omega)
  refine MemSpec.mono (start74Table_spec (C := 128) h p order (by unfold low74Dir; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    bCell pCell memCell rankCell memWords rankWords) ?_
  rintro k m' ⟨lst, f, same, st, hk⟩
  exact ⟨lst, f, same, f.same le_rfl (Or.inl (by omega)), st, hk⟩

#print axioms startRow74_localRuns
#print axioms startRow74_round0
#print axioms startRow74_previousFull
#print axioms startRow74_shape
#print axioms start74Loop_spec
#print axioms start74Setup_spec
#print axioms start74Table_spec
#print axioms start74Table_persistRegion

end BaselineAudit
