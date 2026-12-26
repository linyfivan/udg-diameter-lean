module

public import MemSpecLayoutAudit
public import LeafInitRamAudit
public import RankArcPackedFieldMemoryAudit

namespace BaselineAudit
open UDG.Ram Set

public theorem copyRealDeref_spec {w srcPtr off dstPtr p q : ℕ} {x : ℝ} {m : Mem w}
    (src : m (BitVec.ofNat w srcPtr) = some (.word (BitVec.ofNat w p)))
    (dst : m (BitVec.ofNat w dstPtr) = some (.word (BitVec.ofNat w q)))
    (cell : m (BitVec.ofNat w (p + off)) = some (.real x))
    (srcFits : srcPtr < 2 ^ w := by omega) (offFits : off < 2 ^ w := by omega)
    (dstFits : dstPtr < 2 ^ w := by omega) :
    MemSpec (copyRealDeref srcPtr off dstPtr) m (Writes 10 (cellUpdate m (q + off) (.real x))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact copyRealDeref_exec srcFits offFits dstFits src dst cell

@[expose] public def moveRealsDownBody (C : ℕ) : Stmt :=
  .seq (copyRealDeref (C + 1) 0 (C + 2))
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) 1) (subConstCell C C 1)))

@[expose] public def moveRealsDown (C : ℕ) : Stmt := whileCell C (moveRealsDownBody C)

@[expose] public def moveRealsUpBody (C : ℕ) : Stmt :=
  .seq (subConstCell (C + 1) (C + 1) 1)
  (.seq (subConstCell (C + 2) (C + 2) 1)
  (.seq (copyRealDeref (C + 1) 0 (C + 2)) (subConstCell C C 1)))

@[expose] public def moveRealsUp (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 1) (C + 1) C 1)
  (.seq (bumpCell (C + 2) (C + 2) C 1) (whileCell C (moveRealsUpBody C)))

private theorem moveRealsDown_gen {w C src dst len : ℕ} {v : ℕ → ℝ} {m : Mem w}
    (ctrlS : C + 3 ≤ src) (ctrlD : C + 3 ≤ dst) (sep : dst ≤ src ∨ src + len ≤ dst)
    (srcFits : src + len < 2 ^ w) (dstFits : dst + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.real (v j))) :
    MemSpec (moveRealsDown C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
      Keeps (C + 3) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 32 * len + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 28)
    (fun i m' ↦ i ≤ len ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + (len - i)))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + (len - i)))) ∧
      (∀ j, j < len - i → m' (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
      Keeps (C + 3) dst (dst + (len - i)) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have rd : m₁ (BitVec.ofNat w (src + (len - (i + 1)) + 0)) =
        some (.real (v (len - (i + 1)))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (by omega)]
      exact vals _ (by omega)
    unfold moveRealsDownBody
    mstep copyRealDeref_spec hs hd rd
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show src + (len - (i + 1)) + 1 = src + (len - i) by omega]
    · cell_read [show dst + (len - (i + 1)) + 1 = dst + (len - i) by omega]
    · intro j hj
      by_cases hjd : j = len - (i + 1)
      · subst hjd; cell_read
      · have := done j (by omega)
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f.mono le_rfl le_rfl (by omega)
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · refine ⟨le_rfl, lenCell, by simpa using srcCell, by simpa using dstCell,
      fun j hj ↦ by omega, ?_, Same.refl _ _ _⟩
    simpa using Keeps.refl (C + 3) dst dst m
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun j hj ↦ done j (by omega), by simpa using f, same, by omega⟩

public theorem moveRealsDown_spec {w C src dst len : ℕ} {v : ℕ → ℝ} {m : Mem w}
    (ctrl : C + 3 ≤ dst) (down : dst ≤ src) (fits : src + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.real (v j))) :
    MemSpec (moveRealsDown C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
      Keeps (C + 3) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 32 * len + 3 :=
  moveRealsDown_gen (by omega) ctrl (Or.inl down) fits (by omega) lenCell srcCell dstCell vals

public theorem moveRealsDown_spec_apart {w C src dst len : ℕ} {v : ℕ → ℝ} {m : Mem w}
    (ctrl : C + 3 ≤ src) (apart : src + len ≤ dst) (fits : dst + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.real (v j))) :
    MemSpec (moveRealsDown C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
      Keeps (C + 3) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 32 * len + 3 :=
  moveRealsDown_gen ctrl (by omega) (Or.inr apart) (by omega) fits lenCell srcCell dstCell vals

public theorem moveRealsUp_spec {w C src dst len : ℕ} {v : ℕ → ℝ} {m : Mem w}
    (ctrl : C + 3 ≤ src) (up : src ≤ dst) (fits : dst + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.real (v j))) :
    MemSpec (moveRealsUp C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
      Keeps (C + 3) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 32 * len + 19 := by
  unfold moveRealsUp
  mstep bumpCell_spec (mult := 1) srcCell lenCell
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 28)
    (fun i m' ↦ i ≤ len ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + i))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + i))) ∧
      (∀ j, i ≤ j → j < len → m' (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
      Keeps (C + 3) (dst + i) (dst + len) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have rd : m₁ (BitVec.ofNat w (src + i + 0)) = some (.real (v i)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      exact vals _ (by omega)
    unfold moveRealsUpBody
    mstep subConstCell_spec hs
    mstep subConstCell_spec (by cell_read)
    mstep copyRealDeref_spec (p := src + i) (q := dst + i)
      (by cell_read [show src + (i + 1) - 1 = src + i by omega])
      (by cell_read [show dst + (i + 1) - 1 = dst + i by omega]) (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show src + (i + 1) - 1 = src + i by omega]
    · cell_read [show dst + (i + 1) - 1 = dst + i by omega]
    · intro j lj hj
      by_cases hji : j = i
      · subst hji; cell_read
      · have := done j (by omega) hj
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f.mono le_rfl (by omega) le_rfl
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · refine ⟨le_rfl, by cell_read, by cell_read, by cell_read, fun j lj hj ↦ by omega, ?_, ?_⟩
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ m
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ m
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun j hj ↦ done j (by omega) hj, by simpa using f, same, by omega⟩

@[expose] public noncomputable def arcCenterCoord (pieces : List (ℝ × (ℝ × ℝ))) (j : ℕ) : ℝ :=
  ((pieces[j / 2]?).map fun p ↦ if j % 2 = 0 then p.2.1 else p.2.2).getD 0

public theorem arcRecordWords_iff {w e c : ℕ} {m : Mem w} {pieces : List (ℝ × (ℝ × ℝ))} :
    ArcRecordWords m e c pieces ↔ ∀ j (h : j < pieces.length),
      m (BitVec.ofNat w (e + j)) = some (.real pieces[j].1) ∧
      m (BitVec.ofNat w (c + 2 * j)) = some (.real pieces[j].2.1) ∧
      m (BitVec.ofNat w (c + 2 * j + 1)) = some (.real pieces[j].2.2) := by
  induction pieces generalizing e c with
  | nil => simp [ArcRecordWords]
  | cons head tail ih =>
    rcases head with ⟨s, a, b⟩
    simp only [ArcRecordWords, ih]
    constructor
    · rintro ⟨h0, h1, h2, rest⟩ j hj
      cases j with
      | zero => exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
      | succ i =>
        obtain ⟨x, y, z⟩ := rest i (by simpa using hj)
        refine ⟨?_, ?_, ?_⟩
        · rw [show e + (i + 1) = e + 1 + i by omega]; simpa using x
        · rw [show c + 2 * (i + 1) = c + 2 + 2 * i by omega]; simpa using y
        · rw [show c + 2 * (i + 1) + 1 = c + 2 + 2 * i + 1 by omega]; simpa using z
    · intro h
      obtain ⟨x, y, z⟩ := h 0 (by simp)
      refine ⟨by simpa using x, by simpa using y, by simpa using z, fun i hi ↦ ?_⟩
      obtain ⟨x, y, z⟩ := h (i + 1) (by simpa using hi)
      refine ⟨?_, ?_, ?_⟩
      · rw [show e + 1 + i = e + (i + 1) by omega]; simpa using x
      · rw [show c + 2 + 2 * i = c + 2 * (i + 1) by omega]; simpa using y
      · rw [show c + 2 + 2 * i + 1 = c + 2 * (i + 1) + 1 by omega]; simpa using z

public theorem arcRecordWords_flat {w e c : ℕ} {m : Mem w} {pieces : List (ℝ × (ℝ × ℝ))}
    (words : ArcRecordWords m e c pieces) :
    (∀ j, j < pieces.length →
      m (BitVec.ofNat w (e + j)) = some (.real (arcSavedEndpoint pieces j))) ∧
    (∀ j, j < 2 * pieces.length →
      m (BitVec.ofNat w (c + j)) = some (.real (arcCenterCoord pieces j))) := by
  have h := arcRecordWords_iff.mp words
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simpa [arcSavedEndpoint, List.getElem?_eq_getElem hj] using (h j hj).1
  · have hi : j / 2 < pieces.length := by omega
    obtain ⟨-, y, z⟩ := h (j / 2) hi
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
    · rw [show c + j = c + 2 * (j / 2) by omega]
      simpa [arcCenterCoord, List.getElem?_eq_getElem hi, h0] using y
    · rw [show c + j = c + 2 * (j / 2) + 1 by omega]
      simpa [arcCenterCoord, List.getElem?_eq_getElem hi, h1] using z

public theorem arcRecordWords_of_flat {w e c : ℕ} {m : Mem w} {pieces : List (ℝ × (ℝ × ℝ))}
    (ends : ∀ j, j < pieces.length →
      m (BitVec.ofNat w (e + j)) = some (.real (arcSavedEndpoint pieces j)))
    (centers : ∀ j, j < 2 * pieces.length →
      m (BitVec.ofNat w (c + j)) = some (.real (arcCenterCoord pieces j))) :
    ArcRecordWords m e c pieces := by
  refine arcRecordWords_iff.mpr fun j hj ↦ ⟨?_, ?_, ?_⟩
  · simpa [arcSavedEndpoint, List.getElem?_eq_getElem hj] using ends j hj
  · have d0 : 2 * j / 2 = j := by omega
    have m0 : 2 * j % 2 = 0 := by omega
    simpa [arcCenterCoord, d0, m0, List.getElem?_eq_getElem hj] using centers (2 * j) (by omega)
  · have d1 : (2 * j + 1) / 2 = j := by omega
    have m1 : (2 * j + 1) % 2 = 1 := by omega
    rw [show c + 2 * j + 1 = c + (2 * j + 1) by omega]
    simpa [arcCenterCoord, d1, m1, List.getElem?_eq_getElem hj] using
      centers (2 * j + 1) (by omega)

public theorem rankArcPackedField_of_records {w p e c : ℕ} {m : Mem w}
    {pieces : List (ℝ × (ℝ × ℝ))}
    (desc : ArcFieldDescriptorMemory p pieces.length e c m)
    (words : ArcRecordWords m e c pieces)
    (endFits : e + pieces.length ≤ 2 ^ w) (centerFits : c + 2 * pieces.length < 2 ^ w) :
    RankArcPackedFieldMemory p e c (some pieces) m := by
  have h := arcRecordWords_iff.mp words
  refine ⟨desc, ⟨endFits, fun i hi ↦ ?_⟩, ⟨centerFits, fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa [arcSavedEndpoint, List.getElem?_eq_getElem hi] using (h i hi).1
  · simpa using (h i.val i.isLt).2.1
  · simpa using (h i.val i.isLt).2.2

public theorem rankArcPackedField_none {w p e c : ℕ} {m : Mem w}
    (desc : ArcFieldDescriptorMemory p 0 e c m) : RankArcPackedFieldMemory p e c none m :=
  ⟨desc, trivial⟩

public theorem RankArcPackedFieldMemory.none_of_nil {w p e c : ℕ} {m : Mem w}
    (h : RankArcPackedFieldMemory p e c (some []) m) : RankArcPackedFieldMemory p e c none m :=
  ⟨h.descriptorCells, trivial⟩

public theorem RankArcPackedFieldMemory.records {w p e c : ℕ} {m : Mem w}
    {pieces : List (ℝ × (ℝ × ℝ))} (h : RankArcPackedFieldMemory p e c (some pieces) m) :
    ArcFieldDescriptorMemory p pieces.length e c m ∧ ArcRecordWords m e c pieces ∧
      e + pieces.length ≤ 2 ^ w ∧ c + 2 * pieces.length < 2 ^ w := by
  obtain ⟨ends, centers⟩ := h.arrays
  refine ⟨h.descriptorCells, arcRecordWords_iff.mpr fun j hj ↦ ⟨?_, ?_, ?_⟩, ends.capacity,
    centers.capacity⟩
  · simpa [arcSavedEndpoint, List.getElem?_eq_getElem hj] using ends.cells j hj
  · simpa using centers.xCells ⟨j, hj⟩
  · simpa using centers.yCells ⟨j, hj⟩

public theorem RankArcPackedFieldMemory.redescribe {w s p e c : ℕ} {m m' : Mem w}
    {field : Option (List (ℝ × (ℝ × ℝ)))} (old : RankArcPackedFieldMemory s e c field m)
    (desc : ArcFieldDescriptorMemory p (arcFieldPieceCount field) e c m')
    (sameE : Same e (e + arcFieldPieceCount field) m m')
    (sameC : Same c (c + 2 * arcFieldPieceCount field) m m') :
    RankArcPackedFieldMemory p e c field m' := by
  cases field with
  | none => exact ⟨desc, trivial⟩
  | some pieces =>
    obtain ⟨ends, centers⟩ := old.arrays
    have ec := ends.capacity
    have cc := centers.capacity
    simp only [arcFieldPieceCount, Option.map_some, Option.getD_some] at sameE sameC
    refine ⟨desc, ⟨ec, fun i hi ↦ ?_⟩, ⟨cc, fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · rw [sameE.read (by omega) (by omega) (by omega)]
      exact ends.cells i hi
    · have := i.isLt
      rw [sameC.read (by omega) (by omega) (by omega)]
      exact centers.xCells i
    · have := i.isLt
      rw [sameC.read (by omega) (by omega) (by omega)]
      exact centers.yCells i

@[expose] public def loadArcFieldDescriptor (P D : ℕ) : Stmt :=
  .seq (derefWordCell P 0 D) (.seq (derefWordCell P 1 (D + 1)) (derefWordCell P 2 (D + 2)))

@[expose] public def storeArcFieldDescriptor (D P : ℕ) : Stmt :=
  .seq (storeWordDeref D P 0) (.seq (storeWordDeref (D + 1) P 1) (storeWordDeref (D + 2) P 2))

@[expose] public def copyArcFieldDescriptor (S P D : ℕ) : Stmt :=
  .seq (loadArcFieldDescriptor S D) (storeArcFieldDescriptor D P)

public theorem loadArcFieldDescriptor_spec {w P D p count e c : ℕ} {m : Mem w}
    (order : P < D) (below : D + 3 ≤ p)
    (ptr : m (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)))
    (desc : ArcFieldDescriptorMemory p count e c m) :
    MemSpec (loadArcFieldDescriptor P D) m fun k m' ↦
      m' (BitVec.ofNat w D) = some (.word (BitVec.ofNat w count)) ∧
      m' (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w e)) ∧
      m' (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w c)) ∧
      Keeps 0 D (D + 3) m m' ∧ k = 21 := by
  obtain ⟨cap, h0, h1, h2⟩ := desc
  unfold loadArcFieldDescriptor
  mstep derefWordCell_spec ptr (by cell_read)
  mstep derefWordCell_spec (by cell_read) (by cell_read)
  mlast derefWordCell_spec (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, ?_, rfl⟩
  refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
  refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
  exact Keeps.cellUpdate _ _ (by omega) (Or.inr ⟨by omega, by omega⟩)

public theorem storeArcFieldDescriptor_spec {w D P p count e c : ℕ} {m : Mem w}
    (order : P < p) (below : D + 3 ≤ p) (fits : p + 2 < 2 ^ w)
    (countCell : m (BitVec.ofNat w D) = some (.word (BitVec.ofNat w count)))
    (endCell : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w e)))
    (centerCell : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w c)))
    (ptr : m (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p))) :
    MemSpec (storeArcFieldDescriptor D P) m fun k m' ↦
      ArcFieldDescriptorMemory p count e c m' ∧ Keeps 0 p (p + 3) m m' ∧ k = 21 := by
  unfold storeArcFieldDescriptor
  mstep storeWordDeref_spec countCell ptr
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (by cell_read) (by cell_read)
  refine ⟨⟨fits, by cell_read, by cell_read, by cell_read⟩, ?_, rfl⟩
  refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
  refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
  exact Keeps.cellUpdate _ _ (by omega) (Or.inr ⟨by omega, by omega⟩)

public theorem copyArcFieldDescriptor_spec {w S P D s p count e c : ℕ} {m : Mem w}
    (srcSlot : S < D) (dstSlot : P < D) (srcAbove : D + 3 ≤ s) (dstAbove : D + 3 ≤ p)
    (fits : p + 2 < 2 ^ w)
    (src : m (BitVec.ofNat w S) = some (.word (BitVec.ofNat w s)))
    (dst : m (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)))
    (desc : ArcFieldDescriptorMemory s count e c m) :
    MemSpec (copyArcFieldDescriptor S P D) m fun k m' ↦
      ArcFieldDescriptorMemory p count e c m' ∧ Keeps (D + 3) p (p + 3) m m' ∧
      Same 0 D m m' ∧ k = 42 := by
  unfold copyArcFieldDescriptor
  refine MemSpec.bind (loadArcFieldDescriptor_spec srcSlot srcAbove src desc) ?_
  rintro k₁ m₁ ⟨d0, d1, d2, keep1, rfl⟩
  have ptr : m₁ (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)) := by
    rw [keep1.read (by omega) (by omega) (Or.inl dstSlot)]; exact dst
  refine MemSpec.mono (storeArcFieldDescriptor_spec (by omega) dstAbove fits d0 d1 d2 ptr) ?_
  rintro k m' ⟨desc', keep2, rfl⟩
  refine ⟨desc', fun i fi ci wi ↦ ?_, ?_, rfl⟩
  · rw [keep2.read fi (by omega) wi, keep1.read fi (by omega) (Or.inr (by omega))]
  · exact (keep1.same le_rfl (Or.inl le_rfl)).trans (keep2.same le_rfl (Or.inl (by omega)))

public theorem copyArcFieldDescriptor_packed {w S P D s p e c : ℕ} {m : Mem w}
    {field : Option (List (ℝ × (ℝ × ℝ)))}
    (srcSlot : S < D) (dstSlot : P < D) (srcAbove : D + 3 ≤ s) (dstAbove : D + 3 ≤ p)
    (endsAbove : p + 3 ≤ e) (centersAbove : p + 3 ≤ c) (fits : p + 2 < 2 ^ w)
    (src : m (BitVec.ofNat w S) = some (.word (BitVec.ofNat w s)))
    (dst : m (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)))
    (packed : RankArcPackedFieldMemory s e c field m) :
    MemSpec (copyArcFieldDescriptor S P D) m fun k m' ↦
      RankArcPackedFieldMemory p e c field m' ∧ Keeps (D + 3) p (p + 3) m m' ∧
      Same 0 D m m' ∧ k = 42 := by
  refine MemSpec.mono (copyArcFieldDescriptor_spec srcSlot dstSlot srcAbove dstAbove fits src dst
    packed.descriptorCells) ?_
  rintro k m' ⟨desc', keep, same, rfl⟩
  exact ⟨packed.redescribe desc' (keep.same (by omega) (Or.inr endsAbove))
    (keep.same (by omega) (Or.inr centersAbove)), keep, same, rfl⟩

@[expose] public def storeArcField (F : ℕ) : Stmt :=
  .seq (copyWordCell F (F + 6))
  (.seq (copyWordCell (F + 3) (F + 7))
  (.seq (copyWordCell (F + 1) (F + 8))
  (.seq (moveRealsDown (F + 6))
  (.seq (bumpCell (F + 6) F F 1)
  (.seq (copyWordCell (F + 4) (F + 7))
  (.seq (copyWordCell (F + 2) (F + 8))
  (.seq (moveRealsDown (F + 6)) (storeArcFieldDescriptor F (F + 5)))))))))

private theorem storeArcField_gen {w F p dE dC sE sC : ℕ} {m : Mem w}
    {pieces : List (ℝ × (ℝ × ℝ))}
    (ctrlE : F + 9 ≤ sE) (ctrlC : F + 9 ≤ sC) (ctrlP : F + 9 ≤ p)
    (descBelow : p + 3 ≤ dE) (endsBelow : dE + pieces.length ≤ dC)
    (top : dC + 2 * pieces.length < 2 ^ w)
    (srcEFits : sE + pieces.length < 2 ^ w) (srcCFits : sC + 2 * pieces.length < 2 ^ w)
    (sepE : dE ≤ sE ∨ sE + pieces.length ≤ dE)
    (keepC : sC + 2 * pieces.length ≤ dE ∨ dE + pieces.length ≤ sC)
    (sepC : dC ≤ sC ∨ sC + 2 * pieces.length ≤ dC)
    (countCell : m (BitVec.ofNat w F) = some (.word (BitVec.ofNat w pieces.length)))
    (dECell : m (BitVec.ofNat w (F + 1)) = some (.word (BitVec.ofNat w dE)))
    (dCCell : m (BitVec.ofNat w (F + 2)) = some (.word (BitVec.ofNat w dC)))
    (sECell : m (BitVec.ofNat w (F + 3)) = some (.word (BitVec.ofNat w sE)))
    (sCCell : m (BitVec.ofNat w (F + 4)) = some (.word (BitVec.ofNat w sC)))
    (pCell : m (BitVec.ofNat w (F + 5)) = some (.word (BitVec.ofNat w p)))
    (words : ArcRecordWords m sE sC pieces) :
    MemSpec (storeArcField F) m fun k m' ↦
      RankArcPackedFieldMemory p dE dC (some pieces) m' ∧
      Keeps (F + 9) p (dC + 2 * pieces.length) m m' ∧
      Same (p + 3) dE m m' ∧ Same (dE + pieces.length) dC m m' ∧ Same 0 (F + 6) m m' ∧
      k ≤ 96 * pieces.length + 55 := by
  obtain ⟨ends, centers⟩ := arcRecordWords_flat words
  have n1 : F + 6 + 1 = F + 7 := rfl
  have n2 : F + 6 + 2 = F + 8 := rfl
  have two : pieces.length + pieces.length = 2 * pieces.length := by omega
  unfold storeArcField
  mstep copyWordCell_spec countCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (moveRealsDown_gen (C := F + 6) (v := arcSavedEndpoint pieces)
    (by omega) (by omega) sepE srcEFits (by omega) (by cell_read) (by cell_read [n1])
    (by cell_read [n2]) (fun j hj ↦ by have := ends j hj; cell_read)) ?_
  rintro k₁ m₁ ⟨ends1, keep1, same1, cost1⟩
  have c0 : m₁ (BitVec.ofNat w F) = some (.word (BitVec.ofNat w pieces.length)) := by
    cell_read [same1.read]
  mstep bumpCell_spec (mult := 1) c0 c0
  mstep copyWordCell_spec (src := F + 4) (by cell_read [same1.read])
  mstep copyWordCell_spec (src := F + 2) (by cell_read [same1.read])
  refine MemSpec.bind (moveRealsDown_gen (C := F + 6) (len := 2 * pieces.length)
    (v := arcCenterCoord pieces) (by omega) (by omega) sepC srcCFits (by omega)
    (by cell_read [two]) (by cell_read [n1]) (by cell_read [n2])
    (fun j hj ↦ by have := centers j hj; cell_read [keep1.read])) ?_
  rintro k₂ m₃ ⟨cent3, keep3, same3, cost3⟩
  refine MemSpec.mono (storeArcFieldDescriptor_spec (D := F) (P := F + 5)
    (p := p) (count := pieces.length) (e := dE) (c := dC) (by omega) (by omega) (by omega)
    (by cell_read [same3.read, same1.read]) (by cell_read [same3.read, same1.read])
    (by cell_read [same3.read, same1.read]) (by cell_read [same3.read, same1.read])) ?_
  rintro k m₄ ⟨desc4, keep4, rfl⟩
  refine ⟨rankArcPackedField_of_records desc4
    (arcRecordWords_of_flat (fun j hj ↦ ?_) (fun j hj ↦ ?_)) (by omega) (by omega),
    fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, by omega⟩
  · have := ends1 j hj
    cell_read [keep4.read, keep3.read]
  · have := cent3 j hj
    cell_read [keep4.read]
  · cell_read [keep4.read, keep3.read, keep1.read]
  · cell_read [keep4.read, keep3.read, keep1.read]
  · cell_read [keep4.read, keep3.read, keep1.read]
  · cell_read [keep4.read, same3.read, same1.read]

public theorem storeArcField_spec_up {w F p dE dC sE sC : ℕ} {m : Mem w}
    {pieces : List (ℝ × (ℝ × ℝ))}
    (ctrlE : F + 9 ≤ sE) (ctrlC : F + 9 ≤ sC)
    (srcE : sE + pieces.length ≤ p) (srcC : sC + 2 * pieces.length ≤ p)
    (descBelow : p + 3 ≤ dE) (endsBelow : dE + pieces.length ≤ dC)
    (top : dC + 2 * pieces.length < 2 ^ w)
    (countCell : m (BitVec.ofNat w F) = some (.word (BitVec.ofNat w pieces.length)))
    (dECell : m (BitVec.ofNat w (F + 1)) = some (.word (BitVec.ofNat w dE)))
    (dCCell : m (BitVec.ofNat w (F + 2)) = some (.word (BitVec.ofNat w dC)))
    (sECell : m (BitVec.ofNat w (F + 3)) = some (.word (BitVec.ofNat w sE)))
    (sCCell : m (BitVec.ofNat w (F + 4)) = some (.word (BitVec.ofNat w sC)))
    (pCell : m (BitVec.ofNat w (F + 5)) = some (.word (BitVec.ofNat w p)))
    (words : ArcRecordWords m sE sC pieces) :
    MemSpec (storeArcField F) m fun k m' ↦
      RankArcPackedFieldMemory p dE dC (some pieces) m' ∧
      Keeps (F + 9) p (dC + 2 * pieces.length) m m' ∧
      Same (p + 3) dE m m' ∧ Same (dE + pieces.length) dC m m' ∧ Same 0 (F + 6) m m' ∧
      k ≤ 96 * pieces.length + 55 :=
  storeArcField_gen ctrlE ctrlC (by omega) descBelow endsBelow top (by omega) (by omega)
    (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) countCell dECell dCCell sECell
    sCCell pCell words

public theorem storeArcField_spec_down {w F p dE dC sE sC : ℕ} {m : Mem w}
    {pieces : List (ℝ × (ℝ × ℝ))}
    (ctrl : F + 9 ≤ p) (descBelow : p + 3 ≤ dE) (endsBelow : dE + pieces.length ≤ dC)
    (srcE : dC + 2 * pieces.length ≤ sE) (srcC : dC + 2 * pieces.length ≤ sC)
    (srcEFits : sE + pieces.length < 2 ^ w) (srcCFits : sC + 2 * pieces.length < 2 ^ w)
    (countCell : m (BitVec.ofNat w F) = some (.word (BitVec.ofNat w pieces.length)))
    (dECell : m (BitVec.ofNat w (F + 1)) = some (.word (BitVec.ofNat w dE)))
    (dCCell : m (BitVec.ofNat w (F + 2)) = some (.word (BitVec.ofNat w dC)))
    (sECell : m (BitVec.ofNat w (F + 3)) = some (.word (BitVec.ofNat w sE)))
    (sCCell : m (BitVec.ofNat w (F + 4)) = some (.word (BitVec.ofNat w sC)))
    (pCell : m (BitVec.ofNat w (F + 5)) = some (.word (BitVec.ofNat w p)))
    (words : ArcRecordWords m sE sC pieces) :
    MemSpec (storeArcField F) m fun k m' ↦
      RankArcPackedFieldMemory p dE dC (some pieces) m' ∧
      Keeps (F + 9) p (dC + 2 * pieces.length) m m' ∧
      Same (p + 3) dE m m' ∧ Same (dE + pieces.length) dC m m' ∧ Same 0 (F + 6) m m' ∧
      k ≤ 96 * pieces.length + 55 :=
  storeArcField_gen (by omega) (by omega) ctrl descBelow endsBelow (by omega) srcEFits srcCFits
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) countCell dECell dCCell sECell
    sCCell pCell words

#print axioms copyRealDeref_spec
#print axioms moveRealsDown_spec
#print axioms moveRealsDown_spec_apart
#print axioms moveRealsUp_spec
#print axioms arcRecordWords_iff
#print axioms arcRecordWords_flat
#print axioms arcRecordWords_of_flat
#print axioms rankArcPackedField_of_records
#print axioms rankArcPackedField_none
#print axioms RankArcPackedFieldMemory.none_of_nil
#print axioms RankArcPackedFieldMemory.records
#print axioms RankArcPackedFieldMemory.redescribe
#print axioms loadArcFieldDescriptor_spec
#print axioms storeArcFieldDescriptor_spec
#print axioms copyArcFieldDescriptor_spec
#print axioms copyArcFieldDescriptor_packed
#print axioms storeArcField_spec_up
#print axioms storeArcField_spec_down

end BaselineAudit
