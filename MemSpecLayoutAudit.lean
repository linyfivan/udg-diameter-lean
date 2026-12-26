module

public import MemSpecAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def Keeps {w : ℕ} (c lo hi : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → c ≤ i → (i < lo ∨ hi ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

@[expose] public def Same {w : ℕ} (lo hi : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → lo ≤ i → i < hi → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem Keeps.refl {w : ℕ} (c lo hi : ℕ) (m : Mem w) : Keeps c lo hi m m :=
  fun _ _ _ _ ↦ rfl

public theorem Keeps.trans {w c lo hi : ℕ} {m₁ m₂ m₃ : Mem w} (h₁ : Keeps c lo hi m₁ m₂)
    (h₂ : Keeps c lo hi m₂ m₃) : Keeps c lo hi m₁ m₃ :=
  fun i fi ci wi ↦ (h₂ i fi ci wi).trans (h₁ i fi ci wi)

public theorem Keeps.mono {w c lo hi c' lo' hi' : ℕ} {m m' : Mem w} (h : Keeps c lo hi m m')
    (hc : c ≤ c') (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : Keeps c' lo' hi' m m' :=
  fun i fi ci wi ↦ h i fi (by omega) (by omega)

public theorem Keeps.hull {w c lo₁ hi₁ lo₂ hi₂ : ℕ} {m₁ m₂ m₃ : Mem w}
    (h₁ : Keeps c lo₁ hi₁ m₁ m₂) (h₂ : Keeps c lo₂ hi₂ m₂ m₃) :
    Keeps c (min lo₁ lo₂) (max hi₁ hi₂) m₁ m₃ :=
  (h₁.mono le_rfl (by omega) (by omega)).trans (h₂.mono le_rfl (by omega) (by omega))

public theorem Keeps.read {w c lo hi : ℕ} {m m' : Mem w} (h : Keeps c lo hi m m') {i : ℕ}
    (fi : i < 2 ^ w) (ci : c ≤ i) (wi : i < lo ∨ hi ≤ i) :
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := h i fi ci wi

public theorem Keeps.same {w c lo hi a b : ℕ} {m m' : Mem w} (h : Keeps c lo hi m m')
    (low : c ≤ a) (off : b ≤ lo ∨ hi ≤ a) : Same a b m m' :=
  fun i fi li ui ↦ h i fi (by omega) (by omega)

public theorem Keeps.cellUpdate {w c lo hi a : ℕ} (m : Mem w) (v : Value w) (fa : a < 2 ^ w)
    (ha : a < c ∨ (lo ≤ a ∧ a < hi)) : Keeps c lo hi m (BaselineAudit.cellUpdate m a v) :=
  fun i fi ci wi ↦ cellUpdate_other m v fi fa (by omega)

public theorem Keeps.update {w c lo hi a : ℕ} {m m' : Mem w} {v : Value w}
    (h : Keeps c lo hi m m') (fa : a < 2 ^ w) (ha : a < c ∨ (lo ≤ a ∧ a < hi)) :
    Keeps c lo hi m (BaselineAudit.cellUpdate m' a v) :=
  fun i fi ci wi ↦ (cellUpdate_other m' v fi fa (by omega)).trans (h i fi ci wi)

public theorem Same.refl {w : ℕ} (lo hi : ℕ) (m : Mem w) : Same lo hi m m :=
  fun _ _ _ _ ↦ rfl

public theorem Same.trans {w lo hi : ℕ} {m₁ m₂ m₃ : Mem w} (h₁ : Same lo hi m₁ m₂)
    (h₂ : Same lo hi m₂ m₃) : Same lo hi m₁ m₃ :=
  fun i fi li ui ↦ (h₂ i fi li ui).trans (h₁ i fi li ui)

public theorem Same.mono {w lo hi lo' hi' : ℕ} {m m' : Mem w} (h : Same lo hi m m')
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : Same lo' hi' m m' :=
  fun i fi li ui ↦ h i fi (by omega) (by omega)

public theorem Same.read {w lo hi : ℕ} {m m' : Mem w} (h : Same lo hi m m') {i : ℕ}
    (fi : i < 2 ^ w) (li : lo ≤ i) (ui : i < hi) :
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := h i fi li ui

public theorem Same.update {w lo hi a : ℕ} {m m' : Mem w} {v : Value w}
    (h : Same lo hi m m') (fa : a < 2 ^ w) (ha : a < lo ∨ hi ≤ a) :
    Same lo hi m (BaselineAudit.cellUpdate m' a v) :=
  fun i fi li ui ↦ (cellUpdate_other m' v fi fa (by omega)).trans (h i fi li ui)

public theorem MemSpec.countdown {w : ℕ} {slot : ℕ} {body : Stmt}
    (Inv : ℕ → Mem w → Prop) (cost : ℕ → ℕ) (fits : slot < 2 ^ w)
    (cell : ∀ i m, Inv i m → i < 2 ^ w ∧ m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w i)))
    (step : ∀ i m, Inv (i + 1) m → MemSpec body m (fun k m' ↦ Inv i m' ∧ k ≤ cost i))
    {N : ℕ} {m : Mem w} (start : Inv N m) :
    MemSpec (BaselineAudit.whileCell slot body) m
      (fun k m' ↦ Inv 0 m' ∧ k ≤ (∑ i ∈ Finset.range N, (cost i + 4)) + 3) := by
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) Inv id
    (fun i ↦ ∑ j ∈ Finset.range i, (cost j + 4)) fits
    (fun g m hI ↦ ⟨_, (cell g m hI).2⟩) ?_ start) ?_
  · intro g m v hI hv hz
    obtain ⟨gFits, gCell⟩ := cell g m hI
    cases g with
    | zero =>
      rw [gCell] at hv
      exact absurd (Value.word.inj (Option.some.inj hv)).symm hz
    | succ i =>
      refine MemSpec.mono (step i m hI) ?_
      intro k m' ⟨hI', hk⟩
      refine ⟨i, hI', Nat.lt_succ_self i, ?_⟩
      simp only [Finset.sum_range_succ]
      omega
  · intro k m' ⟨g', hI', hzero, hk⟩
    obtain ⟨gFits, gCell⟩ := cell g' m' hI'
    have g0 : g' = 0 := by
      by_contra pos
      rw [gCell] at hzero
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero pos) gFits
        (Value.word.inj (Option.some.inj hzero))
    subst g0
    exact ⟨hI', hk⟩

public theorem MemSpec.countdown_const {w : ℕ} {slot c : ℕ} {body : Stmt}
    (Inv : ℕ → Mem w → Prop) (fits : slot < 2 ^ w)
    (cell : ∀ i m, Inv i m → i < 2 ^ w ∧ m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w i)))
    (step : ∀ i m, Inv (i + 1) m → MemSpec body m (fun k m' ↦ Inv i m' ∧ k ≤ c))
    {N : ℕ} {m : Mem w} (start : Inv N m) :
    MemSpec (BaselineAudit.whileCell slot body) m
      (fun k m' ↦ Inv 0 m' ∧ k ≤ (c + 4) * N + 3) := by
  refine MemSpec.mono (MemSpec.countdown Inv (fun _ ↦ c) fits cell step start) ?_
  rintro k m' ⟨hI, hk⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hk
  exact ⟨hI, by rw [mul_comm]; exact hk⟩

section adapters
variable {w : ℕ} {m : Mem w}

public theorem bumpControl_spec {slot v delta : ℕ} {op : WordBinaryOp} {result : BitVec w}
    (cell : m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w v)))
    (eval : evalWordBinary op (.word (BitVec.ofNat w v)) (.word (BitVec.ofNat w delta)) =
      some (.word result))
    (slotFits : slot < 2 ^ w := by omega) (deltaFits : delta < 2 ^ w := by omega) :
    MemSpec (bumpControl slot delta op) m (Writes 6 (cellUpdate m slot (.word result))) :=
  .of_exec fun _ _ _ hσ ↦ by
    subst hσ
    obtain ⟨out, e, hm, -⟩ := bumpControl_exec slotFits deltaFits cell eval
    exact ⟨out, e, hm⟩

public theorem copyRealCell_spec {src dst : ℕ} {x : ℝ}
    (cell : m (BitVec.ofNat w src) = some (.real x))
    (srcFits : src < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (copyRealCell src dst) m (Writes 4 (cellUpdate m dst (.real x))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact copyRealCell_exec srcFits dstFits cell

public theorem derefWordCell_spec {ptrSlot off dst p : ℕ} {v : BitVec w}
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (cell : m (BitVec.ofNat w (p + off)) = some (.word v))
    (ptrFits : ptrSlot < 2 ^ w := by omega) (offFits : off < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (derefWordCell ptrSlot off dst) m (Writes 7 (cellUpdate m dst (.word v))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact derefWordCell_exec ptrFits offFits dstFits ptr cell

public theorem storeDiffIndirect_spec {aSlot bSlot ptrSlot a b p : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (ptrFits : ptrSlot < 2 ^ w := by omega) (bLe : b ≤ a := by omega)
    (aLt : a < 2 ^ w := by omega) :
    MemSpec (storeDiffIndirect aSlot bSlot ptrSlot) m
      (Writes 8 (cellUpdate m p (.word (BitVec.ofNat w (a - b))))) :=
  .of_exec fun _ _ _ hσ ↦ by
    subst hσ; exact storeDiffIndirect_exec aFits bFits ptrFits bLe aLt aCell bCell ptr

public theorem storeScanStop_spec {pL pR : ℕ} {a b : ℝ} {S : EnvelopeScanSlots}
    (leCell : m (BitVec.ofNat w S.leftEnd) = some (.word (BitVec.ofNat w pL)))
    (reCell : m (BitVec.ofNat w S.rightEnd) = some (.word (BitVec.ofNat w pR)))
    (aCell : m (BitVec.ofNat w pL) = some (.real a))
    (bCell : m (BitVec.ofNat w pR) = some (.real b))
    (oneFits : 1 < 2 ^ w := by omega) (leFits : S.leftEnd < 2 ^ w := by omega)
    (reFits : S.rightEnd < 2 ^ w := by omega) (hiFits : S.span.hi < 2 ^ w := by omega) :
    MemSpec (storeScanStop S) m
      (fun k m' ↦ k ≤ 11 ∧ m' = cellUpdate m S.span.hi (.real (min a b))) := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨k, out, e, hk, hm⟩ := storeScanStop_exec (tape := tape) (cursor := cursor) oneFits
    leFits reFits hiFits leCell reCell aCell bCell
  exact ⟨k, out, e, hk, hm⟩

end adapters

@[expose] public def moveDownBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 3))
  (.seq (storeWordDeref (C + 3) (C + 2) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) 1) (subConstCell C C 1))))

@[expose] public def moveWordsDown (C : ℕ) : Stmt := whileCell C (moveDownBody C)

@[expose] public def moveUpBody (C : ℕ) : Stmt :=
  .seq (subConstCell (C + 1) (C + 1) 1)
  (.seq (subConstCell (C + 2) (C + 2) 1)
  (.seq (derefWordCell (C + 1) 0 (C + 3))
  (.seq (storeWordDeref (C + 3) (C + 2) 0) (subConstCell C C 1))))

@[expose] public def moveWordsUp (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 1) (C + 1) C 1)
  (.seq (bumpCell (C + 2) (C + 2) C 1) (whileCell C (moveUpBody C)))

public theorem moveWordsDown_spec {w C src dst len : ℕ} {v : ℕ → BitVec w} {m : Mem w}
    (ctrl : C + 4 ≤ dst) (down : dst ≤ src) (fits : src + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.word (v j))) :
    MemSpec (moveWordsDown C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.word (v j))) ∧
      Keeps (C + 4) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 36 * len + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 32)
    (fun i m' ↦ i ≤ len ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + (len - i)))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + (len - i)))) ∧
      (∀ j, j < len - i → m' (BitVec.ofNat w (dst + j)) = some (.word (v j))) ∧
      Keeps (C + 4) dst (dst + (len - i)) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have rd : m₁ (BitVec.ofNat w (src + (len - (i + 1)) + 0)) =
        some (.word (v (len - (i + 1)))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inr (by omega))]
      exact vals _ (by omega)
    unfold moveDownBody
    mstep derefWordCell_spec hs rd
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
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
      refine Keeps.update ?_ (by omega) (by omega)
      exact f.mono le_rfl le_rfl (by omega)
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · refine ⟨le_rfl, lenCell, by simpa using srcCell, by simpa using dstCell,
      fun j hj ↦ by omega, ?_, Same.refl _ _ _⟩
    simpa using Keeps.refl (C + 4) dst dst m
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun j hj ↦ done j (by omega), by simpa using f, same, by omega⟩

public theorem moveWordsUp_spec {w C src dst len : ℕ} {v : ℕ → BitVec w} {m : Mem w}
    (ctrl : C + 4 ≤ src) (up : src ≤ dst) (fits : dst + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.word (v j))) :
    MemSpec (moveWordsUp C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.word (v j))) ∧
      Keeps (C + 4) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 36 * len + 19 := by
  unfold moveWordsUp
  mstep bumpCell_spec (mult := 1) srcCell lenCell
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 32)
    (fun i m' ↦ i ≤ len ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + i))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + i))) ∧
      (∀ j, i ≤ j → j < len → m' (BitVec.ofNat w (dst + j)) = some (.word (v j))) ∧
      Keeps (C + 4) (dst + i) (dst + len) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have rd : m₁ (BitVec.ofNat w (src + i)) = some (.word (v i)) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]
      exact vals _ (by omega)
    unfold moveUpBody
    mstep subConstCell_spec hs
    mstep subConstCell_spec (by cell_read)
    mstep derefWordCell_spec (p := src + i)
      (by cell_read [show src + (i + 1) - 1 = src + i by omega]) (by cell_read)
    mstep storeWordDeref_spec (p := dst + i) (by cell_read)
      (by cell_read [show dst + (i + 1) - 1 = dst + i by omega])
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show src + (i + 1) - 1 = src + i by omega]
    · cell_read
    · intro j lj hj
      by_cases hji : j = i
      · subst hji; cell_read
      · have := done j (by omega) hj
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f.mono le_rfl (by omega) le_rfl
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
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

public theorem countdown_example {w cnt acc N a0 : ℕ} {m : Mem w} (hw : cnt < 2 ^ w)
    (ha : acc < 2 ^ w) (ne : cnt ≠ acc) (fiveFits : 5 < 2 ^ w) (NFits : N < 2 ^ w)
    (c0 : m (BitVec.ofNat w cnt) = some (.word (BitVec.ofNat w N)))
    (a0c : m (BitVec.ofNat w acc) = some (.word (BitVec.ofNat w a0))) :
    MemSpec (BaselineAudit.whileCell cnt
        (.seq (addConstCell acc acc 5) (subConstCell cnt cnt 1))) m
      (fun k m' ↦ m' (BitVec.ofNat w acc) = some (.word (BitVec.ofNat w (a0 + 5 * N))) ∧
        Keeps (max cnt acc + 1) 0 0 m m' ∧ k ≤ 16 * N + 3) := by
  refine MemSpec.mono (MemSpec.countdown
    (fun i m' ↦ i ≤ N ∧ m' (BitVec.ofNat w cnt) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w acc) = some (.word (BitVec.ofNat w (a0 + 5 * (N - i)))) ∧
      Keeps (max cnt acc + 1) 0 0 m m') (fun _ ↦ 12) hw ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hacc, hk⟩
    mstep addConstCell_spec hacc
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_⟩, by omega⟩
    · rw [show a0 + 5 * (N - i) = a0 + 5 * (N - (i + 1)) + 5 by omega]
      cell_read
    · exact (hk.update ha (Or.inl (by omega))).update hw (Or.inl (by omega))
  · exact ⟨le_rfl, c0, by simpa using a0c, Keeps.refl _ _ _ m⟩
  · rintro k m' ⟨⟨-, -, hacc, hk⟩, cost⟩
    refine ⟨by simpa using hacc, hk, ?_⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at cost
    omega

#print axioms Keeps.refl
#print axioms Keeps.trans
#print axioms Keeps.mono
#print axioms Keeps.hull
#print axioms Keeps.read
#print axioms Keeps.same
#print axioms Keeps.cellUpdate
#print axioms Keeps.update
#print axioms Same.refl
#print axioms Same.trans
#print axioms Same.mono
#print axioms Same.read
#print axioms Same.update
#print axioms MemSpec.countdown
#print axioms MemSpec.countdown_const
#print axioms bumpControl_spec
#print axioms copyRealCell_spec
#print axioms derefWordCell_spec
#print axioms storeDiffIndirect_spec
#print axioms storeScanStop_spec
#print axioms moveWordsDown_spec
#print axioms moveWordsUp_spec
#print axioms countdown_example

end BaselineAudit
