module

public import Layout74Audit
public import IntervalRadixLoopAudit
public import CellOpsDerefRamAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def StableBefore (key : ℕ → ℕ) (i j : ℕ) : Prop :=
  key i < key j ∨ (key i = key j ∧ i < j)

@[expose] public def IsStableOrder (key : ℕ → ℕ) (k : ℕ) (ord : List ℕ) : Prop :=
  ord.Perm (List.range k) ∧ ord.Pairwise (StableBefore key)

public theorem IsStableOrder.unique {key : ℕ → ℕ} {k : ℕ} {ord ord' : List ℕ}
    (h : IsStableOrder key k ord) (h' : IsStableOrder key k ord') : ord = ord' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ by unfold StableBefore at hab hba; omega)
    h.2 h'.2 (h.1.trans h'.1.symm)

public theorem IsStableOrder.length {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) : ord.length = k := by
  simpa using h.1.length_eq

public theorem order74_mem_packed {key : ℕ → ℕ} {k x : ℕ}
    (hx : x ∈ (List.range k).map (fun i ↦ key i * k + i)) :
    x % k < k ∧ x / k = key (x % k) ∧ x = key (x % k) * k + x % k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hik : i < k := List.mem_range.mp hi
  have hmod : (key i * k + i) % k = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hik]
  have hdiv : (key i * k + i) / k = key i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hik, Nat.zero_add]
  rw [hmod, hdiv]
  exact ⟨hik, rfl, rfl⟩

public theorem order74_packed_isStableOrder {key : ℕ → ℕ} {k : ℕ} {S : List ℕ}
    (perm : S.Perm ((List.range k).map (fun i ↦ key i * k + i)))
    (sorted : S.Pairwise (· < ·)) : IsStableOrder key k (S.map (· % k)) := by
  refine ⟨?_, ?_⟩
  · refine (perm.map (· % k)).trans ?_
    rw [List.map_map]
    have residues : List.map ((· % k) ∘ fun i ↦ key i * k + i) (List.range k) = List.range k := by
      conv_rhs => rw [← List.map_id (List.range k)]
      apply List.map_congr_left
      intro i hi
      have hik : i < k := List.mem_range.mp hi
      simp only [Function.comp_apply, id]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hik]
    rw [residues]
  · rw [List.pairwise_map]
    refine sorted.imp_of_mem ?_
    intro x y hx hy hxy
    obtain ⟨xk, -, xe⟩ := order74_mem_packed (perm.mem_iff.mp hx)
    obtain ⟨yk, -, ye⟩ := order74_mem_packed (perm.mem_iff.mp hy)
    unfold StableBefore
    generalize x % k = i at xk xe
    generalize y % k = j at yk ye
    subst xe ye
    rcases lt_trichotomy (key i) (key j) with h | h | h
    · exact Or.inl h
    · rw [h] at hxy
      exact Or.inr ⟨h, by omega⟩
    · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega

@[expose] public def order74OpCells (op : WordBinaryOp) (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary op 0 0 1)) (storeRankArcControl 0 7 dst)))

section ops
variable {w : ℕ} {m : Mem w}

public theorem order74OpCells_spec {op : WordBinaryOp} {dst aSlot bSlot : ℕ} {x y r : BitVec w}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word x))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word y))
    (eval : evalWordBinary op (.word x) (.word y) = some (.word r))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells op dst aSlot bSlot) m (Writes 7 (cellUpdate m dst (.word r))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
    (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
  let s3 := s2.writeWord 0 r
  have e3 : Exec tape (.prim (.wordBinary op 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary op 0 0 1 (by rw [f2 0 (by decide) (by decide)]; exact r0) r1 eval
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := r) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, s3, m2, m1]

public theorem order74AddCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .add dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a + b))))) :=
  order74OpCells_spec aCell bCell (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
    aFits bFits dstFits

public theorem order74MulCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .mul dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a * b))))) :=
  order74OpCells_spec aCell bCell (by simp [evalWordBinary, BitVec.ofNat_mul_ofNat])
    aFits bFits dstFits

public theorem order74DivCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w := by omega) (bPos : 0 < b := by omega) (bLt : b < 2 ^ w := by omega)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .div dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a / b))))) := by
  refine order74OpCells_spec aCell bCell ?_ aFits bFits dstFits
  simp only [evalWordBinary, ofNat_word_ne_zero bPos bLt, ite_false, Option.some.injEq,
    Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  have q : a / b < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self a b) aLt
  simp [Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt, Nat.mod_eq_of_lt q]

public theorem order74RemCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w := by omega) (bPos : 0 < b := by omega) (bLt : b < 2 ^ w := by omega)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .rem dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a % b))))) := by
  refine order74OpCells_spec aCell bCell ?_ aFits bFits dstFits
  simp only [evalWordBinary, ofNat_word_ne_zero bPos bLt, ite_false, Option.some.injEq,
    Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  have q : a % b < 2 ^ w := lt_of_le_of_lt (Nat.mod_le a b) aLt
  simp [Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt, Nat.mod_eq_of_lt q]

end ops

@[expose] public def order74PackBody (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 10) (C + 2) (C + 9))
  (.seq (derefWordCell (C + 10) 0 (C + 11))
  (.seq (order74OpCells .mul (C + 11) (C + 11) (C + 1))
  (.seq (order74OpCells .add (C + 10) (C + 3) (C + 9))
  (.seq (derefWordCell (C + 10) 0 (C + 12))
  (.seq (order74OpCells .add (C + 11) (C + 11) (C + 12))
  (.seq (order74OpCells .mul (C + 11) (C + 11) C)
  (.seq (order74OpCells .add (C + 11) (C + 11) (C + 9))
  (.seq (order74OpCells .add (C + 10) (C + 5) (C + 9))
  (.seq (storeWordDeref (C + 11) (C + 10) 0)
  (.seq (addConstCell (C + 9) (C + 9) 1) (subConstCell (C + 8) (C + 8) 1)))))))))))

@[expose] public def order74Pack (C : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 8))
    (.seq (order74OpCells .sub (C + 9) C C) (whileCell (C + 8) (order74PackBody C)))

@[expose] public def order74Radix (C : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 (C + 4))
  (.seq (loadRankArcControl 1 7 (C + 5))
  (.seq (loadRankArcControl 2 7 (C + 6))
  (.seq (loadRankArcControl 3 7 C)
  (.seq (.prim (.wordConst 4 0))
  (.seq (.prim (.wordConst 5 1))
  (.seq radixLoop (storeRankArcControl 1 7 (C + 13))))))))

@[expose] public def order74UnpackBody (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 10) (C + 13) (C + 9))
  (.seq (derefWordCell (C + 10) 0 (C + 11))
  (.seq (order74OpCells .div (C + 12) (C + 11) C)
  (.seq (order74OpCells .rem (C + 11) (C + 11) C)
  (.seq (order74OpCells .add (C + 10) (C + 7) (C + 9))
  (.seq (storeWordDeref (C + 11) (C + 10) 0)
  (.seq (order74OpCells .add (C + 10) (C + 10) C)
  (.seq (order74OpCells .add (C + 10) (C + 10) C)
  (.seq (storeWordDeref (C + 12) (C + 10) 0)
  (.seq (order74OpCells .add (C + 10) (C + 7) C)
  (.seq (order74OpCells .add (C + 10) (C + 10) (C + 11))
  (.seq (storeWordDeref (C + 9) (C + 10) 0)
  (.seq (addConstCell (C + 9) (C + 9) 1) (subConstCell (C + 8) (C + 8) 1)))))))))))))

@[expose] public def order74Unpack (C : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 8))
    (.seq (order74OpCells .sub (C + 9) C C) (whileCell (C + 8) (order74UnpackBody C)))

@[expose] public def order74SortProgram (C : ℕ) : Stmt :=
  .seq (order74Pack C) (.seq (order74Radix C) (order74Unpack C))

public theorem order74PackBody_spec {w C k s A B a t j x y : ℕ} {m : Mem w}
    (ctrlA : C + 14 ≤ A) (ctrlB : C + 14 ≤ B) (hiBelow : A + k ≤ a) (loBelow : B + k ≤ a)
    (fits : a + k < 2 ^ w) (ht : t < k)
    (c0 : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (c1 : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (c2 : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (c5 : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (c8 : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (j + 1))))
    (c9 : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w t)))
    (rA : m (BitVec.ofNat w (A + t)) = some (.word (BitVec.ofNat w x)))
    (rB : m (BitVec.ofNat w (B + t)) = some (.word (BitVec.ofNat w y))) :
    MemSpec (order74PackBody C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (t + 1))) ∧
      m' (BitVec.ofNat w (a + t)) = some (.word (BitVec.ofNat w ((x * s + y) * k + t))) ∧
      Keeps (C + 14) (a + t) (a + t + 1) m m' ∧ Same 0 (C + 8) m m' ∧ c ≤ 82 := by
  unfold order74PackBody
  mstep order74AddCells_spec c2 c9
  mstep derefWordCell_spec (p := A + t) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := B + t) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := a + t) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

public theorem order74Pack_spec {w C k s A B a : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (ctrlA : C + 14 ≤ A) (ctrlB : C + 14 ≤ B) (hiBelow : A + k ≤ a) (loBelow : B + k ≤ a)
    (fits : a + k < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (aCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (order74Pack C) m fun c m' ↦
      (∀ t, t < k → m' (BitVec.ofNat w (a + t)) =
        some (.word (BitVec.ofNat w ((hi t * s + lo t) * k + t)))) ∧
      Keeps (C + 14) a (a + k) m m' ∧ Same 0 (C + 8) m m' ∧ c ≤ 86 * k + 14 := by
  unfold order74Pack
  mstep copyWordCell_spec kCell
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  refine MemSpec.mono (MemSpec.countdown_const (c := 82)
    (fun j m' ↦ j ≤ k ∧ m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (k - j))) ∧
      (∀ t, t < k - j → m' (BitVec.ofNat w (a + t)) =
        some (.word (BitVec.ofNat w ((hi t * s + lo t) * k + t)))) ∧
      Keeps (C + 14) a (a + (k - j)) m m' ∧ Same 0 (C + 8) m m') (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hcur, done, f, same⟩
    generalize ht : k - (j + 1) = t at hcur done f
    have rd (i : ℕ) (hi : i < C + 8) : m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
      same.read (by omega) (by omega) hi
    have rA : m₁ (BitVec.ofNat w (A + t)) = some (.word (BitVec.ofNat w (hi t))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact hiVals t (by omega)
    have rB : m₁ (BitVec.ofNat w (B + t)) = some (.word (BitVec.ofNat w (lo t))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact loVals t (by omega)
    refine MemSpec.mono (order74PackBody_spec ctrlA ctrlB hiBelow loBelow fits (by omega)
      ((rd _ (by omega)).trans kCell) ((rd _ (by omega)).trans sCell)
      ((rd _ (by omega)).trans ACell) ((rd _ (by omega)).trans BCell)
      ((rd _ (by omega)).trans aCell) hc hcur rA rB) ?_
    rintro c m₂ ⟨d8, d9, dat, f2, s2, cost⟩
    refine ⟨⟨by omega, d8, by rwa [show k - j = t + 1 by omega], ?_, ?_, same.trans s2⟩, cost⟩
    · intro u hu
      by_cases hut : u = t
      · subst hut; exact dat
      · rw [f2.read (by omega) (by omega) (by omega)]; exact done u (by omega)
    · exact (f.mono le_rfl le_rfl (by omega)).trans (f2.mono le_rfl (by omega) (by omega))
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self], fun t ht ↦ by omega, ?_, ?_⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, done, f, same⟩, cost⟩
    exact ⟨fun t ht ↦ done t (by omega), by simpa using f, same, by omega⟩

public theorem order74Radix_spec {w C k R a b : ℕ} {xs : List ℕ} {m : Mem w}
    (hlen : xs.length = k) (ctrl : C + 15 ≤ a) (bufs : a + k + 3 ≤ b) (fits : b + k + 1 < 2 ^ w)
    (digits : R ≤ w) (vals : ∀ x ∈ xs, x < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (aCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w b)))
    (data : PositionWords a xs m) :
    MemSpec (order74Radix C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 13)) =
        some (.word (BitVec.ofNat w (if R % 2 = 0 then a else b))) ∧
      PositionWords (if R % 2 = 0 then a else b) (radixSortPositions R xs) m' ∧
      Keeps (C + 14) (a - 1) (b + k + 2) m m' ∧ Same 0 (C + 13) m m' ∧
      c ≤ (20 * k + 23) * R + 13 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (slot := C + 4) (tape := tape)
    (cursor := cursor) 0 7 (by omega) RCell
  obtain ⟨s2, e2, r1, m2, o2⟩ := loadRankArcControl_exec (σ := s1) (slot := C + 5) (tape := tape)
    (cursor := cursor) 1 7 (by omega) (by rw [m1]; exact aCell)
  obtain ⟨s3, e3, r2, m3, o3⟩ := loadRankArcControl_exec (σ := s2) (slot := C + 6) (tape := tape)
    (cursor := cursor) 2 7 (by omega) (by rw [m2, m1]; exact bCell)
  obtain ⟨s4, e4, r3, m4, o4⟩ := loadRankArcControl_exec (σ := s3) (slot := C) (tape := tape)
    (cursor := cursor) 3 7 (by omega) (by rw [m3, m2, m1]; exact kCell)
  let s5 := s4.writeWord 4 (BitVec.ofNat w 0)
  have e5 : Exec tape (.prim (.wordConst 4 0)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordConst 4 (by omega)
  let s6 := s5.writeWord 5 (BitVec.ofNat w 1)
  have e6 : Exec tape (.prim (.wordConst 5 1)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.wordConst 5 (by omega)
  have mem6 : s6.memory = σ.memory := by simp [s6, s5, m4, m3, m2, m1]
  have regs : RadixRegisters a b xs.length 0 R s6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s6, s5, Store.writeWord]
      rw [o4 0 (by decide) (by decide), o3 0 (by decide) (by decide),
        o2 0 (by decide) (by decide)]
      exact r0
    · simp [s6, s5, Store.writeWord]
      rw [o4 1 (by decide) (by decide), o3 1 (by decide) (by decide)]
      exact r1
    · simp [s6, s5, Store.writeWord]
      rw [o4 2 (by decide) (by decide)]
      exact r2
    · simp [s6, s5, Store.writeWord, hlen]
      exact r3
    · simp [s6, s5, Store.writeWord]
    · simp [s6, s5, Store.writeWord]
  have layout : RadixBuffers w a b xs.length :=
    ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
  obtain ⟨out, steps, e7, reg1, data', cost, frame⟩ :=
    radixLoop_exec (tape := tape) (cursor := cursor) (d := 0) (remaining := R) (by omega) vals
      layout regs (by rw [mem6]; exact data)
  obtain ⟨s8, e8, m8, -⟩ := storeRankArcControl_exec (σ := out) (slot := C + 13) (tape := tape)
    (cursor := cursor) 1 7 (by decide) (by omega) reg1
  have m8' : s8.memory = cellUpdate out.memory (C + 13)
      (.word (BitVec.ofNat w (if R % 2 = 0 then a else b))) := by
    rw [m8]; rfl
  have sorted : radixPassesFrom 0 R xs = radixSortPositions R xs := by
    have h := radixPassesFrom_eq 0 R xs
    rw [Nat.zero_add] at h
    exact h
  have fixed (i : ℕ) (fi : i < 2 ^ w) (outside : i < a - 1 ∨ b + k + 2 ≤ i) :
      out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
    rw [frame _ (by unfold OutsidePositions; simp [Nat.mod_eq_of_lt fi]; omega)
      (by unfold OutsidePositions; simp [Nat.mod_eq_of_lt fi]; omega), mem6]
  rw [hlen] at cost
  have fF : (if R % 2 = 0 then a else b) + k ≤ b + k := by split <;> omega
  have fF' : a ≤ (if R % 2 = 0 then a else b) := by split <;> omega
  refine ⟨_, s8, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 e8)))))), ?_, ?_, ?_, ?_, by omega⟩
  · rw [m8']; exact cellUpdate_same _ _ _
  · intro j hj
    have hj' : j < k := by
      rw [← hlen, ← (radixSortPositions_perm R xs).length_eq]; exact hj
    have hj2 : j < (radixPassesFrom 0 R xs).length := by rw [sorted]; exact hj
    rw [m8', cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    have h := data' j hj2
    simp only [sorted] at h
    exact h
  · intro i fi ci wi
    rw [m8', cellUpdate_other _ _ fi (by omega) (by omega)]
    exact fixed i fi wi
  · intro i fi li ui
    rw [m8', cellUpdate_other _ _ fi (by omega) (by omega)]
    exact fixed i fi (Or.inl (by omega))

public theorem order74UnpackBody_spec {w C k out F r j x : ℕ} {m : Mem w}
    (ctrlF : C + 14 ≤ F) (fOut : F + k ≤ out) (fits : out + 3 * k < 2 ^ w) (hr : r < k)
    (hx : x < 2 ^ w)
    (c0 : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (c7 : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (c8 : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (j + 1))))
    (c9 : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w r)))
    (c13 : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w F)))
    (rx : m (BitVec.ofNat w (F + r)) = some (.word (BitVec.ofNat w x))) :
    MemSpec (order74UnpackBody C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (r + 1))) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w F)) ∧
      m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w (x % k))) ∧
      m' (BitVec.ofNat w (out + r + k + k)) = some (.word (BitVec.ofNat w (x / k))) ∧
      m' (BitVec.ofNat w (out + k + x % k)) = some (.word (BitVec.ofNat w r)) ∧
      (∀ i, i < 2 ^ w → C + 14 ≤ i → i ≠ out + r → i ≠ out + r + k + k →
        i ≠ out + k + x % k → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      Same 0 (C + 8) m m' ∧ c ≤ 96 := by
  have hm : x % k < k := Nat.mod_lt _ (by omega)
  have hd : x / k < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hx
  unfold order74UnpackBody
  mstep order74AddCells_spec c13 c9
  mstep derefWordCell_spec (p := F + r) (by cell_read) (by cell_read)
  mstep order74DivCells_spec (by cell_read) (by cell_read)
  mstep order74RemCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := out + r) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := out + r + k + k) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := out + k + x % k) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    ?_, ?_, by omega⟩
  · intro i fi ci h1 h2 h3
    cell_read
  · intro i fi li ui
    cell_read

public theorem order74Unpack_spec {w C k out F : ℕ} {v : ℕ → ℕ} {m : Mem w}
    (ctrlF : C + 14 ≤ F) (fOut : F + k ≤ out) (fits : out + 3 * k < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (FCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w F)))
    (vals : ∀ r, r < k → m (BitVec.ofNat w (F + r)) = some (.word (BitVec.ofNat w (v r))))
    (vfit : ∀ r, r < k → v r < 2 ^ w)
    (inj : ∀ r r', r < k → r' < k → v r % k = v r' % k → r = r') :
    MemSpec (order74Unpack C) m fun c m' ↦
      (∀ r, r < k →
        m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w (v r % k))) ∧
        m' (BitVec.ofNat w (out + k + v r % k)) = some (.word (BitVec.ofNat w r)) ∧
        m' (BitVec.ofNat w (out + 2 * k + r)) = some (.word (BitVec.ofNat w (v r / k)))) ∧
      Keeps (C + 14) out (out + 3 * k) m m' ∧ Same 0 (C + 8) m m' ∧ c ≤ 100 * k + 14 := by
  unfold order74Unpack
  mstep copyWordCell_spec kCell
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  refine MemSpec.mono (MemSpec.countdown_const (c := 96)
    (fun j m' ↦ j ≤ k ∧ m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (k - j))) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w F)) ∧
      (∀ r, r < k - j →
        m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w (v r % k))) ∧
        m' (BitVec.ofNat w (out + k + v r % k)) = some (.word (BitVec.ofNat w r)) ∧
        m' (BitVec.ofNat w (out + 2 * k + r)) = some (.word (BitVec.ofNat w (v r / k)))) ∧
      Keeps (C + 14) out (out + 3 * k) m m' ∧ Same 0 (C + 8) m m') (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hcur, h13, done, f, same⟩
    generalize ht : k - (j + 1) = t at hcur done
    have rd (i : ℕ) (hi : i < C + 8) : m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
      same.read (by omega) (by omega) hi
    have rx : m₁ (BitVec.ofNat w (F + t)) = some (.word (BitVec.ofNat w (v t))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact vals t (by omega)
    refine MemSpec.mono (order74UnpackBody_spec ctrlF fOut fits (by omega) (vfit t (by omega))
      ((rd _ (by omega)).trans kCell) ((rd _ (by omega)).trans outCell) hc hcur h13 rx) ?_
    rintro c m₂ ⟨d8, d9, d13, dO, dL, dI, frame, s2, cost⟩
    have kpos : 0 < k := by omega
    refine ⟨⟨by omega, d8, by rwa [show k - j = t + 1 by omega], d13, ?_, ?_, same.trans s2⟩,
      cost⟩
    · intro u hu
      have hmu : v u % k < k := Nat.mod_lt _ kpos
      have hmt : v t % k < k := Nat.mod_lt _ kpos
      by_cases hut : u = t
      · subst hut
        exact ⟨dO, dI, by rw [show out + 2 * k + u = out + u + k + k by omega]; exact dL⟩
      · have ne : v u % k ≠ v t % k := fun e ↦ hut (inj u t (by omega) (by omega) e)
        obtain ⟨o1, o2, o3⟩ := done u (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [frame _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact o1
        · rw [frame _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact o2
        · rw [frame _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact o3
    · have hmt : v t % k < k := Nat.mod_lt _ kpos
      exact f.trans fun i fi ci wi ↦ frame i fi ci (by omega) (by omega) (by omega)
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self], by cell_read,
      fun r hr ↦ by omega, ?_, ?_⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, -, done, f, same⟩, cost⟩
    exact ⟨fun r hr ↦ done r (by omega), f, same, by omega⟩

public theorem order74Sort_spec {w C k s A B R a b out : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (ctrlA : C + 14 ≤ A) (ctrlB : C + 14 ≤ B) (hiBelow : A + k + 1 ≤ a)
    (loBelow : B + k + 1 ≤ a) (bufs : a + k + 3 ≤ b) (outAbove : b + k + 2 ≤ out)
    (fits : out + 3 * k < 2 ^ w) (digits : R ≤ w)
    (keysFit : ∀ i, i < k → (hi i * s + lo i) * k + i < 2 ^ R)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (aCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (order74SortProgram C) m fun c m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ hi i * s + lo i) k ord ∧
        (∀ r (h : r < ord.length),
          m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w ord[r])) ∧
          m' (BitVec.ofNat w (out + k + ord[r])) = some (.word (BitVec.ofNat w r)) ∧
          m' (BitVec.ofNat w (out + 2 * k + r)) =
            some (.word (BitVec.ofNat w (hi ord[r] * s + lo ord[r])))) ∧
        Same 0 (C + 8) m m' ∧
        (∀ i, i < 2 ^ w → C + 14 ≤ i → (i < a - 1 ∨ b + k + 2 ≤ i) →
          (i < out ∨ out + 3 * k ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
        c ≤ (20 * k + 23) * R + 186 * k + 41 := by
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = (List.range k).map (fun i ↦ (hi i * s + lo i) * k + i) :=
    ⟨_, rfl⟩
  have xsLen : xs.length = k := by simp [hxs]
  have pow : 2 ^ R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have xsFit : ∀ x ∈ xs, x < 2 ^ R := by
    intro x hx
    rw [hxs] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact keysFit i (List.mem_range.mp hi)
  have xsNodup : xs.Nodup := by
    rw [hxs]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    have := congrArg (· % k) e
    rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hj)] at this
  obtain ⟨perm, sorted⟩ := radixSortPositions_correct R xsFit xsNodup
  obtain ⟨S, hS⟩ : ∃ S, S = radixSortPositions R xs := ⟨_, rfl⟩
  rw [← hS] at perm sorted
  have SLen : S.length = k := perm.length_eq.trans xsLen
  have SNodup : S.Nodup := perm.nodup_iff.mpr xsNodup
  have mem (r : ℕ) (hr : r < k) :
      S[r]'(by omega) ∈ (List.range k).map (fun i ↦ (fun i ↦ hi i * s + lo i) i * k + i) := by
    have h := perm.mem_iff.mp (List.getElem_mem (l := S) (n := r) (by omega))
    subst hxs
    exact h
  unfold order74SortProgram
  refine MemSpec.bind (order74Pack_spec (hi := hi) (lo := lo) ctrlA ctrlB (by omega) (by omega)
    (by omega) kCell sCell ACell BCell aCell hiVals loVals) ?_
  rintro c₁ m₁ ⟨packed, f₁, same₁, cost₁⟩
  have rd₁ (i : ℕ) (hi : i < C + 8) : m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    same₁.read (by omega) (by omega) hi
  have data : PositionWords a xs m₁ := by
    intro j hj
    have hjk : j < k := by omega
    subst hxs
    simpa using packed j hjk
  refine MemSpec.bind (order74Radix_spec (xs := xs) xsLen (by omega) bufs (by omega) digits
    (fun x hx ↦ lt_of_lt_of_le (xsFit x hx) pow) ((rd₁ _ (by omega)).trans kCell)
    ((rd₁ _ (by omega)).trans RCell) ((rd₁ _ (by omega)).trans aCell)
    ((rd₁ _ (by omega)).trans bCell) data) ?_
  rintro c₂ m₂ ⟨c13, sortedData, f₂, same₂, cost₂⟩
  rw [← hS] at sortedData
  generalize hF : (if R % 2 = 0 then a else b) = F at c13 sortedData
  have hFa : a ≤ F := by subst hF; split <;> omega
  have hFb : F ≤ b := by subst hF; split <;> omega
  have rd₂ (i : ℕ) (hi : i < C + 8) : m₂ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    (same₂.read (by omega) (by omega) (by omega)).trans (rd₁ i hi)
  refine MemSpec.mono (order74Unpack_spec (v := fun r ↦ S.getD r 0) (F := F) (by omega)
    (by omega) fits ((rd₂ _ (by omega)).trans kCell) ((rd₂ _ (by omega)).trans outCell) c13
    ?_ ?_ ?_) ?_
  · intro r hr
    simp only [List.getD_eq_getElem _ _ (show r < S.length by omega)]
    exact sortedData r (by omega)
  · intro r hr
    simp only [List.getD_eq_getElem _ _ (show r < S.length by omega)]
    exact lt_of_lt_of_le (xsFit _ (perm.mem_iff.mp (List.getElem_mem _))) pow
  · intro r r' hr hr' e
    simp only [List.getD_eq_getElem _ _ (show r < S.length by omega),
      List.getD_eq_getElem _ _ (show r' < S.length by omega)] at e
    obtain ⟨-, -, e1⟩ := order74_mem_packed (mem r hr)
    obtain ⟨-, -, e2⟩ := order74_mem_packed (mem r' hr')
    have eq : S[r]'(by omega) = S[r']'(by omega) := by rw [e1, e2, e]
    exact (List.Nodup.getElem_inj_iff SNodup).mp eq
  · rintro c₃ m₃ ⟨outs, f₃, same₃, cost₃⟩
    refine ⟨S.map (· % k), order74_packed_isStableOrder (key := fun i ↦ hi i * s + lo i)
      (by rw [← hxs]; exact perm) sorted, ?_, ?_, ?_, by omega⟩
    · intro r hr
      have hrk : r < k := by simpa [SLen] using hr
      obtain ⟨o1, o2, o3⟩ := outs r hrk
      simp only [List.getD_eq_getElem _ _ (show r < S.length by omega)] at o1 o2 o3
      obtain ⟨-, dk, -⟩ := order74_mem_packed (mem r hrk)
      simp only [List.getElem_map]
      refine ⟨o1, o2, ?_⟩
      rw [o3, dk]
    · exact (same₁.trans (same₂.mono le_rfl (by omega))).trans same₃
    · intro i fi ci w1 w2
      rw [f₃.read fi ci w2, f₂.read fi ci w1, f₁.read fi ci (by omega)]

public theorem order74Sort_sortRegion {n w C k s A B R : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (hw : w = wordWidth 96 n) (ctrlA : C + 14 ≤ A) (ctrlB : C + 14 ≤ B)
    (hiBelow : A + k ≤ regionBase n .sort) (loBelow : B + k ≤ regionBase n .sort)
    (size : k ≤ n) (digits : R ≤ w)
    (keysFit : ∀ i, i < k → (hi i * s + lo i) * k + i < 2 ^ R)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (aCell : m (BitVec.ofNat w (C + 5)) =
      some (.word (BitVec.ofNat w (regionBase n .sort + 1))))
    (bCell : m (BitVec.ofNat w (C + 6)) =
      some (.word (BitVec.ofNat w (regionBase n .sort + k + 4))))
    (outCell : m (BitVec.ofNat w (C + 7)) =
      some (.word (BitVec.ofNat w (regionBase n .sort + 2 * k + 6))))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (order74SortProgram C) m fun c m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ hi i * s + lo i) k ord ∧
        (∀ r (h : r < ord.length),
          m' (BitVec.ofNat w (regionBase n .sort + 2 * k + 6 + r)) =
            some (.word (BitVec.ofNat w ord[r])) ∧
          m' (BitVec.ofNat w (regionBase n .sort + 2 * k + 6 + k + ord[r])) =
            some (.word (BitVec.ofNat w r)) ∧
          m' (BitVec.ofNat w (regionBase n .sort + 2 * k + 6 + 2 * k + r)) =
            some (.word (BitVec.ofNat w (hi ord[r] * s + lo ord[r])))) ∧
        Same 0 (C + 8) m m' ∧
        Keeps (C + 14) (regionBase n .sort) (regionBase n .sort + seg n) m m' ∧
        c ≤ 229 * (k + 1) * (R + 1) := by
  have cap : 5 * k + 6 < seg n := by
    have := quadratic_le_seg n
    nlinarith
  have fits : regionBase n .sort + (5 * k + 6) < 2 ^ w := hw ▸ regionBase_add_lt .sort cap
  refine MemSpec.mono (order74Sort_spec (a := regionBase n .sort + 1)
    (b := regionBase n .sort + k + 4) (out := regionBase n .sort + 2 * k + 6) ctrlA ctrlB
    (by omega) (by omega) (by omega) (by omega) (by omega) digits keysFit kCell sCell ACell BCell
    RCell aCell bCell outCell hiVals loVals) ?_
  rintro c m' ⟨ord, hord, outs, same, frame, cost⟩
  refine ⟨ord, hord, outs, same, ?_, ?_⟩
  · intro i fi ci wi
    exact frame i fi ci (by omega) (by omega)
  · have : (20 * k + 23) * R + 186 * k + 41 ≤ 229 * (k + 1) * (R + 1) := by
      nlinarith [Nat.zero_le (k * R)]
    omega

#print axioms IsStableOrder.unique
#print axioms IsStableOrder.length
#print axioms order74_mem_packed
#print axioms order74_packed_isStableOrder
#print axioms order74OpCells_spec
#print axioms order74AddCells_spec
#print axioms order74MulCells_spec
#print axioms order74DivCells_spec
#print axioms order74RemCells_spec
#print axioms order74PackBody_spec
#print axioms order74Pack_spec
#print axioms order74Radix_spec
#print axioms order74UnpackBody_spec
#print axioms order74Unpack_spec
#print axioms order74Sort_spec
#print axioms order74Sort_sortRegion

end BaselineAudit
