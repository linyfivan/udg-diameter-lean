module

public import Imp12ConvMathAudit
public import Imp12ConvInvRamAudit
public import Imp02CanonicalTreeAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

public theorem eqCells_spec {w : ℕ} {m : Mem w} {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w) (bLt : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .eq dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (if a = b then 1 else 0))))) := by
  refine order74OpCells_spec aCell bCell ?_ aFits bFits dstFits
  simp only [evalWordBinary, comparisonWord, Option.some.injEq, Value.word.injEq]
  by_cases h : a = b
  · subst h; simp
  · have ne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro e
      have := congrArg BitVec.toNat e
      simp [Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt] at this
      exact h this
    simp [ne, h]

@[expose] public def denseBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 2) 0 (C + 6))
  (.seq (order74OpCells .eq (C + 7) (C + 6) (C + 5))
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (subCells (C + 4) (C + 4) (C + 7))
  (.seq (copyWordCell (C + 6) (C + 5))
  (.seq (derefWordCell (C + 1) 0 (C + 8))
  (.seq (bumpCell (C + 8) (C + 3) (C + 8) 1)
  (.seq (storeWordDeref (C + 4) (C + 8) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) 1) (subConstCell C C 1))))))))))

@[expose] public def denseFromSortedProgram (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 2) (C + 1) C 2)
  (.seq (derefWordCell (C + 2) 0 (C + 5))
  (.seq (order74OpCells .sub (C + 4) C C) (whileCell C (denseBody C))))

public theorem denseCount_step (ks : ℕ → ℕ) (r : ℕ) :
    denseCount ks (r - 1) + 1 - (if ks r = ks (r - 1) then 1 else 0) = denseCount ks r := by
  cases r with
  | zero => simp [denseCount]
  | succ r =>
    simp only [Nat.add_sub_cancel, denseCount]
    split_ifs <;> omega

public theorem denseCount_le (ks : ℕ → ℕ) : ∀ r, denseCount ks r ≤ r
  | 0 => by simp [denseCount]
  | r + 1 => by
    have := denseCount_le ks r
    simp only [denseCount]
    split_ifs <;> omega

@[expose] public def DenseInv {w : ℕ} (C k out Jb : ℕ) (ord ks : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ k ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (out + (k - i)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (out + 2 * k + (k - i)))) ∧
  m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w Jb)) ∧
  m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (denseCount ks (k - i - 1)))) ∧
  m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (ks (k - i - 1)))) ∧
  (∀ r, r < k - i → m' (BitVec.ofNat w (Jb + ord r)) =
    some (.word (BitVec.ofNat w (denseCount ks r)))) ∧
  Keeps (C + 9) Jb (Jb + k) m m' ∧ Same 0 C m m'

public theorem denseFromSorted_spec {w C k out Jb : ℕ} {ord ks : ℕ → ℕ} {m : Mem w}
    (kPos : 0 < k) (ctrl : C + 9 ≤ Jb) (below : Jb + k ≤ out) (fits : out + 3 * k < 2 ^ w)
    (ordLt : ∀ r, r < k → ord r < k)
    (ordInj : ∀ r r', r < k → r' < k → ord r = ord r' → r = r')
    (ksLt : ∀ r, r < k → ks r < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (outCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w out)))
    (JCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w Jb)))
    (ordCells : ∀ r, r < k → m (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w (ord r))))
    (ksCells : ∀ r, r < k →
      m (BitVec.ofNat w (out + 2 * k + r)) = some (.word (BitVec.ofNat w (ks r)))) :
    MemSpec (denseFromSortedProgram C) m fun c m' ↦
      (∀ r, r < k → m' (BitVec.ofNat w (Jb + ord r)) =
        some (.word (BitVec.ofNat w (denseCount ks r)))) ∧
      Keeps (C + 9) Jb (Jb + k) m m' ∧ Same 0 C m m' ∧ c ≤ 75 * k + 26 := by
  unfold denseFromSortedProgram
  mstep bumpCell_spec (mult := 2) outCell kCell
  mstep derefWordCell_spec (p := out + 2 * k) (off := 0) (by cell_read)
    (by rw [Nat.add_zero, cellUpdate_other _ _ (by omega) (by omega) (by omega)]
        exact ksCells 0 kPos)
  mstep order74OpCells_spec (op := .sub) (r := BitVec.ofNat w 0) (dst := C + 4) (by cell_read)
    (by cell_read) (by simp [evalWordBinary])
  refine MemSpec.mono (MemSpec.countdown_const (c := 71)
    (DenseInv C k out Jb ord ks m) (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, ho, hk, hJ, hcnt, hprev, done, f, same⟩
    have rk : k - (i + 1) < k := by omega
    have kr := ksCells _ rk
    have or_ := ordCells _ rk
    have olt := ordLt _ rk
    have ksl := ksLt _ rk
    have rd1 : m₁ (BitVec.ofNat w (out + 2 * k + (k - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w (ks (k - (i + 1))))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inr (by omega))]; exact kr
    have rd2 : m₁ (BitVec.ofNat w (out + (k - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w (ord (k - (i + 1))))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inr (by omega))]; exact or_
    have prevLt : ks (k - (i + 1) - 1) < 2 ^ w := ksLt _ (by omega)
    have dcle := denseCount_le ks (k - (i + 1) - 1)
    unfold denseBody
    mstep derefWordCell_spec hk rd1
    mstep eqCells_spec (dst := C + 7) (a := ks (k - (i + 1))) (b := ks (k - (i + 1) - 1))
      (by cell_read) (by cell_read) ksl prevLt
    mstep addConstCell_spec (by cell_read)
    mstep subCells_spec (by cell_read) (by cell_read) (by omega) (by omega) (by omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    mstep copyWordCell_spec (by cell_read)
    mstep derefWordCell_spec (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := Jb + 1 * ord (k - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    rw [denseCount_step] at *
    refine ⟨⟨by omega, by cell_read, ?_, ?_, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show out + (k - (i + 1)) + 1 = out + (k - i) by omega]
    · cell_read [show out + 2 * k + (k - (i + 1)) + 1 = out + 2 * k + (k - i) by omega]
    · cell_read [show k - i - 1 = k - (i + 1) by omega, denseCount_step]
    · cell_read [show k - i - 1 = k - (i + 1) by omega]
    · intro r hr
      by_cases hrt : r = k - (i + 1)
      · subst hrt
        cell_read [denseCount_step]
      · have rt : r < k - (i + 1) := by omega
        have := done r rt
        have olr := ordLt r (by omega)
        have ne : ord r ≠ ord (k - (i + 1)) := fun e ↦ hrt (ordInj _ _ (by omega) rk e)
        cell_read
    · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      exact f
    · refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self, Nat.add_zero], ?_, by cell_read,
      ?_, ?_, fun r hr ↦ by omega, ?_, ?_⟩
    · cell_read [Nat.sub_self, Nat.add_zero, show 2 * k = 2 * k from rfl]
    · cell_read [Nat.sub_self, Nat.zero_sub, denseCount]
    · cell_read [Nat.sub_self, Nat.zero_sub]
    · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      exact Keeps.refl _ _ _ m
    · refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact Same.refl _ _ m
  · rintro c m' ⟨⟨-, -, -, -, -, -, -, done, f, same⟩, hc⟩
    exact ⟨fun r hr ↦ done r (by omega), f, same, by omega⟩

public theorem denseFromSorted_hJ {w C k out Jb : ℕ} {key : ℕ → ℕ} {ord : List ℕ} {m : Mem w}
    (hord : IsStableOrder key k ord)
    (kPos : 0 < k) (ctrl : C + 9 ≤ Jb) (below : Jb + k ≤ out) (fits : out + 3 * k < 2 ^ w)
    (keyLt : ∀ i, i < k → key i < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (outCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w out)))
    (JCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w Jb)))
    (ordCells : ∀ r (h : r < ord.length),
      m (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w ord[r])))
    (ksCells : ∀ r (h : r < ord.length),
      m (BitVec.ofNat w (out + 2 * k + r)) = some (.word (BitVec.ofNat w (key ord[r])))) :
    MemSpec (denseFromSortedProgram C) m fun c m' ↦
      ∃ J : ℕ → ℕ,
        (∀ i, i < k → m' (BitVec.ofNat w (Jb + i)) = some (.word (BitVec.ofNat w (J i)))) ∧
        (∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t ↦ key (ord.getD t 0)) r) ∧
        (∀ i j, i < k → j < k → (J i = J j ↔ key i = key j)) ∧
        (∀ i, i < k → J i < k) ∧
        Keeps (C + 9) Jb (Jb + k) m m' ∧ Same 0 C m m' ∧ c ≤ 75 * k + 26 := by
  have hlen := hord.length
  have nodup : ord.Nodup := hord.1.nodup_iff.mpr List.nodup_range
  have memLt : ∀ r (h : r < ord.length), ord[r] < k := fun r h ↦
    List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem h))
  have gd : ∀ r (hr : r < k), ord.getD r 0 = ord[r]'(by omega) := fun r hr ↦
    List.getD_eq_getElem _ _ _
  refine MemSpec.mono (denseFromSorted_spec (ord := fun r ↦ ord.getD r 0)
    (ks := fun t ↦ key (ord.getD t 0)) kPos ctrl below fits ?_ ?_ ?_ kCell outCell JCell ?_ ?_) ?_
  · intro r hr; rw [gd r hr]; exact memLt r (by omega)
  · intro r r' hr hr' e
    simp only [gd r hr, gd r' hr'] at e
    exact (List.Nodup.getElem_inj_iff nodup).mp e
  · intro r hr; rw [gd r hr]; exact keyLt _ (memLt r (by omega))
  · intro r hr; simp only [gd r hr]; exact ordCells r (by omega)
  · intro r hr; simp only [gd r hr]; exact ksCells r (by omega)
  · rintro c m' ⟨hit, f, same, hc⟩
    let J : ℕ → ℕ := fun i ↦ denseCount (fun t ↦ key (ord.getD t 0)) (ord.idxOf i)
    have hJ : ∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t ↦ key (ord.getD t 0)) r :=
      fun r hr ↦ by simp only [J, nodup.idxOf_getElem r hr]
    refine ⟨J, ?_, hJ, fun i j hi hj ↦ dense_eq_iff hord hJ hi hj,
      fun i hi ↦ dense_lt hord hJ hi, f, same, hc⟩
    intro i hi
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (hord.1.mem_iff.mpr (List.mem_range.mpr hi))
    have := hit r (by omega)
    simp only [gd r (by omega)] at this
    rw [this, hJ r hr]

@[expose] public def packPairsBody (D : ℕ) : Stmt :=
  .seq (derefWordCell (D + 1) 0 (D + 4))
  (.seq (storeWordDeref (D + 4) (D + 2) 0)
  (.seq (derefWordCell (D + 1) 1 (D + 4))
  (.seq (storeWordDeref (D + 4) (D + 3) 0)
  (.seq (addConstCell (D + 1) (D + 1) 2)
  (.seq (addConstCell (D + 2) (D + 2) 1)
  (.seq (addConstCell (D + 3) (D + 3) 1) (subConstCell D D 1)))))))

@[expose] public def packPairsProgram (D : ℕ) : Stmt := whileCell D (packPairsBody D)

public theorem packPairs_spec {w D k src HA LA : ℕ} {lev : ℕ → ℕ} {m : Mem w}
    (ctrl : D + 5 ≤ src) (lvl : src + 2 * k ≤ HA) (hiLo : HA + k ≤ LA) (fits : LA + k < 2 ^ w)
    (kCell : m (BitVec.ofNat w D) = some (.word (BitVec.ofNat w k)))
    (srcCell : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w src)))
    (hiCell : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w HA)))
    (loCell : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w LA)))
    (levCells : ∀ t, t < 2 * k →
      m (BitVec.ofNat w (src + t)) = some (.word (BitVec.ofNat w (lev t)))) :
    MemSpec (packPairsProgram D) m fun c m' ↦
      (∀ t, t < k →
        m' (BitVec.ofNat w (HA + t)) = some (.word (BitVec.ofNat w (lev (2 * t)))) ∧
        m' (BitVec.ofNat w (LA + t)) = some (.word (BitVec.ofNat w (lev (2 * t + 1))))) ∧
      Keeps (D + 5) HA (LA + k) m m' ∧ Same 0 D m m' ∧ c ≤ 56 * k + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 52)
    (fun i m' ↦ i ≤ k ∧ m' (BitVec.ofNat w D) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w (src + 2 * (k - i)))) ∧
      m' (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w (HA + (k - i)))) ∧
      m' (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w (LA + (k - i)))) ∧
      (∀ t, t < k - i →
        m' (BitVec.ofNat w (HA + t)) = some (.word (BitVec.ofNat w (lev (2 * t)))) ∧
        m' (BitVec.ofNat w (LA + t)) = some (.word (BitVec.ofNat w (lev (2 * t + 1))))) ∧
      Keeps (D + 5) HA (LA + k) m m' ∧ Same 0 D m m') (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hh, hl, done, f, same⟩
    have rd0 : m₁ (BitVec.ofNat w (src + 2 * (k - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w (lev (2 * (k - (i + 1)))))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      exact levCells _ (by omega)
    have rd1 : m₁ (BitVec.ofNat w (src + 2 * (k - (i + 1)) + 1)) =
        some (.word (BitVec.ofNat w (lev (2 * (k - (i + 1)) + 1)))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega)), Nat.add_assoc]
      exact levCells _ (by omega)
    unfold packPairsBody
    mstep derefWordCell_spec hs rd0
    mstep storeWordDeref_spec (p := HA + (k - (i + 1))) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := src + 2 * (k - (i + 1))) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := LA + (k - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show src + 2 * (k - (i + 1)) + 2 = src + 2 * (k - i) by omega]
    · cell_read [show HA + (k - (i + 1)) + 1 = HA + (k - i) by omega]
    · cell_read [show LA + (k - (i + 1)) + 1 = LA + (k - i) by omega]
    · intro t ht
      by_cases htk : t = k - (i + 1)
      · subst htk
        exact ⟨by cell_read, by cell_read⟩
      · obtain ⟨d1, d2⟩ := done t (by omega)
        exact ⟨by cell_read, by cell_read⟩
    · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      exact f
    · refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same
  · exact ⟨le_rfl, kCell, by simpa using srcCell, by simpa using hiCell, by simpa using loCell,
      fun t ht ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, done, f, same⟩, hc⟩
    exact ⟨fun t ht ↦ done t (by omega), f, same, by omega⟩

public theorem order74Sort_keeps {w D a b k out : ℕ} {m m' : Mem w}
    (h : ∀ i, i < 2 ^ w → D + 14 ≤ i → (i < a - 1 ∨ b + k + 2 ≤ i) →
      (i < out ∨ out + 3 * k ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i))
    (hab : a ≤ b) (hb : b + k + 2 ≤ out) : Keeps (D + 14) (a - 1) (out + 3 * k) m m' :=
  fun i fi ci wi ↦ h i fi ci (by omega) (by omega)

public theorem pairKey_fits {s k R x y t : ℕ} (hx : x < s) (hy : y < s) (ht : t < k)
    (room : s * s * k ≤ 2 ^ R) : (x * s + y) * k + t < 2 ^ R := by
  have h1 : x * s + y + 1 ≤ s * s := by nlinarith
  have h2 : (x * s + y + 1) * k ≤ s * s * k := Nat.mul_le_mul_right _ h1
  have h3 : (x * s + y) * k + t < (x * s + y + 1) * k := by rw [Nat.succ_mul]; omega
  omega

@[expose] public def levelPackPhase (C : ℕ) : Stmt :=
  .seq (halveCell (C + 1) (C + 1))
  (.seq (copyWordCell (C + 1) (C + 10))
  (.seq (copyWordCell (C + 2) (C + 11))
  (.seq (copyWordCell (C + 5) (C + 12))
  (.seq (copyWordCell (C + 6) (C + 13)) (packPairsProgram (C + 10))))))

@[expose] public def levelSortPhase (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 1) (C + 10))
  (.seq (copyWordCell (C + 3) (C + 11))
  (.seq (copyWordCell (C + 5) (C + 12))
  (.seq (copyWordCell (C + 6) (C + 13))
  (.seq (copyWordCell (C + 4) (C + 14))
  (.seq (copyWordCell (C + 7) (C + 15))
  (.seq (copyWordCell (C + 8) (C + 16))
  (.seq (copyWordCell (C + 9) (C + 17)) (order74SortProgram (C + 10)))))))))

@[expose] public def levelDensePhase (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 1) (C + 10))
  (.seq (copyWordCell (C + 9) (C + 11))
  (.seq (bumpCell (C + 13) (C + 2) (C + 1) 2)
  (.seq (denseFromSortedProgram (C + 10)) (bumpCell (C + 2) (C + 2) (C + 1) 2))))

@[expose] public def levelStepProgram (C : ℕ) : Stmt :=
  .seq (levelPackPhase C) (.seq (levelSortPhase C) (levelDensePhase C))

public theorem levelPack_spec {w C k Lc HA LA : ℕ} {lev : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 24 ≤ Lc) (lvl : Lc + 3 * k ≤ HA) (hiLo : HA + k ≤ LA)
    (fits : LA + k < 2 ^ w)
    (sizeCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (2 * k))))
    (baseCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w Lc)))
    (HACell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w LA)))
    (levCells : ∀ t, t < 2 * k →
      m (BitVec.ofNat w (Lc + t)) = some (.word (BitVec.ofNat w (lev t)))) :
    MemSpec (levelPackPhase C) m fun c m' ↦
      (∀ t, t < k →
        m' (BitVec.ofNat w (HA + t)) = some (.word (BitVec.ofNat w (lev (2 * t)))) ∧
        m' (BitVec.ofNat w (LA + t)) = some (.word (BitVec.ofNat w (lev (2 * t + 1))))) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w k)) ∧
      Same (C + 2) (C + 10) m m' ∧ Same 0 (C + 1) m m' ∧ Keeps (C + 24) HA (LA + k) m m' ∧
      c ≤ 56 * k + 25 := by
  have hk2 : 2 * k / 2 = k := by omega
  unfold levelPackPhase
  mstep halveCell_spec sizeCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (packPairs_spec (D := C + 10) (lev := lev) (src := Lc) (HA := HA) (LA := LA)
    (k := k) (by omega) (by omega) hiLo fits (by cell_read [hk2]) (by cell_read)
    (by cell_read) (by cell_read) (fun t ht ↦ by have := levCells t ht; cell_read)) ?_
  rintro c₁ m₁ ⟨hl, f₁, same₁, cost₁⟩
  refine ⟨hl, ?_, ?_, ?_, ?_, by omega⟩
  · rw [same₁.read (i := C + 1) (by omega) (by omega) (by omega)]; cell_read [hk2]
  · refine Same.trans ?_ (same₁.mono (by omega) (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inl (by omega))
    exact Same.refl _ _ m
  · refine Same.trans ?_ (same₁.mono (by omega) (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    exact Same.refl _ _ m
  · refine Keeps.trans ?_ (f₁.mono (by omega) le_rfl le_rfl)
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    exact Keeps.refl _ _ _ m

public theorem levelSort_spec {w C k s R HA LA a b out : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 24 ≤ HA) (hiLo : HA + k + 1 ≤ LA)
    (loA : LA + k + 1 ≤ a) (bufs : a + k + 3 ≤ b) (outAbove : b + k + 2 ≤ out)
    (fits : out + 3 * k < 2 ^ w) (digits : R ≤ w)
    (keysFit : ∀ i, i < k → (hi i * s + lo i) * k + i < 2 ^ R)
    (kCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w s)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (HACell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w LA)))
    (aCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (HA + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (LA + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (levelSortPhase C) m fun c m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ hi i * s + lo i) k ord ∧
        (∀ r (h : r < ord.length),
          m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w ord[r])) ∧
          m' (BitVec.ofNat w (out + 2 * k + r)) =
            some (.word (BitVec.ofNat w (hi ord[r] * s + lo ord[r])))) ∧
        Same 0 (C + 10) m m' ∧ Keeps (C + 24) HA (out + 3 * k) m m' ∧
        c ≤ (20 * k + 23) * R + 186 * k + 73 := by
  unfold levelSortPhase
  mstep copyWordCell_spec kCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (order74Sort_spec (C := C + 10) (k := k) (s := s) (A := HA) (B := LA)
    (R := R) (a := a) (b := b) (out := out) (hi := hi) (lo := lo) (by omega) (by omega)
    (by omega) (by omega) bufs outAbove fits digits keysFit
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (fun i hi ↦ by have := hiVals i hi; cell_read)
    (fun i hi ↦ by have := loVals i hi; cell_read)) ?_
  rintro c₃ m₃ ⟨ord, hord, outs, sameS, frameS, costS⟩
  refine ⟨ord, hord, fun r hr ↦ ⟨(outs r hr).1, (outs r hr).2.2⟩, ?_, ?_, by omega⟩
  · refine Same.trans ?_ (sameS.mono (by omega) (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    exact Same.refl _ _ m
  · refine Keeps.trans ?_ ((order74Sort_keeps frameS (by omega) outAbove).mono (by omega)
      (by omega) le_rfl)
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    exact Keeps.refl _ _ _ m

public theorem levelDense_spec {w C k Lc out : ℕ} {key : ℕ → ℕ} {ord : List ℕ} {m : Mem w}
    (hord : IsStableOrder key k ord) (kPos : 0 < k)
    (ctrl : C + 24 ≤ Lc) (lvl : Lc + 3 * k ≤ out) (fits : out + 3 * k < 2 ^ w)
    (keyLt : ∀ i, i < k → key i < 2 ^ w)
    (kCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w k)))
    (baseCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w Lc)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (ordCells : ∀ r (h : r < ord.length),
      m (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w ord[r])))
    (ksCells : ∀ r (h : r < ord.length),
      m (BitVec.ofNat w (out + 2 * k + r)) = some (.word (BitVec.ofNat w (key ord[r])))) :
    MemSpec (levelDensePhase C) m fun c m' ↦
      ∃ J : ℕ → ℕ,
        (∀ t, t < k → m' (BitVec.ofNat w (Lc + 2 * k + t)) = some (.word (BitVec.ofNat w (J t)))) ∧
        (∀ i j, i < k → j < k → (J i = J j ↔ key i = key j)) ∧
        (∀ t, t < k → J t < k) ∧
        m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w k)) ∧
        m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (Lc + 2 * k))) ∧
        Same 0 (C + 2) m m' ∧ Same (C + 3) (C + 10) m m' ∧
        Keeps (C + 24) (Lc + 2 * k) (Lc + 3 * k) m m' ∧ c ≤ 75 * k + 52 := by
  have hlen := hord.length
  unfold levelDensePhase
  mstep copyWordCell_spec kCell
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 2) (by cell_read) (by cell_read)
  refine MemSpec.bind (denseFromSorted_hJ (C := C + 10) (Jb := Lc + 2 * k) (out := out)
    (key := key) hord kPos (by omega) (by omega) fits keyLt
    (by cell_read) (by cell_read) (by cell_read)
    (fun r hr ↦ by have := ordCells r hr; cell_read)
    (fun r hr ↦ by have := ksCells r hr; cell_read)) ?_
  rintro c₄ m₄ ⟨J, hJcells, -, hJsep, hJlt, f₄, same₄, cost₄⟩
  have h1 : m₄ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w k)) := by
    rw [same₄.read (i := C + 1) (by omega) (by omega) (by omega)]; cell_read
  have h2 : m₄ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w Lc)) := by
    rw [same₄.read (i := C + 2) (by omega) (by omega) (by omega)]; cell_read
  mlast bumpCell_spec (mult := 2) h2 h1
  refine ⟨J, fun t ht ↦ ?_, hJsep, hJlt, by cell_read, by cell_read, ?_, ?_, ?_, by omega⟩
  · have := hJcells t ht
    cell_read
  · refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.trans ?_ (same₄.mono (by omega) (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    exact Same.refl _ _ m
  · refine Same.update ?_ (by omega) (Or.inl (by omega))
    refine Same.trans ?_ (same₄.mono (by omega) (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    exact Same.refl _ _ m
  · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.trans ?_ (f₄.mono (by omega) le_rfl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    exact Keeps.refl _ _ _ m

public theorem levelStep_spec {w C k Lc s R HA LA a b out : ℕ} {lev : ℕ → ℕ} {m : Mem w}
    (kPos : 0 < k) (ctrl : C + 24 ≤ Lc) (lvl : Lc + 3 * k ≤ HA) (hiLo : HA + k + 1 ≤ LA)
    (loA : LA + k + 1 ≤ a) (bufs : a + k + 3 ≤ b) (outAbove : b + k + 2 ≤ out)
    (fits : out + 3 * k < 2 ^ w) (digits : R ≤ w)
    (levLt : ∀ t, t < 2 * k → lev t < s) (keyRoom : s * s * k ≤ 2 ^ R)
    (sizeCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (2 * k))))
    (baseCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w Lc)))
    (sCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w s)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (HACell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w LA)))
    (aCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (levCells : ∀ t, t < 2 * k →
      m (BitVec.ofNat w (Lc + t)) = some (.word (BitVec.ofNat w (lev t)))) :
    MemSpec (levelStepProgram C) m fun c m' ↦
      ∃ J : ℕ → ℕ,
        (∀ t, t < k → m' (BitVec.ofNat w (Lc + 2 * k + t)) = some (.word (BitVec.ofNat w (J t)))) ∧
        (∀ t t', t < k → t' < k →
          (J t = J t' ↔ lev (2 * t) * s + lev (2 * t + 1) = lev (2 * t') * s + lev (2 * t' + 1))) ∧
        (∀ t, t < k → J t < k) ∧
        m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w k)) ∧
        m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (Lc + 2 * k))) ∧
        Same 0 (C + 1) m m' ∧ Same (C + 3) (C + 10) m m' ∧
        Keeps (C + 24) (Lc + 2 * k) (out + 3 * k) m m' ∧
        c ≤ (20 * k + 23) * R + 317 * k + 150 := by
  have pow : 2 ^ R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  unfold levelStepProgram
  refine MemSpec.bind (levelPack_spec (lev := lev) ctrl lvl (by omega) (by omega)
    sizeCell baseCell HACell LACell levCells) ?_
  rintro c₁ m₁ ⟨hl, e1, sA, s0A, kA, cA⟩
  have rdA : ∀ i, C + 2 ≤ i → i < C + 10 → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i h1 h2 ↦ sA.read (by omega) h1 h2
  refine MemSpec.bind (levelSort_spec (hi := fun t ↦ lev (2 * t)) (lo := fun t ↦ lev (2 * t + 1))
    (s := s) (R := R) (by omega) hiLo loA bufs outAbove fits digits
    (fun i hi ↦ pairKey_fits (levLt _ (by omega)) (levLt _ (by omega)) hi keyRoom) e1
    ((rdA _ (by omega) (by omega)).trans sCell) ((rdA _ (by omega) (by omega)).trans RCell)
    ((rdA _ (by omega) (by omega)).trans HACell) ((rdA _ (by omega) (by omega)).trans LACell)
    ((rdA _ (by omega) (by omega)).trans aCell) ((rdA _ (by omega) (by omega)).trans bCell)
    ((rdA _ (by omega) (by omega)).trans outCell) (fun i hi ↦ (hl i hi).1)
    (fun i hi ↦ (hl i hi).2)) ?_
  rintro c₂ m₂ ⟨ord, hord, outs, sB, kB, cB⟩
  have rdB : ∀ i, i < C + 10 → m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) :=
    fun i h ↦ sB.read (by omega) (by omega) h
  refine MemSpec.mono (levelDense_spec (key := fun i ↦ lev (2 * i) * s + lev (2 * i + 1)) hord kPos
    ctrl (by omega) fits
    (fun i hi ↦ by
      have := pairKey_fits (k := 1) (t := 0) (levLt (2 * i) (by omega))
        (levLt (2 * i + 1) (by omega)) (by omega) (le_trans (Nat.mul_le_mul_left _ kPos) keyRoom)
      simp only [Nat.mul_one, Nat.add_zero] at this
      omega)
    ((rdB _ (by omega)).trans e1)
    ((rdB _ (by omega)).trans ((rdA _ (by omega) (by omega)).trans baseCell))
    ((rdB _ (by omega)).trans ((rdA _ (by omega) (by omega)).trans outCell))
    (fun r hr ↦ (outs r hr).1) (fun r hr ↦ (outs r hr).2)) ?_
  rintro c₃ m₃ ⟨J, hJcells, hJsep, hJlt, f1, f2, sC, sC', kC, cC⟩
  refine ⟨J, hJcells, hJsep, hJlt, f1, f2, ?_, ?_, ?_, ?_⟩
  · exact s0A.trans ((sB.mono (by omega) (by omega)).trans (sC.mono (by omega) (by omega)))
  · exact (sA.mono (by omega) (by omega)).trans ((sB.mono (by omega) (by omega)).trans sC')
  · exact (kA.mono le_rfl (by omega) (by omega)).trans
      ((kB.mono le_rfl (by omega) le_rfl).trans (kC.mono le_rfl le_rfl (by omega)))
  · clear * - cA cB cC
    generalize (20 * k + 23) * R = X at cB ⊢
    omega

public theorem levelStep_canonical {q H h s : ℕ} {vs : Fin (q + 1) → ℕ → Bool} {lev J : ℕ → ℕ}
    (hH : h < H) (hI : CanonicalAt vs H h (fun j o ↦ lev (j.val * 2 ^ (H - h) + o)))
    (levLt : ∀ t, t < (q + 1) * 2 ^ (H - h) → lev t < s)
    (hJ : ∀ t t', t < (q + 1) * 2 ^ (H - (h + 1)) → t' < (q + 1) * 2 ^ (H - (h + 1)) →
      (J t = J t' ↔ lev (2 * t) * s + lev (2 * t + 1) = lev (2 * t') * s + lev (2 * t' + 1))) :
    CanonicalAt vs H (h + 1) (fun j o ↦ J (j.val * 2 ^ (H - (h + 1)) + o)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ (H - (h + 1)) := ⟨_, rfl⟩
  have hpow : 2 ^ (H - h) = 2 * B := by rw [hB, ← pow_succ']; congr 1; omega
  have key : ∀ t, pairKey (fun a o ↦ lev (a * 2 ^ (H - h) + o)) B s t =
      lev (2 * t) * s + lev (2 * t + 1) := by
    intro t
    simp only [pairKey]
    have e := Nat.div_add_mod t B
    have e2 : t / B * 2 ^ (H - h) = 2 * (B * (t / B)) := by rw [hpow]; ring
    rw [show t / B * 2 ^ (H - h) + 2 * (t % B) = 2 * t by omega,
      show t / B * 2 ^ (H - h) + (2 * (t % B) + 1) = 2 * t + 1 by omega]
  refine canonicalAt_succ hH hI ?_
  intro j j' o o' ho ho'
  rw [← hB] at ho ho' ⊢
  refine pairIds_sep (Q := q + 1) (B := B) (s := s)
    (I := fun a o ↦ lev (a * 2 ^ (H - h) + o)) (J := J) ?_ ?_ j.isLt j'.isLt ho ho'
  · intro a ha o ho
    apply levLt
    have : (a + 1) * 2 ^ (H - h) ≤ (q + 1) * 2 ^ (H - h) := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  · intro i i' hi hi'
    rw [key, key]
    exact hJ i i' (by rw [hB] at hi; exact hi) (by rw [hB] at hi'; exact hi')

public theorem leaf_canonical (T : ℕ → Bool) (M q H : ℕ) :
    CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H 0
      (fun j o ↦ (tableVec T M q ((j.val * 2 ^ (H - 0) + o) / 2 ^ H)
        ((j.val * 2 ^ (H - 0) + o) % 2 ^ H)).toNat) := by
  intro j j' o o' ho ho'
  simp only [Nat.sub_zero] at ho ho' ⊢
  rw [pack_div ho, pack_mod ho, pack_div ho', pack_mod ho']
  exact canonicalAt_zero (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H j j' o o'
    (by simpa using ho) (by simpa using ho')

@[expose] public def leafBody (E : ℕ) : Stmt :=
  .seq (order74OpCells .add (E + 9) (E + 4) (E + 8))
  (.seq (derefWordCell (E + 9) 0 (E + 10))
  (.seq (order74OpCells .div (E + 9) (E + 8) (E + 5))
  (.seq (order74OpCells .rem (E + 11) (E + 8) (E + 5))
  (.seq (order74OpCells .mul (E + 9) (E + 9) (E + 6))
  (.seq (order74OpCells .add (E + 9) (E + 9) (E + 11))
  (.seq (order74OpCells .add (E + 9) (E + 7) (E + 9))
  (.seq (storeWordDeref (E + 10) (E + 9) 0)
  (.seq (addConstCell (E + 8) (E + 8) 1) (subConstCell (E + 3) (E + 3) 1)))))))))

@[expose] public def leafProgram (E : ℕ) : Stmt :=
  .seq (fillProgram E)
  (.seq (order74OpCells .sub (E + 8) (E + 3) (E + 3)) (whileCell (E + 3) (leafBody E)))

@[expose] public def leafPart (T : ℕ → Bool) (M P done x : ℕ) : ℕ :=
  if x % P < M ∧ x / P * M + x % P < done then (T (x / P * M + x % P)).toNat else 0

public theorem leafPart_zero (T : ℕ → Bool) (M P x : ℕ) : leafPart T M P 0 x = 0 := by
  simp [leafPart]

public theorem leafPart_succ {T : ℕ → Bool} {M P t x : ℕ} (hMP : M ≤ P) (hM : 0 < M) :
    leafPart T M P (t + 1) x =
      if x = t / M * P + t % M then (T t).toNat else leafPart T M P t x := by
  have tm : t % M < M := Nat.mod_lt _ hM
  by_cases hx : x = t / M * P + t % M
  · subst hx
    simp only [leafPart, pack_div (show t % M < P by omega), pack_mod (show t % M < P by omega),
      pack_div_mod, ↓reduceIte]
    simp [tm]
  · simp only [hx, ↓reduceIte, leafPart]
    have key : x % P < M → x / P * M + x % P ≠ t := by
      intro h e
      apply hx
      have d : t / M = x / P := by rw [← e, pack_div h]
      have r : t % M = x % P := by rw [← e, pack_mod h]
      rw [d, r, pack_div_mod]
    by_cases h : x % P < M
    · have := key h
      by_cases h2 : x / P * M + x % P < t
      · simp [h, h2, show x / P * M + x % P < t + 1 by omega]
      · simp [h, h2, show ¬ x / P * M + x % P < t + 1 by omega]
    · simp [h]

public theorem leafPart_full (T : ℕ → Bool) (M P q x : ℕ) :
    leafPart T M P (q * M) x = (tableVec T M q (x / P) (x % P)).toNat := by
  unfold leafPart tableVec
  by_cases h : x % P < M
  · have iff : x / P * M + x % P < q * M ↔ x / P < q := by
      constructor
      · intro hl
        by_contra hq
        have : q * M ≤ x / P * M := Nat.mul_le_mul_right _ (by omega)
        omega
      · intro hq
        have : (x / P + 1) * M ≤ q * M := Nat.mul_le_mul_right _ hq
        rw [Nat.succ_mul] at this
        omega
    by_cases hq : x / P < q
    · simp [h, hq, iff.mpr hq]
    · simp [h, hq, show ¬ (x / P * M + x % P < q * M) from fun e ↦ hq (iff.mp e)]
  · simp [h]

public theorem leaf_spec {w E Tb L0 M P q : ℕ} {T : ℕ → Bool} {m : Mem w}
    (ctrl : E + 12 ≤ Tb) (tab : Tb + q * M ≤ L0) (fits : L0 + (q + 1) * P < 2 ^ w)
    (rows : M ≤ P)
    (c0 : m (BitVec.ofNat w E) = some (.word (BitVec.ofNat w ((q + 1) * P))))
    (c1 : m (BitVec.ofNat w (E + 1)) = some (.word (BitVec.ofNat w L0)))
    (c2 : m (BitVec.ofNat w (E + 2)) = some (.word (BitVec.ofNat w 0)))
    (c3 : m (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w (q * M))))
    (c4 : m (BitVec.ofNat w (E + 4)) = some (.word (BitVec.ofNat w Tb)))
    (c5 : m (BitVec.ofNat w (E + 5)) = some (.word (BitVec.ofNat w M)))
    (c6 : m (BitVec.ofNat w (E + 6)) = some (.word (BitVec.ofNat w P)))
    (c7 : m (BitVec.ofNat w (E + 7)) = some (.word (BitVec.ofNat w L0)))
    (tabCells : ∀ t, t < q * M →
      m (BitVec.ofNat w (Tb + t)) = some (.word (BitVec.ofNat w (T t).toNat))) :
    MemSpec (leafProgram E) m fun c m' ↦
      (∀ x, x < (q + 1) * P → m' (BitVec.ofNat w (L0 + x)) =
        some (.word (BitVec.ofNat w (tableVec T M q (x / P) (x % P)).toNat))) ∧
      Keeps (E + 12) L0 (L0 + (q + 1) * P) m m' ∧ Same 0 E m m' ∧
      c ≤ 23 * ((q + 1) * P) + 72 * (q * M) + 13 := by
  have PQ : P ≤ (q + 1) * P := Nat.le_mul_of_pos_left _ (by omega)
  unfold leafProgram
  refine MemSpec.bind (fillProgram_spec (C := E) (P := L0) (n := (q + 1) * P) (z := 0)
    (by omega) fits c0 c1 c2) ?_
  rintro c₁ m₁ ⟨zero, f₁, same₁, cost₁⟩
  have rd : ∀ i, E + 3 ≤ i → i < L0 → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i h1 h2 ↦ f₁.read (by omega) h1 (Or.inl h2)
  have d3 := (rd _ (by omega) (by omega)).trans c3
  have d4 := (rd _ (by omega) (by omega)).trans c4
  have d5 := (rd _ (by omega) (by omega)).trans c5
  have d6 := (rd _ (by omega) (by omega)).trans c6
  have d7 := (rd _ (by omega) (by omega)).trans c7
  have dT : ∀ t, t < q * M →
      m₁ (BitVec.ofNat w (Tb + t)) = some (.word (BitVec.ofNat w (T t).toNat)) :=
    fun t ht ↦ (rd _ (by omega) (by omega)).trans (tabCells t ht)
  clear rd
  mstep order74OpCells_spec (op := .sub) (r := BitVec.ofNat w 0) (dst := E + 8) d3 d3
    (by simp [evalWordBinary])
  refine MemSpec.mono (MemSpec.countdown_const (c := 68)
    (fun i m' ↦ i ≤ q * M ∧
      m' (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (E + 8)) = some (.word (BitVec.ofNat w (q * M - i))) ∧
      Same (E + 4) (E + 8) m₁ m' ∧
      (∀ x, x < (q + 1) * P → m' (BitVec.ofNat w (L0 + x)) =
        some (.word (BitVec.ofNat w (leafPart T M P (q * M - i) x)))) ∧
      Keeps (E + 12) L0 (L0 + (q + 1) * P) m₁ m' ∧ Same 0 E m₁ m')
    (by omega) ?_ ?_ (N := q * M) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₂ ⟨hi, hc, ht, sm, cells, f, same⟩
    have Mpos : 0 < M := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hi
    obtain ⟨t, ht'⟩ : ∃ t, t = q * M - (i + 1) := ⟨_, rfl⟩
    rw [← ht'] at ht
    have tlt : t < q * M := by omega
    have tdiv : t / M < q := (Nat.div_lt_iff_lt_mul Mpos).mpr tlt
    have tmod : t % M < M := Nat.mod_lt _ Mpos
    have slot : t / M * P + t % M < q * P := by
      have : (t / M + 1) * P ≤ q * P := Nat.mul_le_mul_right _ tdiv
      rw [Nat.succ_mul] at this
      omega
    have qP : q * P ≤ (q + 1) * P := Nat.mul_le_mul_right _ (by omega)
    have tdle : t / M ≤ t := Nat.div_le_self _ _
    have rd : ∀ i, E + 4 ≤ i → i < E + 8 → m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) :=
      fun i h1 h2 ↦ sm.read (by omega) h1 h2
    have g4 := (rd _ (by omega) (by omega)).trans d4
    have g5 := (rd _ (by omega) (by omega)).trans d5
    have g6 := (rd _ (by omega) (by omega)).trans d6
    have g7 := (rd _ (by omega) (by omega)).trans d7
    have gT : m₂ (BitVec.ofNat w (Tb + t + 0)) = some (.word (BitVec.ofNat w (T t).toNat)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact dT t tlt
    clear rd
    unfold leafBody
    mstep order74AddCells_spec g4 ht
    mstep derefWordCell_spec (by cell_read) (by cell_read)
    mstep order74DivCells_spec (a := t) (b := M) (by cell_read) (by cell_read)
    mstep order74RemCells_spec (a := t) (b := M) (by cell_read) (by cell_read)
    mstep order74MulCells_spec (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := L0 + (t / M * P + t % M)) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show t + 1 = q * M - i by omega]
    · refine Same.update ?_ (by omega) (Or.inl (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact sm
    · intro x hx
      have e : q * M - i = t + 1 := by omega
      rw [e, leafPart_succ rows Mpos]
      by_cases hxe : x = t / M * P + t % M
      · subst hxe
        simp only [↓reduceIte]
        cell_read
      · simp only [hxe, ↓reduceIte]
        have := cells x hx
        rw [← ht'] at this
        cell_read
    · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      exact f
    · refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self], ?_, ?_, ?_, ?_⟩
    · refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact Same.refl _ _ _
    · intro x hx
      rw [Nat.sub_self, leafPart_zero]
      have := zero x hx
      cell_read
    · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
      exact Keeps.refl _ _ _ _
    · refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact Same.refl _ _ _
  · rintro c m' ⟨⟨-, -, -, -, cells, f, same⟩, hc⟩
    refine ⟨fun x hx ↦ ?_, (f₁.mono (by omega) le_rfl le_rfl).trans f,
      ?_, ?_⟩
    · have := cells x hx
      rw [Nat.sub_zero, leafPart_full] at this
      exact this
    · exact (same₁.mono le_rfl le_rfl).trans same
    · omega

@[expose] public def levelBase (L0 Q H : ℕ) : ℕ → ℕ
  | 0 => L0
  | h + 1 => levelBase L0 Q H h + Q * 2 ^ (H - h)

public theorem levelBase_end {L0 Q H : ℕ} (h : ℕ) (hh : h ≤ H) :
    levelBase L0 Q H h + 2 * (Q * 2 ^ (H - h)) ≤ L0 + 2 * (Q * 2 ^ H) := by
  induction h with
  | zero => simp [levelBase]
  | succ h ih =>
    have ih := ih (by omega)
    have e : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by rw [← pow_succ']; congr 1; omega
    simp only [levelBase]
    rw [e] at ih ⊢
    linarith

public theorem levelBase_mono {L0 Q H : ℕ} : ∀ h h', h' < h →
    levelBase L0 Q H h' + Q * 2 ^ (H - h') ≤ levelBase L0 Q H h
  | 0, _, hh => absurd hh (Nat.not_lt_zero _)
  | h + 1, h', hh => by
    simp only [levelBase]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with lt | rfl
    · have := levelBase_mono (L0 := L0) (Q := Q) (H := H) h h' lt
      omega
    · omega

public theorem le_levelBase {L0 Q H : ℕ} : ∀ h, L0 ≤ levelBase L0 Q H h
  | 0 => le_rfl
  | h + 1 => by simp only [levelBase]; have := le_levelBase (L0 := L0) (Q := Q) (H := H) h; omega

@[expose] public def levelLoopBody (C : ℕ) : Stmt := .seq (levelStepProgram C) (subConstCell C C 1)

@[expose] public def levelLoopProgram (C : ℕ) : Stmt := whileCell C (levelLoopBody C)

@[expose] public def LevelLoopInv {w : ℕ} {q : ℕ} (C L0 H s out K : ℕ)
    (vs : Fin (q + 1) → ℕ → Bool) (lev0 : ℕ → ℕ) (m : Mem w) (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ H ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w ((q + 1) * 2 ^ i))) ∧
  m' (BitVec.ofNat w (C + 2)) =
    some (.word (BitVec.ofNat w (levelBase L0 (q + 1) H (H - i)))) ∧
  Same (C + 3) (C + 10) m m' ∧ Keeps (C + 24) L0 (out + 3 * K) m m' ∧ Same 0 C m m' ∧
  ∃ ids : ℕ → ℕ → ℕ, ids 0 = lev0 ∧ ∀ h, h ≤ H - i →
    (∀ t, t < (q + 1) * 2 ^ (H - h) →
      m' (BitVec.ofNat w (levelBase L0 (q + 1) H h + t)) =
        some (.word (BitVec.ofNat w (ids h t))) ∧ ids h t < s) ∧
    CanonicalAt vs H h (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o))

public theorem levelLoop_cost (Q R : ℕ) : ∀ H,
    (∑ i ∈ Finset.range H, ((20 * (Q * 2 ^ i) + 23) * R + 317 * (Q * 2 ^ i) + 156 + 4)) +
      (20 * R + 317) * Q ≤ (20 * R + 317) * (Q * 2 ^ H) + (23 * R + 160) * H
  | 0 => by simp
  | H + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := levelLoop_cost Q R H
    nlinarith [this]

public theorem levelLoopBody_spec {w C L0 q H s R HA LA a b out K i : ℕ}
    {vs : Fin (q + 1) → ℕ → Bool} {lev0 : ℕ → ℕ} {m m₁ : Mem w}
    (hK : K = (q + 1) * 2 ^ H)
    (ctrl : C + 24 ≤ L0) (tree : L0 + 2 * K ≤ HA) (hiLo : HA + K + 1 ≤ LA)
    (loA : LA + K + 1 ≤ a) (bufs : a + K + 3 ≤ b) (outAbove : b + K + 2 ≤ out)
    (fits : out + 3 * K < 2 ^ w) (digits : R ≤ w) (sBig : K ≤ s)
    (keyRoom : s * s * K ≤ 2 ^ R)
    (sCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w s)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (HACell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w LA)))
    (aCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (inv : LevelLoopInv C L0 H s out K vs lev0 m (i + 1) m₁) :
    MemSpec (levelLoopBody C) m₁ fun c m' ↦
      LevelLoopInv C L0 H s out K vs lev0 m i m' ∧
        c ≤ (20 * ((q + 1) * 2 ^ i) + 23) * R + 317 * ((q + 1) * 2 ^ i) + 156 := by
  obtain ⟨hi, hc, hsz, hb, sm, kp, s00, ids, h0, hids⟩ := inv
  obtain ⟨h, hh⟩ : ∃ h, h = H - (i + 1) := ⟨_, rfl⟩
  rw [← hh] at hb
  have hHh : H - h = i + 1 := by omega
  have hHh1 : H - (h + 1) = i := by omega
  obtain ⟨cellsH, canH⟩ := hids h (by omega)
  rw [hHh] at cellsH canH
  have pi : 2 ^ i ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) (by omega)
  have kK : (q + 1) * 2 ^ i ≤ K := by rw [hK]; exact Nat.mul_le_mul_left _ pi
  have kPos : 0 < (q + 1) * 2 ^ i := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have two : (q + 1) * 2 ^ (i + 1) = 2 * ((q + 1) * 2 ^ i) := by rw [pow_succ]; ring
  have endH := levelBase_end (L0 := L0) (Q := q + 1) (H := H) h (by omega)
  rw [hHh, two, ← hK] at endH
  have rd : ∀ x, C + 3 ≤ x → x < C + 10 → m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x h1 h2 ↦ sm.read (by omega) h1 h2
  have lbH := le_levelBase (L0 := L0) (Q := q + 1) (H := H) h
  unfold levelLoopBody
  refine MemSpec.bind (levelStep_spec (k := (q + 1) * 2 ^ i) (Lc := levelBase L0 (q + 1) H h)
    (lev := ids h) (s := s) (R := R) kPos (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) digits
    (fun t ht ↦ (cellsH t (by rw [two]; exact ht)).2)
    (le_trans (Nat.mul_le_mul_left _ kK) keyRoom) (by rw [← two]; exact hsz) hb
    ((rd _ (by omega) (by omega)).trans sCell) ((rd _ (by omega) (by omega)).trans RCell)
    ((rd _ (by omega) (by omega)).trans HACell) ((rd _ (by omega) (by omega)).trans LACell)
    ((rd _ (by omega) (by omega)).trans aCell) ((rd _ (by omega) (by omega)).trans bCell)
    ((rd _ (by omega) (by omega)).trans outCell)
    (fun t ht ↦ (cellsH t (by rw [two]; exact ht)).1)) ?_
  rintro c₂ m₂ ⟨J, hJc, hJsep, hJlt, e1, e2, s0, s3, kk, cost⟩
  have cC : m₂ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (i + 1))) := by
    rw [s0.read (by omega) (by omega) (by omega)]; exact hc
  mlast subConstCell_spec cC
  have lbS : levelBase L0 (q + 1) H (h + 1) =
      levelBase L0 (q + 1) H h + 2 * ((q + 1) * 2 ^ i) := by
    simp only [levelBase]; rw [hHh, two]
  refine ⟨⟨by omega, by cell_read, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [show H - i = h + 1 by omega, lbS]
    cell_read
  · refine Same.update ?_ (by omega) (Or.inl (by omega))
    exact sm.trans s3
  · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    exact kp.trans (kk.mono le_rfl (by omega) (by omega))
  · refine Same.update ?_ (by omega) (Or.inr (by omega))
    exact s00.trans (s0.mono le_rfl (by omega))
  · refine ⟨fun h' ↦ if h' = h + 1 then J else ids h', by simp [h0], fun h' hh' ↦ ?_⟩
    by_cases e : h' = h + 1
    · subst e
      simp only [↓reduceIte]
      rw [hHh1]
      refine ⟨fun t ht ↦ ⟨?_, ?_⟩, ?_⟩
      · rw [lbS]
        have := hJc t ht
        cell_read
      · have := hJlt t ht
        omega
      · have hc' := levelStep_canonical (q := q) (H := H) (h := h) (s := s) (vs := vs)
          (lev := ids h) (J := J) (by omega) (by rw [hHh]; exact canH)
          (fun t ht ↦ (cellsH t (by rw [hHh] at ht; exact ht)).2)
          (fun t t' ht ht' ↦ hJsep t t' (by rw [hHh1] at ht; exact ht)
            (by rw [hHh1] at ht'; exact ht'))
        rw [hHh1] at hc'
        exact hc'
    · simp only [e, ↓reduceIte]
      obtain ⟨cells', can'⟩ := hids h' (by omega)
      refine ⟨fun t ht ↦ ⟨?_, (cells' t ht).2⟩, can'⟩
      have lt : levelBase L0 (q + 1) H h' + t < levelBase L0 (q + 1) H h + 2 * ((q + 1) * 2 ^ i) := by
        rcases Nat.lt_or_ge h' h with hl | hg
        · have := levelBase_mono (L0 := L0) (Q := q + 1) (H := H) h h' hl
          omega
        · have : h' = h := by omega
          subst this
          rw [hHh, two] at ht
          omega
      have := (cells' t ht).1
      have lbh' := le_levelBase (L0 := L0) (Q := q + 1) (H := H) h'
      have lt2 : levelBase L0 (q + 1) H h' + t < 2 ^ w := by omega
      rw [cellUpdate_other _ _ lt2 (by omega) (by omega),
        kk.read lt2 (by omega)
          (Or.inl lt)]
      exact this

public theorem levelLoop_spec {w C L0 q H s R HA LA a b out K : ℕ}
    {vs : Fin (q + 1) → ℕ → Bool} {lev0 : ℕ → ℕ} {m : Mem w}
    (hK : K = (q + 1) * 2 ^ H)
    (ctrl : C + 24 ≤ L0) (tree : L0 + 2 * K ≤ HA) (hiLo : HA + K + 1 ≤ LA)
    (loA : LA + K + 1 ≤ a) (bufs : a + K + 3 ≤ b) (outAbove : b + K + 2 ≤ out)
    (fits : out + 3 * K < 2 ^ w) (digits : R ≤ w) (sBig : K ≤ s)
    (keyRoom : s * s * K ≤ 2 ^ R)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w H)))
    (sizeCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w K)))
    (baseCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w L0)))
    (sCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w s)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (HACell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w LA)))
    (aCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (lev0Cells : ∀ t, t < K → m (BitVec.ofNat w (L0 + t)) = some (.word (BitVec.ofNat w (lev0 t))))
    (lev0Lt : ∀ t, t < K → lev0 t < s)
    (can0 : CanonicalAt vs H 0 (fun j o ↦ lev0 (j.val * 2 ^ (H - 0) + o))) :
    MemSpec (levelLoopProgram C) m fun c m' ↦
      ∃ ids : ℕ → ℕ → ℕ, ids 0 = lev0 ∧ (∀ h, h ≤ H →
        (∀ t, t < (q + 1) * 2 ^ (H - h) →
          m' (BitVec.ofNat w (levelBase L0 (q + 1) H h + t)) =
            some (.word (BitVec.ofNat w (ids h t))) ∧ ids h t < s) ∧
        CanonicalAt vs H h (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o))) ∧
      Keeps (C + 24) L0 (out + 3 * K) m m' ∧ Same 0 C m m' ∧ Same (C + 3) (C + 10) m m' ∧
      c ≤ (20 * R + 317) * K + (23 * R + 160) * H + 3 := by
  refine MemSpec.mono (MemSpec.countdown
    (LevelLoopInv (q := q) C L0 H s out K vs lev0 m)
    (fun i ↦ (20 * ((q + 1) * 2 ^ i) + 23) * R + 317 * ((q + 1) * 2 ^ i) + 156)
    (by omega) ?_ ?_ (N := H) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    refine ⟨?_, hc⟩
    have : i < 2 ^ i := Nat.lt_two_pow_self
    have : 2 ^ i ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hi
    have : 2 ^ H ≤ K := by rw [hK]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro i m₁ inv
    exact levelLoopBody_spec hK ctrl tree hiLo loA bufs outAbove fits digits sBig keyRoom sCell
      RCell HACell LACell aCell bCell outCell inv
  · refine ⟨le_rfl, cntCell, by rw [← hK]; exact sizeCell, by simpa [levelBase] using baseCell,
      Same.refl _ _ _, Keeps.refl _ _ _ _, Same.refl _ _ _, fun _ ↦ lev0, rfl, fun h hh ↦ ?_⟩
    have : h = 0 := by omega
    subst this
    refine ⟨fun t ht ↦ ⟨?_, lev0Lt t (by rw [hK]; simpa using ht)⟩, can0⟩
    simpa [levelBase] using lev0Cells t (by rw [hK]; simpa using ht)
  · rintro c m' ⟨⟨-, -, -, -, s3, kp, s0, ids, h0, hids⟩, hc⟩
    refine ⟨ids, h0, fun h hh ↦ hids h (by omega), kp, s0, s3, ?_⟩
    have := levelLoop_cost (q + 1) R H
    rw [← hK] at this
    omega

public theorem two_pow_clog_lt {M : ℕ} (hM : 0 < M) : 2 ^ Nat.clog 2 M < 2 * M := by
  rcases Nat.lt_or_ge 1 M with h | h
  · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have pos : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 M = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
    rw [hk, Nat.pred_succ] at this
    rw [hk, pow_succ]
    omega
  · have : M = 1 := by omega
    subst this
    simp

public theorem wordConst_spec {w : ℕ} {m : Mem w} (r : Register) {n : ℕ} (fits : n < 2 ^ w) :
    MemSpec (.prim (.wordConst r n)) m (fun c m' ↦ c = 1 ∧ m' = m) := by
  intro tape cursor σ hσ
  exact ⟨1, _, Exec.wordConst r fits, rfl, by rw [← hσ]; rfl⟩

@[expose] public def canonTreeProgram (C : ℕ) : Stmt :=
  iteCell (C + 29) (.prim (.wordConst 7 0))
    (.seq (copyWordCell (C + 36) C)
    (.seq (copyWordCell (C + 24) (C + 1))
    (.seq (copyWordCell (C + 25) (C + 2))
    (.seq (leafProgram (C + 24)) (levelLoopProgram C)))))

public theorem canonTree_spec_empty {w C : ℕ} {m : Mem w} (fits : C + 29 < 2 ^ w)
    (MCell : m (BitVec.ofNat w (C + 29)) = some (.word (BitVec.ofNat w 0))) :
    MemSpec (canonTreeProgram C) m fun c m' ↦ m' = m ∧ c = 5 := by
  unfold canonTreeProgram
  refine MemSpec.iteCell_zero (by simpa using MCell) ?_ fits
  exact MemSpec.mono (wordConst_spec 7 (by omega)) fun c m' ⟨hc, hm⟩ ↦ ⟨hm, by omega⟩

public theorem canonTree_spec {w C Tb L0 M q H s R HA LA a b out K : ℕ} {T : ℕ → Bool}
    {m : Mem w} (hM : 0 < M) (hH : H = Nat.clog 2 M) (hK : K = (q + 1) * 2 ^ H)
    (ctrl : C + 37 ≤ Tb) (tab : Tb + q * M ≤ L0) (tree : L0 + 2 * K ≤ HA)
    (hiLo : HA + K + 1 ≤ LA) (loA : LA + K + 1 ≤ a) (bufs : a + K + 3 ≤ b)
    (outAbove : b + K + 2 ≤ out) (fits : out + 3 * K < 2 ^ w) (digits : R ≤ w)
    (sTwo : 2 ≤ s) (sBig : K ≤ s) (keyRoom : s * s * K ≤ 2 ^ R)
    (sCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w s)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (HACell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w LA)))
    (aCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (c24 : m (BitVec.ofNat w (C + 24)) = some (.word (BitVec.ofNat w K)))
    (c25 : m (BitVec.ofNat w (C + 25)) = some (.word (BitVec.ofNat w L0)))
    (c26 : m (BitVec.ofNat w (C + 26)) = some (.word (BitVec.ofNat w 0)))
    (c27 : m (BitVec.ofNat w (C + 27)) = some (.word (BitVec.ofNat w (q * M))))
    (c28 : m (BitVec.ofNat w (C + 28)) = some (.word (BitVec.ofNat w Tb)))
    (c29 : m (BitVec.ofNat w (C + 29)) = some (.word (BitVec.ofNat w M)))
    (c30 : m (BitVec.ofNat w (C + 30)) = some (.word (BitVec.ofNat w (2 ^ H))))
    (c31 : m (BitVec.ofNat w (C + 31)) = some (.word (BitVec.ofNat w L0)))
    (c36 : m (BitVec.ofNat w (C + 36)) = some (.word (BitVec.ofNat w H)))
    (tabCells : ∀ t, t < q * M →
      m (BitVec.ofNat w (Tb + t)) = some (.word (BitVec.ofNat w (T t).toNat))) :
    MemSpec (canonTreeProgram C) m fun c m' ↦
      ∃ ids : ℕ → ℕ → ℕ,
        (∀ t, t < K → ids 0 t = (tableVec T M q (t / 2 ^ H) (t % 2 ^ H)).toNat) ∧
        (∀ h, h ≤ H →
          (∀ t, t < (q + 1) * 2 ^ (H - h) →
            m' (BitVec.ofNat w (levelBase L0 (q + 1) H h + t)) =
              some (.word (BitVec.ofNat w (ids h t))) ∧ ids h t < s) ∧
          CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
            (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o))) ∧
        Keeps (C + 37) L0 (out + 3 * K) m m' ∧ Same 0 C m m' ∧
        c ≤ (86 * R + 1103) * (M + M * q) := by
  have rows : M ≤ 2 ^ H := by rw [hH]; exact Nat.le_pow_clog (by norm_num) M
  have small : 2 ^ H < 2 * M := by rw [hH]; exact two_pow_clog_lt hM
  have Hlt : H < 2 ^ H := Nat.lt_two_pow_self
  have PK : 2 ^ H ≤ K := by rw [hK]; exact Nat.le_mul_of_pos_left _ (by omega)
  have qMK : q * M ≤ K := by
    rw [hK]
    exact (Nat.mul_le_mul_left _ rows).trans (Nat.mul_le_mul_right _ (by omega))
  have Mfits : M < 2 ^ w := by omega
  unfold canonTreeProgram
  refine MemSpec.iteCell_nonzero c29 (ofNat_word_ne_zero hM Mfits) ?_ (by omega)
  mstep copyWordCell_spec c36
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (leaf_spec (E := C + 24) (Tb := Tb) (L0 := L0) (M := M) (P := 2 ^ H) (q := q)
    (T := T) (by omega) tab (by rw [← hK]; omega) rows (by rw [← hK]; cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (fun t ht ↦ by have := tabCells t ht; cell_read)) ?_
  rintro c₁ m₁ ⟨leaf, kL, sL, cL⟩
  rw [← hK] at leaf kL cL
  have rd : ∀ x, x < C + 24 → m₁ (BitVec.ofNat w x) = _ := fun x hx ↦ sL.read (by omega)
    (by omega) hx
  refine MemSpec.mono (levelLoop_spec (q := q) (H := H) (K := K) (L0 := L0)
    (vs := fun j : Fin (q + 1) ↦ tableVec T M q j.val)
    (lev0 := fun t ↦ (tableVec T M q (t / 2 ^ H) (t % 2 ^ H)).toNat) hK (by omega) tree hiLo
    loA bufs outAbove fits digits sBig keyRoom
    (by rw [rd _ (by omega)]; cell_read) (by rw [rd _ (by omega)]; cell_read)
    (by rw [rd _ (by omega)]; cell_read) (by rw [rd _ (by omega)]; cell_read)
    (by rw [rd _ (by omega)]; cell_read) (by rw [rd _ (by omega)]; cell_read)
    (by rw [rd _ (by omega)]; cell_read) (by rw [rd _ (by omega)]; cell_read)
    (by rw [rd _ (by omega)]; cell_read) (by rw [rd _ (by omega)]; cell_read)
    leaf (fun t ht ↦ by
      have : (tableVec T M q (t / 2 ^ H) (t % 2 ^ H)).toNat ≤ 1 := by
        cases tableVec T M q (t / 2 ^ H) (t % 2 ^ H) <;> simp
      omega)
    (leaf_canonical T M q H)) ?_
  rintro c₂ m₂ ⟨ids, h0, hids, kP, s0, -, cP⟩
  refine ⟨ids, fun t ht ↦ by rw [h0], hids, ?_, ?_, ?_⟩
  · refine Keeps.trans ?_ (kP.mono (by omega) le_rfl le_rfl)
    refine Keeps.trans ?_ (kL.mono (by omega) le_rfl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    refine Keeps.update ?_ (by omega) (Or.inl (by omega))
    exact Keeps.refl _ _ _ m
  · refine Same.trans ?_ s0
    refine Same.trans ?_ (sL.mono le_rfl (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    exact Same.refl _ _ m
  · have hX : 1 ≤ M + M * q := by omega
    have kX : K ≤ 2 * (M + M * q) := by
      rw [hK]
      have := Nat.mul_le_mul_left (q + 1) small.le
      nlinarith
    have hX2 : H ≤ 2 * (M + M * q) := by omega
    have qX : q * M ≤ M + M * q := by nlinarith
    have p1 : (20 * R + 317) * K ≤ (20 * R + 317) * (2 * (M + M * q)) :=
      Nat.mul_le_mul_left _ kX
    have p2 : (23 * R + 160) * H ≤ (23 * R + 160) * (2 * (M + M * q)) :=
      Nat.mul_le_mul_left _ hX2
    clear * - p1 p2 cL cP hX kX qX
    nlinarith

public theorem canonTree_diffIds {q H M : ℕ} {T : ℕ → Bool} {ids : ℕ → ℕ → ℕ}
    (hc : ∀ h, h ≤ H → CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
      (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o))) (j j' : Fin (q + 1)) :
    diffIds (fun h (j : Fin (q + 1)) o ↦ ids h (j.val * 2 ^ (H - h) + o)) j j' H 0 =
      diffList (tableVec T M q j.val) (tableVec T M q j'.val) H 0 :=
  diffIds_eq_diffList (vs := fun j : Fin (q + 1) ↦ tableVec T M q j.val) hc j j' H 0 le_rfl
    (by simp)

#print axioms eqCells_spec
#print axioms denseCount_step
#print axioms denseCount_le
#print axioms denseFromSorted_spec
#print axioms denseFromSorted_hJ
#print axioms packPairs_spec
#print axioms order74Sort_keeps
#print axioms pairKey_fits
#print axioms levelPack_spec
#print axioms levelSort_spec
#print axioms levelDense_spec
#print axioms levelStep_spec
#print axioms levelStep_canonical
#print axioms leaf_canonical
#print axioms leafPart_zero
#print axioms leafPart_succ
#print axioms leafPart_full
#print axioms leaf_spec
#print axioms levelBase_end
#print axioms levelBase_mono
#print axioms le_levelBase
#print axioms levelLoop_cost
#print axioms levelLoopBody_spec
#print axioms levelLoop_spec
#print axioms two_pow_clog_lt
#print axioms wordConst_spec
#print axioms canonTree_spec_empty
#print axioms canonTree_spec
#print axioms canonTree_diffIds

end ImproveAudit
