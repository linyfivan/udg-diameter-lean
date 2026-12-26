module

public import MemSpecLayoutAudit
public import Cache74ParamsAudit
public import Cache74OwnAudit
public import CellOpsDerefRamAudit
public import Static74Audit
public import BeyondImp033NPSafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038Trie
open BaselineAudit UDG.Ram

public abbrev Key := ℕ × ℕ × ℕ × ℕ

@[expose] public def InRange (b : ℕ) (k : Key) : Prop :=
  k.1 < 2 ^ b ∧ k.2.1 < 2 ^ b ∧ k.2.2.1 < 2 ^ b ∧ k.2.2.2 < 2 ^ b

@[expose] public def bitsLSB : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, k => decide (k % 2 = 1) :: bitsLSB n (k / 2)

@[expose] public def keyPath (b : ℕ) (k : Key) : List Bool :=
  bitsLSB b k.1 ++ bitsLSB b k.2.1 ++ bitsLSB b k.2.2.1 ++ bitsLSB b k.2.2.2

public theorem bitsLSB_length (n k : ℕ) : (bitsLSB n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [bitsLSB, ih]

public theorem keyPath_length (b : ℕ) (k : Key) : (keyPath b k).length = 4 * b := by
  simp [keyPath, bitsLSB_length]; omega

public theorem bitsLSB_inj {n k k' : ℕ} (hk : k < 2 ^ n) (hk' : k' < 2 ^ n)
    (h : bitsLSB n k = bitsLSB n k') : k = k' := by
  induction n generalizing k k' with
  | zero => simp at hk hk'; omega
  | succ n ih =>
    simp only [bitsLSB, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [pow_succ] at hk hk'
    have e1 : k / 2 = k' / 2 := ih (by omega) (by omega) h2
    have e2 : k % 2 = k' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one k' with c | c <;> simp_all
    omega

public theorem keyPath_inj {b : ℕ} {k k' : Key} (hk : InRange b k) (hk' : InRange b k')
    (h : keyPath b k = keyPath b k') : k = k' := by
  obtain ⟨a1, a2, a3, a4⟩ := k
  obtain ⟨c1, c2, c3, c4⟩ := k'
  obtain ⟨h1, h2, h3, h4⟩ := hk
  obtain ⟨g1, g2, g3, g4⟩ := hk'
  simp only [keyPath] at h
  obtain ⟨h', e4⟩ := List.append_inj h (by simp [bitsLSB_length])
  obtain ⟨h'', e3⟩ := List.append_inj h' (by simp [bitsLSB_length])
  obtain ⟨e1, e2⟩ := List.append_inj h'' (by simp [bitsLSB_length])
  simp only at h1 h2 h3 h4 g1 g2 g3 g4
  rw [bitsLSB_inj h1 g1 e1, bitsLSB_inj h2 g2 e2, bitsLSB_inj h3 g3 e3, bitsLSB_inj h4 g4 e4]

public theorem bit_toNat (k : ℕ) : (decide (k % 2 = 1)).toNat = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with a | a <;> simp [a]

public theorem toNat_le_one (x : Bool) : x.toNat ≤ 1 := by cases x <;> simp

public abbrev NodeMap := List Bool → Option ℕ

@[expose] public def childAddr (base : ℕ) (N : NodeMap) (p : List Bool) : ℕ :=
  match N p with
  | some j => base + 4 * j
  | none => 0

public structure TrieCells {w : ℕ} (b base : ℕ) (m : Mem w) (F : Key → Option ℕ) (N : NodeMap)
    (cnt : ℕ) : Prop where
  root : N [] = some 0
  lt : ∀ p i, N p = some i → i < cnt
  inj : ∀ p q i, N p = some i → N q = some i → p = q
  closed : ∀ p x j, N (p ++ [x]) = some j → ∃ i, N p = some i
  child : ∀ p i (x : Bool), N p = some i →
    Holds m (base + 4 * i + x.toNat) (childAddr base N (p ++ [x]))
  key : ∀ k, InRange b k → ∀ i, N (keyPath b k) = some i →
    Holds m (base + 4 * i + 2) (if (F k).isSome then 1 else 0) ∧
      Holds m (base + 4 * i + 3) ((F k).getD 0)
  keyNode : ∀ k, InRange b k → F k ≠ none → ∃ i, N (keyPath b k) = some i
  outside : ∀ k, ¬ InRange b k → F k = none
  fit : ∀ k v, F k = some v → v < 2 ^ w

@[expose] public def TrieRep {w : ℕ} (b base C : ℕ) (m : Mem w) (F : Key → Option ℕ)
    (cnt : ℕ) : Prop :=
  Holds m (C + 7) (base + 4 * cnt) ∧ ∃ N, TrieCells b base m F N cnt

section Cells
variable {w b base cnt : ℕ} {m m' : Mem w} {F : Key → Option ℕ} {N : NodeMap}

public theorem TrieCells.one_le (h : TrieCells b base m F N cnt) : 1 ≤ cnt :=
  h.lt [] 0 h.root

public theorem TrieCells.congr (h : TrieCells b base m F N cnt)
    (same : ∀ a, base ≤ a → a < base + 4 * cnt → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) :
    TrieCells b base m' F N cnt where
  root := h.root
  lt := h.lt
  inj := h.inj
  closed := h.closed
  child p i x hp := by
    have := h.lt p i hp
    have := toNat_le_one x
    exact (same _ (by omega) (by omega)).trans (h.child p i x hp)
  key k hk i hi := by
    have := h.lt _ i hi
    exact ⟨(same _ (by omega) (by omega)).trans (h.key k hk i hi).1,
      (same _ (by omega) (by omega)).trans (h.key k hk i hi).2⟩
  keyNode := h.keyNode
  outside := h.outside
  fit := h.fit

private theorem snoc_ne_nil (p : List Bool) (x : Bool) : p ++ [x] ≠ [] := by simp

private theorem snoc_inj {p q : List Bool} {x y : Bool} (h : p ++ [x] = q ++ [y]) :
    p = q ∧ x = y := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

private theorem ne_snoc_self (p : List Bool) (x : Bool) : p ≠ p ++ [x] := by
  intro h; have := congrArg List.length h; simp at this

public theorem TrieCells.alloc (h : TrieCells b base m F N cnt) {pre : List Bool} {x : Bool}
    {ic : ℕ} (hc : N pre = some ic) (hn : N (pre ++ [x]) = none)
    (same : ∀ a, base ≤ a → a < base + 4 * cnt → a ≠ base + 4 * ic + x.toNat →
      m' (BitVec.ofNat w a) = m (BitVec.ofNat w a))
    (link : Holds m' (base + 4 * ic + x.toNat) (base + 4 * cnt))
    (fresh : ∀ f, f < 4 → Holds m' (base + 4 * cnt + f) 0) :
    TrieCells b base m' F (Function.update N (pre ++ [x]) (some cnt)) (cnt + 1) where
  root := by rw [Function.update_of_ne (Ne.symm (snoc_ne_nil pre x))]; exact h.root
  lt p i hp := by
    by_cases e : p = pre ++ [x]
    · subst e; simp at hp; omega
    · rw [Function.update_of_ne e] at hp; have := h.lt p i hp; omega
  inj p q i hp hq := by
    by_cases ep : p = pre ++ [x] <;> by_cases eq : q = pre ++ [x]
    · rw [ep, eq]
    · subst ep; simp at hp; rw [Function.update_of_ne eq] at hq
      have := h.lt q i hq; omega
    · subst eq; simp at hq; rw [Function.update_of_ne ep] at hp
      have := h.lt p i hp; omega
    · rw [Function.update_of_ne ep] at hp; rw [Function.update_of_ne eq] at hq
      exact h.inj p q i hp hq
  closed p y j hp := by
    by_cases e : p ++ [y] = pre ++ [x]
    · obtain ⟨rfl, rfl⟩ := snoc_inj e
      exact ⟨ic, by rw [Function.update_of_ne (ne_snoc_self p y)]; exact hc⟩
    · rw [Function.update_of_ne e] at hp
      obtain ⟨i, hi⟩ := h.closed p y j hp
      by_cases e' : p = pre ++ [x]
      · exact ⟨cnt, by rw [e']; simp⟩
      · exact ⟨i, by rw [Function.update_of_ne e']; exact hi⟩
  child p i y hp := by
    have hy := toNat_le_one y
    have hx := toNat_le_one x
    by_cases ep : p = pre ++ [x]
    · subst ep
      simp at hp
      subst hp
      have hnone : N (pre ++ [x] ++ [y]) = none := by
        cases hq : N (pre ++ [x] ++ [y]) with
        | none => rfl
        | some j => obtain ⟨i, hi⟩ := h.closed _ y j hq; rw [hn] at hi; cases hi
      have : childAddr base (Function.update N (pre ++ [x]) (some cnt)) (pre ++ [x] ++ [y]) = 0 := by
        unfold childAddr
        rw [Function.update_of_ne (Ne.symm (ne_snoc_self _ y)), hnone]
      rw [this]
      exact fresh y.toNat (by omega)
    · rw [Function.update_of_ne ep] at hp
      have ilt := h.lt p i hp
      by_cases el : p ++ [y] = pre ++ [x]
      · obtain ⟨rfl, rfl⟩ := snoc_inj el
        rw [hc] at hp
        cases hp
        have : childAddr base (Function.update N (p ++ [y]) (some cnt)) (p ++ [y]) =
            base + 4 * cnt := by simp [childAddr]
        rw [this]; exact link
      · have hne : base + 4 * i + y.toNat ≠ base + 4 * ic + x.toNat := by
          intro e
          by_cases ei : i = ic
          · subst ei
            have := h.inj p pre i hp hc
            subst this
            have : y = x := by cases x <;> cases y <;> simp_all
            exact el (by rw [this])
          · omega
        have : childAddr base (Function.update N (pre ++ [x]) (some cnt)) (p ++ [y]) =
            childAddr base N (p ++ [y]) := by
          unfold childAddr; rw [Function.update_of_ne el]
        rw [this]
        exact (same _ (by omega) (by omega) hne).trans (h.child p i y hp)
  key k hk i hi := by
    have hx := toNat_le_one x
    by_cases e : keyPath b k = pre ++ [x]
    · rw [e] at hi; simp at hi; subst hi
      have hF : F k = none := by
        by_contra hF
        obtain ⟨j, hj⟩ := h.keyNode k hk hF
        rw [e, hn] at hj; cases hj
      rw [hF]
      exact ⟨fresh 2 (by omega), fresh 3 (by omega)⟩
    · rw [Function.update_of_ne e] at hi
      have ilt := h.lt _ i hi
      have hne : ∀ f, 2 ≤ f → f < 4 → base + 4 * i + f ≠ base + 4 * ic + x.toNat := by
        intro f h2 h4 e'
        by_cases ei : i = ic
        · subst ei; omega
        · omega
      exact ⟨(same _ (by omega) (by omega) (hne 2 le_rfl (by omega))).trans (h.key k hk i hi).1,
        (same _ (by omega) (by omega) (hne 3 (by omega) (by omega))).trans (h.key k hk i hi).2⟩
  keyNode k hk hF := by
    obtain ⟨i, hi⟩ := h.keyNode k hk hF
    by_cases e : keyPath b k = pre ++ [x]
    · exact ⟨cnt, by rw [e]; simp⟩
    · exact ⟨i, by rw [Function.update_of_ne e]; exact hi⟩
  outside := h.outside
  fit := h.fit

public theorem TrieCells.insert (h : TrieCells b base m F N cnt) {k : Key} (hk : InRange b k)
    {i v : ℕ} (hi : N (keyPath b k) = some i) (hv : v < 2 ^ w)
    (same : ∀ a, base ≤ a → a < base + 4 * cnt → a ≠ base + 4 * i + 2 → a ≠ base + 4 * i + 3 →
      m' (BitVec.ofNat w a) = m (BitVec.ofNat w a))
    (pres : Holds m' (base + 4 * i + 2) 1) (pay : Holds m' (base + 4 * i + 3) v) :
    TrieCells b base m' (Function.update F k (some v)) N cnt where
  root := h.root
  lt := h.lt
  inj := h.inj
  closed := h.closed
  child p j y hp := by
    have := h.lt p j hp
    have := toNat_le_one y
    have := h.lt _ i hi
    exact (same _ (by omega) (by omega) (by omega) (by omega)).trans (h.child p j y hp)
  key k' hk' j hj := by
    by_cases e : k' = k
    · subst e
      rw [hi] at hj; cases hj
      simp only [Function.update_self, Option.isSome_some, ↓reduceIte, Option.getD_some]
      exact ⟨pres, pay⟩
    · rw [Function.update_of_ne e]
      have hne : j ≠ i := by
        intro ej; subst ej
        exact e (keyPath_inj hk' hk (h.inj _ _ j hj hi))
      have := h.lt _ j hj
      have := h.lt _ i hi
      exact ⟨(same _ (by omega) (by omega) (by omega) (by omega)).trans (h.key k' hk' j hj).1,
        (same _ (by omega) (by omega) (by omega) (by omega)).trans (h.key k' hk' j hj).2⟩
  keyNode k' hk' hF := by
    by_cases e : k' = k
    · subst e; exact ⟨i, hi⟩
    · rw [Function.update_of_ne e] at hF; exact h.keyNode k' hk' hF
  outside k' hk' := by
    have e : k' ≠ k := fun e ↦ hk' (e ▸ hk)
    rw [Function.update_of_ne e]; exact h.outside k' hk'
  fit k' v' hv' := by
    by_cases e : k' = k
    · subst e; simp at hv'; omega
    · rw [Function.update_of_ne e] at hv'; exact h.fit k' v' hv'

@[expose] public def rootOnly : NodeMap := fun p ↦ if p = [] then some 0 else none

public theorem TrieCells.empty (zeros : ∀ f, f < 4 → Holds m (base + f) 0) :
    TrieCells b base m (fun _ ↦ none) rootOnly 1 where
  root := by simp [rootOnly]
  lt p i hp := by
    unfold rootOnly at hp; split_ifs at hp; cases hp; omega
  inj p q i hp hq := by
    unfold rootOnly at hp hq; split_ifs at hp hq with h1 h2; rw [h1, h2]
  closed p x j hp := by simp [rootOnly] at hp
  child p i x hp := by
    unfold rootOnly at hp; split_ifs at hp with h1; cases hp; subst h1
    have : childAddr base rootOnly ([] ++ [x]) = 0 := by simp [childAddr, rootOnly]
    rw [this, show base + 4 * 0 + x.toNat = base + x.toNat by ring]
    exact zeros _ (by have := toNat_le_one x; omega)
  key k _ i hi := by
    unfold rootOnly at hi; split_ifs at hi; cases hi
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    exact ⟨zeros 2 (by omega), zeros 3 (by omega)⟩
  keyNode _ _ hF := absurd rfl hF
  outside _ _ := rfl
  fit _ _ hv := by cases hv

end Cells

@[expose] public def trieAlloc (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 7) (C + 10))
  (.seq (storeWordDeref (C + 15) (C + 10) 0)
  (.seq (storeWordDeref (C + 15) (C + 10) 1)
  (.seq (storeWordDeref (C + 15) (C + 10) 2)
  (.seq (storeWordDeref (C + 15) (C + 10) 3)
  (.seq (addConstCell (C + 7) (C + 7) 4)
    (storeWordDeref (C + 10) (C + 12) 0))))))

@[expose] public def trieStep (C : ℕ) : Stmt :=
  .seq (wordOpCells .rem (C + 11) (C + 8) (C + 14))
  (.seq (wordOpCells .div (C + 8) (C + 8) (C + 14))
  (.seq (wordOpCells .add (C + 12) (C + 10) (C + 11))
  (.seq (derefWordCell (C + 12) 0 (C + 13))
  (.seq (iteCell (C + 13) (trieAlloc C) (copyWordCell (C + 13) (C + 10)))
    (subConstCell (C + 9) (C + 9) 1)))))

@[expose] public def trieField (b C t : ℕ) : Stmt :=
  .seq (copyWordCell (C + t) (C + 8))
  (.seq (storeConstCell b (C + 9)) (whileCell (C + 9) (trieStep C)))

@[expose] public def trieLookupOrInsert (b base C : ℕ) : Stmt :=
  .seq (storeConstCell 2 (C + 14))
  (.seq (storeConstCell 0 (C + 15))
  (.seq (storeConstCell 1 (C + 16))
  (.seq (storeConstCell base (C + 10))
  (.seq (trieField b C 0)
  (.seq (trieField b C 1)
  (.seq (trieField b C 2)
  (.seq (trieField b C 3)
  (.seq (derefWordCell (C + 10) 2 (C + 5))
    (iteCell (C + 5)
      (.seq (storeWordDeref (C + 16) (C + 10) 2)
        (.seq (storeWordDeref (C + 4) (C + 10) 3) (copyWordCell (C + 4) (C + 6))))
      (derefWordCell (C + 10) 3 (C + 6)))))))))))

@[expose] public def trieInit (base C : ℕ) : Stmt :=
  .seq (storeConstCell 0 base)
  (.seq (storeConstCell 0 (base + 1))
  (.seq (storeConstCell 0 (base + 2))
  (.seq (storeConstCell 0 (base + 3)) (storeConstCell (base + 4) (C + 7)))))

section Leaf
variable {w : ℕ}

private theorem eval_rem_ofNat {a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) (pos : 0 < c) :
    evalWordBinary .rem (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (a % c))) := by
  have ne := ofNat_word_ne_zero pos hc
  simp only [evalWordBinary, ne, ite_false, Option.some.injEq, Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat w a) % (BitVec.ofNat w c)).toNat = _
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le a c) ha)]

private theorem eval_add_ofNat' {a c : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w c)) =
      some (.word (BitVec.ofNat w (a + c))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem iteCell_zero_writes {slot k : ℕ} {x y : Stmt} {m m' : Mem w}
    (cell : Holds m slot 0) (hx : MemSpec x m (Writes k m')) (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m (Writes (k + 4) m') :=
  MemSpec.iteCell_zero cell (MemSpec.mono hx fun _ _ ⟨h1, h2⟩ ↦ ⟨by rw [h1], h2⟩) fits

public theorem iteCell_nonzero_writes {slot k v : ℕ} {x y : Stmt} {m m' : Mem w}
    (cell : Holds m slot v) (pos : 0 < v) (vfit : v < 2 ^ w) (hy : MemSpec y m (Writes k m'))
    (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m (Writes (k + 3) m') :=
  MemSpec.iteCell_nonzero cell (ofNat_word_ne_zero pos vfit)
    (MemSpec.mono hy fun _ _ ⟨h1, h2⟩ ↦ ⟨by rw [h1], h2⟩) fits

public theorem trieAlloc_spec {C c a : ℕ} {m : Mem w}
    (hc : Holds m (C + 7) c) (hz : Holds m (C + 15) 0) (ha : Holds m (C + 12) a)
    (lay : C + 17 ≤ c) (cfit : c + 4 < 2 ^ w) :
    MemSpec (trieAlloc C) m (Writes 45
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m
        (C + 10) (.word (BitVec.ofNat w c))) (c + 0) (.word (BitVec.ofNat w 0)))
        (c + 1) (.word (BitVec.ofNat w 0))) (c + 2) (.word (BitVec.ofNat w 0)))
        (c + 3) (.word (BitVec.ofNat w 0))) (C + 7) (.word (BitVec.ofNat w (c + 4))))
        (a + 0) (.word (BitVec.ofNat w c)))) := by
  unfold trieAlloc
  mstep copyWordCell_spec hc
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast storeWordDeref_spec (by cell_read) (by cell_read)
  exact ⟨rfl, rfl⟩

end Leaf

public structure WalkSt {w : ℕ} (b base C : ℕ) (F : Key → Option ℕ) (m₀ : Mem w) (N₀ : NodeMap)
    (cnt₀ : ℕ) (P : List Bool) (pre : List Bool) (N : NodeMap) (cnt : ℕ) (m : Mem w) : Prop where
  cells : TrieCells b base m F N cnt
  cursor : Holds m (C + 7) (base + 4 * cnt)
  node : ∃ i, N pre = some i ∧ Holds m (C + 10) (base + 4 * i)
  two : Holds m (C + 14) 2
  zero : Holds m (C + 15) 0
  one : Holds m (C + 16) 1
  pref : pre <+: P
  cntLo : cnt₀ ≤ cnt
  cntHi : cnt ≤ cnt₀ + pre.length
  old : (∃ i, N₀ pre = some i) → N = N₀ ∧ cnt = cnt₀
  low : Same 0 (C + 5) m₀ m
  frame : Keeps (C + 17) base (base + 4 * cnt) m₀ m
  lay : C + 17 ≤ base
  room : base + 4 * (cnt₀ + P.length) < 2 ^ w
  closed₀ : ∀ p x j, N₀ (p ++ [x]) = some j → ∃ i, N₀ p = some i

section Walk
variable {w b base C cnt₀ : ℕ} {F : Key → Option ℕ} {m₀ m m' : Mem w} {N₀ N : NodeMap}
  {P pre : List Bool} {cnt : ℕ}

public theorem WalkSt.fitW (st : WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt m) :
    base + 4 * cnt + 4 * (P.length - pre.length) < 2 ^ w := by
  have := st.pref.length_le
  have := st.cntHi
  have := st.room
  omega

public theorem WalkSt.scratch {pre' : List Bool} (st : WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt m)
    (keep : Keeps 0 (C + 5) (C + 17) m m')
    (cursor : Holds m' (C + 7) (base + 4 * cnt))
    (node : ∃ i, N pre' = some i ∧ Holds m' (C + 10) (base + 4 * i))
    (two : Holds m' (C + 14) 2) (zero : Holds m' (C + 15) 0) (one : Holds m' (C + 16) 1)
    (pref : pre' <+: P) (cntHi : cnt ≤ cnt₀ + pre'.length)
    (old : (∃ i, N₀ pre' = some i) → N = N₀ ∧ cnt = cnt₀) :
    WalkSt b base C F m₀ N₀ cnt₀ P pre' N cnt m' where
  cells := by
    have := st.fitW
    have := st.lay
    exact st.cells.congr fun a h1 h2 ↦ keep a (by omega) (Nat.zero_le _) (Or.inr (by omega))
  cursor := cursor
  node := node
  two := two
  zero := zero
  one := one
  pref := pref
  cntLo := st.cntLo
  cntHi := cntHi
  old := old
  low := st.low.trans fun i fi _ ui ↦ keep i fi (Nat.zero_le _) (Or.inl ui)
  frame := st.frame.trans fun i fi ci _ ↦ keep i fi (Nat.zero_le _) (Or.inr ci)
  lay := st.lay
  room := st.room
  closed₀ := st.closed₀

public theorem WalkSt.update (st : WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt m) {a : ℕ}
    (v : Value w) (h1 : C + 5 ≤ a) (h2 : a < C + 17) (h7 : a ≠ C + 7) (h10 : a ≠ C + 10)
    (h14 : a ≠ C + 14) (h15 : a ≠ C + 15) (h16 : a ≠ C + 16) :
    WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt (cellUpdate m a v) := by
  have := st.fitW
  have := st.lay
  have afit : a < 2 ^ w := by omega
  obtain ⟨i, hi, hn⟩ := st.node
  refine st.scratch (Keeps.cellUpdate m v afit (Or.inr ⟨h1, h2⟩)) ?_ ⟨i, hi, ?_⟩ ?_ ?_ ?_ st.pref
    st.cntHi st.old
  · exact (cellUpdate_other m v (by omega) afit (Ne.symm h7)).trans st.cursor
  · exact (cellUpdate_other m v (by omega) afit (Ne.symm h10)).trans hn
  · exact (cellUpdate_other m v (by omega) afit (Ne.symm h14)).trans st.two
  · exact (cellUpdate_other m v (by omega) afit (Ne.symm h15)).trans st.zero
  · exact (cellUpdate_other m v (by omega) afit (Ne.symm h16)).trans st.one

public theorem WalkSt.alloc (st : WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt m) {x : Bool}
    {ic bit : ℕ} (hbit : x.toNat = bit) (hc : N pre = some ic) (hn : N (pre ++ [x]) = none)
    (pref : pre ++ [x] <+: P)
    (keep : ∀ a, a < 2 ^ w → (a < C + 5 ∨ (C + 17 ≤ a ∧ a ≠ base + 4 * ic + bit ∧
      (a < base + 4 * cnt ∨ base + 4 * cnt + 4 ≤ a))) →
      m' (BitVec.ofNat w a) = m (BitVec.ofNat w a))
    (link : Holds m' (base + 4 * ic + bit) (base + 4 * cnt))
    (fresh : ∀ f, f < 4 → Holds m' (base + 4 * cnt + f) 0)
    (cursor : Holds m' (C + 7) (base + 4 * cnt + 4))
    (node : Holds m' (C + 10) (base + 4 * cnt))
    (two : Holds m' (C + 14) 2) (zero : Holds m' (C + 15) 0) (one : Holds m' (C + 16) 1) :
    WalkSt b base C F m₀ N₀ cnt₀ P (pre ++ [x]) (Function.update N (pre ++ [x]) (some cnt))
      (cnt + 1) m' := by
  subst hbit
  have hfit := st.fitW
  have hlen := pref.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hlay := st.lay
  have iclt := st.cells.lt _ _ hc
  have hx := toNat_le_one x
  exact {
  cells := st.cells.alloc hc hn
    (fun a h1 h2 h3 ↦ keep a (by omega) (Or.inr ⟨by omega, h3, Or.inl h2⟩)) link fresh
  cursor := by rw [show base + 4 * (cnt + 1) = base + 4 * cnt + 4 by ring]; exact cursor
  node := ⟨cnt, by simp, node⟩
  two := two
  zero := zero
  one := one
  pref := pref
  cntLo := by have := st.cntLo; omega
  cntHi := by have := st.cntHi; simp; omega
  old := by
    rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := st.closed₀ _ _ _ hj
    obtain ⟨rfl, -⟩ := st.old ⟨i, hi⟩
    rw [hj] at hn; cases hn
  low := st.low.trans fun i fi _ ui ↦ keep i fi (Or.inl ui)
  frame := (st.frame.mono le_rfl le_rfl (by omega)).trans fun i fi ci wi ↦
    keep i fi (Or.inr ⟨ci, by omega, by omega⟩)
  lay := st.lay
  room := st.room
  closed₀ := st.closed₀ }

end Walk

local macro "hread" : tactic => `(tactic| cell_read [Holds, Nat.add_sub_cancel])

public theorem trieStep_spec {w b base C cnt₀ : ℕ} {F : Key → Option ℕ} {m₀ m : Mem w}
    {N₀ N : NodeMap} {P pre : List Bool} {cnt kc i : ℕ}
    (st : WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt m)
    (pref : pre ++ [decide (kc % 2 = 1)] <+: P)
    (kcell : Holds m (C + 8) kc) (kfit : kc < 2 ^ w)
    (ctr : Holds m (C + 9) (i + 1)) (ifit : i + 1 < 2 ^ w) :
    MemSpec (trieStep C) m fun k m' ↦ ∃ N' cnt',
      WalkSt b base C F m₀ N₀ cnt₀ P (pre ++ [decide (kc % 2 = 1)]) N' cnt' m' ∧
      Holds m' (C + 8) (kc / 2) ∧ Holds m' (C + 9) i ∧ k ≤ 83 := by
  obtain ⟨ic, hic, hnode⟩ := st.node
  have iclt := st.cells.lt _ _ hic
  have hcnt := st.cntHi
  have hlen := pref.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hlay := st.lay
  have hroom := st.room
  have hmod : kc % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hdiv : kc / 2 ≤ kc := Nat.div_le_self _ _
  have two := st.two
  have zero := st.zero
  have one := st.one
  have cur := st.cursor
  have hx : (decide (kc % 2 = 1)).toNat = kc % 2 := bit_toNat kc
  have hch := st.cells.child pre ic (decide (kc % 2 = 1)) hic
  rw [hx] at hch
  unfold trieStep
  cases hN : N (pre ++ [decide (kc % 2 = 1)]) with
  | some j =>
    have jlt := st.cells.lt _ _ hN
    have hca : childAddr base N (pre ++ [decide (kc % 2 = 1)]) = base + 4 * j := by
      simp [childAddr, hN]
    rw [hca] at hch
    mstep wordOpCells_spec kcell two (eval_rem_ofNat kfit (by omega) (by norm_num))
    mstep wordOpCells_spec (by hread) (by hread) (eval_div_ofNat kfit (by omega) (by norm_num))
    mstep wordOpCells_spec (by hread) (by hread) eval_add_ofNat'
    mstep derefWordCell_spec (by hread) (by hread)
    mstep iteCell_nonzero_writes (by hread) (by omega) (by omega)
      (copyWordCell_spec (by hread))
    mlast subConstCell_spec (by hread)
    refine ⟨N, cnt, st.scratch ?_ (by hread) ⟨j, hN, by hread⟩ (by hread)
      (by hread) (by hread) pref (by simp; omega) ?_, by hread, by hread, by omega⟩
    · repeat' (first
        | exact Keeps.refl _ _ _ _
        | refine Keeps.update ?_ (by omega) (by omega))
    · rintro ⟨j', hj'⟩
      obtain ⟨i', hi'⟩ := st.closed₀ _ _ _ hj'
      exact st.old ⟨i', hi'⟩
  | none =>
    have hca : childAddr base N (pre ++ [decide (kc % 2 = 1)]) = 0 := by
      simp [childAddr, hN]
    rw [hca] at hch
    mstep wordOpCells_spec kcell two (eval_rem_ofNat kfit (by omega) (by norm_num))
    mstep wordOpCells_spec (by hread) (by hread) (eval_div_ofNat kfit (by omega) (by norm_num))
    mstep wordOpCells_spec (by hread) (by hread) eval_add_ofNat'
    mstep derefWordCell_spec (by hread) (by hread)
    mstep iteCell_zero_writes (by hread)
      (trieAlloc_spec (c := base + 4 * cnt) (a := base + 4 * ic + kc % 2) (by hread)
        (by hread) (by hread) (by omega) (by omega))
    mlast subConstCell_spec (by hread)
    refine ⟨_, _, st.alloc hx hic hN pref ?_ (by hread) ?_ (by hread) (by hread)
      (by hread) (by hread) (by hread), by hread, by hread, by omega⟩
    · intro a afit ha
      simp (disch := omega) only [cellUpdate_other, Nat.add_zero]
    · intro f hf
      interval_cases f <;> hread

public theorem trieField_spec {w b base C cnt₀ t : ℕ} {F : Key → Option ℕ} {m₀ m : Mem w}
    {N₀ N : NodeMap} {P pre T : List Bool} {cnt k : ℕ}
    (st : WalkSt b base C F m₀ N₀ cnt₀ P pre N cnt m)
    (ht : t < 5) (kcell : Holds m (C + t) k) (kfit : k < 2 ^ w) (bfit : b < 2 ^ w)
    (hT : pre ++ bitsLSB b k = T) (hTP : T <+: P) :
    MemSpec (trieField b C t) m fun c m' ↦ ∃ N' cnt',
      WalkSt b base C F m₀ N₀ cnt₀ P T N' cnt' m' ∧ c ≤ 87 * b + 10 := by
  have hlay := st.lay
  have hfit := st.fitW
  unfold trieField
  mstep copyWordCell_spec kcell
  mstep storeConstCell_spec
  refine MemSpec.mono (MemSpec.countdown_const (c := 83)
    (fun i m' ↦ i ≤ b ∧ ∃ pre' kc N' cnt', pre' ++ bitsLSB i kc = T ∧ kc < 2 ^ w ∧
      Holds m' (C + 8) kc ∧ Holds m' (C + 9) i ∧ WalkSt b base C F m₀ N₀ cnt₀ P pre' N' cnt' m')
    (by omega) ?_ ?_ (N := b) ⟨le_rfl, pre, k, N, cnt, hT, kfit, by hread, by hread, ?_⟩) ?_
  · rintro i m' ⟨hi, -, -, -, -, -, -, -, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m' ⟨hi, pre', kc, N', cnt', hT', kfit', kc', ic', st'⟩
    have hsplit : pre' ++ [decide (kc % 2 = 1)] ++ bitsLSB i (kc / 2) = T := by
      rw [← hT']; simp [bitsLSB]
    have pref' : pre' ++ [decide (kc % 2 = 1)] <+: P :=
      List.IsPrefix.trans ⟨bitsLSB i (kc / 2), hsplit⟩ hTP
    refine MemSpec.mono (trieStep_spec st' pref' kc' kfit' ic' (by omega)) ?_
    rintro c m'' ⟨N'', cnt'', st'', kc'', ic'', hc⟩
    exact ⟨⟨by omega, _, kc / 2, N'', cnt'', hsplit,
      lt_of_le_of_lt (Nat.div_le_self _ _) kfit', kc'', ic'', st''⟩, hc⟩
  · exact (st.update _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).update _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · rintro c m' ⟨⟨-, pre', kc, N', cnt', hT', -, -, -, st'⟩, hc⟩
    simp only [bitsLSB, List.append_nil] at hT'
    subst hT'
    exact ⟨N', cnt', st', by omega⟩

public theorem TrieRep.congr {w b base C cnt : ℕ} {F : Key → Option ℕ} {m m' : Mem w}
    (h : TrieRep b base C m F cnt)
    (h7 : m' (BitVec.ofNat w (C + 7)) = m (BitVec.ofNat w (C + 7)))
    (same : ∀ a, base ≤ a → a < base + 4 * cnt → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) :
    TrieRep b base C m' F cnt :=
  ⟨h7.trans h.1, h.2.choose, h.2.choose_spec.congr same⟩

public theorem trieLookupOrInsert_spec {w b base C cnt cap pv : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key}
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieLookupOrInsert b base C) m fun c m' ↦ ∃ cnt',
      Holds m' (C + 5) (if (F k).isSome then 1 else 0) ∧
      Holds m' (C + 6) ((F k).getD pv) ∧
      TrieRep b base C m' (Function.update F k (some ((F k).getD pv))) cnt' ∧
      cnt ≤ cnt' ∧ cnt' ≤ cnt + 4 * b ∧ ((F k).isSome → cnt' = cnt) ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt') m m' ∧
      c ≤ 348 * b + 81 := by
  obtain ⟨hcur, N₀, cells₀⟩ := rep
  have bfit : b < 2 ^ w := lt_of_le_of_lt bw Nat.lt_two_pow_self
  have pw : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) bw
  have r1 := hk.1
  have r2 := hk.2.1
  have r3 := hk.2.2.1
  have r4 := hk.2.2.2
  have hP := keyPath_length b k
  have one := cells₀.one_le
  unfold trieLookupOrInsert
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (trieField_spec (b := b) (base := base) (C := C) (F := F) (m₀ := m)
    (N₀ := N₀) (cnt₀ := cnt) (N := N₀) (cnt := cnt) (pre := []) (P := keyPath b k)
    (T := bitsLSB b k.1) ?_ (by omega)
    (t := 0) (k := k.1) (by hread) (by omega) bfit rfl
    ⟨bitsLSB b k.2.1 ++ bitsLSB b k.2.2.1 ++ bitsLSB b k.2.2.2,
      by simp [keyPath, List.append_assoc]⟩) ?_
  · exact {
      cells := cells₀.congr fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other]
      cursor := by hread
      node := ⟨0, cells₀.root, by simp only [mul_zero, Nat.add_zero]; hread⟩
      two := by hread
      zero := by hread
      one := by hread
      pref := List.nil_prefix
      cntLo := le_rfl
      cntHi := by simp
      old := fun _ ↦ ⟨rfl, rfl⟩
      low := fun i fi _ ui ↦ by simp (disch := omega) only [cellUpdate_other]
      frame := fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other]
      lay := lay
      room := by rw [hP]; omega
      closed₀ := cells₀.closed }
  rintro c1 m1 ⟨N1, cnt1, st1, hc1⟩
  refine MemSpec.bind (trieField_spec (T := bitsLSB b k.1 ++ bitsLSB b k.2.1) st1 (by omega)
    (t := 1) (k := k.2.1) ((st1.low.read (by omega) (by omega) (by omega)).trans k2)
    (by omega) bfit rfl
    ⟨bitsLSB b k.2.2.1 ++ bitsLSB b k.2.2.2, by simp [keyPath, List.append_assoc]⟩) ?_
  rintro c2 m2 ⟨N2, cnt2, st2, hc2⟩
  refine MemSpec.bind (trieField_spec
    (T := bitsLSB b k.1 ++ bitsLSB b k.2.1 ++ bitsLSB b k.2.2.1) st2 (by omega)
    (t := 2) (k := k.2.2.1) ((st2.low.read (by omega) (by omega) (by omega)).trans k3)
    (by omega) bfit rfl ⟨bitsLSB b k.2.2.2, by simp [keyPath, List.append_assoc]⟩) ?_
  rintro c3 m3 ⟨N3, cnt3, st3, hc3⟩
  refine MemSpec.bind (trieField_spec (T := keyPath b k) st3 (by omega)
    (t := 3) (k := k.2.2.2) ((st3.low.read (by omega) (by omega) (by omega)).trans k4)
    (by omega) bfit rfl List.prefix_rfl) ?_
  rintro c4 m4 ⟨N, cnt', st, hc4⟩
  obtain ⟨iL, hiL, hnodeL⟩ := st.node
  obtain ⟨hpres, hpay⟩ := st.cells.key k hk iL hiL
  have iLlt := st.cells.lt _ _ hiL
  have hfit := st.fitW
  have hhi := st.cntHi
  have hlo := st.cntLo
  rw [hP] at hhi
  have pv4 : Holds m4 (C + 4) pv := (st.low.read (by omega) (by omega) (by omega)).trans pvCell
  have cur4 := st.cursor
  have one4 := st.one
  cases hF : F k with
  | some v =>
    rw [hF] at hpres hpay
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some] at hpres hpay
    obtain ⟨rfl, rfl⟩ := st.old (cells₀.keyNode k hk (by rw [hF]; simp))
    have vfit : v < 2 ^ w := cells₀.fit k v hF
    mstep derefWordCell_spec hnodeL hpres
    refine MemSpec.mono (iteCell_nonzero_writes (by hread) one_pos (by omega)
      (derefWordCell_spec (by hread) (by hread))) ?_
    rintro c m' ⟨rfl, rfl⟩
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [Function.update_eq_self_iff.mpr hF.symm]
    refine ⟨cnt', by hread, by hread,
      ⟨by hread, N, st.cells.congr fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other]⟩,
      le_rfl, by omega, fun _ ↦ rfl, ?_, ?_, by omega⟩
    · exact st.low.trans fun i fi _ ui ↦ by simp (disch := omega) only [cellUpdate_other]
    · exact st.frame.trans fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other]
  | none =>
    rw [hF] at hpres hpay
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none] at hpres hpay
    mstep derefWordCell_spec hnodeL hpres
    refine MemSpec.iteCell_zero (by show Holds _ (C + 5) 0; hread) ?_ (by omega)
    mstep storeWordDeref_spec (by hread) (by hread)
    mstep storeWordDeref_spec (by hread) (by hread)
    mlast copyWordCell_spec (by hread)
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    refine ⟨cnt', by hread, by hread,
      ⟨by hread, N, st.cells.insert hk hiL hpv
        (fun a h1 h2 h3 h4 ↦ by simp (disch := omega) only [cellUpdate_other])
        (by hread) (by hread)⟩,
      hlo, by omega, fun h ↦ by simp at h, ?_, ?_, by omega⟩
    · exact st.low.trans fun i fi _ ui ↦ by simp (disch := omega) only [cellUpdate_other]
    · exact st.frame.trans fun i fi ci wi ↦ by simp (disch := omega) only [cellUpdate_other]

public theorem trieLookupOrInsert_hit {w b base C cnt cap pv v : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key} (hF : F k = some v)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieLookupOrInsert b base C) m fun c m' ↦
      Holds m' (C + 5) 1 ∧ Holds m' (C + 6) v ∧ TrieRep b base C m' F cnt ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt) m m' ∧ c ≤ 348 * b + 81 := by
  refine MemSpec.mono (trieLookupOrInsert_spec rep lay capOK capFit bw hk hpv k1 k2 k3 k4
    pvCell) ?_
  rintro c m' ⟨cnt', h5, h6, hr, -, -, heq, hs, hkp, hc⟩
  simp only [hF, Option.isSome_some, ↓reduceIte, Option.getD_some] at h5 h6 hr heq
  rw [← hF, Function.update_eq_self] at hr
  obtain rfl := heq trivial
  exact ⟨h5, h6, hr, hs, hkp, hc⟩

public theorem trieLookupOrInsert_miss {w b base C cnt cap pv : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key} (hF : F k = none)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    MemSpec (trieLookupOrInsert b base C) m fun c m' ↦ ∃ cnt',
      Holds m' (C + 5) 0 ∧ Holds m' (C + 6) pv ∧
      TrieRep b base C m' (Function.update F k (some pv)) cnt' ∧
      cnt ≤ cnt' ∧ cnt' ≤ cnt + 4 * b ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 17) base (base + 4 * cnt') m m' ∧ c ≤ 348 * b + 81 := by
  refine MemSpec.mono (trieLookupOrInsert_spec rep lay capOK capFit bw hk hpv k1 k2 k3 k4
    pvCell) ?_
  rintro c m' ⟨cnt', h5, h6, hr, hlo, hhi, -, hs, hkp, hc⟩
  simp only [hF, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none] at h5 h6 hr
  exact ⟨cnt', h5, h6, hr, hlo, hhi, hs, hkp, hc⟩

public theorem update_other {F : Key → Option ℕ} {k k' : Key} (v : ℕ) (h : k' ≠ k) :
    Function.update F k (some v) k' = F k' :=
  Function.update_of_ne h _ _

public theorem trieInit_spec {w b base C : ℕ} {m : Mem w} (lay : C + 8 ≤ base)
    (fit : base + 4 < 2 ^ w) :
    MemSpec (trieInit base C) m fun c m' ↦ TrieRep b base C m' (fun _ ↦ none) 1 ∧
      Same 0 (C + 7) m m' ∧ Keeps (C + 8) base (base + 4) m m' ∧ c = 15 := by
  unfold trieInit
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mlast storeConstCell_spec
  refine ⟨⟨by rw [mul_one]; hread, rootOnly, TrieCells.empty fun f hf ↦ ?_⟩, ?_, ?_, rfl⟩
  · interval_cases f <;> hread
  · intro i fi _ ui; simp (disch := omega) only [cellUpdate_other]
  · intro i fi ci wi; simp (disch := omega) only [cellUpdate_other]

public theorem trieLookupOrInsert_realFree (b base C : ℕ) :
    (trieLookupOrInsert b base C).RealFree = true := rfl

public theorem trieInit_realFree (base C : ℕ) : (trieInit base C).RealFree = true := rfl

public theorem trieLookupOrInsert_safe {w b base C cnt cap pv : ℕ} {F : Key → Option ℕ}
    {m : Mem w} {k : Key} (U : Catalogue w)
    (rep : TrieRep b base C m F cnt)
    (lay : C + 17 ≤ base) (capOK : cnt + 4 * b ≤ cap) (capFit : base + 4 * cap < 2 ^ w)
    (bw : b ≤ w) (hk : InRange b k) (hpv : pv < 2 ^ w)
    (k1 : Holds m C k.1) (k2 : Holds m (C + 1) k.2.1) (k3 : Holds m (C + 2) k.2.2.1)
    (k4 : Holds m (C + 3) k.2.2.2) (pvCell : Holds m (C + 4) pv) :
    SafeAtG U (trieLookupOrInsert b base C) m :=
  SafeAtG.of_realFree_memSpec (trieLookupOrInsert_realFree b base C)
    (trieLookupOrInsert_spec rep lay capOK capFit bw hk hpv k1 k2 k3 k4 pvCell)

public theorem trieInit_safe {w b base C : ℕ} {m : Mem w} (U : Catalogue w)
    (lay : C + 8 ≤ base) (fit : base + 4 < 2 ^ w) : SafeAtG U (trieInit base C) m :=
  SafeAtG.of_realFree_memSpec (trieInit_realFree base C) (trieInit_spec (b := b) lay fit)

@[expose] public def trieDemo : Stmt :=
  .seq (trieInit 32 0)
  (.seq (storeConstCell 1 0)
  (.seq (storeConstCell 2 1)
  (.seq (storeConstCell 3 2)
  (.seq (storeConstCell 0 3)
  (.seq (storeConstCell 0 4)
  (.seq (trieLookupOrInsert 2 32 0)
  (.seq (copyWordCell 5 20)
  (.seq (storeConstCell 7 4) (trieLookupOrInsert 2 32 0)))))))))

public theorem trieDemo_spec {w : ℕ} (hw : 7 ≤ w) (m : Mem w) :
    MemSpec trieDemo m fun _ m' ↦ Holds m' 20 0 ∧ Holds m' 5 1 ∧ Holds m' 6 0 := by
  have big : 128 ≤ 2 ^ w :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2 ^ 7 ≤ 2 ^ w)
  have hk : InRange 2 ((1, 2, 3, 0) : Key) := by simp [InRange]
  unfold trieDemo
  refine MemSpec.bind (trieInit_spec (b := 2) (base := 32) (C := 0) (by norm_num) (by omega)) ?_
  rintro c0 m0 ⟨rep0, -, -, -⟩
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  refine MemSpec.bind (trieLookupOrInsert_miss (cap := 20) (k := ((1, 2, 3, 0) : Key)) (pv := 0)
    rfl (rep0.congr (by simp (disch := omega) only [cellUpdate_other])
      fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other])
    (by norm_num) (by norm_num) (by omega) (by omega) hk (by omega)
    (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c1 m1 ⟨cnt1, h5, h6, rep1, -, hhi, hs1, -, -⟩
  mstep copyWordCell_spec h5
  mstep storeConstCell_spec
  have r1 : Holds m1 0 1 := (hs1.read (by omega) (by omega) (by omega)).trans (by hread)
  have r2 : Holds m1 1 2 := (hs1.read (by omega) (by omega) (by omega)).trans (by hread)
  have r3 : Holds m1 2 3 := (hs1.read (by omega) (by omega) (by omega)).trans (by hread)
  have r4 : Holds m1 3 0 := (hs1.read (by omega) (by omega) (by omega)).trans (by hread)
  refine MemSpec.mono (trieLookupOrInsert_hit (cap := 20) (k := ((1, 2, 3, 0) : Key)) (pv := 7)
    (v := 0) (Function.update_self _ _ _)
    (rep1.congr (by simp (disch := omega) only [cellUpdate_other])
      fun a h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other])
    (by norm_num) (by omega) (by omega) (by omega) hk (by omega)
    (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro c2 m2 ⟨g5, g6, -, -, hk2, -⟩
  exact ⟨(hk2.read (by omega) (by omega) (by omega)).trans (by hread), g5, g6⟩

#print axioms TrieCells.alloc
#print axioms TrieCells.insert
#print axioms keyPath_inj
#print axioms trieStep_spec
#print axioms trieField_spec
#print axioms trieLookupOrInsert_spec
#print axioms trieLookupOrInsert_hit
#print axioms trieLookupOrInsert_miss
#print axioms trieInit_spec
#print axioms trieLookupOrInsert_safe
#print axioms trieInit_safe
#print axioms trieDemo_spec

end BeyondImp038Trie
