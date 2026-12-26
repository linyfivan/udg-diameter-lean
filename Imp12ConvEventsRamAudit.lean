module

public import Imp12ConvMathAudit
public import Imp12ConvInvRamAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

section OddMath

@[expose] public def EvOddState (l : List ℕ) (prev p : ℕ) (out : List ℕ) : Prop :=
  p = l.count prev % 2 ∧ out.Pairwise (· < ·) ∧ (∀ y ∈ out, y < prev) ∧
    (∀ y, y ∈ out ↔ (y ∈ oddPart l ∧ y ≠ prev)) ∧ (∀ y ∈ l, y ≤ prev) ∧
    (prev ∈ l ∨ l = [])

public theorem evOddState_nil : EvOddState [] 0 0 [] := by
  refine ⟨rfl, List.Pairwise.nil, by simp, fun y => ?_, by simp, Or.inr rfl⟩
  simp [mem_oddPart]

public theorem evOddState_step {l out : List ℕ} {prev p x : ℕ} (h : EvOddState l prev p out)
    (hx : ∀ y ∈ l, y ≤ x) :
    EvOddState (l ++ [x]) x (1 - (if x = prev then 1 else 0) * p)
      (if p - (if x = prev then 1 else 0) * p = 1 then out ++ [prev] else out) := by
  obtain ⟨hp, hs, hlt, hmem, hle, hin⟩ := h
  have cnt : ∀ y, y ≠ x → (l ++ [x]).count y = l.count y := by
    intro y hy
    rw [List.count_append, List.count_singleton]
    simp [Ne.symm hy]
  by_cases e : x = prev
  · subst e
    simp only [↓reduceIte, one_mul, Nat.sub_self, zero_ne_one]
    refine ⟨?_, hs, hlt, fun y => ?_, ?_, Or.inl (by simp)⟩
    · simp only [List.count_append, List.count_singleton_self]; omega
    · rw [hmem y]
      by_cases hy : y = x
      · subst hy; simp
      · rw [mem_oddPart, mem_oddPart, cnt y hy]
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hle y h
      · simp at h; omega
  · simp only [e, ↓reduceIte, zero_mul, Nat.sub_zero]
    have hp2 : p < 2 := by rw [hp]; exact Nat.mod_lt _ (by norm_num)

    have prevLe : l ≠ [] → prev ≤ x := by
      intro hne
      rcases hin with h | h
      · exact hx prev h
      · exact absurd h hne
    have xNot : x ∉ l := by
      intro hxl
      have := hle x hxl
      have := prevLe (List.ne_nil_of_mem hxl)
      omega
    have outNil : l = [] → out = [] := by
      intro hl
      subst hl
      rcases out with _ | ⟨y, ys⟩
      · rfl
      · have := (hmem y).mp (by simp)
        simp [mem_oddPart] at this
    refine ⟨?_, ?_, ?_, fun y => ?_, ?_, Or.inl (by simp)⟩
    · rw [List.count_append, List.count_singleton, List.count_eq_zero_of_not_mem xNot]; simp
    · split_ifs with hp1
      · refine List.pairwise_append.mpr ⟨hs, by simp, ?_⟩
        intro a ha b hb
        simp at hb; subst hb; exact hlt a ha
      · exact hs
    · split_ifs with hp1
      · have prevIn : prev ∈ l := by
          rcases hin with h | h
          · exact h
          · subst h; simp at hp; omega
        have := prevLe (List.ne_nil_of_mem prevIn)
        intro y hy
        rcases List.mem_append.mp hy with h | h
        · have := hlt y h; omega
        · simp at h; omega
      · intro y hy
        by_cases hl : l = []
        · rw [outNil hl] at hy; simp at hy
        · have := hlt y hy; have := prevLe hl; omega
    · by_cases hyx : y = x
      · subst hyx
        constructor
        · intro hy
          exfalso
          split_ifs at hy with hp1
          · rcases List.mem_append.mp hy with h | h
            · have := hlt y h
              by_cases hl : l = []
              · rw [outNil hl] at h; simp at h
              · have := prevLe hl; omega
            · simp at h; exact e h
          · have := hlt y hy
            by_cases hl : l = []
            · rw [outNil hl] at hy; simp at hy
            · have := prevLe hl; omega
        · rintro ⟨-, h⟩; exact absurd rfl h
      · rw [mem_oddPart, cnt y hyx, ← mem_oddPart]
        simp only [ne_eq, hyx, not_false_eq_true, and_true]
        by_cases hyp : y = prev
        · subst hyp
          rw [mem_oddPart, ← hp]
          have : y ∉ out := fun h => ((hmem y).mp h).2 rfl
          split_ifs with hp1
          · simp [hp1]
          · simp [this]; omega
        · have := hmem y
          simp only [ne_eq, hyp, not_false_eq_true, and_true] at this
          rw [← this]
          split_ifs
          · simp [hyp]
          · rfl
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hx y h
      · simp at h; omega

public theorem evOddState_final {l out : List ℕ} {prev p : ℕ} (h : EvOddState l prev p out) :
    (if p = 1 then out ++ [prev] else out).Pairwise (· < ·) ∧
      ∀ y, y ∈ (if p = 1 then out ++ [prev] else out) ↔ y ∈ oddPart l := by
  obtain ⟨hp, hs, hlt, hmem, -, -⟩ := h
  refine ⟨?_, fun y => ?_⟩
  · split_ifs
    · refine List.pairwise_append.mpr ⟨hs, by simp, ?_⟩
      intro a ha b hb
      simp at hb; subst hb; exact hlt a ha
    · exact hs
  · by_cases hyp : y = prev
    · subst hyp
      have : y ∉ out := fun h => ((hmem y).mp h).2 rfl
      rw [mem_oddPart, ← hp]
      split_ifs with hp1
      · simp [hp1]
      · simp [this]; omega
    · have := hmem y
      simp only [ne_eq, hyp, not_false_eq_true, and_true] at this
      rw [← this]
      split_ifs
      · simp [hyp]
      · rfl

end OddMath

#print axioms evOddState_nil
#print axioms evOddState_step
#print axioms evOddState_final

section leaf
variable {w : ℕ} {m : Mem w}

public theorem evEqCells_spec {dst aSlot bSlot a b : ℕ}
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
      apply h
      have := congrArg BitVec.toNat e
      simpa [Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt] using this
    simp [h, ne]

public theorem evSubCells_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (bLe : b ≤ a) (bLt : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .sub dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a - b))))) :=
  order74OpCells_spec aCell bCell
    (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ bLt bLe]) aFits bFits
    dstFits

end leaf

public theorem evPW_frame {w base : ℕ} {xs : List ℕ} {mem mem' : Mem w}
    (h : PositionWords base xs mem)
    (frame : ∀ j, j < xs.length → mem' (BitVec.ofNat w (base + j)) =
      mem (BitVec.ofNat w (base + j))) : PositionWords base xs mem' :=
  fun j hj => (frame j hj).trans (h j hj)

public theorem evPW_snoc {w base x : ℕ} {xs : List ℕ} {mem : Mem w}
    (h : PositionWords base xs mem)
    (hx : mem (BitVec.ofNat w (base + xs.length)) = some (.word (BitVec.ofNat w x))) :
    PositionWords base (xs ++ [x]) mem := by
  refine positionWords_append h ?_
  intro j hj
  have : j = 0 := by simp at hj; omega
  subst this
  simpa using hx

@[expose] public def evOddBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 7))
  (.seq (order74OpCells .eq (C + 8) (C + 7) (C + 4))
  (.seq (order74OpCells .mul (C + 8) (C + 8) (C + 5))
  (.seq (order74OpCells .sub (C + 9) (C + 5) (C + 8))
  (.seq (storeWordDeref (C + 4) (C + 3) 0)
  (.seq (order74OpCells .add (C + 3) (C + 3) (C + 9))
  (.seq (order74OpCells .sub (C + 5) (C + 6) (C + 8))
  (.seq (copyWordCell (C + 7) (C + 4))
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1)))))))))

@[expose] public def oddScanProgram (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 2) (C + 3))
  (.seq (order74OpCells .sub (C + 4) C C)
  (.seq (copyWordCell (C + 4) (C + 5))
  (.seq (addConstCell (C + 6) (C + 4) 1)
  (.seq (whileCell C (evOddBody C))
  (.seq (storeWordDeref (C + 4) (C + 3) 0)
  (.seq (order74OpCells .add (C + 3) (C + 3) (C + 5))
  (order74OpCells .sub (C + 10) (C + 3) (C + 2))))))))

@[expose] public def EvOddInv {w : ℕ} (C K OB k : ℕ) (v : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ k ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (K + (k - i)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w OB)) ∧
  m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w 1)) ∧
  (∃ prev p : ℕ, ∃ out : List ℕ, EvOddState ((List.range (k - i)).map v) prev p out ∧
    prev < 2 ^ w ∧ out.length ≤ k - i ∧
    m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (OB + out.length))) ∧
    m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w prev)) ∧
    m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)) ∧
    PositionWords OB out m') ∧
  Keeps (C + 11) OB (OB + k + 1) m m' ∧ Same 0 C m m'

public theorem evOddBody_spec {w C K OB k i : ℕ} {v : ℕ → ℕ} {m m₁ : Mem w}
    (ctrl : C + 11 ≤ K) (below : K + k ≤ OB) (fits : OB + k + 1 < 2 ^ w)
    (vLt : ∀ r, r < k → v r < 2 ^ w)
    (sorted : ∀ r r', r ≤ r' → r' < k → v r ≤ v r')
    (keys : ∀ r, r < k → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (v r))))
    (inv : EvOddInv C K OB k v m (i + 1) m₁) :
    MemSpec (evOddBody C) m₁ fun c m' ↦ EvOddInv C K OB k v m i m' ∧ c ≤ 65 := by
  obtain ⟨hi, c0, c1, c2, c6, ⟨prev, p, out, st, prevLt, outLen, c3, c4, c5, pw⟩, f, same⟩ := inv
  have tk : k - (i + 1) < k := by omega
  have xLt := vLt _ tk
  have p2 : p < 2 := by rw [st.1]; exact Nat.mod_lt _ (by norm_num)
  have rd : m₁ (BitVec.ofNat w (K + (k - (i + 1)) + 0)) =
      some (.word (BitVec.ofNat w (v (k - (i + 1))))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
    exact keys _ tk
  have step := evOddState_step (x := v (k - (i + 1))) st (by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    exact sorted _ _ (by have := List.mem_range.mp hr; omega) tk)
  generalize he : (if v (k - (i + 1)) = prev then 1 else 0) = e at step
  have e1 : e ≤ 1 := by rw [← he]; split <;> omega
  have ep1 : e * p ≤ p := by
    rcases Nat.lt_or_ge e 1 with h | h
    · have : e = 0 := by omega
      subst this; simp
    · have : e = 1 := by omega
      subst this; simp
  have ep2 : e * p ≤ 1 := by
    rcases Nat.lt_or_ge p 1 with h | h
    · have : p = 0 := by omega
      subst this; simp
    · have : p = 1 := by omega
      subst this; omega
  generalize hout' : (if p - e * p = 1 then out ++ [prev] else out) = out' at step
  have len' : out'.length = out.length + (p - e * p) := by
    rw [← hout']
    split_ifs with h
    · simp [h]
    · simp; omega
  unfold evOddBody
  mstep derefWordCell_spec c1 rd
  mstep evEqCells_spec (a := v (k - (i + 1))) (b := prev) (by cell_read) (by cell_read) xLt prevLt
  rw [he]
  mstep order74MulCells_spec (a := e) (b := p) (by cell_read) (by cell_read)
  mstep evSubCells_spec (a := p) (b := e * p) (by cell_read) (by cell_read) ep1 (by omega)
  mstep storeWordDeref_spec (p := OB + out.length) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := OB + out.length) (b := p - e * p) (by cell_read) (by cell_read)
  mstep evSubCells_spec (a := 1) (b := e * p) (by cell_read) (by cell_read) ep2 (by omega)
  mstep copyWordCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  have pre : List.range (k - i) = List.range (k - (i + 1)) ++ [k - (i + 1)] := by
    rw [show k - i = k - (i + 1) + 1 by omega, List.range_succ]
  refine ⟨⟨by omega, by cell_read, ?_, by cell_read, by cell_read,
    ⟨v (k - (i + 1)), 1 - e * p, out', ?_, xLt, by omega, ?_, by cell_read, by cell_read, ?_⟩,
    ?_, ?_⟩, by omega⟩
  · cell_read [show K + (k - (i + 1)) + 1 = K + (k - i) by omega]
  · rw [pre, List.map_append, List.map_singleton]; exact step
  · cell_read [len', Nat.add_assoc]
  · rw [← hout']
    split_ifs with h
    · refine evPW_snoc (evPW_frame pw fun j hj => by cell_read) ?_
      cell_read
    · exact evPW_frame pw fun j hj => by cell_read
  · refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    exact f
  · refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (Or.inr (by omega))
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    exact same

public theorem oddScanProgram_spec {w C K OB k : ℕ} {v : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 11 ≤ K) (below : K + k ≤ OB) (fits : OB + k + 1 < 2 ^ w)
    (vLt : ∀ r, r < k → v r < 2 ^ w)
    (sorted : ∀ r r', r ≤ r' → r' < k → v r ≤ v r')
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w K)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w OB)))
    (keys : ∀ r, r < k → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (v r)))) :
    MemSpec (oddScanProgram C) m fun c m' ↦
      ∃ out : List ℕ, out = (oddPart ((List.range k).map v)).sort ∧
        out.Pairwise (· < ·) ∧ (∀ y, y ∈ out ↔ y ∈ oddPart ((List.range k).map v)) ∧
        PositionWords OB out m' ∧
        m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w out.length)) ∧
        Keeps (C + 11) OB (OB + k + 1) m m' ∧ Same 0 C m m' ∧ c ≤ 69 * k + 45 := by
  unfold oddScanProgram
  mstep copyWordCell_spec dstCell
  mstep evSubCells_spec (a := k) (b := k) (by cell_read) (by cell_read) le_rfl (by omega)
  mstep copyWordCell_spec (by cell_read)
  mstep addConstCell_spec (a := k - k) (by cell_read)
  refine MemSpec.bind (MemSpec.countdown_const (c := 65) (EvOddInv C K OB k v m) (by omega)
    ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact evOddBody_spec ctrl below fits vLt sorted keys inv
  · refine ⟨le_rfl, by cell_read, ?_, by cell_read, ?_,
      ⟨0, 0, [], ?_, by omega, by simp, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · cell_read [Nat.sub_self]
    · cell_read [Nat.sub_self, Nat.zero_add]
    · simp only [Nat.sub_self, List.range_zero, List.map_nil]; exact evOddState_nil
    · cell_read [List.length_nil]
    · cell_read [Nat.sub_self]
    · cell_read [Nat.sub_self]
    · intro j hj; simp at hj
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ m
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ m
  · rintro c₁ m₂ ⟨⟨-, -, -, c2, -, ⟨prev, p, out, st, prevLt, outLen, c3, c4, c5, pw⟩, f, same⟩,
      cost⟩
    simp only [Nat.sub_zero] at st outLen
    obtain ⟨fs, fm⟩ := evOddState_final st
    have p2 : p < 2 := by rw [st.1]; exact Nat.mod_lt _ (by norm_num)
    have finLen : (if p = 1 then out ++ [prev] else out).length = out.length + p := by
      split_ifs with h
      · simp [h]
      · simp; omega
    mstep storeWordDeref_spec (p := OB + out.length) c4 c3
    mstep order74AddCells_spec (a := OB + out.length) (b := p) (by cell_read) (by cell_read)
    mlast evSubCells_spec (a := OB + out.length + p) (b := OB) (by cell_read) (by cell_read)
      (by omega) (by omega)
    refine ⟨_, eq_sort_of_sorted fs fm, fs, fm, ?_, ?_, ?_, ?_, by omega⟩
    · split_ifs with h
      · refine evPW_snoc (evPW_frame pw fun j hj => by cell_read) ?_
        cell_read
      · exact evPW_frame pw fun j hj => by cell_read
    · cell_read [finLen, show OB + out.length + p - OB = out.length + p by omega]
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same

#print axioms evEqCells_spec
#print axioms evSubCells_spec
#print axioms evPW_frame
#print axioms evPW_snoc
#print axioms evOddBody_spec
#print axioms oddScanProgram_spec

public theorem evRPW_get {w : ℕ} {mem : Mem w} :
    ∀ {p : ℕ} {l : List (ℕ × ℕ)}, RunPairWords mem p l → ∀ j (hj : j < l.length),
      mem (BitVec.ofNat w (p + 3 * j)) = some (.word (BitVec.ofNat w l[j].1)) ∧
      mem (BitVec.ofNat w (p + 3 * j + 1)) = some (.word (BitVec.ofNat w l[j].2))
  | _, [], _, j, hj => by simp at hj
  | p, (lo, hi) :: tail, h, j, hj => by
    obtain ⟨-, -, hlo, hhi, rest⟩ := h
    cases j with
    | zero => exact ⟨by simpa using hlo, by simpa using hhi⟩
    | succ j =>
      obtain ⟨a, b⟩ := evRPW_get rest j (by simpa using hj)
      refine ⟨?_, ?_⟩
      · rw [show p + 3 * (j + 1) = p + 3 + 3 * j by ring]; simpa using a
      · rw [show p + 3 * (j + 1) + 1 = p + 3 + 3 * j + 1 by ring]; simpa using b

public theorem evRPW_frame {w : ℕ} {mem mem' : Mem w} :
    ∀ {p : ℕ} {l : List (ℕ × ℕ)}, RunPairWords mem p l →
      (∀ a, p ≤ a → a < p + 3 * l.length → mem' (BitVec.ofNat w a) = mem (BitVec.ofNat w a)) →
      RunPairWords mem' p l
  | _, [], _, _ => trivial
  | p, (lo, hi) :: tail, h, fr => by
    obtain ⟨hl, hh, hlo, hhi, rest⟩ := h
    refine ⟨hl, hh, ?_, ?_, evRPW_frame rest fun a h1 h2 => fr a (by omega) ?_⟩
    · rw [fr p le_rfl (by simp only [List.length_cons]; omega)]; exact hlo
    · rw [fr (p + 1) (by omega) (by simp only [List.length_cons]; omega)]; exact hhi
    · simp only [List.length_cons] at h2 ⊢; omega

public theorem evRPW_of_get {w : ℕ} {mem : Mem w} :
    ∀ {p : ℕ} {l : List (ℕ × ℕ)}, (∀ r ∈ l, r.1 < 2 ^ w ∧ r.2 < 2 ^ w) →
      (∀ j (hj : j < l.length),
        mem (BitVec.ofNat w (p + 3 * j)) = some (.word (BitVec.ofNat w l[j].1)) ∧
        mem (BitVec.ofNat w (p + 3 * j + 1)) = some (.word (BitVec.ofNat w l[j].2))) →
      RunPairWords mem p l
  | _, [], _, _ => trivial
  | p, (lo, hi) :: tail, lt, h => by
    have h0 := h 0 (by simp)
    refine ⟨(lt (lo, hi) (by simp)).1, (lt (lo, hi) (by simp)).2, by simpa using h0.1, by simpa using h0.2,
      evRPW_of_get (fun r hr => lt r (by simp [hr])) fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    refine ⟨?_, ?_⟩
    · rw [show p + 3 + 3 * j = p + 3 * (j + 1) by ring]; simpa using this.1
    · rw [show p + 3 + 3 * j + 1 = p + 3 * (j + 1) + 1 by ring]; simpa using this.2

#print axioms evRPW_get
#print axioms evRPW_frame
#print axioms evRPW_of_get

public theorem evRunEndpoints_append (a b : List (ℕ × ℕ)) :
    runEndpoints (a ++ b) = runEndpoints a ++ runEndpoints b := by
  simp [runEndpoints, List.flatMap_append]

@[expose] public def evRowEvents (W : ℕ) (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) : List ℕ :=
  (List.range M).flatMap (fun s => packRow W s (runEndpoints (runs s)))

@[expose] public def evRunTotal (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) : ℕ :=
  ∑ s ∈ Finset.range M, (runs s).length

public theorem evRowEvents_succ (W : ℕ) (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    evRowEvents W runs (M + 1) = evRowEvents W runs M ++ packRow W M (runEndpoints (runs M)) := by
  simp [evRowEvents, List.range_succ, List.flatMap_append]

public theorem evRunTotal_succ (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    evRunTotal runs (M + 1) = evRunTotal runs M + (runs M).length := by
  simp [evRunTotal, Finset.sum_range_succ]

public theorem evRowEvents_length (W : ℕ) (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    (evRowEvents W runs M).length = 2 * evRunTotal runs M := by
  induction M with
  | zero => simp [evRowEvents, evRunTotal]
  | succ M ih =>
    rw [evRowEvents_succ, List.length_append, ih, evRunTotal_succ]
    simp [packRow, runEndpoints_length]
    ring

public theorem evRunTotal_mono (runs : ℕ → List (ℕ × ℕ)) {s M : ℕ} (h : s ≤ M) :
    evRunTotal runs s ≤ evRunTotal runs M :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

#print axioms evRunEndpoints_append
#print axioms evRowEvents_succ
#print axioms evRowEvents_length
#print axioms evRunTotal_mono
#print axioms evRunTotal_succ

@[expose] public def evRunBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 5) 0 (C + 7))
  (.seq (order74OpCells .add (C + 7) (C + 4) (C + 7))
  (.seq (storeWordDeref (C + 7) (C + 3) 0)
  (.seq (derefWordCell (C + 5) 1 (C + 7))
  (.seq (order74OpCells .add (C + 7) (C + 4) (C + 7))
  (.seq (storeWordDeref (C + 7) (C + 3) 1)
  (.seq (addConstCell (C + 3) (C + 3) 2)
  (.seq (addConstCell (C + 5) (C + 5) 3) (subConstCell (C + 6) (C + 6) 1))))))))

@[expose] public def evRowBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 5))
  (.seq (derefWordCell (C + 1) 1 (C + 6))
  (.seq (whileCell (C + 6) (evRunBody C))
  (.seq (order74OpCells .add (C + 4) (C + 4) (C + 2))
  (.seq (addConstCell (C + 1) (C + 1) 2) (subConstCell C C 1)))))

@[expose] public def runsToEventsProgram (C : ℕ) : Stmt :=
  .seq (order74OpCells .sub (C + 4) C C) (whileCell C (evRowBody C))

public theorem evRunLoop_spec {w C P cur W s : ℕ} {rs : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 9 ≤ P) (runsBelow : P + 3 * rs.length ≤ cur)
    (fits : cur + 2 * rs.length < 2 ^ w)
    (cntCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w rs.length)))
    (ptrCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w P)))
    (curCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w cur)))
    (baseCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (s * W))))
    (data : RunPairWords m P rs) :
    MemSpec (whileCell (C + 6) (evRunBody C)) m fun c m' ↦
      PositionWords cur (packRow W s (runEndpoints rs)) m' ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (cur + 2 * rs.length))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (s * W))) ∧
      Keeps (C + 9) cur (cur + 2 * rs.length) m m' ∧ Same 0 (C + 3) m m' ∧
      c ≤ 64 * rs.length + 3 := by
  have get := evRPW_get data
  refine MemSpec.mono (MemSpec.countdown_const (c := 60)
    (fun j m' ↦ j ≤ rs.length ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (P + 3 * (rs.length - j)))) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (cur + 2 * (rs.length - j)))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (s * W))) ∧
      PositionWords cur (packRow W s (runEndpoints (rs.take (rs.length - j)))) m' ∧
      Keeps (C + 9) cur (cur + 2 * rs.length) m m' ∧ Same 0 (C + 3) m m')
    (by omega) ?_ ?_ (N := rs.length) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, c6, c5, c3, c4, pw, f, same⟩
    have dlt : rs.length - (j + 1) < rs.length := by omega
    obtain ⟨glo, ghi⟩ := get _ dlt
    generalize hd : rs.length - (j + 1) = d at dlt glo ghi c5 c3 pw
    have hd' : rs.length - j = d + 1 := by omega
    have rlo : m₁ (BitVec.ofNat w (P + 3 * d + 0)) = some (.word (BitVec.ofNat w rs[d].1)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact glo
    have rhi : m₁ (BitVec.ofNat w (P + 3 * d + 1)) = some (.word (BitVec.ofNat w rs[d].2)) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact ghi
    have plen : (packRow W s (runEndpoints (rs.take d))).length = 2 * d := by
      simp [packRow, runEndpoints_length, List.length_take]; omega
    unfold evRunBody
    mstep derefWordCell_spec c5 rlo
    mstep order74AddCells_spec (a := s * W) (b := rs[d].1) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := cur + 2 * d) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := P + 3 * d) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (a := s * W) (b := rs[d].2) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := cur + 2 * d) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, by cell_read, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [hd', show P + 3 * d + 3 = P + 3 * (d + 1) by ring]
    · cell_read [hd', show cur + 2 * d + 2 = cur + 2 * (d + 1) by ring]
    · rw [hd', List.take_succ_eq_append_getElem dlt, evRunEndpoints_append]
      simp only [packRow, List.map_append] at pw ⊢
      simp only [packRow] at plen
      refine positionWords_append (evPW_frame pw fun i hi => by rw [plen] at hi; cell_read) ?_
      intro i hi
      have hi2 : i < 2 := by simpa [runEndpoints] using hi
      rw [show (List.map (fun i => s * W + i) (List.take d rs |> runEndpoints)).length = 2 * d by
        simpa [packRow] using plen]
      interval_cases i
      · simp only [runEndpoints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil, List.getElem_cons_zero, Nat.add_zero]
        cell_read
      · simp only [runEndpoints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_cons, List.map_nil, List.getElem_cons_succ, List.getElem_cons_zero]
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · refine ⟨le_rfl, cntCell, ?_, ?_, baseCell, ?_, Keeps.refl _ _ _ m, Same.refl _ _ m⟩
    · simpa using ptrCell
    · simpa using curCell
    · intro i hi; simp [packRow, runEndpoints] at hi
  · rintro c m' ⟨⟨-, -, -, c3, c4, pw, f, same⟩, hc⟩
    simp only [Nat.sub_zero, List.take_length] at c3 pw
    exact ⟨pw, c3, c4, f, same, by omega⟩

#print axioms evRunLoop_spec

@[expose] public def EvRowsInv {w : ℕ} (C D EB W M : ℕ) (runs : ℕ → List (ℕ × ℕ)) (m : Mem w)
    (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ M ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (D + 2 * (M - i)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w W)) ∧
  m' (BitVec.ofNat w (C + 3)) =
    some (.word (BitVec.ofNat w (EB + 2 * evRunTotal runs (M - i)))) ∧
  m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w ((M - i) * W))) ∧
  PositionWords EB (evRowEvents W runs (M - i)) m' ∧
  Keeps (C + 9) EB (EB + 2 * evRunTotal runs M) m m' ∧ Same 0 C m m'

public theorem evRowBody_spec {w C D EB W M i : ℕ} {ptr : ℕ → ℕ} {runs : ℕ → List (ℕ × ℕ)}
    {m m₁ : Mem w}
    (ctrl : C + 9 ≤ D) (dirBelow : D + 2 * M ≤ EB)
    (runsAt : ∀ s, s < M → C + 9 ≤ ptr s ∧ ptr s + 3 * (runs s).length ≤ EB)
    (fits : EB + 2 * evRunTotal runs M < 2 ^ w)
    (dir : ∀ s, s < M →
      m (BitVec.ofNat w (D + 2 * s)) = some (.word (BitVec.ofNat w (ptr s))) ∧
      m (BitVec.ofNat w (D + 2 * s + 1)) = some (.word (BitVec.ofNat w (runs s).length)))
    (data : ∀ s, s < M → RunPairWords m (ptr s) (runs s))
    (inv : EvRowsInv C D EB W M runs m (i + 1) m₁) :
    MemSpec (evRowBody C) m₁ fun c m' ↦
      EvRowsInv C D EB W M runs m i m' ∧ c ≤ 64 * (runs (M - (i + 1))).length + 36 := by
  obtain ⟨hi, c0, c1, c2, c3, c4, pw, f, same⟩ := inv
  generalize hs : M - (i + 1) = s at c1 c3 c4 pw ⊢
  have hs' : M - i = s + 1 := by omega
  have sM : s < M := by omega
  obtain ⟨dp, dc⟩ := dir s sM
  obtain ⟨pl, pu⟩ := runsAt s sM
  have tot : evRunTotal runs s + (runs s).length ≤ evRunTotal runs M := by
    rw [← evRunTotal_succ]; exact evRunTotal_mono runs (by omega)
  have rd0 : m₁ (BitVec.ofNat w (D + 2 * s + 0)) = some (.word (BitVec.ofNat w (ptr s))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact dp
  have rd1 : m₁ (BitVec.ofNat w (D + 2 * s + 1)) =
      some (.word (BitVec.ofNat w (runs s).length)) := by
    rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact dc
  unfold evRowBody
  mstep derefWordCell_spec c1 rd0
  mstep derefWordCell_spec (p := D + 2 * s) (by cell_read) (by cell_read)
  refine MemSpec.bind (evRunLoop_spec (P := ptr s) (cur := EB + 2 * evRunTotal runs s) (W := W)
    (s := s) (rs := runs s) (by omega) (by omega) (by omega) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (evRPW_frame (data s sM) fun a h1 h2 => ?_)) ?_
  · have := f.read (i := a) (by omega) (by omega) (Or.inl (by omega))
    cell_read
  rintro c₂ m₂ ⟨pw2, c3', c4', f2, same2, cost2⟩
  have keep2 : ∀ x, x < 2 ^ w → C + 9 ≤ x → x < EB + 2 * evRunTotal runs s →
      m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := fun x h1 h2 h3 => by
    rw [f2.read h1 h2 (Or.inl h3)]; cell_read
  have low : ∀ x, x < C + 3 → m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := fun x hx => by
    rw [same2.read (by omega) (by omega) hx]; cell_read
  have r0 := (low C (by omega)).trans c0
  have r1 := (low (C + 1) (by omega)).trans c1
  have r2 := (low (C + 2) (by omega)).trans c2
  mstep order74AddCells_spec (a := s * W) (b := W) c4' r2
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨⟨by omega, by cell_read, ?_, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [hs']; cell_read [show D + 2 * s + 2 = D + 2 * (s + 1) by ring]
  · rw [hs', show EB + 2 * evRunTotal runs (s + 1) =
      EB + 2 * evRunTotal runs s + 2 * (runs s).length by rw [evRunTotal_succ]; ring]
    cell_read
  · rw [hs', show (s + 1) * W = s * W + W by ring]; cell_read
  · rw [hs', evRowEvents_succ]
    refine positionWords_append (evPW_frame pw fun j hj => ?_) ?_
    · rw [evRowEvents_length] at hj
      have := keep2 (EB + j) (by omega) (by omega) (by omega)
      cell_read
    · rw [evRowEvents_length]
      exact evPW_frame pw2 fun j hj => by
        simp only [packRow, List.length_map, runEndpoints_length] at hj
        cell_read
  · refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine f.trans (Keeps.trans ?_ (f2.mono le_rfl (by omega) (by omega)))
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    exact Keeps.refl _ _ _ m₁
  · refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine same.trans (Same.trans ?_ (same2.mono le_rfl (by omega)))
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    exact Same.refl _ _ m₁

public theorem evRowCost_sum (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    ∑ i ∈ Finset.range M, (64 * (runs (M - (i + 1))).length + 36 + 4) =
      64 * evRunTotal runs M + 40 * M := by
  have h := Finset.sum_range_reflect (fun s => (runs s).length) M
  have e : ∑ i ∈ Finset.range M, (runs (M - (i + 1))).length =
      ∑ j ∈ Finset.range M, (runs (M - 1 - j)).length :=
    Finset.sum_congr rfl fun i _ => by rw [show M - (i + 1) = M - 1 - i by omega]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  rw [e, h, evRunTotal]
  ring

public theorem runsToEventsProgram_spec {w C D EB W M : ℕ} {ptr : ℕ → ℕ}
    {runs : ℕ → List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 9 ≤ D) (dirBelow : D + 2 * M ≤ EB)
    (runsAt : ∀ s, s < M → C + 9 ≤ ptr s ∧ ptr s + 3 * (runs s).length ≤ EB)
    (fits : EB + 2 * evRunTotal runs M < 2 ^ w)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w M)))
    (dirCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w D)))
    (mulCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w W)))
    (outCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w EB)))
    (dir : ∀ s, s < M →
      m (BitVec.ofNat w (D + 2 * s)) = some (.word (BitVec.ofNat w (ptr s))) ∧
      m (BitVec.ofNat w (D + 2 * s + 1)) = some (.word (BitVec.ofNat w (runs s).length)))
    (data : ∀ s, s < M → RunPairWords m (ptr s) (runs s)) :
    MemSpec (runsToEventsProgram C) m fun c m' ↦
      PositionWords EB (evRowEvents W runs M) m' ∧
      (evRowEvents W runs M).length = 2 * evRunTotal runs M ∧
      m' (BitVec.ofNat w (C + 3)) =
        some (.word (BitVec.ofNat w (EB + 2 * evRunTotal runs M))) ∧
      Keeps (C + 9) EB (EB + 2 * evRunTotal runs M) m m' ∧ Same 0 C m m' ∧
      c ≤ 64 * evRunTotal runs M + 40 * M + 10 := by
  unfold runsToEventsProgram
  mstep evSubCells_spec (a := M) (b := M) cntCell cntCell le_rfl (by omega)
  refine MemSpec.mono (MemSpec.countdown (EvRowsInv C D EB W M runs m)
    (fun i ↦ 64 * (runs (M - (i + 1))).length + 36) (by omega) ?_ ?_ (N := M) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact evRowBody_spec ctrl dirBelow runsAt fits dir data inv
  · refine ⟨le_rfl, by cell_read, ?_, by cell_read, ?_, ?_, ?_, ?_, ?_⟩
    · cell_read [Nat.sub_self]
    · cell_read [Nat.sub_self, evRunTotal, Finset.range_zero, Finset.sum_empty]
    · cell_read [Nat.sub_self, Nat.zero_mul]
    · intro j hj; simp [evRowEvents] at hj
    · exact Keeps.update (Keeps.refl _ _ _ m) (by omega) (by omega)
    · exact Same.update (Same.refl _ _ m) (by omega) (by omega)
  · rintro c m' ⟨⟨-, -, -, -, c3, -, pw, f, same⟩, cost⟩
    simp only [Nat.sub_zero] at c3 pw
    have := evRowCost_sum runs M
    exact ⟨pw, evRowEvents_length W runs M, c3, f, same, by omega⟩

#print axioms evRowBody_spec
#print axioms evRowCost_sum
#print axioms runsToEventsProgram_spec

@[expose] public def evRowCount (key : ℕ → ℕ) (W P s : ℕ) : ℕ :=
  ((List.range P).filter (fun u => key (2 * u) / W = s)).length

@[expose] public def evRowStart (key : ℕ → ℕ) (W P s : ℕ) : ℕ :=
  ∑ s' ∈ Finset.range s, evRowCount key W P s'

public theorem evRowCount_succ (key : ℕ → ℕ) (W t s : ℕ) :
    evRowCount key W (t + 1) s = evRowCount key W t s + if key (2 * t) / W = s then 1 else 0 := by
  unfold evRowCount
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : key (2 * t) / W = s <;> simp [h]

public theorem evRowStart_le (key : ℕ → ℕ) (W P M : ℕ) : evRowStart key W P M ≤ P := by
  induction P with
  | zero => simp [evRowStart, evRowCount]
  | succ P ih =>
    unfold evRowStart at ih ⊢
    simp only [evRowCount_succ, Finset.sum_add_distrib]
    have : ∑ s ∈ Finset.range M, (if key (2 * P) / W = s then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]; split <;> omega
    omega

public theorem evRowStart_succ (key : ℕ → ℕ) (W P s : ℕ) :
    evRowStart key W P (s + 1) = evRowStart key W P s + evRowCount key W P s := by
  simp [evRowStart, Finset.sum_range_succ]

@[expose] public def evZeroBody (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 9) (C + 7) 1)
  (.seq (addConstCell (C + 7) (C + 7) 2) (subConstCell C C 1))

@[expose] public def evPairBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 7) 0 (C + 9))
  (.seq (derefWordCell (C + 7) 1 (C + 10))
  (.seq (order74OpCells .rem (C + 11) (C + 9) (C + 4))
  (.seq (storeWordDeref (C + 11) (C + 8) 0)
  (.seq (order74OpCells .rem (C + 11) (C + 10) (C + 4))
  (.seq (storeWordDeref (C + 11) (C + 8) 1)
  (.seq (order74OpCells .div (C + 11) (C + 9) (C + 4))
  (.seq (order74OpCells .add (C + 12) (C + 5) (C + 11))
  (.seq (order74OpCells .add (C + 12) (C + 12) (C + 11))
  (.seq (derefWordCell (C + 12) 1 (C + 11))
  (.seq (addConstCell (C + 11) (C + 11) 1)
  (.seq (storeWordDeref (C + 11) (C + 12) 1)
  (.seq (addConstCell (C + 7) (C + 7) 2)
  (.seq (addConstCell (C + 8) (C + 8) 3) (subConstCell C C 1))))))))))))))

@[expose] public def evHeadBody (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 8) (C + 7) 0)
  (.seq (derefWordCell (C + 7) 1 (C + 11))
  (.seq (bumpCell (C + 8) (C + 8) (C + 11) 3)
  (.seq (addConstCell (C + 7) (C + 7) 2) (subConstCell C C 1))))

@[expose] public def decodeRowsProgram (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 1) C)
  (.seq (copyWordCell (C + 5) (C + 7))
  (.seq (order74OpCells .sub (C + 9) (C + 1) (C + 1))
  (.seq (whileCell C (evZeroBody C))
  (.seq (halveCell C (C + 2))
  (.seq (copyWordCell (C + 3) (C + 7))
  (.seq (copyWordCell (C + 6) (C + 8))
  (.seq (whileCell C (evPairBody C))
  (.seq (copyWordCell (C + 1) C)
  (.seq (copyWordCell (C + 5) (C + 7))
  (.seq (copyWordCell (C + 6) (C + 8)) (whileCell C (evHeadBody C))))))))))))

public theorem evZeroLoop_spec {w C HD M : ℕ} {m : Mem w}
    (ctrl : C + 13 ≤ HD) (fits : HD + 2 * M < 2 ^ w)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w M)))
    (curCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w HD)))
    (zeroCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w 0))) :
    MemSpec (whileCell C (evZeroBody C)) m fun c m' ↦
      (∀ s, s < M → m' (BitVec.ofNat w (HD + 2 * s + 1)) = some (.word (BitVec.ofNat w 0))) ∧
      Keeps (C + 13) HD (HD + 2 * M) m m' ∧ Same 0 C m m' ∧ Same (C + 1) (C + 7) m m' ∧
      c ≤ 23 * M + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 19)
    (fun j m' ↦ j ≤ M ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (HD + 2 * (M - j)))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w 0)) ∧
      (∀ s, s < M - j → m' (BitVec.ofNat w (HD + 2 * s + 1)) = some (.word (BitVec.ofNat w 0))) ∧
      Keeps (C + 13) HD (HD + 2 * M) m m' ∧ Same 0 C m m' ∧ Same (C + 1) (C + 7) m m')
    (by omega) ?_ ?_ (N := M) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, c0, c7, c9, done, f, same, mid⟩
    unfold evZeroBody
    mstep storeWordDeref_spec (p := HD + 2 * (M - (j + 1))) c9 c7
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, by cell_read, fun s hs => ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show HD + 2 * (M - (j + 1)) + 2 = HD + 2 * (M - j) by omega]
    · by_cases e : s = M - (j + 1)
      · subst e; cell_read
      · have := done s (by omega)
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact mid
  · exact ⟨le_rfl, cntCell, by simpa using curCell, zeroCell, fun s hs => by omega,
      Keeps.refl _ _ _ m, Same.refl _ _ m, Same.refl _ _ m⟩
  · rintro c m' ⟨⟨-, -, -, -, done, f, same, mid⟩, hc⟩
    exact ⟨fun s hs => done s (by omega), f, same, mid, by omega⟩

public theorem evPairLoop_spec {w C K L HD OR M W P : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 13 ≤ K) (keysBelow : K + L ≤ HD) (headBelow : HD + 2 * M ≤ OR)
    (fits : OR + 3 * P < 2 ^ w) (pairs : 2 * P ≤ L) (Wpos : 0 < W) (WLt : W < 2 ^ w)
    (keyLt : ∀ r, r < L → key r < 2 ^ w) (rowLt : ∀ u, u < P → key (2 * u) / W < M)
    (keys : ∀ r, r < L → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (key r))))
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w P)))
    (WCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W)))
    (HDCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HD)))
    (curCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w K)))
    (outCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w OR)))
    (zeros : ∀ s, s < M → m (BitVec.ofNat w (HD + 2 * s + 1)) = some (.word (BitVec.ofNat w 0))) :
    MemSpec (whileCell C (evPairBody C)) m fun c m' ↦
      (∀ u, u < P →
        m' (BitVec.ofNat w (OR + 3 * u)) = some (.word (BitVec.ofNat w (key (2 * u) % W))) ∧
        m' (BitVec.ofNat w (OR + 3 * u + 1)) =
          some (.word (BitVec.ofNat w (key (2 * u + 1) % W)))) ∧
      (∀ s, s < M → m' (BitVec.ofNat w (HD + 2 * s + 1)) =
        some (.word (BitVec.ofNat w (evRowCount key W P s)))) ∧
      Keeps (C + 13) HD (OR + 3 * P) m m' ∧ Same 0 C m m' ∧ Same (C + 1) (C + 7) m m' ∧
      c ≤ 105 * P + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 101)
    (fun j m' ↦ j ≤ P ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (K + 2 * (P - j)))) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (OR + 3 * (P - j)))) ∧
      (∀ u, u < P - j →
        m' (BitVec.ofNat w (OR + 3 * u)) = some (.word (BitVec.ofNat w (key (2 * u) % W))) ∧
        m' (BitVec.ofNat w (OR + 3 * u + 1)) =
          some (.word (BitVec.ofNat w (key (2 * u + 1) % W)))) ∧
      (∀ s, s < M → m' (BitVec.ofNat w (HD + 2 * s + 1)) =
        some (.word (BitVec.ofNat w (evRowCount key W (P - j) s)))) ∧
      Keeps (C + 13) HD (OR + 3 * P) m m' ∧ Same 0 C m m' ∧ Same (C + 1) (C + 7) m m')
    (by omega) ?_ ?_ (N := P) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, c0, c7, c8, done, cnts, f, same, mid⟩
    generalize ht : P - (j + 1) = t at c7 c8 done cnts
    have ht' : P - j = t + 1 := by omega
    have tP : t < P := by omega
    have r4 : m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W)) := by
      rw [mid.read (by omega) (by omega) (by omega)]; exact WCell
    have r5 : m₁ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HD)) := by
      rw [mid.read (by omega) (by omega) (by omega)]; exact HDCell
    have ka : m₁ (BitVec.ofNat w (K + 2 * t + 0)) = some (.word (BitVec.ofNat w (key (2 * t)))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact keys _ (by omega)
    have kb : m₁ (BitVec.ofNat w (K + 2 * t + 1)) =
        some (.word (BitVec.ofNat w (key (2 * t + 1)))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]
      rw [show K + 2 * t + 1 = K + (2 * t + 1) by ring]; exact keys _ (by omega)
    have aLt := keyLt (2 * t) (by omega)
    have bLt := keyLt (2 * t + 1) (by omega)
    have rowM := rowLt t tP
    generalize hrow : key (2 * t) / W = row at rowM
    have cntRow := cnts row rowM
    have cntLe : evRowCount key W t row ≤ t := by
      unfold evRowCount
      exact (List.length_filter_le _ _).trans (by simp)
    have rowAddr : HD + row + row + 1 = HD + 2 * row + 1 := by ring
    unfold evPairBody
    mstep derefWordCell_spec c7 ka
    mstep derefWordCell_spec (p := K + 2 * t) (by cell_read) (by cell_read)
    mstep order74RemCells_spec (a := key (2 * t)) (b := W) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := OR + 3 * t) (by cell_read) (by cell_read)
    mstep order74RemCells_spec (a := key (2 * t + 1)) (b := W) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := OR + 3 * t) (by cell_read) (by cell_read)
    mstep order74DivCells_spec (a := key (2 * t)) (b := W) (by cell_read) (by cell_read)
    rw [hrow]
    mstep order74AddCells_spec (a := HD) (b := row) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (a := HD + row) (b := row) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := HD + row + row) (by cell_read) (by cell_read [rowAddr])
    mstep addConstCell_spec (by cell_read)
    mstep storeWordDeref_spec (p := HD + row + row) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, fun u hu => ?_, fun s hs => ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [ht', show K + 2 * t + 2 = K + 2 * (t + 1) by ring]
    · cell_read [ht', show OR + 3 * t + 3 = OR + 3 * (t + 1) by ring]
    · rw [ht'] at hu
      by_cases e : u = t
      · subst e
        exact ⟨by cell_read, by cell_read⟩
      · obtain ⟨d1, d2⟩ := done u (by omega)
        exact ⟨by cell_read, by cell_read⟩
    · rw [ht', evRowCount_succ, hrow]
      by_cases e : s = row
      · subst e
        simp only [↓reduceIte]
        cell_read [rowAddr]
      · have := cnts s hs
        simp only [Ne.symm e, ↓reduceIte, Nat.add_zero]
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact mid
  · refine ⟨le_rfl, cntCell, by simpa using curCell, by simpa using outCell,
      fun u hu => by omega, fun s hs => ?_, Keeps.refl _ _ _ m, Same.refl _ _ m, Same.refl _ _ m⟩
    simpa [evRowCount] using zeros s hs
  · rintro c m' ⟨⟨-, -, -, -, done, cnts, f, same, mid⟩, hc⟩
    simp only [Nat.sub_zero] at done cnts
    exact ⟨done, cnts, f, same, mid, by omega⟩

public theorem evHeadLoop_spec {w C HD OR M : ℕ} {cnt : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 13 ≤ HD) (fits : HD + 2 * M < 2 ^ w)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w M)))
    (curCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w HD)))
    (outCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w OR)))
    (cnts : ∀ s, s < M → m (BitVec.ofNat w (HD + 2 * s + 1)) =
      some (.word (BitVec.ofNat w (cnt s)))) :
    MemSpec (whileCell C (evHeadBody C)) m fun c m' ↦
      (∀ s, s < M →
        m' (BitVec.ofNat w (HD + 2 * s)) =
          some (.word (BitVec.ofNat w (OR + 3 * ∑ s' ∈ Finset.range s, cnt s'))) ∧
        m' (BitVec.ofNat w (HD + 2 * s + 1)) = some (.word (BitVec.ofNat w (cnt s)))) ∧
      Keeps (C + 13) HD (HD + 2 * M) m m' ∧ Same 0 C m m' ∧ Same (C + 1) (C + 7) m m' ∧
      c ≤ 40 * M + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 36)
    (fun j m' ↦ j ≤ M ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (HD + 2 * (M - j)))) ∧
      m' (BitVec.ofNat w (C + 8)) =
        some (.word (BitVec.ofNat w (OR + 3 * ∑ s' ∈ Finset.range (M - j), cnt s'))) ∧
      (∀ s, s < M - j → m' (BitVec.ofNat w (HD + 2 * s)) =
        some (.word (BitVec.ofNat w (OR + 3 * ∑ s' ∈ Finset.range s, cnt s')))) ∧
      (∀ s, s < M → m' (BitVec.ofNat w (HD + 2 * s + 1)) = some (.word (BitVec.ofNat w (cnt s)))) ∧
      Keeps (C + 13) HD (HD + 2 * M) m m' ∧ Same 0 C m m' ∧ Same (C + 1) (C + 7) m m')
    (by omega) ?_ ?_ (N := M) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, c0, c7, c8, done, cs, f, same, mid⟩
    generalize ht : M - (j + 1) = t at c7 c8 done
    have ht' : M - j = t + 1 := by omega
    have tM : t < M := by omega
    unfold evHeadBody
    mstep storeWordDeref_spec (p := HD + 2 * t) c8 c7
    mstep derefWordCell_spec (p := HD + 2 * t) (by cell_read) (by have := cs t tM; cell_read)
    mstep bumpCell_spec (mult := 3) (a := OR + 3 * ∑ s' ∈ Finset.range t, cnt s') (b := cnt t)
      (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, fun s hs => ?_, fun s hs => ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [ht', show HD + 2 * t + 2 = HD + 2 * (t + 1) by ring]
    · cell_read [ht', Finset.sum_range_succ, Nat.mul_add, Nat.add_assoc]
    · rw [ht'] at hs
      by_cases e : s = t
      · subst e; cell_read
      · have := done s (by omega)
        cell_read
    · have := cs s hs
      cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact mid
  · exact ⟨le_rfl, cntCell, by simpa using curCell, by simpa using outCell, fun s hs => by omega,
      cnts, Keeps.refl _ _ _ m, Same.refl _ _ m, Same.refl _ _ m⟩
  · rintro c m' ⟨⟨-, -, -, -, done, cs, f, same, mid⟩, hc⟩
    simp only [Nat.sub_zero] at done
    exact ⟨fun s hs => ⟨done s hs, cs s hs⟩, f, same, mid, by omega⟩

#print axioms evRowCount_succ
#print axioms evRowStart_le
#print axioms evRowStart_succ
#print axioms evZeroLoop_spec
#print axioms evPairLoop_spec
#print axioms evHeadLoop_spec

public theorem decodeRowsProgram_spec {w C K L HD OR M W : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 13 ≤ K) (keysBelow : K + L ≤ HD) (headBelow : HD + 2 * M ≤ OR)
    (fits : OR + 3 * (L / 2) < 2 ^ w) (Wpos : 0 < W) (WLt : W < 2 ^ w)
    (keyLt : ∀ r, r < L → key r < 2 ^ w) (rowLt : ∀ u, u < L / 2 → key (2 * u) / W < M)
    (keys : ∀ r, r < L → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (key r))))
    (MCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w M)))
    (LCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w L)))
    (KCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w K)))
    (WCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W)))
    (HDCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HD)))
    (ORCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w OR))) :
    MemSpec (decodeRowsProgram C) m fun c m' ↦
      (∀ u, u < L / 2 →
        m' (BitVec.ofNat w (OR + 3 * u)) = some (.word (BitVec.ofNat w (key (2 * u) % W))) ∧
        m' (BitVec.ofNat w (OR + 3 * u + 1)) =
          some (.word (BitVec.ofNat w (key (2 * u + 1) % W)))) ∧
      (∀ s, s < M →
        m' (BitVec.ofNat w (HD + 2 * s)) =
          some (.word (BitVec.ofNat w (OR + 3 * evRowStart key W (L / 2) s))) ∧
        m' (BitVec.ofNat w (HD + 2 * s + 1)) =
          some (.word (BitVec.ofNat w (evRowCount key W (L / 2) s)))) ∧
      Keeps (C + 13) HD (OR + 3 * (L / 2)) m m' ∧ Same 0 C m m' ∧
      c ≤ 63 * M + 105 * (L / 2) + 50 := by
  unfold decodeRowsProgram
  mstep copyWordCell_spec MCell
  mstep copyWordCell_spec (by cell_read)
  mstep evSubCells_spec (a := M) (b := M) (by cell_read) (by cell_read) le_rfl (by omega)
  refine MemSpec.bind (evZeroLoop_spec (HD := HD) (M := M) (by omega) (by omega) (by cell_read)
    (by cell_read) (by cell_read [Nat.sub_self])) ?_
  rintro c₁ m₁ ⟨zs, f1, s1, mid1, cost1⟩
  have r1 : ∀ x, C + 1 ≤ x → x < C + 7 → m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x h1 h2 => by rw [mid1.read (by omega) h1 h2]; cell_read
  mstep halveCell_spec (a := L) ((r1 (C + 2) (by omega) (by omega)).trans LCell)
  mstep copyWordCell_spec (by have := (r1 (C + 3) (by omega) (by omega)).trans KCell; cell_read)
  mstep copyWordCell_spec (by have := (r1 (C + 6) (by omega) (by omega)).trans ORCell; cell_read)
  have k1 : ∀ x, x < 2 ^ w → C + 13 ≤ x → x < HD →
      m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) := fun x h1 h2 h3 => by
    rw [f1.read h1 h2 (Or.inl h3)]; cell_read
  refine MemSpec.bind (evPairLoop_spec (P := L / 2) (key := key) ctrl keysBelow headBelow fits
    (by omega) Wpos WLt keyLt rowLt (fun r hr => ?_) (by cell_read)
    (by have := (r1 (C + 4) (by omega) (by omega)).trans WCell; cell_read)
    (by have := (r1 (C + 5) (by omega) (by omega)).trans HDCell; cell_read)
    (by cell_read) (by cell_read) (fun s hs => by have := zs s hs; cell_read)) ?_
  · have := (k1 (K + r) (by omega) (by omega) (by omega)).trans (keys r hr)
    cell_read
  rintro c₃ m₃ ⟨runs, cnts, f3, s3, mid3, cost3⟩
  have r3 : ∀ x, C + 1 ≤ x → x < C + 7 → m₃ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x h1 h2 => by rw [mid3.read (by omega) h1 h2]; have := r1 x h1 h2; cell_read
  mstep copyWordCell_spec ((r3 (C + 1) (by omega) (by omega)).trans MCell)
  mstep copyWordCell_spec (by have := (r3 (C + 5) (by omega) (by omega)).trans HDCell; cell_read)
  mstep copyWordCell_spec (by have := (r3 (C + 6) (by omega) (by omega)).trans ORCell; cell_read)
  refine MemSpec.mono (evHeadLoop_spec (cnt := evRowCount key W (L / 2)) (HD := HD) (M := M)
    (OR := OR) (by omega) (by omega) (by cell_read) (by cell_read) (by cell_read)
    (fun s hs => by have := cnts s hs; cell_read)) ?_
  rintro c₄ m₄ ⟨heads, f4, s4, mid4, cost4⟩
  refine ⟨fun u hu => ?_, fun s hs => heads s hs, ?_, ?_, by omega⟩
  · obtain ⟨a, b⟩ := runs u hu
    refine ⟨?_, ?_⟩
    · rw [f4.read (by omega) (by omega) (Or.inr (by omega))]; cell_read
    · rw [f4.read (by omega) (by omega) (Or.inr (by omega))]; cell_read
  · have k0 : Keeps (C + 13) HD (OR + 3 * (L / 2)) m
        (cellUpdate (cellUpdate (cellUpdate m C (.word (BitVec.ofNat w M))) (C + 7)
          (.word (BitVec.ofNat w HD))) (C + 9) (.word (BitVec.ofNat w (M - M)))) := by
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ m
    refine k0.trans ((f1.mono le_rfl le_rfl (by omega)).trans ?_)
    refine Keeps.trans ?_ ((f3.trans ?_).trans (f4.mono le_rfl le_rfl (by omega)))
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ m₁
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ m₃
  · have s0 : Same 0 C m
        (cellUpdate (cellUpdate (cellUpdate m C (.word (BitVec.ofNat w M))) (C + 7)
          (.word (BitVec.ofNat w HD))) (C + 9) (.word (BitVec.ofNat w (M - M)))) := by
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ m
    refine s0.trans (s1.trans ?_)
    refine Same.trans ?_ ((s3.trans ?_).trans s4)
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ m₁
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ m₃

#print axioms decodeRowsProgram_spec

section DecodeMath

public theorem evPairUp_append : ∀ (l₁ l₂ : List ℕ), l₁.length % 2 = 0 →
    pairUp (l₁ ++ l₂) = pairUp l₁ ++ pairUp l₂
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, l₂, h => by
    rw [List.cons_append, List.cons_append, pairUp_cons_cons, pairUp_cons_cons,
      evPairUp_append rest l₂ (by simp only [List.length_cons] at h; omega), List.cons_append]

public theorem evPairUp_map (f : ℕ → ℕ) : ∀ l : List ℕ,
    pairUp (l.map f) = (pairUp l).map (fun q => (f q.1, f q.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [List.map_cons, List.map_cons, pairUp_cons_cons, pairUp_cons_cons, evPairUp_map f rest,
      List.map_cons]

public theorem evMem_pairUp : ∀ {l : List ℕ} {q : ℕ × ℕ}, q ∈ pairUp l → q.1 ∈ l ∧ q.2 ∈ l
  | [], _, h => by simp at h
  | [_], _, h => by simp [pairUp] at h
  | a :: b :: rest, q, h => by
    rw [pairUp_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := evMem_pairUp h
      exact ⟨by simp [h1], by simp [h2]⟩

public theorem evPairUp_range : ∀ (L : ℕ) (key : ℕ → ℕ),
    pairUp ((List.range L).map key) =
      (List.range (L / 2)).map (fun u => (key (2 * u), key (2 * u + 1)))
  | 0, _ => rfl
  | 1, _ => rfl
  | L + 2, key => by
    have ih := evPairUp_range L (fun i => key (i + 2))
    have e1 : (List.range (L + 2)).map key =
        key 0 :: key 1 :: (List.range L).map (fun i => key (i + 2)) := by
      simp [List.range_succ_eq_map, List.map_map, Function.comp_def]
    rw [e1, pairUp_cons_cons, ih, show (L + 2) / 2 = L / 2 + 1 by omega, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    congr 1

public theorem evFilter_split {W n : ℕ} : ∀ {l : List ℕ},
    l.Pairwise (fun x y => x / W ≤ y / W) →
    l.filter (fun x => x / W < n + 1) =
      l.filter (fun x => x / W < n) ++ l.filter (fun x => x / W = n)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    have ih := evFilter_split (n := n) h.2
    rcases lt_trichotomy (x / W) n with c | c | c
    · rw [List.filter_cons_of_pos (p := fun x => decide (x / W < n + 1)) (by simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_pos (p := fun x => decide (x / W < n)) (by simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_neg (p := fun x => decide (x / W = n)) (by simp only [decide_eq_true_eq]; omega), ih,
        List.cons_append]
    · have hnil : l.filter (fun x => x / W < n) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := h.1 y hy; simp; omega
      rw [List.filter_cons_of_pos (p := fun x => decide (x / W < n + 1)) (by simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_neg (p := fun x => decide (x / W < n)) (by simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_pos (p := fun x => decide (x / W = n)) (by simp only [decide_eq_true_eq]; omega), ih, hnil, List.nil_append, List.nil_append]
    · have h1 : l.filter (fun x => x / W < n + 1) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := h.1 y hy; simp; omega
      have h2 : l.filter (fun x => x / W < n) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := h.1 y hy; simp; omega
      have h3 : l.filter (fun x => x / W = n) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by have := h.1 y hy; simp; omega
      rw [List.filter_cons_of_neg (p := fun x => decide (x / W < n + 1)) (by simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_neg (p := fun x => decide (x / W < n)) (by simp only [decide_eq_true_eq]; omega),
        List.filter_cons_of_neg (p := fun x => decide (x / W = n)) (by simp only [decide_eq_true_eq]; omega), h1, h2, h3,
        List.nil_append]

public theorem evFilter_rows {W : ℕ} {l : List ℕ} (h : l.Pairwise (fun x y => x / W ≤ y / W)) :
    ∀ n, l.filter (fun x => x / W < n) =
      (List.range n).flatMap (fun s => l.filter (fun x => x / W = s))
  | 0 => by simp
  | n + 1 => by
    rw [evFilter_split h, evFilter_rows h n, List.range_succ, List.flatMap_append]
    simp

public theorem evFilter_row (W s : ℕ) (l : List ℕ) :
    l.filter (fun x => x / W = s) = packRow W s (rowList W s l) := by
  unfold packRow rowList
  rw [List.map_map]
  conv_lhs => rw [← List.map_id (l.filter (fun x => x / W = s))]
  apply List.map_congr_left
  intro x hx
  have hd := of_decide_eq_true (List.mem_filter.mp hx).2
  simp only [Function.comp_apply, id]
  have := pack_div_mod W x
  rw [hd] at this
  omega

public theorem evRows_decomp {W M : ℕ} {l : List ℕ}
    (h : l.Pairwise (fun x y => x / W ≤ y / W)) (hM : ∀ x ∈ l, x / W < M) :
    l = (List.range M).flatMap (fun s => packRow W s (rowList W s l)) := by
  have e : l.filter (fun x => x / W < M) = l :=
    List.filter_eq_self.mpr (fun x hx => by simpa using hM x hx)
  conv_lhs => rw [← e]
  rw [evFilter_rows h M]
  simp only [evFilter_row]

public theorem evFlat_even {α : Type*} {Y : ℕ → List α} :
    ∀ M, (∀ s, s < M → (Y s).length % 2 = 0) → ((List.range M).flatMap Y).length % 2 = 0
  | 0, _ => by simp
  | M + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have := evFlat_even M (fun s hs => h s (by omega))
    have := h M (by omega)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

public theorem evPairUp_flatMap {Y : ℕ → List ℕ} :
    ∀ M, (∀ s, s < M → (Y s).length % 2 = 0) →
      pairUp ((List.range M).flatMap Y) = (List.range M).flatMap (fun s => pairUp (Y s))
  | 0, _ => by simp
  | M + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      evPairUp_append _ _ (evFlat_even M (fun s hs => h s (by omega))),
      evPairUp_flatMap M (fun s hs => h s (by omega))]
    simp

public theorem evFlat_length {α : Type*} (X : ℕ → List α) :
    ∀ M, ((List.range M).flatMap X).length = ∑ s ∈ Finset.range M, (X s).length
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, evFlat_length X M,
      Finset.sum_range_succ]
    simp

public theorem evFlat_get {α : Type*} (X : ℕ → List α) :
    ∀ M {s j : ℕ}, s < M → (hj : j < (X s).length) →
      ((List.range M).flatMap X)[(∑ s' ∈ Finset.range s, (X s').length) + j]? = some (X s)[j]
  | 0, _, _, hs, _ => by omega
  | M + 1, s, j, hs, hj => by
    rw [List.range_succ, List.flatMap_append]
    have hlen := evFlat_length X M
    rcases Nat.lt_or_ge s M with h | h
    · have le : (∑ s' ∈ Finset.range (s + 1), (X s').length) ≤
          ∑ s' ∈ Finset.range M, (X s').length :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [Finset.sum_range_succ] at le
      rw [List.getElem?_append_left (by omega)]
      exact evFlat_get X M h hj
    · have e : s = M := by omega
      subst e
      rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
      simp [List.getElem?_eq_getElem hj]

public theorem evRowPairs_count {W : ℕ} (hW : 0 < W) {B : ℕ → List (ℕ × ℕ)}
    (hB : ∀ s q, q ∈ B s → q.1 < W) (s : ℕ) :
    ∀ M, (((List.range M).flatMap (fun s' => (B s').map (fun q => (s' * W + q.1, s' * W + q.2)))).filter
      (fun q => q.1 / W = s)).length = if s < M then (B s).length else 0
  | 0 => by simp
  | M + 1 => by
    rw [List.range_succ, List.flatMap_append, List.filter_append, List.length_append,
      evRowPairs_count hW hB s M]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map,
      List.length_map]
    by_cases e : M = s
    · subst e
      rw [List.filter_eq_self.mpr]
      · simp
      · intro q hq
        simp [pack_div (hB _ q hq)]
    · rw [List.filter_eq_nil_iff.mpr]
      · by_cases h : s < M
        · simp [h, show s < M + 1 by omega]
        · simp [h, show ¬ s < M + 1 by omega]
      · intro q hq
        simp [pack_div (hB _ q hq), e]

public theorem evDecode_runs {w L M W OR : ℕ} {key : ℕ → ℕ} {mem : Mem w}
    (hW : 0 < W) (WLt : W < 2 ^ w)
    (sorted : ((List.range L).map key).Pairwise (· < ·))
    (rowLt : ∀ r, r < L → key r / W < M)
    (even : ∀ s, s < M → (rowList W s ((List.range L).map key)).length % 2 = 0)
    (runsOut : ∀ u, u < L / 2 →
      mem (BitVec.ofNat w (OR + 3 * u)) = some (.word (BitVec.ofNat w (key (2 * u) % W))) ∧
      mem (BitVec.ofNat w (OR + 3 * u + 1)) =
        some (.word (BitVec.ofNat w (key (2 * u + 1) % W))))
    {s : ℕ} (hs : s < M) :
    evRowCount key W (L / 2) s = (pairUp (rowList W s ((List.range L).map key))).length ∧
      evRowStart key W (L / 2) s =
        ∑ s' ∈ Finset.range s, (pairUp (rowList W s' ((List.range L).map key))).length ∧
      RunPairWords mem (OR + 3 * evRowStart key W (L / 2) s)
        (pairUp (rowList W s ((List.range L).map key))) := by
  generalize hO : (List.range L).map key = O at sorted even
  have rowSorted : O.Pairwise (fun x y => x / W ≤ y / W) :=
    sorted.imp fun h => Nat.div_le_div_right (le_of_lt h)
  have rowsM : ∀ x ∈ O, x / W < M := by
    intro x hx
    rw [← hO] at hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact rowLt r (List.mem_range.mp hr)
  have dec := evRows_decomp rowSorted rowsM
  have hB : ∀ s q, q ∈ pairUp (rowList W s O) → q.1 < W := fun s q hq =>
    mem_rowList_lt hW (evMem_pairUp hq).1
  have hB2 : ∀ s q, q ∈ pairUp (rowList W s O) → q.2 < W := fun s q hq =>
    mem_rowList_lt hW (evMem_pairUp hq).2
  have pairs : (List.range (L / 2)).map (fun u => (key (2 * u), key (2 * u + 1))) =
      (List.range M).flatMap (fun s' => (pairUp (rowList W s' O)).map
        (fun q => (s' * W + q.1, s' * W + q.2))) := by
    rw [← evPairUp_range L key, hO]
    conv_lhs => rw [dec]
    rw [evPairUp_flatMap M (fun s hs => by simp [packRow, even s hs])]
    simp only [packRow, evPairUp_map]
  have count : ∀ t, t < M → evRowCount key W (L / 2) t = (pairUp (rowList W t O)).length := by
    intro t ht
    have := evRowPairs_count hW hB t M
    rw [← pairs, List.filter_map, List.length_map] at this
    simp only [ht, ↓reduceIte] at this
    rw [← this]
    rfl
  have start : evRowStart key W (L / 2) s =
      ∑ s' ∈ Finset.range s, (pairUp (rowList W s' O)).length :=
    Finset.sum_congr rfl fun t ht => count t (by have := Finset.mem_range.mp ht; omega)
  refine ⟨count s hs, start, evRPW_of_get (fun q hq => ⟨by have := hB s q hq; omega,
    by have := hB2 s q hq; omega⟩) fun j hj => ?_⟩
  have g := evFlat_get (fun s' => (pairUp (rowList W s' O)).map
    (fun q => (s' * W + q.1, s' * W + q.2))) M hs (j := j) (by simpa using hj)
  simp only [List.length_map] at g
  rw [← pairs] at g
  obtain ⟨hu, gu⟩ := List.getElem?_eq_some_iff.mp g
  simp only [List.length_map, List.length_range] at hu
  simp only [List.getElem_map, List.getElem_range, Prod.mk.injEq] at gu
  obtain ⟨g1, g2⟩ := gu
  obtain ⟨o1, o2⟩ := runsOut _ hu
  have q1 := hB s _ (List.getElem_mem hj)
  have q2 := hB2 s _ (List.getElem_mem hj)
  rw [start, show OR + 3 * (∑ s' ∈ Finset.range s, (pairUp (rowList W s' O)).length) + 3 * j =
    OR + 3 * ((∑ s' ∈ Finset.range s, (pairUp (rowList W s' O)).length) + j) by ring]
  refine ⟨?_, ?_⟩
  · rw [o1, g1, pack_mod q1]
  · rw [o2, g2, pack_mod q2]

end DecodeMath

#print axioms evPairUp_append
#print axioms evPairUp_map
#print axioms evMem_pairUp
#print axioms evPairUp_range
#print axioms evFilter_split
#print axioms evFilter_rows
#print axioms evFilter_row
#print axioms evRows_decomp
#print axioms evFlat_even
#print axioms evPairUp_flatMap
#print axioms evFlat_length
#print axioms evFlat_get
#print axioms evRowPairs_count
#print axioms evDecode_runs

public theorem evRow_bd {W s : ℕ} {l O : List ℕ} {T : Finset ℕ} (hW : 0 < W)
    (hO : O.Pairwise (· < ·)) (hOm : ∀ x, x ∈ O ↔ x ∈ oddPart l)
    (hrow : rowSlice W s (oddPart l) = bd T) :
    (∀ x, x ∈ rowList W s O ↔ x ∈ bd T) ∧ (rowList W s O).length % 2 = 0 := by
  have hm : ∀ x, x ∈ rowList W s O ↔ x ∈ bd T := by
    intro x
    have hO' : oddPart l = O.toFinset := by ext y; rw [List.mem_toFinset, hOm]
    have hnd : O.Nodup := hO.imp (fun h => ne_of_lt h)
    rw [← hrow, hO', ← oddPart_of_nodup hnd, rowSlice_oddPart hW, oddPart_of_nodup,
      List.mem_toFinset]
    exact (rowList_sorted hO).imp (fun h => ne_of_lt h)
  refine ⟨hm, ?_⟩
  rw [eq_sort_of_sorted (rowList_sorted hO) hm,
    ← runEndpoints_eq_sort (sortedRuns_canonical T) (runSet_sortedRuns T), runEndpoints_length]
  omega

public theorem evDecode_bd {w L M W OR : ℕ} {key : ℕ → ℕ} {mem : Mem w} {l : List ℕ}
    {T : ℕ → Finset ℕ} (hW : 0 < W) (WLt : W < 2 ^ w)
    (sorted : ((List.range L).map key).Pairwise (· < ·))
    (members : ∀ x, x ∈ (List.range L).map key ↔ x ∈ oddPart l)
    (rowLt : ∀ r, r < L → key r / W < M)
    (rows : ∀ s, s < M → rowSlice W s (oddPart l) = bd (T s))
    (runsOut : ∀ u, u < L / 2 →
      mem (BitVec.ofNat w (OR + 3 * u)) = some (.word (BitVec.ofNat w (key (2 * u) % W))) ∧
      mem (BitVec.ofNat w (OR + 3 * u + 1)) =
        some (.word (BitVec.ofNat w (key (2 * u + 1) % W))))
    {s : ℕ} (hs : s < M) :
    RunPairWords mem (OR + 3 * evRowStart key W (L / 2) s)
        ((starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))) ∧
      evRowCount key W (L / 2) s = (starts (T s)).card ∧
      CanonicalRuns ((starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))) ∧
      runSet ((starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))) = (T s : Set ℕ) := by
  have even : ∀ t, t < M → (rowList W t ((List.range L).map key)).length % 2 = 0 :=
    fun t ht => (evRow_bd hW sorted members (rows t ht)).2
  obtain ⟨cnt, -, rpw⟩ := evDecode_runs hW WLt sorted rowLt even runsOut hs
  obtain ⟨e, c, u⟩ := decode_row hW sorted members (rows s hs)
  rw [e] at cnt rpw
  refine ⟨rpw, ?_, sortedRuns_canonical _, runSet_sortedRuns _⟩
  rw [cnt, List.length_map, Finset.length_sort]

public theorem decodeRowsProgram_bd_spec {w C K L HD OR M W : ℕ} {key : ℕ → ℕ} {m : Mem w}
    {l : List ℕ} {T : ℕ → Finset ℕ}
    (ctrl : C + 13 ≤ K) (keysBelow : K + L ≤ HD) (headBelow : HD + 2 * M ≤ OR)
    (fits : OR + 3 * (L / 2) < 2 ^ w) (Wpos : 0 < W) (WLt : W < 2 ^ w)
    (keyLt : ∀ r, r < L → key r < 2 ^ w)
    (sorted : ((List.range L).map key).Pairwise (· < ·))
    (members : ∀ x, x ∈ (List.range L).map key ↔ x ∈ oddPart l)
    (rowLt : ∀ r, r < L → key r / W < M)
    (rows : ∀ s, s < M → rowSlice W s (oddPart l) = bd (T s))
    (keys : ∀ r, r < L → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (key r))))
    (MCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w M)))
    (LCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w L)))
    (KCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w K)))
    (WCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W)))
    (HDCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w HD)))
    (ORCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w OR))) :
    MemSpec (decodeRowsProgram C) m fun c m' ↦
      (∀ s, s < M →
        m' (BitVec.ofNat w (HD + 2 * s)) =
          some (.word (BitVec.ofNat w (OR + 3 * evRowStart key W (L / 2) s))) ∧
        m' (BitVec.ofNat w (HD + 2 * s + 1)) =
          some (.word (BitVec.ofNat w (starts (T s)).card)) ∧
        RunPairWords m' (OR + 3 * evRowStart key W (L / 2) s)
          ((starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))) ∧
        CanonicalRuns ((starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))) ∧
        runSet ((starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))) = (T s : Set ℕ)) ∧
      Keeps (C + 13) HD (OR + 3 * (L / 2)) m m' ∧ Same 0 C m m' ∧
      c ≤ 63 * M + 105 * (L / 2) + 50 := by
  refine MemSpec.mono (decodeRowsProgram_spec ctrl keysBelow headBelow fits Wpos WLt keyLt
    (fun u hu => rowLt (2 * u) (by omega)) keys MCell LCell KCell WCell HDCell ORCell) ?_
  rintro c m' ⟨runsOut, heads, f, same, cost⟩
  refine ⟨fun s hs => ?_, f, same, cost⟩
  obtain ⟨rpw, cnt, can, un⟩ := evDecode_bd Wpos WLt sorted members rowLt rows runsOut hs
  obtain ⟨h0, h1⟩ := heads s hs
  exact ⟨h0, by rw [h1, cnt], rpw, can, un⟩

#print axioms evRow_bd
#print axioms evDecode_bd
#print axioms decodeRowsProgram_bd_spec

public theorem evStable_perm {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ} (h : IsStableOrder key k ord) :
    ((List.range k).map (fun r => key (ord.getD r 0))).Perm ((List.range k).map key) := by
  have hlen := h.length
  have e : (List.range k).map (fun r => key (ord.getD r 0)) = ord.map key := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ (by simpa [hlen] using h1)]
  rw [e]
  exact h.1.map key

@[expose] public def evSortOddProgram (C : ℕ) : Stmt :=
  .seq (order74SortProgram C) (oddScanProgram (C + 14))

public theorem evSortOdd_spec {w C k s A B R a b out OB : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (ctrlA : C + 25 ≤ A) (ctrlB : C + 25 ≤ B) (hiBelow : A + k + 1 ≤ a)
    (loBelow : B + k + 1 ≤ a) (bufs : a + k + 3 ≤ b) (outAbove : b + k + 2 ≤ out)
    (oddAbove : out + 3 * k ≤ OB) (fits : OB + k + 1 < 2 ^ w) (digits : R ≤ w)
    (keysFit : ∀ i, i < k → (hi i * s + lo i) * k + i < 2 ^ R)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (aCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (cnt2 : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w k)))
    (src2 : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (out + 2 * k))))
    (dst2 : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w OB)))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (evSortOddProgram C) m fun c m' ↦
      ∃ O : List ℕ, O = (oddPart ((List.range k).map (fun i => hi i * s + lo i))).sort ∧
        O.Pairwise (· < ·) ∧
        (∀ y, y ∈ O ↔ y ∈ oddPart ((List.range k).map (fun i => hi i * s + lo i))) ∧
        PositionWords OB O m' ∧
        m' (BitVec.ofNat w (C + 24)) = some (.word (BitVec.ofNat w O.length)) ∧
        Keeps (C + 25) (a - 1) (OB + k + 1) m m' ∧ Same 0 (C + 8) m m' ∧
        c ≤ (20 * k + 23) * R + 255 * k + 86 := by
  unfold evSortOddProgram
  refine MemSpec.bind (order74Sort_spec (by omega) (by omega) hiBelow loBelow bufs outAbove
    (by omega) digits keysFit kCell sCell ACell BCell RCell aCell bCell outCell hiVals loVals) ?_
  rintro c₁ m₁ ⟨ord, hord, outs, same1, frame1, cost1⟩
  have hlen := hord.length
  have rd : ∀ i, i < 2 ^ w → C + 14 ≤ i → i < a - 1 →
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := fun i h1 h2 h3 =>
    frame1 i h1 (by omega) (Or.inl h3) (Or.inl (by omega))
  have ordLt : ∀ r (h : r < ord.length), ord[r] < k := fun r h =>
    List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem h))
  have keysOut : ∀ r, r < k → m₁ (BitVec.ofNat w (out + 2 * k + r)) =
      some (.word (BitVec.ofNat w ((fun i => hi i * s + lo i) (ord.getD r 0)))) := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (outs r (by omega)).2.2
  have vLt : ∀ r, r < k → (fun i => hi i * s + lo i) (ord.getD r 0) < 2 ^ w := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by omega)]
    have kf := keysFit _ (ordLt r (by omega))
    have : hi ord[r] * s + lo ord[r] ≤ (hi ord[r] * s + lo ord[r]) * k :=
      Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) digits
    simp only
    omega
  refine MemSpec.mono (oddScanProgram_spec (C := C + 14) (K := out + 2 * k) (OB := OB) (k := k)
    (v := fun r => (fun i => hi i * s + lo i) (ord.getD r 0)) (by omega) (by omega) fits vLt
    (stableOrder_keys_mono hord) ((rd _ (by omega) (by omega) (by omega)).trans cnt2)
    ((rd _ (by omega) (by omega) (by omega)).trans src2)
    ((rd _ (by omega) (by omega) (by omega)).trans dst2) keysOut) ?_
  rintro c₂ m₂ ⟨O, hO, ps, hm, pw, len, f2, s2, cost2⟩
  rw [oddPart_perm (evStable_perm hord)] at hO hm
  refine ⟨O, hO, ps, hm, pw, by rw [show C + 24 = C + 14 + 10 by ring]; exact len, ?_, ?_, ?_⟩
  · intro i fi ci wi
    rw [f2.read fi (by omega) (by omega)]
    exact frame1 i fi (by omega) (by omega) (by omega)
  · exact same1.trans (s2.mono le_rfl (by omega))
  · generalize (20 * k + 23) * R = X at cost1 ⊢
    omega

#print axioms evStable_perm
#print axioms evSortOdd_spec

@[expose] public def evExpandPairs (key : ℕ → ℕ) (P : ℕ) : List ℕ :=
  (List.range P).flatMap (fun u => List.range' (key (2 * u)) (key (2 * u + 1) - key (2 * u)))

public theorem evExpandPairs_succ (key : ℕ → ℕ) (P : ℕ) :
    evExpandPairs key (P + 1) =
      evExpandPairs key P ++ List.range' (key (2 * P)) (key (2 * P + 1) - key (2 * P)) := by
  simp [evExpandPairs, List.range_succ, List.flatMap_append]

@[expose] public def evExpPosBody (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 4) (C + 3) 0)
  (.seq (addConstCell (C + 3) (C + 3) 1)
  (.seq (addConstCell (C + 4) (C + 4) 1) (subConstCell (C + 5) (C + 5) 1)))

@[expose] public def evExpPairBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 2) 0 (C + 4))
  (.seq (derefWordCell (C + 2) 1 (C + 6))
  (.seq (order74OpCells .sub (C + 5) (C + 6) (C + 4))
  (.seq (whileCell (C + 5) (evExpPosBody C))
  (.seq (addConstCell (C + 2) (C + 2) 2) (subConstCell C C 1)))))

@[expose] public def expandPairsProgram (C : ℕ) : Stmt :=
  .seq (halveCell C (C + 1)) (whileCell C (evExpPairBody C))

public theorem evExpPosLoop_spec {w C x len cur : ℕ} {m : Mem w}
    (ctrl : C + 7 ≤ cur) (fits : cur + len < 2 ^ w)
    (cntCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w len)))
    (xCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w x)))
    (curCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w cur))) :
    MemSpec (whileCell (C + 5) (evExpPosBody C)) m fun c m' ↦
      PositionWords cur (List.range' x len) m' ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (cur + len))) ∧
      Keeps (C + 7) cur (cur + len) m m' ∧ Same 0 (C + 3) m m' ∧ c ≤ 29 * len + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 25)
    (fun j m' ↦ j ≤ len ∧ m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (x + (len - j)))) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (cur + (len - j)))) ∧
      PositionWords cur (List.range' x (len - j)) m' ∧
      Keeps (C + 7) cur (cur + len) m m' ∧ Same 0 (C + 3) m m')
    (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, c5, c4, c3, pw, f, same⟩
    generalize hd : len - (j + 1) = d at c4 c3 pw
    have hd' : len - j = d + 1 := by omega
    unfold evExpPosBody
    mstep storeWordDeref_spec (p := cur + d) c4 c3
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [hd', Nat.add_assoc]
    · cell_read [hd', Nat.add_assoc]
    · rw [hd', List.range'_concat, Nat.one_mul]
      refine evPW_snoc (evPW_frame pw fun i hi => by simp at hi; cell_read) ?_
      simp only [List.length_range']
      cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      exact same
  · exact ⟨le_rfl, cntCell, by simpa using xCell, by simpa using curCell,
      fun i hi => by simp at hi, Keeps.refl _ _ _ m, Same.refl _ _ m⟩
  · rintro c m' ⟨⟨-, -, -, c3, pw, f, same⟩, hc⟩
    simp only [Nat.sub_zero] at c3 pw
    exact ⟨pw, c3, f, same, by omega⟩

public theorem evExpandPairs_length (key : ℕ → ℕ) (P : ℕ) :
    (evExpandPairs key P).length = ∑ u ∈ Finset.range P, (key (2 * u + 1) - key (2 * u)) := by
  induction P with
  | zero => simp [evExpandPairs]
  | succ P ih => rw [evExpandPairs_succ, List.length_append, ih, Finset.sum_range_succ]; simp

@[expose] public def EvExpInv {w : ℕ} (C K EB P : ℕ) (key : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ P ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (K + 2 * (P - i)))) ∧
  m' (BitVec.ofNat w (C + 3)) =
    some (.word (BitVec.ofNat w (EB + (evExpandPairs key (P - i)).length))) ∧
  PositionWords EB (evExpandPairs key (P - i)) m' ∧
  Keeps (C + 7) EB (EB + (evExpandPairs key P).length) m m' ∧ Same 0 C m m'

public theorem evExpandPairs_mono (key : ℕ → ℕ) {t P : ℕ} (h : t ≤ P) :
    (evExpandPairs key t).length ≤ (evExpandPairs key P).length := by
  rw [evExpandPairs_length, evExpandPairs_length]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

public theorem evExpPairBody_spec {w C K L EB P i : ℕ} {key : ℕ → ℕ} {m m₁ : Mem w}
    (ctrl : C + 7 ≤ K) (keysBelow : K + L ≤ EB) (pairs : 2 * P ≤ L)
    (fits : EB + (evExpandPairs key P).length < 2 ^ w)
    (keyLt : ∀ r, r < L → key r < 2 ^ w) (mono : ∀ u, u < P → key (2 * u) ≤ key (2 * u + 1))
    (keys : ∀ r, r < L → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (key r))))
    (inv : EvExpInv C K EB P key m (i + 1) m₁) :
    MemSpec (evExpPairBody C) m₁ fun c m' ↦ EvExpInv C K EB P key m i m' ∧
      c ≤ 29 * (key (2 * (P - (i + 1)) + 1) - key (2 * (P - (i + 1)))) + 36 := by
  obtain ⟨hi, c0, c2, c3, pw, f, same⟩ := inv
  generalize hu : P - (i + 1) = u at c2 c3 pw ⊢
  have hu' : P - i = u + 1 := by omega
  have uP : u < P := by omega
  have tot := evExpandPairs_mono key (show u + 1 ≤ P by omega)
  rw [evExpandPairs_succ, List.length_append, List.length_range'] at tot
  have ka : m₁ (BitVec.ofNat w (K + 2 * u + 0)) = some (.word (BitVec.ofNat w (key (2 * u)))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact keys _ (by omega)
  have kb : m₁ (BitVec.ofNat w (K + 2 * u + 1)) =
      some (.word (BitVec.ofNat w (key (2 * u + 1)))) := by
    rw [f.read (by omega) (by omega) (Or.inl (by omega)), show K + 2 * u + 1 = K + (2 * u + 1) by ring]
    exact keys _ (by omega)
  have aLt := keyLt (2 * u) (by omega)
  unfold evExpPairBody
  mstep derefWordCell_spec c2 ka
  mstep derefWordCell_spec (p := K + 2 * u) (by cell_read) (by cell_read)
  mstep evSubCells_spec (a := key (2 * u + 1)) (b := key (2 * u)) (by cell_read) (by cell_read)
    (mono u uP) aLt
  refine MemSpec.bind (evExpPosLoop_spec (x := key (2 * u)) (len := key (2 * u + 1) - key (2 * u))
    (cur := EB + (evExpandPairs key u).length) (by omega) (by omega) (by cell_read) (by cell_read)
    (by cell_read)) ?_
  rintro c₂ m₂ ⟨pw2, c3', f2, same2, cost2⟩
  have low : ∀ x, x < C + 3 → m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := fun x hx => by
    rw [same2.read (by omega) (by omega) hx]; cell_read
  have r0 := (low C (by omega)).trans c0
  have r2 := (low (C + 2) (by omega)).trans c2
  mstep addConstCell_spec r2
  mlast subConstCell_spec (by cell_read)
  refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [hu']; cell_read [show K + 2 * u + 2 = K + 2 * (u + 1) by ring]
  · rw [hu', evExpandPairs_succ, List.length_append, List.length_range', ← Nat.add_assoc]
    cell_read
  · rw [hu', evExpandPairs_succ]
    refine positionWords_append (evPW_frame pw fun j hj => ?_) (evPW_frame pw2 fun j hj => ?_)
    · have e2 : m₂ (BitVec.ofNat w (EB + j)) = m₁ (BitVec.ofNat w (EB + j)) := by
        rw [f2.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
      cell_read
    · simp only [List.length_range'] at hj
      cell_read
  · refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine f.trans (Keeps.trans ?_ (f2.mono le_rfl (by omega) (by omega)))
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    exact Keeps.refl _ _ _ m₁
  · refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine same.trans (Same.trans ?_ (same2.mono le_rfl (by omega)))
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    refine Same.update ?_ (by omega) (by omega)
    exact Same.refl _ _ m₁

public theorem expandPairsProgram_spec {w C K L EB : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 7 ≤ K) (keysBelow : K + L ≤ EB)
    (fits : EB + (evExpandPairs key (L / 2)).length < 2 ^ w)
    (keyLt : ∀ r, r < L → key r < 2 ^ w)
    (mono : ∀ u, u < L / 2 → key (2 * u) ≤ key (2 * u + 1))
    (LCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w L)))
    (KCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w K)))
    (outCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w EB)))
    (keys : ∀ r, r < L → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (key r)))) :
    MemSpec (expandPairsProgram C) m fun c m' ↦
      PositionWords EB (evExpandPairs key (L / 2)) m' ∧
      m' (BitVec.ofNat w (C + 3)) =
        some (.word (BitVec.ofNat w (EB + (evExpandPairs key (L / 2)).length))) ∧
      Keeps (C + 7) EB (EB + (evExpandPairs key (L / 2)).length) m m' ∧ Same 0 C m m' ∧
      c ≤ 29 * (evExpandPairs key (L / 2)).length + 40 * (L / 2) + 9 := by
  unfold expandPairsProgram
  mstep halveCell_spec (a := L) LCell
  refine MemSpec.mono (MemSpec.countdown (EvExpInv C K EB (L / 2) key m)
    (fun i ↦ 29 * (key (2 * (L / 2 - (i + 1)) + 1) - key (2 * (L / 2 - (i + 1)))) + 36)
    (by omega) ?_ ?_ (N := L / 2) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact evExpPairBody_spec ctrl keysBelow (by omega) fits keyLt mono keys inv
  · refine ⟨le_rfl, by cell_read, ?_, ?_, ?_, ?_, ?_⟩
    · cell_read [Nat.sub_self]
    · cell_read [Nat.sub_self, evExpandPairs, List.range_zero, List.flatMap_nil,
        List.length_nil]
    · intro j hj; simp [evExpandPairs] at hj
    · exact Keeps.update (Keeps.refl _ _ _ m) (by omega) (by omega)
    · exact Same.update (Same.refl _ _ m) (by omega) (by omega)
  · rintro c m' ⟨⟨-, -, -, c3, pw, f, same⟩, cost⟩
    simp only [Nat.sub_zero] at c3 pw
    have hsum : ∑ i ∈ Finset.range (L / 2),
        (29 * (key (2 * (L / 2 - (i + 1)) + 1) - key (2 * (L / 2 - (i + 1)))) + 36 + 4) =
        29 * (evExpandPairs key (L / 2)).length + 40 * (L / 2) := by
      have h := Finset.sum_range_reflect (fun u => key (2 * u + 1) - key (2 * u)) (L / 2)
      have e : ∑ i ∈ Finset.range (L / 2), (key (2 * (L / 2 - (i + 1)) + 1) -
          key (2 * (L / 2 - (i + 1)))) = ∑ j ∈ Finset.range (L / 2),
          (key (2 * (L / 2 - 1 - j) + 1) - key (2 * (L / 2 - 1 - j))) :=
        Finset.sum_congr rfl fun i _ => by rw [show L / 2 - (i + 1) = L / 2 - 1 - i by omega]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul]
      rw [e, h, evExpandPairs_length]
      ring
    exact ⟨pw, c3, f, same, by omega⟩

#print axioms evExpandPairs_succ
#print axioms evExpPosLoop_spec
#print axioms evExpandPairs_length
#print axioms evExpandPairs_mono
#print axioms evExpPairBody_spec
#print axioms expandPairsProgram_spec

@[expose] public def evTogEmit (W W' N' : ℕ) (lam pos : ℕ → ℕ) (x : ℕ) : List ℕ :=
  if pos (lam (x % W)) < N' then
    [x / W * W' + pos (lam (x % W)), x / W * W' + pos (lam (x % W)) + 1]
  else []

@[expose] public def evToggleList (W W' N' : ℕ) (lam pos v : ℕ → ℕ) (t : ℕ) : List ℕ :=
  (List.range t).flatMap (fun r => evTogEmit W W' N' lam pos (v r))

public theorem evToggleList_succ (W W' N' : ℕ) (lam pos v : ℕ → ℕ) (t : ℕ) :
    evToggleList W W' N' lam pos v (t + 1) =
      evToggleList W W' N' lam pos v t ++ evTogEmit W W' N' lam pos (v t) := by
  simp [evToggleList, List.range_succ, List.flatMap_append]

public theorem evToggleList_length_le (W W' N' : ℕ) (lam pos v : ℕ → ℕ) (t : ℕ) :
    (evToggleList W W' N' lam pos v t).length ≤ 2 * t := by
  induction t with
  | zero => simp [evToggleList]
  | succ t ih =>
    rw [evToggleList_succ, List.length_append]
    unfold evTogEmit
    split <;> simp <;> omega

public theorem evLtCells_spec {w : ℕ} {m : Mem w} {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w) (bLt : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .lt dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (if a < b then 1 else 0))))) := by
  refine order74OpCells_spec aCell bCell ?_ aFits bFits dstFits
  simp only [evalWordBinary, comparisonWord, Option.some.injEq, Value.word.injEq]
  have : (BitVec.ofNat w a).ult (BitVec.ofNat w b) = decide (a < b) := by
    simp [BitVec.ult, Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt]
  rw [this]
  by_cases h : a < b <;> simp [h]

@[expose] public def evTogBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 8))
  (.seq (order74OpCells .div (C + 9) (C + 8) (C + 2))
  (.seq (order74OpCells .rem (C + 10) (C + 8) (C + 2))
  (.seq (order74OpCells .add (C + 10) (C + 4) (C + 10))
  (.seq (derefWordCell (C + 10) 0 (C + 10))
  (.seq (order74OpCells .add (C + 10) (C + 5) (C + 10))
  (.seq (derefWordCell (C + 10) 0 (C + 10))
  (.seq (order74OpCells .lt (C + 11) (C + 10) (C + 6))
  (.seq (order74OpCells .mul (C + 9) (C + 9) (C + 3))
  (.seq (order74OpCells .add (C + 12) (C + 9) (C + 10))
  (.seq (storeWordDeref (C + 12) (C + 7) 0)
  (.seq (addConstCell (C + 12) (C + 12) 1)
  (.seq (storeWordDeref (C + 12) (C + 7) 1)
  (.seq (order74OpCells .add (C + 7) (C + 7) (C + 11))
  (.seq (order74OpCells .add (C + 7) (C + 7) (C + 11))
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1))))))))))))))))

@[expose] public def toggleProgram (C : ℕ) : Stmt := whileCell C (evTogBody C)

public theorem toggleProgram_spec {w C X k LA N P n TB W W' N' : ℕ} {v lam pos : ℕ → ℕ}
    {m : Mem w}
    (ctrlX : C + 13 ≤ X) (ctrlLA : C + 13 ≤ LA) (ctrlP : C + 13 ≤ P)
    (xBelow : X + k ≤ TB) (laBelow : LA + N ≤ TB) (pBelow : P + n ≤ TB)
    (fits : TB + 2 * k < 2 ^ w) (Wpos : 0 < W) (WLt : W < 2 ^ w) (N'Lt : N' < 2 ^ w)
    (vLt : ∀ t, t < k → v t < 2 ^ w) (iLt : ∀ t, t < k → v t % W < N)
    (lamLt : ∀ i, i < N → lam i < n) (posLt : ∀ p, p < n → pos p < 2 ^ w)
    (xs : ∀ t, t < k → m (BitVec.ofNat w (X + t)) = some (.word (BitVec.ofNat w (v t))))
    (lams : ∀ i, i < N → m (BitVec.ofNat w (LA + i)) = some (.word (BitVec.ofNat w (lam i))))
    (poss : ∀ p, p < n → m (BitVec.ofNat w (P + p)) = some (.word (BitVec.ofNat w (pos p))))
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w X)))
    (WCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w W)))
    (W'Cell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w W')))
    (LACell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w LA)))
    (PCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w P)))
    (N'Cell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w N')))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w TB))) :
    MemSpec (toggleProgram C) m fun c m' ↦
      PositionWords TB (evToggleList W W' N' lam pos v k) m' ∧
      m' (BitVec.ofNat w (C + 7)) =
        some (.word (BitVec.ofNat w (TB + (evToggleList W W' N' lam pos v k).length))) ∧
      Keeps (C + 13) TB (TB + 2 * k) m m' ∧ Same 0 C m m' ∧ c ≤ 120 * k + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 116)
    (fun j m' ↦ j ≤ k ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (X + (k - j)))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w
        (TB + (evToggleList W W' N' lam pos v (k - j)).length))) ∧
      PositionWords TB (evToggleList W W' N' lam pos v (k - j)) m' ∧
      Keeps (C + 13) TB (TB + 2 * k) m m' ∧ Same 0 C m m' ∧ Same (C + 2) (C + 7) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, c0, c1, c7, pw, f, same, mid⟩
    generalize ht : k - (j + 1) = t at c1 c7 pw
    have ht' : k - j = t + 1 := by omega
    have tk : t < k := by omega
    have lenLe := evToggleList_length_le W W' N' lam pos v t
    have rmid : ∀ x, C + 2 ≤ x → x < C + 7 → m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
      fun x h1 h2 => mid.read (by omega) h1 h2
    have r2 := (rmid (C + 2) (by omega) (by omega)).trans WCell
    have r3 := (rmid (C + 3) (by omega) (by omega)).trans W'Cell
    have r4 := (rmid (C + 4) (by omega) (by omega)).trans LACell
    have r5 := (rmid (C + 5) (by omega) (by omega)).trans PCell
    have r6 := (rmid (C + 6) (by omega) (by omega)).trans N'Cell
    have xLt := vLt t tk
    have iN := iLt t tk
    have vn := lamLt _ iN
    have jLt := posLt _ vn
    have rx : m₁ (BitVec.ofNat w (X + t + 0)) = some (.word (BitVec.ofNat w (v t))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact xs t tk
    have rl : m₁ (BitVec.ofNat w (LA + v t % W + 0)) =
        some (.word (BitVec.ofNat w (lam (v t % W)))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact lams _ iN
    have rp : m₁ (BitVec.ofNat w (P + lam (v t % W) + 0)) =
        some (.word (BitVec.ofNat w (pos (lam (v t % W))))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact poss _ vn
    unfold evTogBody
    mstep derefWordCell_spec c1 rx
    mstep order74DivCells_spec (a := v t) (b := W) (by cell_read) (by cell_read)
    mstep order74RemCells_spec (a := v t) (b := W) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (a := LA) (b := v t % W) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := LA + v t % W) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (a := P) (b := lam (v t % W)) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := P + lam (v t % W)) (by cell_read) (by cell_read)
    mstep evLtCells_spec (a := pos (lam (v t % W))) (b := N') (by cell_read) (by cell_read)
      jLt N'Lt
    mstep order74MulCells_spec (a := v t / W) (b := W') (by cell_read) (by cell_read)
    mstep order74AddCells_spec (a := v t / W * W') (b := pos (lam (v t % W))) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := TB + (evToggleList W W' N' lam pos v t).length)
      (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep storeWordDeref_spec (p := TB + (evToggleList W W' N' lam pos v t).length)
      (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    have emitLen : (evTogEmit W W' N' lam pos (v t)).length =
        (if pos (lam (v t % W)) < N' then 1 else 0) + (if pos (lam (v t % W)) < N' then 1 else 0) := by
      unfold evTogEmit; split <;> simp
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [ht', show X + t + 1 = X + (t + 1) by ring]
    · rw [ht', evToggleList_succ, List.length_append, emitLen]
      cell_read [Nat.add_assoc]
    · rw [ht', evToggleList_succ]
      refine positionWords_append (evPW_frame pw fun i hi => by cell_read) ?_
      unfold evTogEmit
      split
      · intro i hi
        have hi2 : i < 2 := by simpa using hi
        interval_cases i
        · simp only [List.getElem_cons_zero, Nat.add_zero]
          cell_read
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          cell_read
      · intro i hi; simp at hi
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (Or.inr ⟨by omega, by omega⟩)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (Or.inr (by omega))
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact mid
  · refine ⟨le_rfl, cntCell, by simpa using srcCell, ?_, ?_, Keeps.refl _ _ _ m, Same.refl _ _ m,
      Same.refl _ _ m⟩
    · simpa [evToggleList] using outCell
    · intro i hi; simp [evToggleList] at hi
  · rintro c m' ⟨⟨-, -, -, c7, pw, f, same, -⟩, hc⟩
    simp only [Nat.sub_zero] at c7 pw
    exact ⟨pw, c7, f, same, by omega⟩

#print axioms evToggleList_succ
#print axioms evToggleList_length_le
#print axioms evLtCells_spec
#print axioms toggleProgram_spec

section Step57Math

public theorem evPairs_rows {L M W : ℕ} {key : ℕ → ℕ}
    (sorted : ((List.range L).map key).Pairwise (· < ·))
    (rowLt : ∀ r, r < L → key r / W < M)
    (even : ∀ s, s < M → (rowList W s ((List.range L).map key)).length % 2 = 0) :
    (List.range (L / 2)).map (fun u => (key (2 * u), key (2 * u + 1))) =
      (List.range M).flatMap (fun s => (pairUp (rowList W s ((List.range L).map key))).map
        (fun q => (s * W + q.1, s * W + q.2))) := by
  generalize hO : (List.range L).map key = O at sorted even ⊢
  have rowSorted : O.Pairwise (fun x y => x / W ≤ y / W) :=
    sorted.imp fun h => Nat.div_le_div_right (le_of_lt h)
  have rowsM : ∀ x ∈ O, x / W < M := by
    intro x hx
    rw [← hO] at hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact rowLt r (List.mem_range.mp hr)
  have dec := evRows_decomp rowSorted rowsM
  rw [← evPairUp_range L key, hO]
  conv_lhs => rw [dec]
  rw [evPairUp_flatMap M (fun s hs => by simp [packRow, even s hs])]
  simp only [packRow, evPairUp_map]

public theorem evExpand_canonical {runs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) :
    runs.flatMap (fun r => List.range' r.1 (r.2 - r.1)) = S.sort := by
  refine eq_sort_of_sorted ?_ fun x => ?_
  · refine List.pairwise_flatMap.mpr ⟨fun r _ => List.pairwise_lt_range' 1, ?_⟩
    refine hc.2.imp fun {a b} hab => ?_
    intro x hx y hy
    rw [List.mem_range'_1] at hx hy
    omega
  · rw [← Finset.mem_coe, ← hs]
    simp only [List.mem_flatMap, List.mem_range'_1]
    constructor
    · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, hr, h1, by omega⟩
    · rintro ⟨r, hr, h1, h2⟩; exact ⟨r, hr, h1, by omega⟩

public theorem evSorted_lt {L : ℕ} {key : ℕ → ℕ}
    (sorted : ((List.range L).map key).Pairwise (· < ·)) {i j : ℕ} (hij : i < j) (hj : j < L) :
    key i < key j := by
  have := List.pairwise_iff_getElem.mp sorted i j (by simp; omega) (by simp; omega) hij
  simpa using this

public theorem evExpand_bd {L M W : ℕ} {key : ℕ → ℕ} {l : List ℕ} {T : ℕ → Finset ℕ}
    (hW : 0 < W) (sorted : ((List.range L).map key).Pairwise (· < ·))
    (members : ∀ x, x ∈ (List.range L).map key ↔ x ∈ oddPart l)
    (rowLt : ∀ r, r < L → key r / W < M)
    (rows : ∀ s, s < M → rowSlice W s (oddPart l) = bd (T s)) :
    evExpandPairs key (L / 2) = (List.range M).flatMap (fun s => packRow W s (T s).sort) := by
  have even : ∀ t, t < M → (rowList W t ((List.range L).map key)).length % 2 = 0 :=
    fun t ht => (evRow_bd hW sorted members (rows t ht)).2
  have pairs := evPairs_rows sorted rowLt even
  have hB : ∀ s q, q ∈ pairUp (rowList W s ((List.range L).map key)) → q.1 < W := fun s q hq =>
    mem_rowList_lt hW (evMem_pairUp hq).1
  unfold evExpandPairs
  rw [← List.flatMap_map (fun u => (key (2 * u), key (2 * u + 1)))
    (fun q => List.range' q.1 (q.2 - q.1)), pairs, List.flatMap_assoc]
  refine List.flatMap_congr fun s hs => ?_
  have hsM := List.mem_range.mp hs
  rw [List.flatMap_map, ← (evExpand_canonical (decode_row hW sorted members (rows s hsM)).2.1
    (decode_row hW sorted members (rows s hsM)).2.2)]
  unfold packRow
  rw [List.map_flatMap]
  refine List.flatMap_congr fun q hq => ?_
  rw [List.map_add_range', show s * W + q.2 - (s * W + q.1) = q.2 - q.1 by omega]

@[expose] public def evTg (N' : ℕ) (lam pos : ℕ → ℕ) (i : ℕ) : List ℕ :=
  if pos (lam i) < N' then [pos (lam i), pos (lam i) + 1] else []

public theorem evToggleList_rows {W W' N' M k : ℕ} {lam pos v : ℕ → ℕ} {E : ℕ → List ℕ}
    (hE : ∀ s, ∀ i ∈ E s, i < W)
    (hv : (List.range k).map v = (List.range M).flatMap (fun s => packRow W s (E s))) :
    evToggleList W W' N' lam pos v k =
      (List.range M).flatMap (fun s => packRow W' s ((E s).flatMap (evTg N' lam pos))) := by
  unfold evToggleList
  rw [← List.flatMap_map v (evTogEmit W W' N' lam pos), hv, List.flatMap_assoc]
  refine List.flatMap_congr fun s _ => ?_
  unfold packRow
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun i hi => ?_
  have hi' := hE s i hi
  unfold evTogEmit evTg
  rw [pack_div hi', pack_mod hi']
  split <;> simp [Nat.add_assoc]

public theorem evTg_perm (N' : ℕ) (lam pos : ℕ → ℕ) (X : Finset ℕ) :
    (X.sort.flatMap (evTg N' lam pos)).Perm
      (((X.filter (fun i => pos (lam i) < N')).toList.map (fun i => pos (lam i))).flatMap
        (fun e => [e, e + 1])) := by
  have h1 : X.sort.flatMap (evTg N' lam pos) =
      ((X.sort.filter (fun i => pos (lam i) < N')).map (fun i => pos (lam i))).flatMap
        (fun e => [e, e + 1]) := by
    rw [List.flatMap_map]
    generalize X.sort = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      unfold evTg
      by_cases h : pos (lam x) < N' <;> simp [h]
  rw [h1]
  refine List.Perm.flatMap_right _ (List.Perm.map _ ?_)
  refine List.perm_of_nodup_nodup_toFinset_eq ((Finset.sort_nodup _ _).filter _)
    (Finset.nodup_toList _) ?_
  ext x
  simp [Finset.mem_filter]

end Step57Math

#print axioms evPairs_rows
#print axioms evExpand_canonical
#print axioms evSorted_lt
#print axioms evExpand_bd
#print axioms evToggleList_rows
#print axioms evTg_perm

public theorem evMap_getD (xs : List ℕ) :
    (List.range xs.length).map (fun t => xs.getD t 0) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

public theorem evStep57 {L M W W' N' : ℕ} {key lam pos : ℕ → ℕ} {l : List ℕ}
    {T : ℕ → Finset ℕ} (hW : 0 < W) (sorted : ((List.range L).map key).Pairwise (· < ·))
    (members : ∀ x, x ∈ (List.range L).map key ↔ x ∈ oddPart l)
    (rowLt : ∀ r, r < L → key r / W < M)
    (rows : ∀ s, s < M → rowSlice W s (oddPart l) = bd (T s))
    (hT : ∀ s, ∀ i ∈ T s, i < W) :
    evToggleList W W' N' lam pos (fun t => (evExpandPairs key (L / 2)).getD t 0)
        (evExpandPairs key (L / 2)).length =
      (List.range M).flatMap (fun s => packRow W' s ((T s).sort.flatMap (evTg N' lam pos))) ∧
      ∀ s, ((T s).sort.flatMap (evTg N' lam pos)).Perm
        ((((T s).filter (fun i => pos (lam i) < N')).toList.map (fun i => pos (lam i))).flatMap
          (fun e => [e, e + 1])) := by
  refine ⟨evToggleList_rows (E := fun s => (T s).sort) (fun s i hi => hT s i
    ((Finset.mem_sort _).mp hi)) ?_, fun s => evTg_perm N' lam pos (T s)⟩
  rw [evMap_getD]
  exact evExpand_bd hW sorted members rowLt rows

#print axioms evMap_getD
#print axioms evStep57

end ImproveAudit
