module

public import Section74RawRefinementAudit
import all IntervalRowRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareSampledRefinement : Stmt :=
  .seq (loadRowWord 0 18) (.seq (loadRowWord 1 21) (.seq (loadRowWord 2 22)
    (.seq (loadRowWord 3 19) (.prim (.wordConst 5 1)))))

public theorem prepareSampledRefinement_exec {w n a b raw : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fit : 22 < 2 ^ w)
    (size : σ.memory 18 = some (.word (BitVec.ofNat w n)))
    (old : σ.memory 21 = some (.word (BitVec.ofNat w a)))
    (bits : σ.memory 22 = some (.word (BitVec.ofNat w b)))
    (scratch : σ.memory 19 = some (.word (BitVec.ofNat w raw))) :
    ∃ out : Store w, Exec tape prepareSampledRefinement σ cursor 9 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w n)) ∧ out.reg 1 = some (.word (BitVec.ofNat w a)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w b)) ∧ out.reg 3 = some (.word (BitVec.ofNat w raw)) ∧
      out.reg 5 = some (.word 1) ∧ out.memory = σ.memory := by
  let s := (σ.writeWord 7 (BitVec.ofNat w 18)).writeWord 0 (BitVec.ofNat w n)
  let t := (s.writeWord 7 (BitVec.ofNat w 21)).writeWord 1 (BitVec.ofNat w a)
  let u := (t.writeWord 7 (BitVec.ofNat w 22)).writeWord 2 (BitVec.ofNat w b)
  let v := (u.writeWord 7 (BitVec.ofNat w 19)).writeWord 3 (BitVec.ofNat w raw)
  let out := v.writeWord 5 1
  have x₁ : Exec tape (loadRowWord 0 18) σ cursor 2 (.normal s cursor) :=
    loadRowWord_exec 0 (by omega) size
  have x₂ : Exec tape (loadRowWord 1 21) s cursor 2 (.normal t cursor) :=
    loadRowWord_exec 1 (by omega) old
  have x₃ : Exec tape (loadRowWord 2 22) t cursor 2 (.normal u cursor) :=
    loadRowWord_exec 2 fit bits
  have x₄ : Exec tape (loadRowWord 3 19) u cursor 2 (.normal v cursor) :=
    loadRowWord_exec 3 (by omega) scratch
  have x₅ : Exec tape (.prim (.wordConst 5 1)) v cursor 1 (.normal out cursor) :=
    Exec.wordConst 5 (by omega)
  refine ⟨out, Exec.seqNormal x₁ (Exec.seqNormal x₂ (Exec.seqNormal x₃ (Exec.seqNormal x₄ x₅))),
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, v, u, t, s, Store.writeWord]

@[expose] public def storeRefinementWord (src : Register) (address : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 address)) (.prim (.store 7 src))

private theorem storeRefinementWord_exec {w a : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (src : Register) (different : src ≠ 7) {value : BitVec w}
    (fit : a < 2 ^ w) (reg : σ.reg src = some (.word value)) :
    Exec tape (storeRefinementWord src a) σ cursor 2
      (.normal ((σ.writeWord 7 (BitVec.ofNat w a)).writeCellWord (BitVec.ofNat w a) value) cursor) := by
  have first := Exec.wordConst (tape := tape) (cursor := cursor) (σ := σ) 7 fit
  have next := Exec.storeWord (tape := tape) (cursor := cursor) (σ := σ.writeWord 7 (BitVec.ofNat w a))
    7 src (addr := BitVec.ofNat w a) (by simp) (by simpa [Store.writeWord, different] using reg)
  exact Exec.seqNormal first next

@[expose] public def advanceSampledRefinement : Stmt :=
  .seq (loadRowWord 1 21) (.seq (loadRowWord 2 20) (.seq (loadRowWord 3 22)
    (.seq (loadRowWord 4 18) (.seq (.prim (.wordBinary .add 3 3 4))
      (.seq (storeRefinementWord 2 21) (.seq (storeRefinementWord 1 20)
        (.seq (storeRefinementWord 3 22) (.seq (loadRowWord 0 23)
          (.seq (.prim (.wordConst 5 1)) (.seq (.prim (.wordBinary .sub 0 0 5))
            (.prim (.store 7 0))))))))))))

public theorem advanceSampledRefinement_exec {w n old next bits rest : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fit : 23 < 2 ^ w)
    (size : σ.memory 18 = some (.word (BitVec.ofNat w n)))
    (oldCell : σ.memory 21 = some (.word (BitVec.ofNat w old)))
    (nextCell : σ.memory 20 = some (.word (BitVec.ofNat w next)))
    (bitsCell : σ.memory 22 = some (.word (BitVec.ofNat w bits)))
    (remaining : σ.memory 23 = some (.word (BitVec.ofNat w (rest + 1)))) :
    ∃ out : Store w, Exec tape advanceSampledRefinement σ cursor 20 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w rest)) ∧
      out.memory 21 = some (.word (BitVec.ofNat w next)) ∧
      out.memory 20 = some (.word (BitVec.ofNat w old)) ∧
      out.memory 22 = some (.word (BitVec.ofNat w (bits + n))) ∧
      out.memory 23 = some (.word (BitVec.ofNat w rest)) ∧
      (∀ addr, addr ≠ 20 → addr ≠ 21 → addr ≠ 22 → addr ≠ 23 →
        out.memory addr = σ.memory addr) := by
  let load (st : Store w) (r : Register) (slot value : ℕ) :=
    (st.writeWord 7 (BitVec.ofNat w slot)).writeWord r (BitVec.ofNat w value)
  let save (st : Store w) (slot value : ℕ) :=
    (st.writeWord 7 (BitVec.ofNat w slot)).writeCellWord (BitVec.ofNat w slot) (BitVec.ofNat w value)
  let a := load σ 1 21 old
  let b := load a 2 20 next
  let c := load b 3 22 bits
  let d := load c 4 18 n
  let e := d.writeWord 3 (BitVec.ofNat w (bits + n))
  let f := save e 21 next
  let g := save f 20 old
  let h := save g 22 (bits + n)
  let i := load h 0 23 (rest + 1)
  let j := i.writeWord 5 1
  let k := j.writeWord 0 (BitVec.ofNat w rest)
  let out := k.writeCellWord (BitVec.ofNat w 23) (BitVec.ofNat w rest)
  have apart {x y : ℕ} (hx : x ≤ 23) (hy : y ≤ 23) (different : x ≠ y) :
      BitVec.ofNat w x ≠ BitVec.ofNat w y := by
    intro eq
    have hxFit := hx.trans_lt fit
    have hyFit := hy.trans_lt fit
    exact different (by simpa [Nat.mod_eq_of_lt hxFit, Nat.mod_eq_of_lt hyFit] using congrArg BitVec.toNat eq)
  have x₁ : Exec tape (loadRowWord 1 21) σ cursor 2 (.normal a cursor) :=
    loadRowWord_exec 1 (by omega) oldCell
  have x₂ : Exec tape (loadRowWord 2 20) a cursor 2 (.normal b cursor) :=
    loadRowWord_exec 2 (by omega) nextCell
  have x₃ : Exec tape (loadRowWord 3 22) b cursor 2 (.normal c cursor) :=
    loadRowWord_exec 3 (by omega) bitsCell
  have x₄ : Exec tape (loadRowWord 4 18) c cursor 2 (.normal d cursor) :=
    loadRowWord_exec 4 (by omega) size
  have x₅ : Exec tape (.prim (.wordBinary .add 3 3 4)) d cursor 1 (.normal e cursor) :=
    Exec.wordBinary .add 3 3 4 (a := BitVec.ofNat w bits) (b := BitVec.ofNat w n)
      (by simp [d, c, load, Store.writeWord]) (by simp [d, load])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have x₆ : Exec tape (storeRefinementWord 2 21) e cursor 2 (.normal f cursor) :=
    storeRefinementWord_exec 2 (by decide) (by omega) (by simp [e, d, c, b, load, Store.writeWord])
  have x₇ : Exec tape (storeRefinementWord 1 20) f cursor 2 (.normal g cursor) :=
    storeRefinementWord_exec 1 (by decide) (by omega)
      (by simp [f, e, d, c, b, a, save, load, Store.writeCellWord, Store.writeWord])
  have x₈ : Exec tape (storeRefinementWord 3 22) g cursor 2 (.normal h cursor) :=
    storeRefinementWord_exec 3 (by decide) (by omega)
      (by simp [g, f, e, save, Store.writeCellWord, Store.writeWord])
  have untouched (addr : BitVec w) (a20 : addr ≠ BitVec.ofNat w 20)
      (a21 : addr ≠ BitVec.ofNat w 21) (a22 : addr ≠ BitVec.ofNat w 22) :
      h.memory addr = σ.memory addr := by
    simp only [h, g, f, e, d, c, b, a, save, load, Store.writeCellWord, Store.writeWord_memory,
      ite_eq_right a20, ite_eq_right a21, ite_eq_right a22]
  have x₉ : Exec tape (loadRowWord 0 23) h cursor 2 (.normal i cursor) :=
    loadRowWord_exec 0 fit
      ((untouched _ (apart (by decide) (by decide) (by decide))
        (apart (by decide) (by decide) (by decide))
        (apart (by decide) (by decide) (by decide))).trans remaining)
  have oneFit : 1 < 2 ^ w := by omega
  have x₁₀ : Exec tape (.prim (.wordConst 5 1)) i cursor 1 (.normal j cursor) :=
    Exec.wordConst 5 oneFit
  have x₁₁ : Exec tape (.prim (.wordBinary .sub 0 0 5)) j cursor 1 (.normal k cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (rest + 1)) (b := BitVec.ofNat w 1)
      (by simp [j, i, load, Store.writeWord]) (by simp [j]) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (rest + 1) 1 oneFit (by omega))
  have x₁₂ : Exec tape (.prim (.store 7 0)) k cursor 1 (.normal out cursor) :=
    Exec.storeWord 7 0 (by simp [k, j, i, load, Store.writeWord]) (by simp [k])
  refine ⟨out, Exec.seqNormal x₁ (Exec.seqNormal x₂ (Exec.seqNormal x₃ (Exec.seqNormal x₄
    (Exec.seqNormal x₅ (Exec.seqNormal x₆ (Exec.seqNormal x₇ (Exec.seqNormal x₈
      (Exec.seqNormal x₉ (Exec.seqNormal x₁₀ (Exec.seqNormal x₁₁ x₁₂)))))))))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [out, k, Store.writeCellWord]
  · have a22 := apart (x := 21) (y := 22) (by decide) (by decide) (by decide)
    have a20 := apart (x := 21) (y := 20) (by decide) (by decide) (by decide)
    have a23 := apart (x := 21) (y := 23) (by decide) (by decide) (by decide)
    change out.memory (BitVec.ofNat w 21) = _
    simp only [out, k, j, i, h, g, f, save, load, Store.writeWord_memory, Store.writeCellWord,
      ite_eq_right a23, ite_eq_right a22, ite_eq_right a20, ite_true]
  · have a22 := apart (x := 20) (y := 22) (by decide) (by decide) (by decide)
    have a23 := apart (x := 20) (y := 23) (by decide) (by decide) (by decide)
    change out.memory (BitVec.ofNat w 20) = _
    simp only [out, k, j, i, h, g, save, load, Store.writeWord_memory, Store.writeCellWord,
      ite_eq_right a23, ite_eq_right a22, ite_true]
  · have a23 := apart (x := 22) (y := 23) (by decide) (by decide) (by decide)
    change out.memory (BitVec.ofNat w 22) = _
    simp only [out, k, j, i, h, save, load, Store.writeWord_memory, Store.writeCellWord,
      ite_eq_right a23, ite_true]
  · change out.memory (BitVec.ofNat w 23) = _
    simp [out, Store.writeCellWord]
  · intro addr a20 a21 a22 a23
    change addr ≠ BitVec.ofNat w 23 at a23
    exact (show out.memory addr = h.memory addr by
      simp only [out, k, j, i, load, Store.writeWord_memory, Store.writeCellWord, ite_eq_right a23]).trans
      (untouched addr a20 a21 a22)

@[expose] public def sampledRefinementBody : Stmt :=
  .seq prepareSampledRefinement (.seq refineSignatureLabelsProgram advanceSampledRefinement)

public structure SampledRefinementHeader {w : ℕ} (n raw table old next bits remaining : ℕ)
    (mem : BitVec w → Option (Value w)) : Prop where
  capacity : mem 16 = some (.word (BitVec.ofNat w (2 * n)))
  tableBase : mem 17 = some (.word (BitVec.ofNat w table))
  columns : mem 18 = some (.word (BitVec.ofNat w n))
  scratch : mem 19 = some (.word (BitVec.ofNat w raw))
  nextBase : mem 20 = some (.word (BitVec.ofNat w next))
  oldBase : mem 21 = some (.word (BitVec.ofNat w old))
  bitBase : mem 22 = some (.word (BitVec.ofNat w bits))
  count : mem 23 = some (.word (BitVec.ofNat w remaining))

public theorem sampledRefinementBody_exec {w n raw table a b bits remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (old : Fin n → ℕ) (value : Fin n → Bool)
    (state : SampledRefinementHeader n raw table a b bits (remaining + 1) σ.memory)
    (oldFit : ∀ x, old x < n)
    (oldWords : PositionWords a ((List.finRange n).map old) σ.memory)
    (bitWords : PositionWords bits ((List.finRange n).map (fun x ↦ (value x).toNat)) σ.memory)
    (header : 24 ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table)
    (bitApart : bits + n ≤ raw ∨ raw + n ≤ bits)
    (bitFit : bits + n < 2 ^ w) (tableFit : table + 2 * n < 2 ^ w) :
    let labels := numberRefinementKeys (fun x ↦ signatureRefinementKey (old x) (value x))
    ∃ (out : Store w) (cost : ℕ),
      Exec tape sampledRefinementBody σ cursor cost (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      SampledRefinementHeader n raw table b a (bits + n) remaining out.memory ∧
      PositionWords b ((List.finRange n).map labels) out.memory ∧ cost ≤ 35 * n + 48 ∧
      (∀ addr, addr ≠ 20 → addr ≠ 21 → addr ≠ 22 → addr ≠ 23 →
        OutsidePositions raw n addr → OutsidePositions b n addr →
        OutsidePositions table (2 * n) addr → out.memory addr = σ.memory addr) := by
  obtain ⟨ready, setup, ct, ar, br, rr, unit, mem⟩ :=
    prepareSampledRefinement_exec (tape := tape) (cursor := cursor) (by omega)
      state.columns state.oldBase state.bitBase state.scratch
  obtain ⟨mapped, cost, refineRun, _, labels, bound, frame⟩ :=
    refineSignatureLabelsProgram_steps (tape := tape) (cursor := cursor) old value oldFit
      (by rw [mem]; exact oldWords) (by rw [mem]; exact bitWords) ct ar br rr unit
      (by rw [mem]; exact state.capacity) (by rw [mem]; exact state.tableBase)
      (by rw [mem]; exact state.columns) (by rw [mem]; exact state.scratch)
      (by rw [mem]; exact state.nextBase) (by omega) (Or.inr rawA) bitApart
      (by omega) bitFit rawB afterB tableFit
  have keep (i : ℕ) (small : i ≤ 23) :
      mapped.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
    have natural : (BitVec.ofNat w i).toNat = i := by
      simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ w)]
    rw [frame, mem]
    all_goals exact Or.inl (by rw [natural]; omega)
  obtain ⟨out, advance, remainingReg, oldCell, nextCell, bitCell, countCell, untouched⟩ :=
    advanceSampledRefinement_exec (tape := tape) (cursor := cursor) (by omega)
      ((keep 18 (by decide)).trans state.columns)
      ((keep 21 (by decide)).trans state.oldBase)
      ((keep 20 (by decide)).trans state.nextBase)
      ((keep 22 (by decide)).trans state.bitBase)
      ((keep 23 (by decide)).trans state.count)
  have apart {i j : ℕ} (low : 24 ≤ i) (hi : i < 2 ^ w) (small : j ≤ 23) :
      BitVec.ofNat w i ≠ BitVec.ofNat w j := by
    intro eq
    have h := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega : j < 2 ^ w)] at h
    omega
  have unchangedHeader (i : ℕ) (small : i ≤ 19) :
      out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
    have avoid (j : ℕ) (lo : 20 ≤ j) (hi : j ≤ 23) : BitVec.ofNat w i ≠ BitVec.ofNat w j := by
      intro eq
      have h := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ w),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ w)] at h
      omega
    exact (untouched _ (avoid 20 (by decide) (by decide)) (avoid 21 (by decide) (by decide))
      (avoid 22 (by decide) (by decide)) (avoid 23 (by decide) (by decide))).trans (keep i (by omega))
  have newWords : PositionWords b ((List.finRange n).map
      (numberRefinementKeys (fun x ↦ signatureRefinementKey (old x) (value x)))) out.memory := by
    intro i hi
    have ih : i < n := by simpa using hi
    have fit : b + i < 2 ^ w := by omega
    rw [untouched _ (apart (by omega) fit (by decide)) (apart (by omega) fit (by decide))
      (apart (by omega) fit (by decide)) (apart (by omega) fit (by decide))]
    exact labels i hi
  refine ⟨out, 9 + (cost + 20), Exec.seqNormal setup (Exec.seqNormal refineRun advance),
    remainingReg, ?_, newWords, by omega, ?_⟩
  · exact ⟨(unchangedHeader 16 (by decide)).trans state.capacity,
      (unchangedHeader 17 (by decide)).trans state.tableBase,
      (unchangedHeader 18 (by decide)).trans state.columns,
      (unchangedHeader 19 (by decide)).trans state.scratch, nextCell, oldCell, bitCell, countCell⟩
  · intro addr h20 h21 h22 h23 rawOutside labelOutside tableOutside
    rw [untouched addr h20 h21 h22 h23, frame addr rawOutside labelOutside tableOutside, mem]

#print axioms prepareSampledRefinement_exec
#print axioms advanceSampledRefinement_exec
#print axioms sampledRefinementBody_exec

end BaselineAudit
