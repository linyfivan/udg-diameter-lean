module

public import IntervalRamAudit

namespace BaselineAudit

open UDG.Ram
open scoped BigOperators

@[expose] public def runLength (runs : Array RankedRun) (i : ℕ) : ℕ :=
  (rankedRunAt runs i).stop - (rankedRunAt runs i).start

@[expose] public def cumulativeRunLength (runs : Array RankedRun) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, runLength runs j

public theorem cumulativeRunLength_le_start {runs : Array RankedRun} (valid : RankedRunsValid runs)
    {i : ℕ} (hi : i < runs.size) :
    cumulativeRunLength runs i ≤ (rankedRunAt runs i).start := by
  induction i with
  | zero => simp [cumulativeRunLength]
  | succ i ih =>
    have hi' : i < runs.size := by omega
    have positive := valid.positive i hi'
    have before := ih hi'
    have ordered := valid.separated i (i + 1) (by omega) hi
    rw [cumulativeRunLength, Finset.sum_range_succ]
    change cumulativeRunLength runs i + runLength runs i ≤ _
    unfold runLength
    omega

public structure RunEndpointMemory {w : ℕ} (runs : Array RankedRun) (base : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : base + 3 * runs.size < 2 ^ w
  stopsFit : ∀ i < runs.size, (rankedRunAt runs i).stop < 2 ^ w
  starts : ∀ i < runs.size, memory (BitVec.ofNat w (base + 3 * i)) =
    some (.word (BitVec.ofNat w (rankedRunAt runs i).start))
  stops : ∀ i < runs.size, memory (BitVec.ofNat w (base + 3 * i + 1)) =
    some (.word (BitVec.ofNat w (rankedRunAt runs i).stop))

@[expose] public def preservesNonCumulative {w : ℕ} (base count : ℕ)
    (before after : BitVec w → Option (Value w)) : Prop :=
  ∀ address, (∀ i < count, address ≠ BitVec.ofNat w (base + 3 * i + 2)) →
    after address = before address

@[expose] public def cumulativeInitialized {w : ℕ} (runs : Array RankedRun)
    (base count : ℕ) (memory : BitVec w → Option (Value w)) : Prop :=
  ∀ i < count, memory (BitVec.ofNat w (base + 3 * i + 2)) =
    some (.word (BitVec.ofNat w (cumulativeRunLength runs i)))

public structure RankBuildRegisters {w : ℕ} (σ : Store w) (runs : Array RankedRun)
    (base i : ℕ) : Prop where
  total : σ.reg 0 = some (.word (BitVec.ofNat w (cumulativeRunLength runs i)))
  remaining : σ.reg 1 = some (.word (BitVec.ofNat w (runs.size - i)))
  address : σ.reg 2 = some (.word (BitVec.ofNat w (base + 3 * i)))

@[expose] public def fillRankBody : Stmt :=
  .seq (.prim (.wordConst 4 1))
    (.seq (.prim (.load .word 5 2))
      (.seq (.prim (.wordBinary .add 7 2 4))
        (.seq (.prim (.load .word 6 7))
          (.seq (.prim (.wordBinary .add 7 7 4))
            (.seq (.prim (.store 7 0))
              (.seq (.prim (.wordBinary .sub 5 6 5))
                (.seq (.prim (.wordBinary .add 0 0 5))
                  (.seq (.prim (.wordBinary .add 2 7 4)) (.prim (.wordBinary .sub 1 1 4))))))))))

@[expose] public def fillRankProgram : Stmt :=
  .loop 1 fillRankBody

private theorem fillRankBody_exec {w : ℕ} {runs : Array RankedRun} {base i : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (ordered : RankedRunsValid runs) (input : RunEndpointMemory runs base σ.memory)
    (regs : RankBuildRegisters σ runs base i) (index : i < runs.size) :
    ∃ out : Store w, Exec tape fillRankBody σ cursor 10 (.normal out cursor) ∧
      RankBuildRegisters out runs base (i + 1) ∧
      out.memory = (σ.writeCellWord (BitVec.ofNat w (base + 3 * i + 2))
        (BitVec.ofNat w (cumulativeRunLength runs i))).memory := by
  let r := rankedRunAt runs i
  let total := cumulativeRunLength runs i
  let address := base + 3 * i
  let remaining := runs.size - i
  have capacity := input.capacity
  have oneFit : 1 < 2 ^ w := by omega
  have startFit : r.start < 2 ^ w := (ordered.positive i index).trans (input.stopsFit i index)
  have startLe : r.start ≤ r.stop := (ordered.positive i index).le
  have nextTotal : total + (r.stop - r.start) = cumulativeRunLength runs (i + 1) := by
    simp [cumulativeRunLength, Finset.sum_range_succ, total, runLength, r]
  let a := σ.writeWord 4 (BitVec.ofNat w 1)
  let b := a.writeWord 5 (BitVec.ofNat w r.start)
  let c := b.writeWord 7 (BitVec.ofNat w (address + 1))
  let d := c.writeWord 6 (BitVec.ofNat w r.stop)
  let e := d.writeWord 7 (BitVec.ofNat w (address + 2))
  let f := e.writeCellWord (BitVec.ofNat w (address + 2)) (BitVec.ofNat w total)
  let g := f.writeWord 5 (BitVec.ofNat w (r.stop - r.start))
  let h := g.writeWord 0 (BitVec.ofNat w (total + (r.stop - r.start)))
  let j := h.writeWord 2 (BitVec.ofNat w (address + 3))
  let out := j.writeWord 1 (BitVec.ofNat w (remaining - 1))
  have ea := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 oneFit
  have eb : Exec tape (.prim (.load .word 5 2)) a cursor 1 (.normal b cursor) :=
    Exec.loadWord 5 2 (addr := BitVec.ofNat w address)
      (by simpa [a, Store.writeWord, address] using regs.address) (input.starts i index)
  have ec : Exec tape (.prim (.wordBinary .add 7 2 4)) b cursor 1 (.normal c cursor) :=
    Exec.wordBinary .add 7 2 4 (a := BitVec.ofNat w address) (b := BitVec.ofNat w 1)
      (by simpa [b, a, Store.writeWord, address] using regs.address)
      (by simp [b, a, Store.writeWord]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have ed : Exec tape (.prim (.load .word 6 7)) c cursor 1 (.normal d cursor) :=
    Exec.loadWord 6 7 (addr := BitVec.ofNat w (address + 1)) (by simp [c]) (input.stops i index)
  have ee : Exec tape (.prim (.wordBinary .add 7 7 4)) d cursor 1 (.normal e cursor) := by
    have plus : (address + 1) + 1 = address + 2 := by omega
    exact Exec.wordBinary .add 7 7 4
      (a := BitVec.ofNat w (address + 1)) (b := BitVec.ofNat w 1)
      (by simp [d, c, Store.writeWord]) (by simp [d, c, b, a, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, plus])
  have ef : Exec tape (.prim (.store 7 0)) e cursor 1 (.normal f cursor) :=
    Exec.storeWord 7 0 (addr := BitVec.ofNat w (address + 2)) (by simp [e])
      (by simpa [e, d, c, b, a, Store.writeWord, total] using regs.total)
  have eg : Exec tape (.prim (.wordBinary .sub 5 6 5)) f cursor 1 (.normal g cursor) :=
    Exec.wordBinary .sub 5 6 5 (a := BitVec.ofNat w r.stop) (b := BitVec.ofNat w r.start)
      (by simp [f, e, d, Store.writeCellWord, Store.writeWord])
      (by simp [f, e, d, c, b, Store.writeCellWord, Store.writeWord])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ startFit startLe)
  have eh : Exec tape (.prim (.wordBinary .add 0 0 5)) g cursor 1 (.normal h cursor) :=
    Exec.wordBinary .add 0 0 5 (a := BitVec.ofNat w total) (b := BitVec.ofNat w (r.stop - r.start))
      (by simpa [g, f, e, d, c, b, a, Store.writeWord, Store.writeCellWord, total] using regs.total)
      (by simp [g]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have ej : Exec tape (.prim (.wordBinary .add 2 7 4)) h cursor 1 (.normal j cursor) := by
    have plus : (address + 2) + 1 = address + 3 := by omega
    exact Exec.wordBinary .add 2 7 4
      (a := BitVec.ofNat w (address + 2)) (b := BitVec.ofNat w 1)
      (by simp [h, g, f, e, Store.writeCellWord, Store.writeWord])
      (by simp [h, g, f, e, d, c, b, a, Store.writeCellWord, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, plus])
  have eo : Exec tape (.prim (.wordBinary .sub 1 1 4)) j cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 1 1 4 (a := BitVec.ofNat w remaining) (b := BitVec.ofNat w 1)
      (by simpa [j, h, g, f, e, d, c, b, a, Store.writeWord, Store.writeCellWord, remaining]
        using regs.remaining)
      (by simp [j, h, g, f, e, d, c, b, a, Store.writeWord, Store.writeCellWord])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le remaining 1 oneFit (by omega)])
  refine ⟨out, ?_, ⟨?_, ?_, ?_⟩, rfl⟩
  · exact Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal ed
      (Exec.seqNormal ee (Exec.seqNormal ef (Exec.seqNormal eg (Exec.seqNormal eh
        (Exec.seqNormal ej eo))))))))
  · simp [out, j, h, Store.writeWord, nextTotal]
  · have eq : remaining - 1 = runs.size - (i + 1) := by dsimp [remaining]; omega
    simp [out, eq]
  · have eq : address + 3 = base + 3 * (i + 1) := by dsimp [address]; omega
    simp [out, j, Store.writeWord, eq]

private theorem wordAddress_ne {w a b : ℕ} (afit : a < 2 ^ w) (bfit : b < 2 ^ w)
    (different : a ≠ b) : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro h
  exact different (by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt afit, Nat.mod_eq_of_lt bfit]
      using (congrArg BitVec.toNat h))

private theorem fillRankProgram_exec_from {w : ℕ} {runs : Array RankedRun} {base i : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (ordered : RankedRunsValid runs) (input : RunEndpointMemory runs base σ.memory)
    (regs : RankBuildRegisters σ runs base i) (upto : i ≤ runs.size)
    (filled : cumulativeInitialized runs base i σ.memory) :
    ∃ out : Store w,
      Exec tape fillRankProgram σ cursor (12 * (runs.size - i) + 1) (.normal out cursor) ∧
      RankBuildRegisters out runs base runs.size ∧
      RunEndpointMemory runs base out.memory ∧
      cumulativeInitialized runs base runs.size out.memory ∧
      preservesNonCumulative base runs.size σ.memory out.memory := by
  by_cases done : i = runs.size
  · subst i
    have stop : σ.reg 1 = some (.word (0 : BitVec w)) := by simpa using regs.remaining
    exact ⟨σ, by simpa [fillRankProgram] using (Exec.loopExit stop : Exec tape fillRankProgram σ cursor 1
      (.normal σ cursor)), regs, input, filled, fun _ _ ↦ rfl⟩
  · have hi : i < runs.size := lt_of_le_of_ne upto done
    have cap := input.capacity
    obtain ⟨s, body, nextRegs, update⟩ :=
      fillRankBody_exec (tape := tape) (cursor := cursor) ordered input regs hi
    let changed := BitVec.ofNat w (base + 3 * i + 2)
    have hit : s.memory changed = some (.word (BitVec.ofNat w (cumulativeRunLength runs i))) := by
      rw [update]
      simp [Store.writeCellWord, changed]
    have unchanged {address : BitVec w} (h : address ≠ changed) : s.memory address = σ.memory address := by
      rw [update]
      simp [Store.writeCellWord, show address ≠ BitVec.ofNat w (base + 3 * i + 2) from h]
    have addrFit : base + 3 * i + 2 < 2 ^ w := by omega
    have nextInput : RunEndpointMemory runs base s.memory := by
      refine ⟨cap, input.stopsFit, ?_, ?_⟩
      · intro j hj
        rw [unchanged (wordAddress_ne (a := base + 3 * j) (by omega) addrFit (by omega))]
        exact input.starts j hj
      · intro j hj
        rw [unchanged (wordAddress_ne (a := base + 3 * j + 1) (by omega) addrFit (by omega))]
        exact input.stops j hj
    have nextFilled : cumulativeInitialized runs base (i + 1) s.memory := by
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | rfl
      · rw [unchanged (wordAddress_ne (a := base + 3 * j + 2) (by omega) addrFit (by omega))]
        exact filled j before
      · exact hit
    obtain ⟨out, rest, outRegs, outInput, allFilled, frame⟩ :=
      fillRankProgram_exec_from ordered nextInput nextRegs (by omega) nextFilled
    have more : BitVec.ofNat w (runs.size - i) ≠ 0 := by
      change BitVec.ofNat w (runs.size - i) ≠ BitVec.ofNat w 0
      exact wordAddress_ne (by omega) (Nat.two_pow_pos w) (by omega)
    have total : 10 + 2 + (12 * (runs.size - (i + 1)) + 1) = 12 * (runs.size - i) + 1 := by omega
    refine ⟨out, total ▸ Exec.loopNormal regs.remaining more body rest, outRegs,
      outInput, allFilled, ?_⟩
    intro address outside
    exact (frame address outside).trans (unchanged (outside i hi))
termination_by runs.size - i
decreasing_by omega

public theorem fillRankProgram_exec {w : ℕ} {runs : Array RankedRun} {base : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (ordered : RankedRunsValid runs) (input : RunEndpointMemory runs base σ.memory)
    (regs : RankBuildRegisters σ runs base 0) :
    ∃ out : Store w,
      Exec tape fillRankProgram σ cursor (12 * runs.size + 1) (.normal out cursor) ∧
      RankedRunMemory runs base out.memory ∧
      RankBuildRegisters out runs base runs.size ∧
      preservesNonCumulative base runs.size σ.memory out.memory := by
  obtain ⟨out, exec, outRegs, outInput, filled, frame⟩ :=
    fillRankProgram_exec_from (tape := tape) (cursor := cursor) ordered input regs (Nat.zero_le _)
      (by intro i hi; omega)
  refine ⟨out, exec, ⟨outInput.capacity, ?_, ?_⟩, outRegs, frame⟩
  · intro i hi field
    have stop := outInput.stopsFit i hi
    have start := (ordered.positive i hi).trans stop
    have before : (rankedRunAt runs i).before < 2 ^ w := by
      rw [ordered.cumulative i hi]
      exact (cumulativeRunLength_le_start ordered hi).trans_lt start
    fin_cases field <;> simp [RankedRun.field, start, stop, before]
  · intro i hi field
    fin_cases field
    · simpa [RankedRun.field] using outInput.starts i hi
    · simpa [RankedRun.field] using outInput.stops i hi
    · simpa [RankedRun.field, ordered.cumulative i hi, cumulativeRunLength, runLength] using
        filled i hi

public theorem fillRankProgram_steps {w : ℕ} {runs : Array RankedRun} {base : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (ordered : RankedRunsValid runs) (input : RunEndpointMemory runs base σ.memory)
    (regs : RankBuildRegisters σ runs base 0) :
    ∃ out : Store w,
      Steps (machineStep fillRankProgram.toProgram) tape (σ.at 0) cursor (12 * runs.size + 1)
        (out.at fillRankProgram.size) cursor ∧
      RankedRunMemory runs base out.memory ∧
      RankBuildRegisters out runs base runs.size ∧
      preservesNonCumulative base runs.size σ.memory out.memory := by
  obtain ⟨out, exec, encoded, final, frame⟩ := fillRankProgram_exec ordered input regs
  refine ⟨out, ?_, encoded, final, frame⟩
  simpa [Reaches] using exec.compile_correct fillRankProgram.toProgram 0
    fillRankProgram.contains_toProgram

#print axioms cumulativeRunLength_le_start
#print axioms fillRankProgram_steps

@[expose] public def rankedEndpointModel (count : ℕ) (start stop : ℕ → ℕ) : Array RankedRun :=
  Array.ofFn (fun i : Fin count ↦
    ⟨start i, stop i, ∑ j ∈ Finset.range i.val, (stop j - start j)⟩)

@[simp] public theorem rankedEndpointModel_size (count : ℕ) (start stop : ℕ → ℕ) :
    (rankedEndpointModel count start stop).size = count := by
  simp [rankedEndpointModel]

private theorem rankedRunAt_endpointModel {count : ℕ} (start stop : ℕ → ℕ) {i : ℕ}
    (hi : i < count) :
    rankedRunAt (rankedEndpointModel count start stop) i =
      ⟨start i, stop i, ∑ j ∈ Finset.range i, (stop j - start j)⟩ := by
  simp [rankedRunAt, rankedEndpointModel, hi]

public theorem rankedEndpointModel_valid {count : ℕ} (start stop : ℕ → ℕ)
    (positive : ∀ i < count, start i < stop i)
    (ordered : ∀ i j, i < j → j < count → stop i ≤ start j) :
    RankedRunsValid (rankedEndpointModel count start stop) := by
  have reading {i : ℕ} (h : i < count) := rankedRunAt_endpointModel start stop h
  constructor
  · intro i hi
    have h : i < count := by simpa using hi
    simpa only [reading h] using positive i h
  · intro i j h hj
    have h' : j < count := by simpa using hj
    simpa only [reading (h.trans h'), reading h'] using ordered i j h h'
  · intro i hi
    have h : i < count := by simpa using hi
    rw [reading h]
    change (∑ j ∈ Finset.range i, (stop j - start j)) = _
    apply Finset.sum_congr rfl
    intro j hj
    rw [reading ((Finset.mem_range.mp hj).trans h)]

public theorem fillRankProgram_from_endpoints_exec {w count base : ℕ} (start stop : ℕ → ℕ)
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (capacity : base + 3 * count < 2 ^ w)
    (positive : ∀ i < count, start i < stop i)
    (ordered : ∀ i j, i < j → j < count → stop i ≤ start j)
    (fits : ∀ i < count, stop i < 2 ^ w)
    (starts : ∀ i < count, σ.memory (BitVec.ofNat w (base + 3 * i)) =
      some (.word (BitVec.ofNat w (start i))))
    (stops : ∀ i < count, σ.memory (BitVec.ofNat w (base + 3 * i + 1)) =
      some (.word (BitVec.ofNat w (stop i))))
    (acc : σ.reg 0 = some (.word 0))
    (len : σ.reg 1 = some (.word (BitVec.ofNat w count)))
    (ptr : σ.reg 2 = some (.word (BitVec.ofNat w base))) :
    ∃ out : Store w,
      Exec tape fillRankProgram σ cursor (12 * count + 1) (.normal out cursor) ∧
      RankedRunMemory (rankedEndpointModel count start stop) base out.memory ∧
      preservesNonCumulative base count σ.memory out.memory := by
  let runs := rankedEndpointModel count start stop
  have sz : runs.size = count := rankedEndpointModel_size count start stop
  have reading {i : ℕ} (h : i < count) := rankedRunAt_endpointModel start stop h
  have input : RunEndpointMemory runs base σ.memory := by
    refine ⟨by simpa only [sz] using capacity, ?_, ?_, ?_⟩
    · intro i hi
      have h : i < count := by simpa only [sz] using hi
      simpa only [show rankedRunAt runs i = _ from reading h] using fits i h
    · intro i hi
      have h : i < count := by simpa only [sz] using hi
      simpa only [show rankedRunAt runs i = _ from reading h] using starts i h
    · intro i hi
      have h : i < count := by simpa only [sz] using hi
      simpa only [show rankedRunAt runs i = _ from reading h] using stops i h
  have reg : RankBuildRegisters σ runs base 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [cumulativeRunLength] using acc
    · simpa [sz] using len
    · simpa using ptr
  obtain ⟨out, run, ranked, _, frame⟩ :=
    fillRankProgram_exec (tape := tape) (cursor := cursor)
      (rankedEndpointModel_valid start stop positive ordered) input reg
  exact ⟨out, by simpa only [rankedEndpointModel_size] using run, ranked,
    by simpa only [rankedEndpointModel_size] using frame⟩

public theorem fillRankProgram_from_endpoints {w count base : ℕ} (start stop : ℕ → ℕ)
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (capacity : base + 3 * count < 2 ^ w)
    (positive : ∀ i < count, start i < stop i)
    (ordered : ∀ i j, i < j → j < count → stop i ≤ start j)
    (fits : ∀ i < count, stop i < 2 ^ w)
    (starts : ∀ i < count, σ.memory (BitVec.ofNat w (base + 3 * i)) =
      some (.word (BitVec.ofNat w (start i))))
    (stops : ∀ i < count, σ.memory (BitVec.ofNat w (base + 3 * i + 1)) =
      some (.word (BitVec.ofNat w (stop i))))
    (acc : σ.reg 0 = some (.word 0))
    (len : σ.reg 1 = some (.word (BitVec.ofNat w count)))
    (ptr : σ.reg 2 = some (.word (BitVec.ofNat w base))) :
    ∃ out : Store w,
      Steps (machineStep fillRankProgram.toProgram) tape (σ.at 0) cursor (12 * count + 1)
        (out.at fillRankProgram.size) cursor ∧
      RankedRunMemory (rankedEndpointModel count start stop) base out.memory ∧
      preservesNonCumulative base count σ.memory out.memory := by
  obtain ⟨out, exec, encoded, frame⟩ := fillRankProgram_from_endpoints_exec start stop capacity
    positive ordered fits starts stops acc len ptr
  refine ⟨out, ?_, encoded, frame⟩
  simpa [Reaches] using exec.compile_correct fillRankProgram.toProgram 0
    fillRankProgram.contains_toProgram

#print axioms rankedEndpointModel_valid
#print axioms fillRankProgram_from_endpoints

end BaselineAudit
