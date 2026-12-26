module

public import IntervalSearchAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def clipLastRun : Stmt :=
  .seq (.prim (.wordBinary .lt 4 7 2))
    (.seq (.ite 4 (.prim (.wordBinary .and 7 2 2)) (.prim (.wordBinary .and 7 7 7)))
      (.prim (.wordBinary .sub 5 7 5)))

private theorem clipLastRun_exec {w start stop endpoint : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (startReg : σ.reg 5 = some (.word (BitVec.ofNat w start)))
    (stopReg : σ.reg 7 = some (.word (BitVec.ofNat w stop)))
    (queryReg : σ.reg 2 = some (.word (BitVec.ofNat w endpoint)))
    (stopFit : stop < 2 ^ w) (endpointFit : endpoint < 2 ^ w)
    (startLe : start ≤ min stop endpoint) :
    ∃ (k : ℕ) (out : Store w), k ≤ 5 ∧
      Exec tape clipLastRun σ cursor k (.normal out cursor) ∧
      out.reg 5 = some (.word (BitVec.ofNat w (min stop endpoint - start))) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.reg 6 = σ.reg 6 ∧ out.memory = σ.memory := by
  let test := if stop < endpoint then (1 : BitVec w) else 0
  let s := σ.writeWord 4 test
  let clipped := min stop endpoint
  let middle := s.writeWord 7 (BitVec.ofNat w clipped)
  let out := middle.writeWord 5 (BitVec.ofNat w (clipped - start))
  have cmp : Exec tape (.prim (.wordBinary .lt 4 7 2)) σ cursor 1 (.normal s cursor) :=
    Exec.wordBinary .lt 4 7 2 stopReg queryReg (eval_lt_nat stopFit endpointFit)
  have choose : ∃ k ≤ 3,
      Exec tape (.ite 4 (.prim (.wordBinary .and 7 2 2)) (.prim (.wordBinary .and 7 7 7)))
        s cursor k (.normal middle cursor) := by
    by_cases lt : stop < endpoint
    · have a : s.reg 7 = some (.word (BitVec.ofNat w stop)) := by
        simpa [s, Store.writeWord] using stopReg
      have t : s.reg 4 = some (.word 1) := by simp [s, test, lt]
      have nz : (1 : BitVec w) ≠ 0 :=
        encoded_nonzero (by omega : 1 < 2 ^ w) (by decide : (1 : ℕ) ≠ 0)
      have copy : Exec tape (.prim (.wordBinary .and 7 7 7)) s cursor 1 (.normal middle cursor) :=
        Exec.wordBinary .and 7 7 7 a a
          (by simp [clipped, min_eq_left lt.le, evalWordBinary])
      exact ⟨2, by decide, Exec.iteNonzero t nz copy⟩
    · have a : s.reg 2 = some (.word (BitVec.ofNat w endpoint)) := by
        simpa [s, Store.writeWord] using queryReg
      have t : s.reg 4 = some (.word 0) := by simp [s, test, lt]
      have copy : Exec tape (.prim (.wordBinary .and 7 2 2)) s cursor 1 (.normal middle cursor) :=
        Exec.wordBinary .and 7 2 2 a a
          (by simp [clipped, min_eq_right (le_of_not_gt lt), evalWordBinary])
      exact ⟨3, by decide, Exec.iteZeroNormal t copy⟩
  obtain ⟨k, hk, branch⟩ := choose
  have startFit : start < 2 ^ w := (startLe.trans (min_le_left _ _)).trans_lt stopFit
  have sub : Exec tape (.prim (.wordBinary .sub 5 7 5)) middle cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 5 7 5 (a := BitVec.ofNat w clipped)
      (by simp [middle]) (by simpa [middle, s, Store.writeWord] using startReg)
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le clipped start startFit startLe)
  refine ⟨1 + (k + 1), out, by omega, Exec.seqNormal cmp (Exec.seqNormal branch sub), ?_⟩
  simp [out, middle, s, clipped, Store.writeWord]

@[expose] public def rankLastRun : Stmt :=
  .seq (.prim (.wordConst 4 1))
    (.seq (.prim (.wordBinary .sub 6 0 4))
      (.seq loadRunStart
        (.seq (.prim (.wordBinary .and 5 7 7))
          (.seq (loadRunField 1) (.seq clipLastRun
            (.seq (loadRunField 2) (.prim (.wordBinary .add 1 7 5))))))))

private theorem rankLastRun_exec {w : ℕ} {runs : Array RankedRun} {base cut endpoint : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (regs : RunCutRegisters σ cut 0 endpoint base) (hcut : 0 < cut) (bound : cut ≤ runs.size)
    (starts : (rankedRunAt runs (cut - 1)).start < endpoint) (endpointFit : endpoint < 2 ^ w) :
    let r := rankedRunAt runs (cut - 1)
    ∃ (k : ℕ) (out : Store w), k ≤ 25 ∧ Exec tape rankLastRun σ cursor k (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (r.before + (min r.stop endpoint - r.start)))) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  dsimp only
  let i := cut - 1
  let r := rankedRunAt runs i
  have index : i < runs.size := by dsimp [i]; omega
  have cap := array.capacity
  have oneFit : 1 < 2 ^ w := by omega
  let a := σ.writeWord 4 (BitVec.ofNat w 1)
  let b := a.writeWord 6 (BitVec.ofNat w i)
  let c := (b.writeWord 4 (BitVec.ofNat w 3)).writeWord 7 (BitVec.ofNat w r.start)
  let d := c.writeWord 5 (BitVec.ofNat w r.start)
  let e := (d.writeWord 4 (BitVec.ofNat w 1)).writeWord 7 (BitVec.ofNat w r.stop)
  have ra := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 oneFit
  have rb : Exec tape (.prim (.wordBinary .sub 6 0 4)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 6 0 4 (b := BitVec.ofNat w 1)
      (by simpa [a, Store.writeWord] using regs.lower) (by simp [a])
      (by simp [evalWordBinary, i, BitVec.ofNat_sub_ofNat_of_le _ _ oneFit hcut])
  have rc : Exec tape loadRunStart b cursor 4 (.normal c cursor) :=
    loadRunStart_exec (by exact array) index
      (by simpa [b, a, Store.writeWord] using regs.arrayBase) (by simp [b])
  have startRead : c.reg 7 = some (.word (BitVec.ofNat w r.start)) := by simp [c]
  have rd : Exec tape (.prim (.wordBinary .and 5 7 7)) c cursor 1 (.normal d cursor) :=
    Exec.wordBinary .and 5 7 7 startRead startRead (by simp [evalWordBinary])
  have re : Exec tape (loadRunField 1) d cursor 6 (.normal e cursor) := by
    have h := loadRunField_exec (tape := tape) (cursor := cursor) 1
      (σ := d) (by exact array) index
      (by simpa [d, c, b, a, Store.writeWord] using regs.arrayBase)
      (by simp [d, c, b, Store.writeWord] : d.reg 6 = some (.word (BitVec.ofNat w i)))
    simpa [RankedRun.field, r, e] using h
  have stopFit : r.stop < 2 ^ w := by
    simpa [RankedRun.field, r] using (array.valuesFit i index 1)
  have minLe : r.start ≤ min r.stop endpoint :=
    le_min (valid.positive i index).le starts.le
  obtain ⟨k, s, hk, clip, lengthReg, queryReg, baseReg, idxReg, memory⟩ :=
    clipLastRun_exec (tape := tape) (cursor := cursor)
      (by simp [e, d, Store.writeWord] : e.reg 5 = some (.word (BitVec.ofNat w r.start)))
      (by simp [e])
      (by simpa [e, d, c, b, a, Store.writeWord] using regs.query)
      stopFit endpointFit minLe
  have array' : RankedRunMemory runs base s.memory := memory ▸ array
  let f := (s.writeWord 4 (BitVec.ofNat w 2)).writeWord 7 (BitVec.ofNat w r.before)
  let out := f.writeWord 1 (BitVec.ofNat w (r.before + (min r.stop endpoint - r.start)))
  have rf : Exec tape (loadRunField 2) s cursor 6 (.normal f cursor) := by
    have h := loadRunField_exec (tape := tape) (cursor := cursor) 2 array' index
      (by rw [baseReg]; simpa [e, d, c, b, a, Store.writeWord] using regs.arrayBase)
      (by rw [idxReg]; simp [e, d, c, b, Store.writeWord])
    simpa [RankedRun.field, r, f] using h
  have rg : Exec tape (.prim (.wordBinary .add 1 7 5)) f cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 1 7 5 (a := BitVec.ofNat w r.before)
      (by simp [f]) (by simpa [f, Store.writeWord] using lengthReg)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  refine ⟨1 + (1 + (4 + (1 + (6 + (k + (6 + 1)))))), out, by omega, ?_, by simp [out, r, i],
    ?_, ?_, memory⟩
  · exact Exec.seqNormal ra (Exec.seqNormal rb (Exec.seqNormal rc (Exec.seqNormal rd
      (Exec.seqNormal re (Exec.seqNormal clip (Exec.seqNormal rf rg))))))
  · simpa [out, f, e, d, c, b, a, Store.writeWord] using queryReg
  · simpa [out, f, e, d, c, b, a, Store.writeWord] using baseReg

@[expose] public def runPrefixRankProgram : Stmt :=
  .seq runCutProgram (.ite 0 (.prim (.wordConst 1 0)) rankLastRun)

public theorem runPrefixRankProgram_exec {w : ℕ} {runs : Array RankedRun} {base endpoint : ℕ}
    {σ : Store w} {tape : BitTape} {cursor digits : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (regs : RunCutRegisters σ 0 runs.size endpoint base) (endpointFit : endpoint < 2 ^ w)
    (window : runs.size < 2 ^ digits) :
    ∃ (k : ℕ) (out : Store w), Exec tape runPrefixRankProgram σ cursor k (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (runPrefixRank runs endpoint))) ∧
      out.memory = σ.memory ∧ k ≤ 15 * digits + 27 ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 := by
  let predicate := fun i ↦ decide ((rankedRunAt runs i).start < endpoint)
  let cut := (prefixCut predicate 0 runs.size).1
  obtain ⟨q, s, search, sregs, memory, hq⟩ :=
    runCutProgram_exec (tape := tape) (cursor := cursor) array regs (by simp) endpointFit
  have probes := prefixCut_probes_le predicate 0 runs.size digits window
  change q ≤ 15 * (prefixCut predicate 0 runs.size).2 + 1 at hq
  have cost : q ≤ 15 * digits + 1 := by omega
  have hspec : cut ≤ runs.size ∧
      ∀ i < runs.size, (rankedRunAt runs i).start < endpoint ↔ i < cut :=
    runPrefixCut_spec runs valid endpoint
  have cap := array.capacity
  by_cases zero : cut = 0
  · have t : s.reg 0 = some (.word 0) := by
      have e : s.reg 0 = some (.word (BitVec.ofNat w cut)) := sregs.lower
      simpa [zero] using e
    let out := s.writeWord 1 (0 : BitVec w)
    have write : Exec tape (.prim (.wordConst 1 0)) s cursor 1 (.normal out cursor) :=
      Exec.wordConst 1 (Nat.two_pow_pos w)
    refine ⟨q + 3, out, Exec.seqNormal search (Exec.iteZeroNormal t write), ?_, memory, by omega, ?_, ?_⟩
    · unfold runPrefixRank
      change out.reg 1 = some (.word (BitVec.ofNat w (if cut = 0 then 0 else _)))
      simp [out, zero]
    · simpa [out, Store.writeWord] using sregs.query.trans regs.query.symm
    · simpa [out, Store.writeWord] using sregs.arrayBase.trans regs.arrayBase.symm
  · have positive : 0 < cut := Nat.pos_of_ne_zero zero
    have idx : cut - 1 < runs.size := by omega
    have starts : (rankedRunAt runs (cut - 1)).start < endpoint := (hspec.2 _ idx).mpr (by omega)
    have array' : RankedRunMemory runs base s.memory := memory ▸ array
    obtain ⟨r, out, hr, rest, result, hquery, hbase, hmem⟩ :=
      rankLastRun_exec (tape := tape) (cursor := cursor)
        array' valid sregs positive hspec.1 starts endpointFit
    have nz : BitVec.ofNat w cut ≠ 0 := encoded_nonzero (by omega) zero
    refine ⟨q + (r + 1), out, Exec.seqNormal search (Exec.iteNonzero sregs.lower nz rest),
      ?_, hmem.trans memory, by omega, hquery.trans (sregs.query.trans regs.query.symm),
      hbase.trans (sregs.arrayBase.trans regs.arrayBase.symm)⟩
    unfold runPrefixRank
    change out.reg 1 = some (.word (BitVec.ofNat w (if cut = 0 then 0 else _)))
    rw [ite_eq_right zero]
    exact result

public theorem runPrefixRank_lt_capacity {w : ℕ} {runs : Array RankedRun} {endpoint : ℕ}
    (valid : RankedRunsValid runs) (endpointFit : endpoint < 2 ^ w) :
    runPrefixRank runs endpoint < 2 ^ w := by
  rw [runPrefixRank_eq_card runs valid]
  refine lt_of_le_of_lt ?_ endpointFit
  have sub :
      (((Finset.range runs.size).biUnion fun i ↦
        Finset.Ico (rankedRunAt runs i).start (rankedRunAt runs i).stop).filter
        (fun i ↦ i < endpoint)) ⊆ Finset.range endpoint :=
    fun _ hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  simpa only [Finset.card_range] using Finset.card_le_card sub

public theorem runPrefixRankProgram_steps {w : ℕ} {runs : Array RankedRun} {base endpoint : ℕ}
    {σ : Store w} {tape : BitTape} {cursor digits : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (regs : RunCutRegisters σ 0 runs.size endpoint base) (endpointFit : endpoint < 2 ^ w)
    (window : runs.size < 2 ^ digits) :
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep runPrefixRankProgram.toProgram) tape (σ.at 0) cursor k
        (out.at runPrefixRankProgram.size) cursor ∧
      out.reg 1 = some (.word (BitVec.ofNat w (runPrefixRank runs endpoint))) ∧
      runPrefixRank runs endpoint < 2 ^ w ∧ out.memory = σ.memory ∧ k ≤ 15 * digits + 27 ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 := by
  obtain ⟨k, out, h, result, mem, cost, query, baseReg⟩ :=
    runPrefixRankProgram_exec (tape := tape) (cursor := cursor) array valid regs endpointFit window
  refine ⟨k, out, ?_, result, runPrefixRank_lt_capacity valid endpointFit, mem, cost, query, baseReg⟩
  simpa [Reaches] using h.compile_correct runPrefixRankProgram.toProgram 0
    runPrefixRankProgram.contains_toProgram

#print axioms runPrefixRank_lt_capacity
#print axioms runPrefixRankProgram_exec
#print axioms runPrefixRankProgram_steps

end BaselineAudit
