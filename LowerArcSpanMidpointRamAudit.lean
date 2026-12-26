module

public import LowerArcHeightRamAudit
public import RealCutProbeRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def computeLowerArcSpanMidpoint (loSlot hiSlot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 4 loSlot))
    (.seq (.prim (.load .real 1 4))
      (.seq (.prim (.wordConst 4 hiSlot))
        (.seq (.prim (.load .real 7 4))
          (.seq (.prim (.realBinary .add 1 1 7))
            (.seq (.prim (.realConst 4 2)) (.prim (.realBinary .div 1 1 4)))))))

public theorem computeLowerArcSpanMidpoint_exec {w loSlot hiSlot : ℕ} {lo hi : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi)) :
    ∃ out, Exec tape (computeLowerArcSpanMidpoint loSlot hiSlot) σ cursor 7 (.normal out cursor) ∧
      out.reg 1 = some (.real ((lo + hi) / 2)) ∧ out.memory = σ.memory ∧
      ∀ r, r ≠ 1 → r ≠ 4 → r ≠ 7 → out.reg r = σ.reg r := by
  let loAddr := σ.writeWord 4 (BitVec.ofNat w loSlot)
  let withLo := loAddr.writeRegisterValue 1 (.real lo)
  let hiAddr := withLo.writeWord 4 (BitVec.ofNat w hiSlot)
  let bounds := hiAddr.writeRegisterValue 7 (.real hi)
  let summed := bounds.writeRegisterValue 1 (.real (lo + hi))
  let divisor := summed.writeRegisterValue 4 (.real 2)
  let out := divisor.writeRegisterValue 1 (.real ((lo + hi) / 2))
  have addressLo : Exec tape (.prim (.wordConst 4 loSlot)) σ cursor 1 (.normal loAddr cursor) :=
    Exec.wordConst 4 loFits
  have readLo : Exec tape (.prim (.load .real 1 4)) loAddr cursor 1 (.normal withLo cursor) :=
    Exec.loadRealValue 1 4 (addr := BitVec.ofNat w loSlot) (by simp [loAddr]) loCell
  have addressHi : Exec tape (.prim (.wordConst 4 hiSlot)) withLo cursor 1 (.normal hiAddr cursor) :=
    Exec.wordConst 4 hiFits
  have readHi : Exec tape (.prim (.load .real 7 4)) hiAddr cursor 1 (.normal bounds cursor) :=
    Exec.loadRealValue 7 4 (addr := BitVec.ofNat w hiSlot) (by simp [hiAddr]) hiCell
  have add : Exec tape (.prim (.realBinary .add 1 1 7)) bounds cursor 1 (.normal summed cursor) :=
    Exec.realBinaryValue .add 1 1 7 (a := lo) (b := hi)
      (by simp [bounds, hiAddr, withLo, Store.writeRegisterValue, Store.writeWord]) (by simp [bounds]) rfl
  have constant : Exec tape (.prim (.realConst 4 2)) summed cursor 1 (.normal divisor cursor) := by
    simpa only [divisor, Rat.cast_ofNat] using
      (Exec.realConstant (σ := summed) (tape := tape) (cursor := cursor) 4 2)
  have divide : Exec tape (.prim (.realBinary .div 1 1 4)) divisor cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .div 1 1 4 (a := lo + hi) (b := 2)
      (by simp [divisor, summed, Store.writeRegisterValue]) (by simp [divisor]) (by simp [evalRealBinary])
  have run : Exec tape (computeLowerArcSpanMidpoint loSlot hiSlot) σ cursor 7 (.normal out cursor) :=
    Exec.seqNormal addressLo (Exec.seqNormal readLo (Exec.seqNormal addressHi (Exec.seqNormal readHi
      (Exec.seqNormal add (Exec.seqNormal constant divide)))))
  refine ⟨out, run, by simp [out], rfl, ?_⟩
  intro r notQuery notScratch notHi
  simp [out, divisor, summed, bounds, hiAddr, withLo, loAddr, Store.writeRegisterValue, Store.writeWord,
    notQuery, notScratch, notHi]

@[expose] public def evaluateLowerArcAtSpanMidpoint (loSlot hiSlot : ℕ) : Stmt :=
  .seq (computeLowerArcSpanMidpoint loSlot hiSlot) evaluateLowerArc

public theorem evaluateLowerArcAtSpanMidpoint_steps {w loSlot hiSlot : ℕ} {R lo hi a b : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (oneFits : 1 < 2 ^ w) (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi))
    (radius : σ.reg 0 = some (.real R)) (centerX : σ.reg 2 = some (.real a))
    (centerY : σ.reg 3 = some (.real b))
    (positive : lo < hi) (support : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - a)^2) :
    ∃ out, Exec tape (evaluateLowerArcAtSpanMidpoint loSlot hiSlot) σ cursor 15 (.normal out cursor) ∧
      Steps (machineStep (evaluateLowerArcAtSpanMidpoint loSlot hiSlot).toProgram)
        tape (σ.at 0) cursor 15 (out.at (evaluateLowerArcAtSpanMidpoint loSlot hiSlot).size) cursor ∧
      out.reg 7 = some (.real (lowerCircularArc R a b ((lo + hi) / 2))) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = some (.real ((lo + hi) / 2)) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  obtain ⟨prepared, compute, sample, before, keep⟩ :=
    computeLowerArcSpanMidpoint_exec (tape := tape) (cursor := cursor) loFits hiFits loCell hiCell
  have radius' := keep 0 (by decide) (by decide) (by decide)
  have x' := keep 2 (by decide) (by decide) (by decide)
  have y' := keep 3 (by decide) (by decide) (by decide)
  obtain ⟨out, eval, _, _, _, height, _, after, radius'', sample', x'', y''⟩ :=
    evaluateLowerArc_steps (tape := tape) (cursor := cursor) (radius'.trans radius)
      sample (x'.trans centerX) (y'.trans centerY) oneFits
  have feasible := support ((lo + hi) / 2) ⟨by linarith, by linarith⟩
  have run : Exec tape (evaluateLowerArcAtSpanMidpoint loSlot hiSlot) σ cursor 15 (.normal out cursor) :=
    Exec.seqNormal compute eval
  refine ⟨out, run, ?_, height feasible, radius''.trans radius', sample'.trans sample,
    x''.trans x', y''.trans y', after.trans before⟩
  simpa [Reaches] using run.compile_correct (evaluateLowerArcAtSpanMidpoint loSlot hiSlot).toProgram 0
    (evaluateLowerArcAtSpanMidpoint loSlot hiSlot).contains_toProgram

#print axioms computeLowerArcSpanMidpoint_exec
#print axioms evaluateLowerArcAtSpanMidpoint_steps

end BaselineAudit
