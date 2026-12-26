module

public import BinaryRankReportRamAudit
public import RankArcPackedMonoAudit
public import IntervalRowBodyAudit

namespace BaselineAudit

open UDG.Ram Set

public structure BinaryReportLayout where
  query : RankArcQuerySlots
  rootSlot : ℕ
  topSlot : ℕ
  baseSlot : ℕ
  outSlot : ℕ
  heightSlot : ℕ
  maxFrames : ℕ
  stackBase : ℕ
  outBase : ℕ
  height : ℕ
  outCap : ℕ

@[expose] public def BinaryReportLayout.stackArea (L : BinaryReportLayout) : Set ℕ :=
  Ico L.stackBase (L.stackBase + 3 * (L.height + 1))

@[expose] public def BinaryReportLayout.outArea (L : BinaryReportLayout) : Set ℕ :=
  Ico L.outBase (L.outBase + 3 * L.outCap)

@[expose] public def BinaryReportLayout.headers (L : BinaryReportLayout) : List ℕ :=
  [L.topSlot, L.outSlot, L.heightSlot, L.query.queryBounds, L.query.queryBounds + 1]

@[expose] public def BinaryReportLayout.writes (L : BinaryReportLayout) : Set ℕ :=
  L.query.mutable L.maxFrames ∪ {a | a ∈ L.headers} ∪ L.stackArea ∪ L.outArea

public structure BinaryReportSpace (w : ℕ) (L : BinaryReportLayout) : Prop where
  query : RankArcQuerySpace w L.query L.maxFrames
  boundsFit : L.query.queryBounds + 1 < 2 ^ w
  radiusFit : L.query.radius < 2 ^ w
  xFit : L.query.queryX < 2 ^ w
  yFit : L.query.queryY < 2 ^ w
  rootFits : L.rootSlot < 2 ^ w
  topFits : L.topSlot < 2 ^ w
  baseFits : L.baseSlot < 2 ^ w
  outFits : L.outSlot < 2 ^ w
  heightFits : L.heightSlot < 2 ^ w
  stackFits : L.stackBase + 3 * (L.height + 1) < 2 ^ w
  outAreaFits : L.outBase + 3 * L.outCap < 2 ^ w
  wordFits : 3 < 2 ^ w
  headersNodup : L.headers.Nodup
  headersApart : ∀ a ∈ L.headers,
    a ∉ L.query.mutable L.maxFrames ∧ a ∉ L.stackArea ∧ a ∉ L.outArea
  stackOut : Disjoint L.stackArea L.outArea
  stackClean : Disjoint L.stackArea (L.query.mutable L.maxFrames)
  outClean : Disjoint L.outArea (L.query.mutable L.maxFrames)
  readClean : ∀ a ∈ [L.rootSlot, L.baseSlot, L.query.radius, L.query.queryX, L.query.queryY],
    a ∉ L.writes
  metaClean : ∀ a ∈ [L.query.radius, L.query.queryX, L.query.queryY],
    a ∉ L.query.mutable L.maxFrames

@[expose] public def reportNoop : Stmt := .prim (.wordConst 0 0)

@[expose] public def dispatchReport (L : BinaryReportLayout) : Stmt :=
  .ite 6
    (.seq (loadRankArcControl 3 7 L.heightSlot)
      (.ite 3 reportNoop (pushReportChildren L.query.queryBounds L.topSlot)))
    (.seq (.prim (.wordConst 0 1))
      (.seq (.prim (.wordBinary .and 0 6 0))
        (.ite 0 reportNoop (emitCoveredReport L.query.queryBounds L.outSlot))))

@[expose] public def reportBody (L : BinaryReportLayout) : Stmt :=
  .seq (popReportFrame L.topSlot)
    (.seq (.prim (.wordBinary .lt 0 1 2))
      (.seq
        (.ite 0 reportNoop
          (.seq (stageReportQuery L.query.queryBounds L.heightSlot)
            (.seq (classifyPackedRankArcRange L.query L.rootSlot) (dispatchReport L))))
        (reportLoopTest L.topSlot L.baseSlot)))

public structure BinaryReportReady {w depth : ℕ} (L : BinaryReportLayout) (rootAddress bound : ℕ)
    (R x y : ℝ) (tree : RankThresholdTree RankArcCacheNode depth) (total : List (ℕ × ℕ))
    (frames : List ReportFrame) (emitted : List (ℕ × ℕ)) (σ : Store w) : Prop where
  stack : ReportStackCells L.stackBase σ.memory frames
  fit : FramesFit L.height frames
  within : FramesWithin bound frames
  top : σ.memory (BitVec.ofNat w L.topSlot) =
    some (.word (BitVec.ofNat w (L.stackBase + 3 * frames.length)))
  base : σ.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase))
  out : σ.memory (BitVec.ofNat w L.outSlot) =
    some (.word (BitVec.ofNat w (L.outBase + 3 * emitted.length)))
  runs : RunPairWords σ.memory L.outBase emitted
  owed : emitted ++ reportFrames (cachedRankArcClassifier R x y tree) frames = total
  root : σ.memory (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress))
  radius : σ.memory (BitVec.ofNat w L.query.radius) = some (.real R)
  queryX : σ.memory (BitVec.ofNat w L.query.queryX) = some (.real x)
  queryY : σ.memory (BitVec.ofNat w L.query.queryY) = some (.real y)
  packed : RankArcPackedTreeMemory L.writes σ.memory rootAddress tree
  test : σ.reg 7 = some (.word (BitVec.ofNat w (3 * frames.length)))

public theorem reportWord_eq_false {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) (h : a ≠ c) :
    (BitVec.ofNat w a = BitVec.ofNat w c) = False :=
  eq_false (reportWord_ne ha hc h)

public theorem reportWord_eq_true {w a c : ℕ} (h : a = c) :
    (BitVec.ofNat w a = BitVec.ofNat w c) = True :=
  eq_true (congrArg _ h)

private theorem reportOne_ne {w : ℕ} (oneFits : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := by
  intro zero
  have := congrArg BitVec.toNat zero
  simp [Nat.mod_eq_of_lt oneFits] at this

public theorem reportNoop_exec {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ} :
    Exec tape reportNoop σ cursor 1 (.normal (σ.writeWord 0 (BitVec.ofNat w 0)) cursor) :=
  (Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 0 (Nat.two_pow_pos w))

public theorem dispatchReport_covered {w lo hi p : ℕ} {L : BinaryReportLayout} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (boundsFit : L.query.queryBounds + 1 < 2 ^ w) (outFits : L.outSlot < 2 ^ w) (oneFits : 1 < 2 ^ w)
    (tag : σ.reg 6 = some (.word 1))
    (loCell : σ.memory (BitVec.ofNat w L.query.queryBounds) = some (.word (BitVec.ofNat w lo)))
    (hiCell : σ.memory (BitVec.ofNat w (L.query.queryBounds + 1)) = some (.word (BitVec.ofNat w hi)))
    (outCell : σ.memory (BitVec.ofNat w L.outSlot) = some (.word (BitVec.ofNat w p))) :
    ∃ out, Exec tape (dispatchReport L) σ cursor 18 (.normal out cursor) ∧
      out.memory = fun i ↦ if i = BitVec.ofNat w L.outSlot then some (.word (BitVec.ofNat w (p + 3)))
        else if i = BitVec.ofNat w (p + 1) then some (.word (BitVec.ofNat w hi))
        else if i = BitVec.ofNat w p then some (.word (BitVec.ofNat w lo)) else σ.memory i := by
  let a := σ.writeWord 0 1
  let b := a.writeWord 0 1
  have e1 : Exec tape (.prim (.wordConst 0 1)) σ cursor 1 (.normal a cursor) := by
    simpa [a] using (Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 0 oneFits)
  have e2 : Exec tape (.prim (.wordBinary .and 0 6 0)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .and 0 6 0 (a := 1) (b := 1) (by simpa [a, Store.writeWord] using tag) (by simp [a])
      (by simp [evalWordBinary])
  obtain ⟨out, emit, memory⟩ := emitCoveredReport_exec (σ := b) (tape := tape) (cursor := cursor)
    (lo := lo) (hi := hi) (p := p) boundsFit outFits oneFits loCell hiCell outCell
  refine ⟨out, Exec.iteNonzero tag (reportOne_ne oneFits)
    (Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.iteNonzero (by simp [b]) (reportOne_ne oneFits) emit))), ?_⟩
  simpa [b, a] using memory

public theorem dispatchReport_avoided {w : ℕ} {L : BinaryReportLayout} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (twoFits : 2 < 2 ^ w) (tag : σ.reg 6 = some (.word 2)) :
    ∃ out, Exec tape (dispatchReport L) σ cursor 6 (.normal out cursor) ∧ out.memory = σ.memory := by
  have oneFits : 1 < 2 ^ w := by omega
  let a := σ.writeWord 0 1
  let b := a.writeWord 0 0
  have e1 : Exec tape (.prim (.wordConst 0 1)) σ cursor 1 (.normal a cursor) := by
    simpa [a] using (Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 0 oneFits)
  have e2 : Exec tape (.prim (.wordBinary .and 0 6 0)) a cursor 1 (.normal b cursor) := by
    refine Exec.wordBinary .and 0 6 0 (a := 2) (b := 1) (by simpa [a, Store.writeWord] using tag)
      (by simp [a]) ?_
    simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt twoFits, Nat.mod_eq_of_lt oneFits]
  have twoNe : (2 : BitVec w) ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    simp [Nat.mod_eq_of_lt twoFits] at this
  exact ⟨_, Exec.iteNonzero tag twoNe (Exec.seqNormal e1 (Exec.seqNormal e2
    (Exec.iteZeroNormal (by simp [b]) reportNoop_exec))), by simp [b, a]⟩

public theorem dispatchReport_leaf {w : ℕ} {L : BinaryReportLayout} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (heightFits : L.heightSlot < 2 ^ w) (tag : σ.reg 6 = some (.word 0))
    (heightCell : σ.memory (BitVec.ofNat w L.heightSlot) = some (.word (BitVec.ofNat w 0))) :
    ∃ out, Exec tape (dispatchReport L) σ cursor 7 (.normal out cursor) ∧ out.memory = σ.memory := by
  obtain ⟨u, load, r3, memory, _⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 3 7
    heightFits heightCell
  exact ⟨_, Exec.iteZeroNormal tag (Exec.seqNormal load
    (Exec.iteZeroNormal (by simpa using r3) reportNoop_exec)), by simpa using memory⟩

public theorem dispatchReport_split {w lo hi g top : ℕ} {L : BinaryReportLayout} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (boundsFit : L.query.queryBounds + 1 < 2 ^ w) (topFits : L.topSlot < 2 ^ w)
    (heightFits : L.heightSlot < 2 ^ w) (twoFits : 2 < 2 ^ w)
    (ordered : lo < hi) (hiFits : hi < 2 ^ w) (gFits : g + 1 < 2 ^ w)
    (tag : σ.reg 6 = some (.word 0))
    (heightCell : σ.memory (BitVec.ofNat w L.heightSlot) = some (.word (BitVec.ofNat w (g + 1))))
    (loCell : σ.memory (BitVec.ofNat w L.query.queryBounds) = some (.word (BitVec.ofNat w lo)))
    (hiCell : σ.memory (BitVec.ofNat w (L.query.queryBounds + 1)) = some (.word (BitVec.ofNat w hi)))
    (topCell : σ.memory (BitVec.ofNat w L.topSlot) = some (.word (BitVec.ofNat w top))) :
    let mid := lo + (hi - lo) / 2
    ∃ out, Exec tape (dispatchReport L) σ cursor 31 (.normal out cursor) ∧
      out.memory = fun i ↦ if i = BitVec.ofNat w L.topSlot then some (.word (BitVec.ofNat w (top + 6)))
        else if i = BitVec.ofNat w (top + 3 + 2) then some (.word (BitVec.ofNat w g))
        else if i = BitVec.ofNat w (top + 3 + 1) then some (.word (BitVec.ofNat w mid))
        else if i = BitVec.ofNat w (top + 3) then some (.word (BitVec.ofNat w lo))
        else if i = BitVec.ofNat w (top + 2) then some (.word (BitVec.ofNat w g))
        else if i = BitVec.ofNat w (top + 1) then some (.word (BitVec.ofNat w hi))
        else if i = BitVec.ofNat w top then some (.word (BitVec.ofNat w mid)) else σ.memory i := by
  intro mid
  obtain ⟨u, load, r3, memory, _⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 3 7
    heightFits heightCell
  have nonzero : BitVec.ofNat w (g + 1) ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    simp [Nat.mod_eq_of_lt gFits] at this
  obtain ⟨out, push, pushed⟩ := pushReportChildren_exec (σ := u) (tape := tape) (cursor := cursor)
    boundsFit topFits twoFits ordered hiFits (by rwa [memory]) (by rwa [memory]) (by rwa [memory]) r3
  exact ⟨out, Exec.iteZeroNormal tag (Exec.seqNormal load (Exec.iteNonzero r3 nonzero push)),
    by rw [pushed, memory]⟩

#print axioms dispatchReport_covered
#print axioms dispatchReport_avoided
#print axioms dispatchReport_leaf
#print axioms dispatchReport_split

public theorem RankArcMemoryPreserved.write_after {w c : ℕ} {S : Set ℕ} {v : Option (Value w)}
    {first inner : BitVec w → Option (Value w)} (update : RankArcMemoryPreserved S first inner)
    (mem : c ∈ S) (fits : c < 2 ^ w) :
    RankArcMemoryPreserved S first (fun i ↦ if i = BitVec.ofNat w c then v else inner i) :=
  update.trans ((RankArcMemoryPreserved.write fits).mono (Set.singleton_subset_iff.mpr mem))

private theorem reportLt_eval {w lo hi : ℕ} (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w lo)) (.word (BitVec.ofNat w hi)) =
      some (.word (if lo < hi then 1 else 0)) := by
  simp [evalWordBinary, comparisonWord, BitVec.ult, Nat.mod_eq_of_lt loFit, Nat.mod_eq_of_lt hiFit]

set_option maxHeartbeats 4000000 in

public theorem reportBody_step {w depth pieceCap P rootAddress bound : ℕ}
    {L : BinaryReportLayout} {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {total : List (ℕ × ℕ)} {f : ReportFrame} {tail : List ReportFrame} {emitted : List (ℕ × ℕ)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : BinaryReportSpace w L)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ L.maxFrames) (totalCap : total.length ≤ L.outCap)
    (ready : BinaryReportReady L rootAddress bound R x y tree total (f :: tail) emitted σ) :
    let classify := cachedRankArcClassifier R x y tree
    ∃ (k : ℕ) (out : Store w), Exec tape (reportBody L) σ cursor k (.normal out cursor) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory ∧
      BinaryReportReady L rootAddress bound R x y tree total (reportStep classify f tail).1
        (emitted ++ (reportStep classify f tail).2.toList) out ∧
      k ≤ 2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 80 := by
  intro classify
  obtain ⟨stack, fit, within, topC, baseC, outC, runs, owed, rootC, radC, xC, yC, packed, _⟩ := ready
  rcases f with ⟨lo, hi, h⟩
  obtain ⟨loFit, hiFit, hFit, loCell, hiCell, hCell, tailCells⟩ := stack
  have nodup := space.headersNodup
  simp [BinaryReportLayout.headers] at nodup
  obtain ⟨⟨tO, tH, tQ, tQ1⟩, ⟨oH, oQ, oQ1⟩, hQ, hQ1⟩ := nodup
  have apart := space.headersApart
  simp [BinaryReportLayout.headers, BinaryReportLayout.stackArea, BinaryReportLayout.outArea] at apart
  obtain ⟨⟨tMut, tS, tA⟩, ⟨oMut, oS, oA⟩, ⟨hMut, hS, hA⟩, ⟨qMut, qS, qA⟩, q1Mut, q1S, q1A⟩ := apart
  have stackFits := space.stackFits
  have outAreaFits := space.outAreaFits
  have topFits := space.topFits
  have outFits := space.outFits
  have heightFits := space.heightFits
  have boundsFit := space.boundsFit
  have wordFits := space.wordFits
  have oneFits : 1 < 2 ^ w := by omega
  have twoFits : 2 < 2 ^ w := by omega
  have fitLen : tail.length + h ≤ L.height := by simpa [FramesFit] using fit.1
  have fitTail : FramesFit L.height tail := fit.2
  have emLen : emitted.length ≤ total.length := by rw [← owed]; simp
  have writesTop : L.topSlot ∈ L.writes := by simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesOut : L.outSlot ∈ L.writes := by simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesHeight : L.heightSlot ∈ L.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesQ : L.query.queryBounds ∈ L.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesQ1 : L.query.queryBounds + 1 ∈ L.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesMut : L.query.mutable L.maxFrames ⊆ L.writes := fun a ha ↦ by
    simp [BinaryReportLayout.writes, ha]
  have writesStack {a : ℕ} (lower : L.stackBase ≤ a) (upper : a < L.stackBase + 3 * (L.height + 1)) :
      a ∈ L.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.stackArea, lower, upper]
  have writesOutArea {a : ℕ} (lower : L.outBase ≤ a) (upper : a < L.outBase + 3 * L.outCap) :
      a ∈ L.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.outArea, lower, upper]
  have stackNotMut {a : ℕ} (lower : L.stackBase ≤ a) (upper : a < L.stackBase + 3 * (L.height + 1)) :
      a ∉ L.query.mutable L.maxFrames :=
    Set.disjoint_left.mp space.stackClean ⟨lower, upper⟩
  have outNotMut {a : ℕ} (lower : L.outBase ≤ a) (upper : a < L.outBase + 3 * L.outCap) :
      a ∉ L.query.mutable L.maxFrames :=
    Set.disjoint_left.mp space.outClean ⟨lower, upper⟩
  have stackNotOut {a : ℕ} (lower : L.stackBase ≤ a) (upper : a < L.stackBase + 3 * (L.height + 1)) :
      a < L.outBase ∨ L.outBase + 3 * L.outCap ≤ a := by
    have := Set.disjoint_left.mp space.stackOut ⟨lower, upper⟩
    simp only [BinaryReportLayout.outArea, Set.mem_Ico, not_and, not_lt] at this
    omega
  have readNot {a : ℕ} (ha : a ∈ [L.rootSlot, L.baseSlot, L.query.radius, L.query.queryX, L.query.queryY]) :
      a ∉ L.writes := space.readClean a ha

  obtain ⟨s1, pop, r11, r12, r13, m1⟩ := popReportFrame_exec (f := ⟨lo, hi, h⟩) (tail := tail)
    (σ := σ) (tape := tape) (cursor := cursor) topFits (by omega)
    (by simp only [Set.mem_Ico, not_and, not_lt]; omega) (by simpa using topC)
    ⟨loFit, hiFit, hFit, loCell, hiCell, hCell, tailCells⟩
  have pres1 : RankArcMemoryPreserved {L.topSlot} σ.memory s1.memory := by
    rw [m1]; exact RankArcMemoryPreserved.write topFits
  let s2 := s1.writeWord 0 (if lo < hi then 1 else 0)
  have ltExec : Exec tape (.prim (.wordBinary .lt 0 1 2)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.wordBinary .lt 0 1 2 r11 r12 (reportLt_eval loFit hiFit)
  have tailStackKeep {S : Set ℕ} {m : BitVec w → Option (Value w)}
      (update : RankArcMemoryPreserved S σ.memory m)
      (clean : ∀ a, L.stackBase ≤ a → a < L.stackBase + 3 * tail.length → a ∉ S) :
      ReportStackCells L.stackBase m tail :=
    tailCells.congr (fun a lower upper ↦ update a (by omega) (clean a lower upper))
  have staticKeep {m : BitVec w → Option (Value w)} (update : RankArcMemoryPreserved L.writes σ.memory m) :
      m (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)) ∧
      m (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress)) ∧
      m (BitVec.ofNat w L.query.radius) = some (.real R) ∧
      m (BitVec.ofNat w L.query.queryX) = some (.real x) ∧
      m (BitVec.ofNat w L.query.queryY) = some (.real y) ∧
      RankArcPackedTreeMemory L.writes m rootAddress tree :=
    ⟨(update _ space.baseFits (readNot (by simp))).trans baseC,
      (update _ space.rootFits (readNot (by simp))).trans rootC,
      (update _ space.radiusFit (readNot (by simp))).trans radC,
      (update _ space.xFit (readNot (by simp))).trans xC,
      (update _ space.yFit (readNot (by simp))).trans yC, packed.congr update⟩
  by_cases empty : hi ≤ lo
  ·
    have r20 : s2.reg 0 = some (.word 0) := by simp [s2, show ¬lo < hi by omega]
    let s3 := s2.writeWord 0 (BitVec.ofNat w 0)
    have topNow : s3.memory (BitVec.ofNat w L.topSlot) =
        some (.word (BitVec.ofNat w (L.stackBase + 3 * tail.length))) := by
      simp [s3, s2, m1]
    have baseNow : s3.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)) :=
      (staticKeep (pres1.mono (Set.singleton_subset_iff.mpr writesTop))).1
    obtain ⟨s4, test, r47, m4⟩ := reportLoopTest_exec (σ := s3) (tape := tape) (cursor := cursor)
      topFits space.baseFits (by omega) topNow baseNow
    have presAll : RankArcMemoryPreserved {L.topSlot} σ.memory s4.memory := by
      rw [m4]; exact pres1
    have stepEq : reportStep classify ⟨lo, hi, h⟩ tail = (tail, none) := by simp [reportStep, empty]
    have stat := staticKeep (presAll.mono (Set.singleton_subset_iff.mpr writesTop))
    refine ⟨11 + (1 + ((1 + 2) + 5)), s4, Exec.seqNormal pop (Exec.seqNormal ltExec
      (Exec.seqNormal (Exec.iteZeroNormal r20 reportNoop_exec) test)),
      presAll.mono (Set.singleton_subset_iff.mpr writesTop), ?_, by omega⟩
    rw [stepEq]
    refine ⟨tailStackKeep presAll (fun a lower upper ↦ by simp; omega), fitTail,
      fun g hg ↦ within g (by simp [hg]), by rw [m4]; exact topNow, stat.1, ?_, ?_, ?_, stat.2.1,
      stat.2.2.1, stat.2.2.2.1, stat.2.2.2.2.1, stat.2.2.2.2.2, r47⟩
    · rw [presAll _ outFits (by simp; omega)]; simpa using outC
    · simpa using runPairWords_of_frame runs (fun a lower upper ↦
        presAll a (by omega) (by simp; omega))
    · have split := reportStep_output (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail
      rw [stepEq] at split
      rw [split] at owed
      simpa using owed
  · have nonEmpty : lo < hi := by omega
    have r20 : s2.reg 0 = some (.word 1) := by simp [s2, nonEmpty]
    obtain ⟨s3, stage, _, m3⟩ := stageReportQuery_exec (σ := s2) (tape := tape) (cursor := cursor)
      boundsFit heightFits (by simpa [s2, Store.writeWord] using r11)
      (by simpa [s2, Store.writeWord] using r12) (by simpa [s2, Store.writeWord] using r13)
    let Spre : Set ℕ := insert L.topSlot (insert L.query.queryBounds
      (insert (L.query.queryBounds + 1) (insert L.heightSlot (L.query.mutable L.maxFrames))))
    have preSub : Spre ⊆ L.writes := by
      intro a ha
      simp only [Spre, Set.mem_insert_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | ha
      · exact writesTop
      · exact writesQ
      · exact writesQ1
      · exact writesHeight
      · exact writesMut ha
    have pres3 : RankArcMemoryPreserved Spre σ.memory s3.memory := by
      rw [m3]
      exact (((pres1.mono (by simp [Spre])).write_after (by simp [Spre]) (by omega)).write_after
        (by simp [Spre]) boundsFit).write_after (by simp [Spre]) heightFits
    have q3 : s3.memory (BitVec.ofNat w L.query.queryBounds) = some (.word (BitVec.ofNat w lo)) := by
      rw [m3]
      simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true]
    have q13 : s3.memory (BitVec.ofNat w (L.query.queryBounds + 1)) =
        some (.word (BitVec.ofNat w hi)) := by
      rw [m3]
      simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true]
    have h3 : s3.memory (BitVec.ofNat w L.heightSlot) = some (.word (BitVec.ofNat w h)) := by
      rw [m3]
      simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true]
    have top3 : s3.memory (BitVec.ofNat w L.topSlot) =
        some (.word (BitVec.ofNat w (L.stackBase + 3 * tail.length))) := by
      rw [m3]
      simp (disch := omega) only [reportWord_eq_false, ite_false]
      simp [s2, m1]
    have stat3 := staticKeep (pres3.mono preSub)
    have rootNotMut : L.rootSlot ∉ L.query.mutable L.maxFrames :=
      fun hm ↦ readNot (a := L.rootSlot) (by simp) (writesMut hm)
    have queryMeta : RankArcQueryMetadata L.query L.maxFrames lo hi R x y s3.memory := by
      refine ⟨boundsFit, space.radiusFit, space.xFit, space.yFit, loFit, hiFit, ?_, q3, q13,
        stat3.2.2.1, stat3.2.2.2.1, stat3.2.2.2.2.1⟩
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact qMut
      · exact q1Mut
      · exact space.metaClean _ (by simp)
      · exact space.metaClean _ (by simp)
      · exact space.metaClean _ (by simp)
    obtain ⟨kc, s4, classExec, _, pres4, r46, costC⟩ := classifyPackedRankArcRange_steps
      (tape := tape) (cursor := cursor) (pieceCap := pieceCap) space.query queryMeta
      (RankArcPackedTreeMemory.mono writesMut stat3.2.2.2.2.2) valid cap positive point space.rootFits
      rootNotMut stat3.2.1 ((probes lo hi).trans budget)
    have classCost : kc ≤ 2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 7 := by
      have := Nat.mul_le_mul_left (13 * Nat.clog 2 (pieceCap + 1) + 115) (probes lo hi)
      omega
    clear costC
    have pres4' : RankArcMemoryPreserved Spre σ.memory s4.memory :=
      pres3.trans (pres4.mono (by intro a ha; simp [Spre, ha]))
    have q4 : s4.memory (BitVec.ofNat w L.query.queryBounds) = some (.word (BitVec.ofNat w lo)) :=
      (pres4 _ (by omega) qMut).trans q3
    have q14 : s4.memory (BitVec.ofNat w (L.query.queryBounds + 1)) =
        some (.word (BitVec.ofNat w hi)) := (pres4 _ boundsFit q1Mut).trans q13
    have h4 : s4.memory (BitVec.ofNat w L.heightSlot) = some (.word (BitVec.ofNat w h)) :=
      (pres4 _ heightFits hMut).trans h3
    have top4 : s4.memory (BitVec.ofNat w L.topSlot) =
        some (.word (BitVec.ofNat w (L.stackBase + 3 * tail.length))) :=
      (pres4 _ topFits tMut).trans top3
    have out4 : s4.memory (BitVec.ofNat w L.outSlot) =
        some (.word (BitVec.ofNat w (L.outBase + 3 * emitted.length))) :=
      (pres4' _ outFits (by simp [Spre]; exact ⟨by omega, by omega, by omega, by omega, oMut⟩)).trans outC
    have tailClean (a : ℕ) (lower : L.stackBase ≤ a) (upper : a < L.stackBase + 3 * tail.length) :
        a ∉ Spre := by
      simp only [Spre, Set.mem_insert_iff, not_or]
      exact ⟨by omega, by omega, by omega, by omega, stackNotMut lower (by omega)⟩
    have runClean (a : ℕ) (lower : L.outBase ≤ a) (upper : a < L.outBase + 3 * emitted.length) :
        a ∉ Spre := by
      simp only [Spre, Set.mem_insert_iff, not_or]
      exact ⟨by omega, by omega, by omega, by omega, outNotMut lower (by omega)⟩
    have runs4 : RunPairWords s4.memory L.outBase emitted :=
      runPairWords_of_frame runs (fun a lower upper ↦ pres4' a (by omega) (runClean a lower upper))
    have tail4 : ReportStackCells L.stackBase s4.memory tail := tailStackKeep pres4' tailClean
    have split := reportStep_output (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail
    have prefixCost : 11 + 1 + 1 + 6 + kc ≤ 2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 26 := by
      omega
    have one_ne : (1 : BitVec w) ≠ 0 := by
      intro zero
      have := congrArg BitVec.toNat zero
      simp [Nat.mod_eq_of_lt oneFits] at this
    have notEmpty : ¬hi ≤ lo := empty
    have owedTail (stepEq : reportStep (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail = (tail, none)) :
        emitted ++ reportFrames (cachedRankArcClassifier R x y tree) tail = total := by
      rw [stepEq] at split
      rw [split] at owed
      simpa using owed

    have quiet (s5 : Store w) (k5 : ℕ) (dispatch : Exec tape (dispatchReport L) s4 cursor k5 (.normal s5 cursor))
        (m5 : s5.memory = s4.memory) (k5le : k5 ≤ 31)
        (stepEq : reportStep (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail = (tail, none)) :
        ∃ (k : ℕ) (out : Store w), Exec tape (reportBody L) σ cursor k (.normal out cursor) ∧
          RankArcMemoryPreserved L.writes σ.memory out.memory ∧
          BinaryReportReady L rootAddress bound R x y tree total
            (reportStep (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail).1
            (emitted ++ (reportStep (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail).2.toList) out ∧
          k ≤ 2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 80 := by
      have pres5 : RankArcMemoryPreserved L.writes σ.memory s5.memory := by
        rw [m5]; exact pres4'.mono preSub
      have stat := staticKeep pres5
      obtain ⟨s6, test, r67, m6⟩ := reportLoopTest_exec (σ := s5) (tape := tape) (cursor := cursor)
        (base := L.stackBase) (n := 3 * tail.length) topFits space.baseFits (by omega) (by rw [m5]; exact top4) stat.1
      refine ⟨11 + (1 + ((6 + (kc + k5) + 1) + 5)), s6, Exec.seqNormal pop (Exec.seqNormal ltExec
        (Exec.seqNormal (Exec.iteNonzero r20 one_ne (Exec.seqNormal stage (Exec.seqNormal classExec dispatch)))
          test)), by rw [m6]; exact pres5, ?_, by omega⟩
      rw [stepEq]
      refine ⟨by rw [m6, m5]; exact tail4, fitTail, fun g hg ↦ within g (by simp [hg]),
        by rw [m6, m5]; exact top4, by rw [m6]; exact stat.1, by rw [m6, m5]; simpa using out4,
        by rw [m6, m5]; simpa using runs4, by simpa using owedTail stepEq, by rw [m6]; exact stat.2.1,
        by rw [m6]; exact stat.2.2.1, by rw [m6]; exact stat.2.2.2.1, by rw [m6]; exact stat.2.2.2.2.1,
        by rw [m6]; exact stat.2.2.2.2.2, r67⟩
    rcases hc : cachedRankArcClassifier R x y tree lo hi with _ | full
    · rw [hc] at r46
      cases h with
      | zero =>
        obtain ⟨s5, dispatch, m5⟩ := dispatchReport_leaf (L := L) (σ := s4) (tape := tape) (cursor := cursor)
          heightFits (by simpa [rankArcClassWord] using r46) h4
        exact quiet s5 7 dispatch m5 (by omega) (by simp [reportStep, notEmpty, hc])
      | succ g =>
        let mid := lo + (hi - lo) / 2
        have stepEq : reportStep (cachedRankArcClassifier R x y tree) ⟨lo, hi, g + 1⟩ tail =
            (⟨lo, mid, g⟩ :: ⟨mid, hi, g⟩ :: tail, none) := by simp [reportStep, notEmpty, hc, mid]
        let t := L.stackBase + 3 * tail.length
        obtain ⟨s5, dispatch, m5⟩ := dispatchReport_split (L := L) (σ := s4) (tape := tape)
          (cursor := cursor) (top := t) boundsFit topFits heightFits twoFits nonEmpty hiFit hFit
          (by simpa [rankArcClassWord] using r46) h4 q4 q14 top4
        have inStack (k : ℕ) (hk : k < 6) : t + k ∈ L.writes := writesStack (by omega) (by omega)
        have pres5 : RankArcMemoryPreserved L.writes σ.memory s5.memory := by
          rw [m5]
          exact ((((((((pres4'.mono preSub).write_after (inStack 0 (by omega)) (by omega)).write_after
            (inStack 1 (by omega)) (by omega)).write_after (inStack 2 (by omega)) (by omega)).write_after
            (by simpa using inStack 3 (by omega)) (by omega)).write_after
            (by simpa [Nat.add_assoc] using inStack 4 (by omega)) (by omega)).write_after
            (by simpa [Nat.add_assoc] using inStack 5 (by omega)) (by omega)).write_after writesTop topFits)
        have stat := staticKeep pres5
        have top5 : s5.memory (BitVec.ofNat w L.topSlot) =
            some (.word (BitVec.ofNat w (L.stackBase + 3 * (tail.length + 2)))) := by
          rw [m5]
          simp only [ite_true, Option.some.injEq, Value.word.injEq]
          congr 1
        obtain ⟨s6, test, r67, m6⟩ := reportLoopTest_exec (σ := s5) (tape := tape) (cursor := cursor)
          (base := L.stackBase) (n := 3 * (tail.length + 2)) topFits space.baseFits (by omega) top5 stat.1
        have midLe : mid ≤ hi := by simp only [mid]; omega
        have midFit : mid < 2 ^ w := lt_of_le_of_lt midLe hiFit
        have gFit : g < 2 ^ w := by omega
        refine ⟨11 + (1 + ((6 + (kc + 31) + 1) + 5)), s6, Exec.seqNormal pop (Exec.seqNormal ltExec
          (Exec.seqNormal (Exec.iteNonzero r20 one_ne (Exec.seqNormal stage (Exec.seqNormal classExec dispatch)))
            test)), by rw [m6]; exact pres5, ?_, by omega⟩
        have fitNext := reportStep_fit (H := L.height) (cachedRankArcClassifier R x y tree) ⟨lo, hi, g + 1⟩ tail fit
        have withinNext := reportStep_within (bound := bound) (cachedRankArcClassifier R x y tree)
          ⟨lo, hi, g + 1⟩ tail within
        have owedNext : emitted ++ reportFrames (cachedRankArcClassifier R x y tree)
            (⟨lo, mid, g⟩ :: ⟨mid, hi, g⟩ :: tail) = total := by
          rw [stepEq] at split
          rw [split] at owed
          simpa using owed
        rw [stepEq] at fitNext withinNext ⊢
        refine ⟨?_, fitNext, withinNext, by rw [m6]; simpa using top5,
          by rw [m6]; exact stat.1, ?_, ?_, by simpa using owedNext, by rw [m6]; exact stat.2.1,
          by rw [m6]; exact stat.2.2.1, by rw [m6]; exact stat.2.2.2.1, by rw [m6]; exact stat.2.2.2.2.1,
          by rw [m6]; exact stat.2.2.2.2.2, by simpa using r67⟩
        · rw [m6]
          refine ⟨loFit, midFit, gFit, ?_, ?_, ?_, midFit, hiFit, gFit, ?_, ?_, ?_,
            tail4.congr (fun a lower upper ↦ ?_)⟩
          all_goals
            rw [m5]
            simp (disch := omega) only [reportWord_eq_false, reportWord_eq_true, ite_false, ite_true,
              List.length_cons, mid]
        · rw [m6, m5]
          simp (disch := omega) only [reportWord_eq_false, ite_false]
          simpa using out4
        · rw [m6]
          simp only [Option.toList_none, List.append_nil]
          refine runPairWords_of_frame runs4 (fun a lower upper ↦ ?_)
          have far (k : ℕ) (hk : k < 6) := stackNotOut (a := t + k) (by omega) (by omega)
          have f0 := far 0 (by omega)
          have f1 := far 1 (by omega)
          have f2 := far 2 (by omega)
          have f3 := far 3 (by omega)
          have f4 := far 4 (by omega)
          have f5 := far 5 (by omega)
          rw [m5]
          simp (disch := omega) only [reportWord_eq_false, ite_false]
    · cases full
      · rw [hc] at r46
        obtain ⟨s5, dispatch, m5⟩ := dispatchReport_avoided (L := L) (σ := s4) (tape := tape)
          (cursor := cursor) twoFits (by simpa [rankArcClassWord] using r46)
        exact quiet s5 6 dispatch m5 (by omega) (by simp [reportStep, notEmpty, hc])
      · rw [hc] at r46
        have stepEq : reportStep (cachedRankArcClassifier R x y tree) ⟨lo, hi, h⟩ tail =
            (tail, some (lo, hi)) := by simp [reportStep, notEmpty, hc]
        have owedNext : emitted ++ [(lo, hi)] ++ reportFrames (cachedRankArcClassifier R x y tree) tail = total := by
          rw [stepEq] at split
          rw [split] at owed
          simpa using owed
        have room : emitted.length + 1 ≤ L.outCap := by
          have := congrArg List.length owedNext
          simp only [List.length_append, List.length_singleton] at this
          omega
        let p := L.outBase + 3 * emitted.length
        obtain ⟨s5, dispatch, m5⟩ := dispatchReport_covered (L := L) (σ := s4) (tape := tape)
          (cursor := cursor) (p := p) boundsFit outFits oneFits
          (by simpa [rankArcClassWord] using r46) q4 q14 out4
        have pres5 : RankArcMemoryPreserved L.writes σ.memory s5.memory := by
          rw [m5]
          exact (((pres4'.mono preSub).write_after (writesOutArea (by omega) (by omega)) (by omega)).write_after
            (writesOutArea (by omega) (by omega)) (by omega)).write_after writesOut outFits
        have stat := staticKeep pres5
        have top5 : s5.memory (BitVec.ofNat w L.topSlot) =
            some (.word (BitVec.ofNat w (L.stackBase + 3 * tail.length))) := by
          rw [m5]
          simp (disch := omega) only [reportWord_eq_false, ite_false]
          exact top4
        obtain ⟨s6, test, r67, m6⟩ := reportLoopTest_exec (σ := s5) (tape := tape) (cursor := cursor)
          (base := L.stackBase) (n := 3 * tail.length) topFits space.baseFits (by omega) top5 stat.1
        refine ⟨11 + (1 + ((6 + (kc + 18) + 1) + 5)), s6, Exec.seqNormal pop (Exec.seqNormal ltExec
          (Exec.seqNormal (Exec.iteNonzero r20 one_ne (Exec.seqNormal stage (Exec.seqNormal classExec dispatch)))
            test)), by rw [m6]; exact pres5, ?_, by omega⟩
        rw [stepEq]
        refine ⟨?_, fitTail, fun g hg ↦ within g (by simp [hg]), by rw [m6]; exact top5,
          by rw [m6]; exact stat.1, ?_, ?_, by simpa using owedNext, by rw [m6]; exact stat.2.1,
          by rw [m6]; exact stat.2.2.1, by rw [m6]; exact stat.2.2.2.1, by rw [m6]; exact stat.2.2.2.2.1,
          by rw [m6]; exact stat.2.2.2.2.2, r67⟩
        · rw [m6]
          refine tail4.congr (fun a lower upper ↦ ?_)
          have := stackNotOut lower (by omega)
          rw [m5]
          simp (disch := omega) only [reportWord_eq_false, ite_false]
        · rw [m6, m5]
          simp only [ite_true, Option.some.injEq, Value.word.injEq, List.length_append]
          congr 1
        · rw [m6]
          refine runPairWords_append (left := emitted) (right := [(lo, hi)]) ?_ ?_
          · refine runPairWords_of_frame runs4 (fun a lower upper ↦ ?_)
            rw [m5]
            simp (disch := omega) only [reportWord_eq_false, ite_false]
          · refine ⟨loFit, hiFit, ?_, ?_, trivial⟩
            · rw [m5]
              simp (disch := omega) only [reportWord_eq_false, reportWord_eq_true, ite_false, ite_true]
            · rw [m5]
              simp (disch := omega) only [reportWord_eq_false, reportWord_eq_true, ite_false, ite_true]

#print axioms reportBody_step

public theorem reportLoop_exec {w depth pieceCap P rootAddress bound : ℕ}
    {L : BinaryReportLayout} {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {total : List (ℕ × ℕ)} {frames : List ReportFrame} {emitted : List (ℕ × ℕ)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : BinaryReportSpace w L)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ L.maxFrames) (totalCap : total.length ≤ L.outCap)
    (ready : BinaryReportReady L rootAddress bound R x y tree total frames emitted σ) :
    ∃ (k : ℕ) (out : Store w),
      Exec tape (.loop 7 (reportBody L)) σ cursor k (.normal out cursor) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory ∧
      BinaryReportReady L rootAddress bound R x y tree total []
        (emitted ++ reportFrames (cachedRankArcClassifier R x y tree) frames) out ∧
      k ≤ (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 82) *
        frameVisits (cachedRankArcClassifier R x y tree) frames + 1 := by
  refine execBinaryReportLoop (cachedRankArcClassifier R x y tree)
    (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 80) (reportBody L)
    (fun frames emitted σ ↦ BinaryReportReady L rootAddress bound R x y tree total frames emitted σ)
    (fun s t ↦ RankArcMemoryPreserved L.writes s.memory t.memory)
    (fun s ↦ RankArcMemoryPreserved.refl _ _) (fun first second ↦ first.trans second) ?_ ?_ frames emitted ready
  · intro frames emitted σ ready
    refine ⟨_, ready.test, ?_⟩
    have short := ready.fit.length_le
    have fits := space.stackFits
    constructor
    · intro zero
      have := congrArg BitVec.toNat zero
      simp [Nat.mod_eq_of_lt (by omega : 3 * frames.length < 2 ^ w)] at this
      exact this
    · intro empty
      simp [empty]
  · intro f tail emitted σ ready
    exact reportBody_step space valid cap positive point probes budget totalCap ready

#print axioms reportLoop_exec

end BaselineAudit
