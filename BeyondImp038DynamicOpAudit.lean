module

public import BeyondImp038EventStreamAudit
public import BeyondImp038DynamicOrAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DynOp
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
  BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038DenseOp BeyondImp038SrcMachine BeyondImp038DescMachine
  BeyondImp038OpMachine BeyondImp038TaggedDesc BeyondImp038EventStream BeyondImp038Dyn
  BeyondImp038DynOr

@[expose] public def opVals38 (n t g b H N EA nA EB nB OA OB OU : ℕ) (i : ℕ) : ℕ :=
  if i < 55 then nsOrVals38 n t g b i
  else if i < 61 then nsW38 n t g + (i - 46)
  else if i = 61 then nsV38 n t g
  else if i = 62 then nsG38 n t g
  else if i < 75 then nsR38 n t g b + (i - 63)
  else if i = 75 then H
  else if i = 76 then N
  else if i = 77 then N + 1
  else if i = 78 then opIA38 n
  else if i = 79 then opIB38 n N
  else if i = 80 then opR038 n N
  else if i = 81 then opR038 n N + 1
  else if i = 82 then opR038 n N + N + 1
  else if i = 83 then opO38 n N
  else if i = 84 then opB38 n N H
  else if i = 85 then opB38 n N H + 1 - opR038 n N
  else if i = 86 then opOB38 n N H
  else if i < 94 then opX38 n N H + (i - 87)
  else if i = 94 then EA
  else if i = 95 then EA + 2 * nA
  else if i = 96 then nA
  else if i = 97 then OA
  else if i = 98 then EB
  else if i = 99 then EB + 2 * nB
  else if i = 100 then nB
  else if i = 101 then OB
  else OU

@[expose] public def wD (i : ℕ) : WordArg38 := if i < 9 then .field (i + 45) else .field (i + 46)

@[expose] public def cN (i : ℕ) : WordArg38 := .field (i + 63)

@[expose] public def xE (i : ℕ) : WordArg38 := .field (i + 87)

@[expose] public def storeWordDerefFT (src ptr off : WordArg38) : TStmt38 :=
  .seq (loadT 0 7 src)
    (.seq (loadT 1 7 ptr)
      (.seq (.word 2 off) (.seq (.prim (.wordBinary .add 1 1 2)) (.prim (.store 1 0)))))

@[expose] public def pushDT : TStmt38 :=
  .seq (storeWordDerefT (wD 4) (wD 1) 0)
  (.seq (storeWordDerefT (wD 5) (wD 1) 1)
  (.seq (storeWordDerefT (wD 6) (wD 1) 2)
  (.seq (storeWordDerefT (wD 7) (wD 1) 3)
  (.seq (storeWordDerefT (wD 8) (wD 1) 4)
  (.seq (storeConstCellT (.literal 0) (wD 9))
  (.seq (storeWordDerefT (wD 9) (wD 1) 5)
  (.seq (addConstCellT (wD 1) (wD 1) 9) (addConstCellT (wD 0) (wD 0) 1))))))))

@[expose] public def popDT : TStmt38 :=
  .seq (subConstCellT (wD 1) (wD 1) 9) (subConstCellT (wD 0) (wD 0) 1)

@[expose] public def flagDT : TStmt38 :=
  .seq (wordOpCellsT .lt (wD 12) (wD 10) (wD 14))
  (iteCellT (wD 12) (storeConstCellT (.literal 0) (wD 12))
    (.seq (addFieldCellT (wD 13) (wD 10) (.field 62))
    (.seq (derefWordCellT (wD 13) 0 (wD 13)) (wordOpCellsT .lt (wD 12) (wD 13) (wD 11)))))

@[expose] public def scanDT : TStmt38 :=
  .seq flagDT (whileCellT (wD 12) (.seq (addConstCellT (wD 10) (wD 10) 1) flagDT))

@[expose] public def ret0DT : TStmt38 := .seq (derefWordCellT (wD 3) 2 (wD 2)) popDT

@[expose] public def leafDT : TStmt38 :=
  .seq (derefWordCellT (wD 3) 1 (wD 13))
  (.seq (addFieldCellT (wD 13) (wD 13) (.field 61))
  (.seq (derefWordCellT (wD 13) 0 (wD 2)) popDT))

@[expose] public def innerDT : TStmt38 :=
  .seq (derefWordCellT (wD 3) 2 (xF 3))
  (.seq kids38T
  (.seq (copyWordCellT (xF 4) (wD 6))
  (.seq (storeWordDerefT (xF 5) (wD 3) 6)
  (.seq (derefWordCellT (wD 3) 0 (wD 4))
  (.seq (subConstCellT (wD 4) (wD 4) 1)
  (.seq (derefWordCellT (wD 3) 1 (wD 5))
  (.seq (wordOpCellsT .add (wD 5) (wD 5) (wD 5))
  (.seq (addConstCellT (wD 11) (wD 5) 1)
  (.seq (storeConstCellT (.literal 1) (wD 12))
  (.seq (wordOpCellsT .shiftLeft (wD 12) (wD 12) (wD 4))
  (.seq (wordOpCellsT .mul (wD 11) (wD 11) (wD 12))
  (.seq scanDT
  (.seq (storeWordDerefT (wD 10) (wD 3) 7)
  (.seq (storeConstCellT (.literal 1) (wD 9))
  (.seq (storeWordDerefT (wD 9) (wD 3) 5)
  (.seq (derefWordCellT (wD 3) 3 (wD 7))
  (.seq (copyWordCellT (wD 10) (wD 8)) pushDT)))))))))))))))))

@[expose] public def phase0DT : TStmt38 :=
  .seq (derefWordCellT (wD 3) 3 (wD 10))
  (.seq (derefWordCellT (wD 3) 4 (wD 14))
  (.seq (wordOpCellsT .lt (wD 9) (wD 10) (wD 14))
  (iteCellT (wD 9) ret0DT
    (.seq (derefWordCellT (wD 3) 0 (wD 9)) (iteCellT (wD 9) leafDT innerDT)))))

@[expose] public def phase1DT : TStmt38 :=
  .seq (storeWordDerefT (wD 2) (wD 3) 8)
  (.seq (storeConstCellT (.literal 2) (wD 9))
  (.seq (storeWordDerefT (wD 9) (wD 3) 5)
  (.seq (derefWordCellT (wD 3) 0 (wD 4))
  (.seq (subConstCellT (wD 4) (wD 4) 1)
  (.seq (derefWordCellT (wD 3) 1 (wD 5))
  (.seq (wordOpCellsT .add (wD 5) (wD 5) (wD 5))
  (.seq (addConstCellT (wD 5) (wD 5) 1)
  (.seq (derefWordCellT (wD 3) 6 (wD 6))
  (.seq (derefWordCellT (wD 3) 7 (wD 7))
  (.seq (derefWordCellT (wD 3) 4 (wD 8)) pushDT))))))))))

@[expose] public def phase2DT : TStmt38 :=
  .seq (derefWordCellT (wD 3) 0 (dF 0))
  (.seq (derefWordCellT (wD 3) 1 (dF 1))
  (.seq (derefWordCellT (wD 3) 8 (dF 2))
  (.seq (copyWordCellT (wD 2) (dF 3))
  (.seq internPair38T
  (.seq (copyWordCellT (dF 6) (wD 2)) popDT)))))

@[expose] public def bodyDT : TStmt38 :=
  .seq (subConstCellT (wD 3) (wD 1) 9)
  (.seq (derefWordCellT (wD 3) 5 (wD 9))
  (iteCellT (wD 9) phase0DT
    (.seq (subConstCellT (wD 9) (wD 9) 1) (iteCellT (wD 9) phase1DT phase2DT))))

@[expose] public def internD38T : TStmt38 :=
  .seq (storeConstCellT (.literal 0) (wD 2))
  (.seq (storeConstCellT (.literal 0) (wD 0))
  (.seq (storeConstCellT (.field 54) (wD 1))
  (.seq pushDT (whileCellT (wD 0) bodyDT))))

@[expose] public def flagST : TStmt38 :=
  .seq (wordOpCellsT .lt (cN 7) (cN 2) (cN 3))
  (iteCellT (cN 7) (storeConstCellT (.literal 0) (cN 7))
    (.seq (derefWordCellT (cN 2) 0 (cN 8)) (wordOpCellsT .eq (cN 7) (cN 8) (cN 1))))

@[expose] public def evST : TStmt38 :=
  .seq (derefWordCellT (cN 2) 1 (cN 8))
  (.seq (addFieldCellT (cN 9) (cN 8) (.field 61))
  (.seq (derefWordCellT (cN 9) 0 (cN 10))
  (.seq (storeConstCellT (.literal 1) (cN 11))
  (.seq (wordOpCellsT .sub (cN 10) (cN 11) (cN 10))
  (.seq (storeWordDerefT (cN 10) (cN 9) 0)
  (.seq (addFieldCellT (cN 9) (cN 5) (.field 62))
  (.seq (storeWordDerefT (cN 8) (cN 9) 0)
  (.seq (addConstCellT (cN 5) (cN 5) 1)
  (.seq (addConstCellT (cN 2) (cN 2) 2) flagST)))))))))

@[expose] public def posST (fI : WordArg38) : TStmt38 :=
  .seq (storeConstCellT (.literal 0) (cN 5))
  (.seq flagST
  (.seq (whileCellT (cN 7) evST)
  (.seq (storeConstCellT (.field 75) (wD 4))
  (.seq (storeConstCellT (.literal 0) (wD 5))
  (.seq (copyWordCellT (cN 4) (wD 6))
  (.seq (storeConstCellT (.literal 0) (wD 7))
  (.seq (copyWordCellT (cN 5) (wD 8))
  (.seq internD38T
  (.seq (copyWordCellT (wD 2) (cN 4))
  (.seq (derefWordCellT (cN 6) 0 (cN 8))
  (.seq (addFieldCellT (cN 8) (cN 8) fI)
  (.seq (storeWordDerefT (cN 4) (cN 8) 0)
  (.seq (addConstCellT (cN 6) (cN 6) 1)
  (.seq (addConstCellT (cN 1) (cN 1) 1) (subConstCellT (cN 0) (cN 0) 1)))))))))))))))

@[expose] public def srcIds38MT (fI : WordArg38) : TStmt38 := whileCellT (cN 0) (posST fI)

@[expose] public def clrBody38T : TStmt38 :=
  .seq (derefWordCellT (cN 2) 1 (cN 8))
  (.seq (addFieldCellT (cN 9) (cN 8) (.field 61))
  (.seq (storeConstCellT (.literal 0) (cN 10))
  (.seq (storeWordDerefT (cN 10) (cN 9) 0)
  (.seq (addConstCellT (cN 2) (cN 2) 2) (subConstCellT (cN 0) (cN 0) 1)))))

@[expose] public def clr38T : TStmt38 := whileCellT (cN 0) clrBody38T

@[expose] public def srcSt38T (fE fEe fnE fO fI : WordArg38) : TStmt38 :=
  .seq (storeConstCellT (.field 76) (cN 0))
  (.seq (storeConstCellT (.literal 0) (cN 1))
  (.seq (storeConstCellT fE (cN 2))
  (.seq (storeConstCellT fEe (cN 3))
  (.seq (storeConstCellT (.literal 0) (cN 4))
  (.seq (storeConstCellT fO (cN 6))
  (.seq (srcIds38MT fI)
  (.seq (storeConstCellT fnE (cN 0))
  (.seq (storeConstCellT fE (cN 2)) clr38T))))))))

@[expose] public def orBody38T : TStmt38 :=
  .seq (derefWordCellT (cN 6) 0 (cN 8))
  (.seq (addFieldCellT (cN 9) (cN 8) (.field 78))
  (.seq (derefWordCellT (cN 9) 0 (wD 6))
  (.seq (addFieldCellT (cN 9) (cN 8) (.field 79))
  (.seq (derefWordCellT (cN 9) 0 (wD 7))
  (.seq (storeConstCellT (.field 75) (wD 4))
  (.seq (storeConstCellT (.literal 0) (wD 5))
  (.seq orRec38T
  (.seq (storeWordDerefT (wD 2) (cN 2) 0)
  (.seq (addConstCellT (cN 2) (cN 2) 1)
  (.seq (addConstCellT (cN 6) (cN 6) 1) (subConstCellT (cN 0) (cN 0) 1)))))))))))

@[expose] public def orLoop38T : TStmt38 := whileCellT (cN 0) orBody38T

@[expose] public def popET : TStmt38 :=
  .seq (subConstCellT (wD 1) (wD 1) 4)
  (.seq (subConstCellT (wD 0) (wD 0) 1)
  (.seq (derefWordCellT (wD 1) 0 (wD 4))
  (.seq (derefWordCellT (wD 1) 1 (wD 5))
  (.seq (derefWordCellT (wD 1) 2 (wD 6))
  (.seq (derefWordCellT (wD 1) 3 (wD 7)) (wordOpCellsT .eq (wD 8) (wD 6) (wD 7)))))))

@[expose] public def leafET : TStmt38 :=
  .seq (storeWordDerefFT (wD 5) (wD 2) (.field 83)) (addConstCellT (wD 2) (wD 2) 1)

@[expose] public def innerET : TStmt38 :=
  .seq (copyWordCellT (wD 6) (xF 3))
  (.seq kids38T
  (.seq (copyWordCellT (xF 4) (wD 9))
  (.seq (copyWordCellT (xF 5) (wD 10))
  (.seq (copyWordCellT (wD 7) (xF 3))
  (.seq kids38T
  (.seq (subConstCellT (wD 4) (wD 4) 1)
  (.seq (wordOpCellsT .add (wD 5) (wD 5) (wD 5))
  (.seq (addConstCellT (wD 8) (wD 5) 1)
  (.seq (storeWordDerefT (wD 4) (wD 1) 0)
  (.seq (storeWordDerefT (wD 8) (wD 1) 1)
  (.seq (storeWordDerefT (wD 10) (wD 1) 2)
  (.seq (storeWordDerefT (xF 5) (wD 1) 3)
  (.seq (storeWordDerefT (wD 4) (wD 1) 4)
  (.seq (storeWordDerefT (wD 5) (wD 1) 5)
  (.seq (storeWordDerefT (wD 9) (wD 1) 6)
  (.seq (storeWordDerefT (xF 4) (wD 1) 7)
  (.seq (addConstCellT (wD 1) (wD 1) 8) (addConstCellT (wD 0) (wD 0) 2))))))))))))))))))

@[expose] public def bodyET : TStmt38 :=
  .seq popET
    (iteCellT (wD 8) (iteCellT (wD 4) leafET innerET) (storeConstCellT (.literal 0) (wD 8)))

@[expose] public def desc38T : TStmt38 :=
  .seq (storeConstCellT (.literal 0) (wD 0))
  (.seq (storeConstCellT (.field 54) (wD 1))
  (.seq (storeWordDerefT (wD 4) (wD 1) 0)
  (.seq (storeWordDerefT (wD 5) (wD 1) 1)
  (.seq (storeWordDerefT (wD 6) (wD 1) 2)
  (.seq (storeWordDerefT (wD 7) (wD 1) 3)
  (.seq (addConstCellT (wD 1) (wD 1) 4)
  (.seq (addConstCellT (wD 0) (wD 0) 1) (whileCellT (wD 0) bodyET))))))))

@[expose] public def allBodyT38T : TStmt38 :=
  .seq (storeConstCellT (.field 75) (wD 4))
  (.seq (storeConstCellT (.literal 0) (wD 5))
  (.seq (derefWordCellT (wD 12) 0 (wD 6))
  (.seq (derefWordCellT (wD 12) 1 (wD 7))
  (.seq desc38T
  (.seq (storeWordDerefFT (wD 2) (wD 12) (.field 85))
  (.seq (addConstCellT (wD 12) (wD 12) 1) (subConstCellT (wD 11) (wD 11) 1)))))))

@[expose] public def descAllTagged38T : TStmt38 :=
  .seq (copyWordCellT (wD 2) (.field 84))
  (.seq (storeConstCellT (.field 80) (wD 12)) (whileCellT (wD 11) allBodyT38T))

@[expose] public def denseOpT38MT : TStmt38 :=
  .seq (srcSt38T (.field 94) (.field 95) (.field 96) (.field 97) (.field 78))
  (.seq (srcSt38T (.field 98) (.field 99) (.field 100) (.field 101) (.field 79))
  (.seq (storeConstCellT (.literal 0) (.field 80))
  (.seq (storeConstCellT (.literal 0) (.field 82))
  (.seq (storeConstCellT (.field 76) (cN 0))
  (.seq (storeConstCellT (.field 81) (cN 2))
  (.seq (storeConstCellT (.field 102) (cN 6))
  (.seq orLoop38T
  (.seq (storeConstCellT (.field 77) (wD 11))
  (.seq (storeConstCellT (.literal 0) (wD 2)) descAllTagged38T)))))))))

@[expose] public def fillBody38T : TStmt38 :=
  .seq (storeWordDerefT (xE 1) (xE 6) 0)
  (.seq (addConstCellT (xE 6) (xE 6) 1) (subConstCellT (xE 5) (xE 5) 1))

@[expose] public def fill38T : TStmt38 := whileCellT (xE 5) fillBody38T

@[expose] public def expandBody38T : TStmt38 :=
  .seq (derefWordCellT (xE 2) 1 (xE 3))
  (.seq (derefWordCellT (xE 2) 0 (xE 4))
  (.seq (wordOpCellsT .sub (xE 5) (xE 3) (xE 4))
  (.seq fill38T
  (.seq (addConstCellT (xE 1) (xE 1) 1)
  (.seq (addConstCellT (xE 2) (xE 2) 1) (subConstCellT (xE 0) (xE 0) 1))))))

@[expose] public def expandTags38T : TStmt38 :=
  .seq (storeConstCellT (.field 77) (xE 0))
  (.seq (storeConstCellT (.literal 0) (xE 1))
  (.seq (storeConstCellT (.field 84) (xE 2))
  (.seq (storeConstCellT (.field 86) (xE 6)) (whileCellT (xE 0) expandBody38T))))

@[expose] public def denseOpS38MT : TStmt38 := .seq denseOpT38MT expandTags38T

public theorem denseOpS38MT_fieldBound : denseOpS38MT.fieldBound = 103 := by decide

public theorem specialize_denseOpS38MT (n t g b H N EA nA EB nB OA OB OU : ℕ) :
    specialize38 (opVals38 n t g b H N EA nA EB nB OA OB OU) denseOpS38MT =
      denseOpS38M n t g b H N EA nA EB nB OA OB OU := rfl

@[expose] public def denseOpS38Dyn (D : ℕ) : Stmt := dynamic38 D denseOpS38MT

section Transfer
variable {w : ℕ}

public theorem evArr_erase38 {D d E : ℕ} {ev : List (ℕ × ℕ)} {m : Mem w} (h : EvArr m E ev)
    (lo : D + d ≤ E) (hi : E + 2 * ev.length ≤ 2 ^ w) : EvArr (erase38 D d m) E ev :=
  fun j hj ↦ ⟨holds_erase38 (h j hj).1 (by omega) (Or.inr (by omega)),
    holds_erase38 (h j hj).2 (by omega) (Or.inr (by omega))⟩

public theorem ordArr_erase38 {D d O : ℕ} {cs : List ℕ} {m : Mem w} (h : OrdArr m O cs)
    (lo : D + d ≤ O) (hi : O + cs.length ≤ 2 ^ w) : OrdArr (erase38 D d m) O cs :=
  fun k hk ↦ holds_erase38 (h k hk) (by omega) (Or.inr (by omega))

public theorem stream37_overlay38 {D d T I : ℕ} {vals : ℕ → ℕ} {s : List (ℕ × ℕ)} {m₀ : Mem w}
    (h : BeyondImp037Level.Stream37 m₀ T I s) (lo1 : D + d ≤ T) (lo2 : D + d ≤ I)
    (hi1 : T + s.length ≤ 2 ^ w) (hi2 : I + s.length ≤ 2 ^ w) :
    BeyondImp037Level.Stream37 (overlay38 D d vals m₀) T I s := fun j hj ↦ by
  rw [overlay38_off vals m₀ (by omega) (Or.inr (by omega)),
    overlay38_off vals m₀ (by omega) (Or.inr (by omega))]
  exact h j hj

end Transfer

section Dyn
variable {n t g b : ℕ}

theorem dynNum38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) {H : ℕ}
    (hH : H ≤ Nat.clog 2 (n + 2)) :
    segBase n arenaSeg38 + stride38 n ≤ nsBase38 n t g ∧
      nsBase38 n t g + stride38 n ≤ segBase n wsSeg38 ∧
      segBase n wsSeg38 < segBase n (wsSeg38 + 1) ∧
      segBase n (wsSeg38 + 1) < 2 ^ wordWidth 96 n ∧ 2 ^ H ≤ zz38 n ∧
      4 * zz38 n ≤ stride38 n ∧ 256 * 37 ≤ segBase n arenaSeg38 := by
  obtain ⟨e37, e38, e39, sw, s256⟩ := seg38_facts n
  obtain ⟨nb1, nb2, nb3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨z, -⟩ := zz38_facts hn
  have h2 : zz38 n ^ 2 ≤ zz38 n ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 64 * zz38 n ≤ zz38 n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ z
  refine ⟨nb1, by omega, by omega, by omega, (nsH38 hb hH).1, by unfold stride38; omega,
    by omega⟩

public theorem opMem38_erase38 (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpIn38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU) {D d : ℕ}
    (hD : D + d ≤ segBase n arenaSeg38) : OpMem38 (erase38 D d m) n t g q EA EB OA OB OU := by
  obtain ⟨h1, h2, h0, h3, h4, h5, -⟩ := dynNum38 hn ht hg hb hH
  obtain ⟨wA, wB, oA, oB, oU, -⟩ := inp
  unfold InWsR38 at wA wB oA oB oU
  have lA : q.ordA.length = q.N := by simpa using hok.permA.length_eq
  have lB : q.ordB.length = q.N := by simpa using hok.permB.length_eq
  have lU : q.ordU.length = q.N := by simpa using hok.permU.length_eq
  have ew : wsBase38 n = segBase n wsSeg38 := rfl
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  exact ⟨evArr_erase38 mem.eA (by omega) (by omega), evArr_erase38 mem.eB (by omega) (by omega),
    ordArr_erase38 mem.oA (by omega) (by omega), ordArr_erase38 mem.oB (by omega) (by omega),
    ordArr_erase38 mem.oU (by omega) (by omega),
    fun r hr ↦ holds_erase38 (mem.vZ r hr) (by omega) (Or.inr (by omega))⟩

public theorem denseOpS38Dyn_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpInS38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState}
    (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) {D : ℕ} (hD : D + 103 ≤ segBase n arenaSeg38)
    (desc : Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m) :
    MemSpec (denseOpS38Dyn D) m fun k m' ↦ ∃ cD' cC',
      (∀ j < q.N + 2, Holds m' (opR038 n q.N + j) ((0 :: ((denseOp38 q st).outs ++ [0])).getD j 0)) ∧
      (∀ j < (denseOp38 q st).rows.flatten.length,
        Holds m' (opO38 n q.N + j) ((denseOp38 q st).rows.flatten.getD j 0)) ∧
      Holds m' (nsW38 n t g + 2) (denseOp38 q st).rows.flatten.length ∧
      Holds m' (opB38 n q.N q.H) 0 ∧
      (∀ j < q.N + 1, Holds m' (opB38 n q.N q.H + j + 1)
        (((denseOp38 q st).rows.take (j + 1)).flatten.length)) ∧
      (denseOp38 q st).rows.flatten.length ≤ (q.N + 1) * 2 ^ q.H ∧
      BeyondImp037Level.Stream37 m' (opO38 n q.N) (opOB38 n q.N q.H)
        (taggedChanges38 (denseOp38 q st).rows) ∧
      DictRep38 (nsDictS38 n t g b) m' (denseOp38 q st).st cD' cC' ∧
      Good P (denseOp38 q st).st ∧
      NsBudget38 b (Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB +
        (denseOp38 q st).workOr)) cD' cC' (denseOp38 q st).st ∧
      (∀ r < 2 ^ q.H, Holds m' (nsV38 n t g + r) 0) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m' ∧
      k ≤ 2 * (opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (denseOp38 q st).rows.flatten.length + 15)) := by
  obtain ⟨h1, h2, h0, h3, h4, h5, h6⟩ := dynNum38 hn ht hg hb hH
  have fitS := inp.fitS
  have fitD : D + 103 ≤ 2 ^ wordWidth 96 n := by omega
  have mem' := opMem38_erase38 hn ht hg hb hH inp.base.base hok mem hD
  have ok := nsDictS38_ok hn ht hg hb
  have rep' : DictRep38 (nsDictS38 n t g b) (erase38 D 103 m) st cD cC :=
    dictRep38_congrNs ok rep fun a fa ho ↦ by
      have := nsSOwned38_inNs hn ht hg hb.2 ho
      unfold InNs38 at this
      exact erase38_off m fa (Or.inr (by omega))
  have hs := denseOpS38M_spec hn ht hg hb hH inp hok hP good mem' rep' bud hQ
  rw [← specialize_denseOpS38MT] at hs
  refine MemSpec.mono (dynamic38_memSpec fitD (by rw [denseOpS38MT_fieldBound]) desc
    (MemSpec.mono hs fun c m₀ qq ↦ ⟨qq, ?_⟩)) ?_
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, o, -⟩ := qq
    refine (erase38_absent fitD m).of_only fitD o fun i hi h ↦ ?_
    rcases h with h | h
    · unfold InNs38 at h; omega
    · unfold InHeader38 at h; omega
  rintro c' m' ⟨c, m₀, ⟨cD', cC', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, o, hc⟩, -, rfl,
    -, hc'⟩
  set K := (q.N + 1) * 2 ^ q.H with hK
  set T := (denseOp38 q st).rows.flatten.length with hT
  have eO : opO38 n q.N = segBase n arenaSeg38 + 3 * q.N + 2 := rfl
  have eB : opB38 n q.N q.H = segBase n arenaSeg38 + 3 * q.N + 2 + K := rfl
  have eOB : opOB38 n q.N q.H = segBase n arenaSeg38 + 3 * q.N + 2 + K + (q.N + 2) := rfl
  have eR0 : opR038 n q.N = segBase n arenaSeg38 + 2 * q.N := rfl
  have eW : nsW38 n t g = nsBase38 n t g + 2 * zz38 n := rfl
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  have tr : ∀ a v, segBase n arenaSeg38 ≤ a → a < segBase n wsSeg38 → Holds m₀ a v →
      Holds (overlay38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU)
        m₀) a v :=
    fun a v l u h ↦ holds_overlay38 h (by omega) (Or.inr (by omega))
  refine ⟨cD', cC', fun j hj ↦ tr _ _ (by omega) (by omega) (c1 j hj),
    fun j hj ↦ tr _ _ (by omega) (by omega) (c2 j hj), tr _ _ (by omega) (by omega) c3,
    tr _ _ (by omega) (by omega) c4, fun j hj ↦ tr _ _ (by omega) (by omega) (c5 j hj), c6, ?_,
    ?_, c9, c10, fun r hr ↦ tr _ _ (by omega) (by omega) (c11 r hr), only_overlay38 desc o,
    overlay38_desc _ _ fitD, hc'.trans (Nat.mul_le_mul_left 2 hc)⟩
  · have hl : (taggedChanges38 (denseOp38 q st).rows).length = T := tc38_length _
    exact stream37_overlay38 c7 (by omega) (by omega) (by omega) (by omega)
  · refine dictRep38_congrNs ok c8 fun a fa ho ↦ ?_
    have := nsSOwned38_inNs hn ht hg hb.2 ho
    unfold InNs38 at this
    exact overlay38_off _ _ fa (Or.inr (by omega))

public theorem denseOpS38Dyn_realFree (D : ℕ) : (denseOpS38Dyn D).RealFree = true := by
  rw [denseOpS38Dyn, dynamic38_realFree_eq D (opVals38 0 0 0 0 0 0 0 0 0 0 0 0 0),
    specialize_denseOpS38MT]
  exact denseOpS38M_realFree _ _ _ _ _ _ _ _ _ _ _ _ _

public theorem denseOpS38Dyn_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2))
    {EA EB OA OB OU : ℕ} (inp : OpInS38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool}
    (hok : ReqOK38 q A B) {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P)
    {st : PState} (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) {D : ℕ} (hD : D + 103 ≤ segBase n arenaSeg38)
    (desc : Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m) :
    SafeAtG U (denseOpS38Dyn D) m :=
  SafeAtG.of_realFree_memSpec (denseOpS38Dyn_realFree D)
    (denseOpS38Dyn_spec hn ht hg hb hH inp hok hP good mem rep bud hQ hD desc)

public theorem denseOpS38Dyn_targetEvents (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2))
    {EA EB OA OB OU : ℕ} (inp : OpInS38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool}
    (hok : ReqOK38 q A B) {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P)
    {st : PState} (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) {D : ℕ} (hD : D + 103 ≤ segBase n arenaSeg38)
    (desc : Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m)
    {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = BeyondImp037ConvMath.bit R i (μ.getD j 0)) :
    MemSpec (denseOpS38Dyn D) m fun k m' ↦
      BeyondImp037Level.Stream37 m' (opO38 n q.N) (opOB38 n q.N q.H)
        (BeyondImp037ConvMath.targetEvents R q.H μ) ∧
      (BeyondImp037ConvMath.targetEvents R q.H μ).length ≤ (q.N + 1) * 2 ^ q.H ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m' ∧
      k ≤ 2 * (opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (BeyondImp037ConvMath.targetEvents R q.H μ).length + 15)) := by
  have e := denseOp38_targetEvents hok hP good hR hl hc
  have el : (BeyondImp037ConvMath.targetEvents R q.H μ).length =
      (denseOp38 q st).rows.flatten.length := by rw [← e, tc38_length]
  refine MemSpec.mono (denseOpS38Dyn_spec hn ht hg hb hH inp hok hP good mem rep bud hQ hD desc) ?_
  rintro k m' ⟨-, -, -, -, -, -, -, hcap, hs, -, -, -, -, ho, d', hk⟩
  rw [e] at hs
  exact ⟨hs, by rw [el]; exact hcap, ho, d', by rw [el]; exact hk⟩

public theorem denseOpS38Dyn_regroupReady (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2))
    (hN : q.N ≤ zz38 n) {EA EB OA OB OU : ℕ} (inp : OpInT38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) {D : ℕ} (hD : D + 103 ≤ segBase n arenaSeg38)
    (desc : Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m)
    {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {mr : ℕ}
    (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ q.H) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = BeyondImp037ConvMath.bit R i (μ.getD j 0))
    {C : ℕ} (hC : C + 33 ≤ opO38 n q.N) :
    MemSpec (denseOpS38Dyn D) m fun k m' ↦
      BeyondImp037Level.Stream37 m' (opO38 n q.N) (opOB38 n q.N q.H)
        (BeyondImp037ConvMath.targetEvents R q.H μ) ∧
      BeyondImp037Decode.RgLay (wordWidth 96 n) C (opO38 n q.N) (opOB38 n q.N q.H)
        (rgA38 n q.N q.H) (rgB38 n q.N q.H) (rgOut38 n q.N q.H) (rgSout38 n q.N q.H)
        (BeyondImp037ConvMath.targetEvents R q.H μ).length mr (BeyondImp037ConvMath.Lt R mr μ) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      Desc38 D 103 (opVals38 n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m' ∧
      k ≤ 2 * (opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (BeyondImp037ConvMath.targetEvents R q.H μ).length + 15)) := by
  have hK2 := BeyondImp037ConvMath.targetEvents_length hR hpad hm μ
  refine MemSpec.mono (denseOpS38Dyn_targetEvents hn ht hg hb hH (opInS38_of hn hN hH inp) hok hP
    good mem rep bud hQ hD desc hR hl hc) ?_
  rintro k m' ⟨hs, hK, ho, d', hk⟩
  exact ⟨hs, rgLay38 hn hN hH hC hK hm (by omega), ho, d', hk⟩

end Dyn

@[expose] public def opD38 : ℕ := 64

public theorem opD38_eq : opD38 = 64 := rfl

public theorem opD38_low (n : ℕ) : opD38 + 103 ≤ segBase n arenaSeg38 := by
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  unfold opD38; omega

public theorem opRegion38_low (n t g : ℕ) {a : ℕ} (ha : a < opD38 + 103) :
    a < segBase n arenaSeg38 ∧ ¬ InHeader38 n a ∧ ¬ InNs38 n t g a ∧ ¬ InWs38 n a := by
  obtain ⟨e37, e38, -, -, s256⟩ := seg38_facts n
  unfold opD38 at ha
  have low : a < segBase n arenaSeg38 := by rw [e37]; omega
  refine ⟨low, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold InHeader38 at h; omega
  · unfold InNs38 nsBase38 at h; omega
  · unfold InWs38 wsBase38 at h; rw [e38] at h; omega

public theorem opDesc38_or {w n t g b H N EA nA EB nB OA OB OU : ℕ} {m : Mem w}
    (h : Desc38 opD38 103 (opVals38 n t g b H N EA nA EB nB OA OB OU) m) :
    Desc38 orD38 55 (nsOrVals38 n t g b) m := fun i hi ↦ by
  have := h i (by omega)
  rw [show orD38 = opD38 from rfl]
  simpa only [opVals38, hi, ↓reduceIte] using this

@[expose] public def demoVals38 (n t g b : ℕ) : ℕ → ℕ :=
  opVals38 n t g b 2 4 (wsBase38 n) 5 (wsBase38 n + 10) 6 (wsBase38 n + 22) (wsBase38 n + 26)
    (wsBase38 n + 30)

@[expose] public def demoDesc38 (n t g b : ℕ) : List ℕ := (List.range 103).map (demoVals38 n t g b)

@[expose] public def opDynDemo38 (n t g b : ℕ) : Stmt :=
  .seq (storeWords38 opD38 (demoDesc38 n t g b))
  (.seq (dictInit38 (nsDictS38 n t g b))
  (.seq (storeWords38 (nsV38 n t g) [0, 0, 0, 0])
  (.seq (storeWords38 (wsBase38 n) opWords38) (denseOpS38Dyn opD38))))

section Demo
variable {n t g b : ℕ}

public theorem demoVals38_fit (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b)
    {i : ℕ} (hi : i < 103) : demoVals38 n t g b i < 2 ^ wordWidth 96 n := by
  have lay := nsSOrLay38 (H := 0) hn ht hg hb (Nat.zero_le _)
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, top⟩ := nsNum38 hn ht hg hb.2
  have h00 := nsSHead38 hn hb.2
  obtain ⟨nb1, nb2, nb3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨s37, s38, s39, sw, s256⟩ := seg38_facts n
  have hb2 := hb.2
  rw [es] at nb1
  rcases Nat.lt_or_ge i 55 with h | h
  · have e : demoVals38 n t g b i = nsOrVals38 n t g b i := by
      simp only [demoVals38, opVals38, h, ↓reduceIte]
    rw [e]; exact orVals38_fit lay i
  · interval_cases i <;>
      simp only [demoVals38, opVals38, nsW38, nsV38, nsG38, nsR38, opIA38, opIB38, opR038,
        opO38, opB38, opOB38, opX38, wsBase38, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceSub,
        Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, ↓reduceIte] <;> omega

public theorem storeWords38_realFree : ∀ (a : ℕ) (l : List ℕ), (storeWords38 a l).RealFree = true
  | _, [] => rfl
  | a, _ :: vs => by
    simp only [storeWords38, Stmt.RealFree, storeWords38_realFree (a + 1) vs, Bool.and_true]
    rfl

theorem evArr_words38 {w : ℕ} {m : Mem w} {base off : ℕ} {L : List ℕ} {ev : List (ℕ × ℕ)}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + 2 * ev.length ≤ L.length)
    (he : ∀ t < ev.length, L.getD (off + 2 * t) 0 = (ev.getD t (0, 0)).1 ∧
      L.getD (off + 2 * t + 1) 0 = (ev.getD t (0, 0)).2) :
    EvArr m (base + off) ev := fun t ht ↦ by
  obtain ⟨e1, e2⟩ := he t ht
  refine ⟨?_, ?_⟩
  · rw [← e1, show base + off + 2 * t = base + (off + 2 * t) by ring]; exact hL _ (by omega)
  · rw [← e2, show base + off + 2 * t + 1 = base + (off + 2 * t + 1) by ring]; exact hL _ (by omega)

theorem ordArr_words38 {w : ℕ} {m : Mem w} {base off : ℕ} {L cs : List ℕ}
    (hL : ∀ i < L.length, Holds m (base + i) (L.getD i 0)) (hl : off + cs.length ≤ L.length)
    (he : ∀ k < cs.length, L.getD (off + k) 0 = cs.getD k 0) : OrdArr m (base + off) cs :=
  fun k hk ↦ by rw [← he k hk, Nat.add_assoc]; exact hL _ (by omega)

set_option maxHeartbeats 4000000 in

public theorem opDynDemo38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) (m : Mem (wordWidth 96 n)) :
    MemSpec (opDynDemo38 n t g b) m fun _ m' ↦
      (∀ j < 6, Holds m' (opR038 n 4 + j) ([0, 8, 8, 0, 9, 0].getD j 0)) ∧
      (∀ j < 8, Holds m' (opO38 n 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      BeyondImp037Level.Stream37 m' (opO38 n 4) (opOB38 n 4 2)
        [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g b) m' (denseOp38 reqD38 PState.empty).st cD cC) ∧
      Desc38 opD38 103 (demoVals38 n t g b) m' := by
  have ok := nsDictS38_ok hn ht hg hb
  obtain ⟨a1, a2, a3, a4, a5, e1, e2, e3, es, top⟩ := nsNum38 hn ht hg hb.2
  have h00 := nsSHead38 hn hb.2
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨p3, p12, -, p11, p7, -, p6⟩ := nsPow38 z
  obtain ⟨nb1, nb2, nb3⟩ := nsBase38_bounds hn ht hg
  obtain ⟨s37, s38, s39, sw, s256⟩ := seg38_facts n
  obtain ⟨d1, d2, d3, d4, dA, dB, dO, -, hok⟩ := demo_op38
  obtain ⟨r1e, tc, -, -⟩ := demoS_rows38
  have l6 := ell38 hn
  have hinv : (nsDictS38 n t g b).inv + 2 * (nsDictS38 n t g b).capI ≤
      nsBase38 n t g + stride38 n := by simp only [nsDictS38, e2, es]; omega
  have eX : (nsDictS38 n t g b).X = nsBase38 n t g + 2 * zz38 n + 9 * b + 24 := rfl
  have low := opD38_low n
  have eW : wsBase38 n = 38 * seg n := s38
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  have lw : opWords38.length = 34 := rfl
  have bw : ∀ u ∈ opWords38, u ≤ 3 := by decide
  unfold opDynDemo38

  refine MemSpec.bind (storeWords38_spec _ opD38 m (by simp [demoDesc38]; omega)
    fun v hv ↦ ?_) ?_
  · simp only [demoDesc38, List.mem_map, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact demoVals38_fit hn ht hg hb hj
  rintro _ m0 ⟨hd0, -⟩
  have desc0 : Desc38 opD38 103 (demoVals38 n t g b) m0 := fun i hi ↦ by
    have := hd0 i (by simp [demoDesc38]; omega)
    simpa [demoDesc38] using this

  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, trieCap38]; omega)
    (by simp only [nsDictS38, trieCap38]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro _ m1 ⟨R1, same1, -, -⟩
  have desc1 : Desc38 opD38 103 (demoVals38 n t g b) m1 := fun i hi ↦
    (same1 (opD38 + i) (by omega) (by omega) (by rw [eX]; unfold opD38 at low ⊢; omega)).trans
      (desc0 i hi)

  refine MemSpec.bind (storeWords38_spec [0, 0, 0, 0] (nsV38 n t g) m1 (by simp; omega)
    fun v hv ↦ by simp at hv; omega) ?_
  rintro _ m2 ⟨hv2, fr2⟩
  refine MemSpec.bind (storeWords38_spec opWords38 (wsBase38 n) m2 (by rw [lw]; omega)
    fun v hv ↦ by have := bw v hv; omega) ?_
  rintro _ m3 ⟨hw3, fr3⟩
  simp only [List.length_cons, List.length_nil] at fr2
  rw [lw] at fr3
  have desc3 : Desc38 opD38 103 (demoVals38 n t g b) m3 := fun i hi ↦ by
    simp only [Holds]
    unfold opD38 at low ⊢
    rw [fr3 (64 + i) (by omega) (Or.inl (by omega)), fr2 (64 + i) (by omega) (Or.inl (by omega))]
    exact desc1 i hi
  have rep3 : DictRep38 (nsDictS38 n t g b) m3 PState.empty 1 1 :=
    dictRep38_congrNs ok R1 fun a fa ho ↦ by
      have hi := hinv
      simp only [OwnedNs38, nsDictS38] at ho hi
      refine (fr3 a fa ?_).trans (fr2 a fa ?_) <;> (try simp only [eV]) <;> omega
  have vZ : ∀ r < 2 ^ reqD38.H, Holds m3 (nsV38 n t g + r) 0 := fun r hr ↦ by
    have hr4 : r < 4 := lt_of_lt_of_le hr (by decide)
    have := hv2 r (by simp; omega)
    simp only [Holds] at this ⊢
    rw [fr3 (nsV38 n t g + r) (by simp only [eV]; omega) (Or.inl (by simp only [eV]; omega))]
    interval_cases r <;> exact this
  have hL : ∀ i < opWords38.length, Holds m3 (wsBase38 n + i) (opWords38.getD i 0) :=
    fun i hi ↦ by rw [List.getD_eq_getElem _ _ hi]; exact hw3 i hi
  have eA := evArr_words38 (off := 0) (ev := reqD38.evA) hL (by decide) (by decide)
  rw [Nat.add_zero] at eA
  have mem : OpMem38 m3 n t g reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨eA, evArr_words38 (ev := reqD38.evB) hL (by decide) (by decide),
      ordArr_words38 (cs := reqD38.ordA) hL (by decide) (by decide),
      ordArr_words38 (cs := reqD38.ordB) hL (by decide) (by decide),
      ordArr_words38 (cs := reqD38.ordU) hL (by decide) (by decide), vZ⟩
  have hEA : ∀ e ∈ reqD38.evA, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have hEB : ∀ e ∈ reqD38.evB, e.2 < 4 ∧ e.1 ≤ 3 := by decide
  have inp : OpIn38 n reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨⟨by omega, by rw [s39, show reqD38.evA.length = 5 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.evB.length = 6 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      ⟨by omega, by rw [s39, show reqD38.N = 4 from rfl]; omega⟩,
      by unfold EvLt; decide, by unfold EvLt; decide,
      fun e he ↦ ⟨lt_of_lt_of_le (hEA e he).1 (by decide), by have := (hEA e he).2; omega⟩,
      fun e he ↦ ⟨lt_of_lt_of_le (hEB e he).1 (by decide), by have := (hEB e he).2; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H = 34 from rfl]; omega⟩
  have inpS : OpInS38 n reqD38 (wsBase38 n) (wsBase38 n + 10) (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30) :=
    ⟨⟨inp, by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H + (reqD38.N + 2) = 40
        from rfl]; omega⟩,
      by rw [es, show 3 * reqD38.N + 2 + (reqD38.N + 1) * 2 ^ reqD38.H + (reqD38.N + 2) +
        (reqD38.N + 1) * 2 ^ reqD38.H + 7 = 67 from rfl]; omega⟩

  refine MemSpec.mono (denseOpS38Dyn_spec (q := reqD38) (A := A1) (B := B1)
    (P := calls38 reqD38 A1 B1) (st := PState.empty) (Q := 0) hn ht hg hb
    (by show 2 ≤ _; omega) inpS hok (fun c hc ↦ List.mem_map.2 ⟨c, hc, rfl⟩)
    (PState.empty_good _) mem rep3 (nsBudget38_init _)
    (by have : zz38 n ^ 3 ≤ zz38 n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
        rw [dA, dB, dO]; omega) (opD38_low n) desc3) ?_
  rintro _ m' ⟨cD', cC', h1, h2, -, -, -, -, h7, h8, -, -, -, -, d', -⟩
  rw [d1, d2] at h1
  rw [d3, d4] at h2
  rw [d3, r1e, tc] at h7
  exact ⟨h1, h2, h7, ⟨cD', cC', h8⟩, d'⟩

@[expose] public def opDynDemoA38 : Stmt := opDynDemo38 32 0 0 42

@[expose] public def opDynDemoB38 : Stmt := opDynDemo38 32 1 3 43

public theorem opDynDemoA38_shape : opDynDemoA38 =
    .seq (storeWords38 opD38 (demoDesc38 32 0 0 42))
    (.seq (dictInit38 (nsDictS38 32 0 0 42))
    (.seq (storeWords38 (nsV38 32 0 0) [0, 0, 0, 0])
    (.seq (storeWords38 (wsBase38 32) opWords38) (denseOpS38Dyn opD38)))) := rfl

public theorem opDynDemoB38_shape : opDynDemoB38 =
    .seq (storeWords38 opD38 (demoDesc38 32 1 3 43))
    (.seq (dictInit38 (nsDictS38 32 1 3 43))
    (.seq (storeWords38 (nsV38 32 1 3) [0, 0, 0, 0])
    (.seq (storeWords38 (wsBase38 32) opWords38) (denseOpS38Dyn opD38)))) := rfl

theorem zz38_32' : zz38 32 = 64 := by decide

theorem nsBits38_32_42 : NsBits38 32 42 := by
  have c : Nat.clog 2 (32 + 2) = 6 := by decide
  have ew := (zz38_facts (n := 32) (by norm_num)).2.2.2.2.1
  unfold NsBits38 keyBits38
  rw [ew, c]
  norm_num

theorem nsBits38_32_43' : NsBits38 32 43 := by
  have c : Nat.clog 2 (32 + 2) = 6 := by decide
  have ew := (zz38_facts (n := 32) (by norm_num)).2.2.2.2.1
  unfold NsBits38 keyBits38
  rw [ew, c]
  norm_num

public theorem opDynDemoA38_spec (m : Mem (wordWidth 96 32)) :
    MemSpec opDynDemoA38 m fun _ m' ↦
      (∀ j < 8, Holds m' (opO38 32 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      BeyondImp037Level.Stream37 m' (opO38 32 4) (opOB38 32 4 2)
        [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
      Desc38 opD38 103 (demoVals38 32 0 0 42) m' :=
  MemSpec.mono (opDynDemo38_spec (by norm_num) (by norm_num) (by rw [zz38_32']; norm_num)
    nsBits38_32_42 m) (by rintro _ _ ⟨-, h2, h3, -, h5⟩; exact ⟨h2, h3, h5⟩)

public theorem opDynDemoB38_spec (m : Mem (wordWidth 96 32)) :
    MemSpec opDynDemoB38 m fun _ m' ↦
      (∀ j < 8, Holds m' (opO38 32 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      BeyondImp037Level.Stream37 m' (opO38 32 4) (opOB38 32 4 2)
        [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
      Desc38 opD38 103 (demoVals38 32 1 3 43) m' :=
  MemSpec.mono (opDynDemo38_spec (by norm_num) (by norm_num) (by rw [zz38_32']; norm_num)
    nsBits38_32_43' m) (by rintro _ _ ⟨-, h2, h3, -, h5⟩; exact ⟨h2, h3, h5⟩)

public theorem opDynDemo38_safe (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) (m : Mem (wordWidth 96 n)) :
    SafeAtG U (opDynDemo38 n t g b) m := by
  refine SafeAtG.of_realFree_memSpec ?_ (opDynDemo38_spec hn ht hg hb m)
  simp only [opDynDemo38, Stmt.RealFree, storeWords38_realFree, dictInit38_realFree,
    denseOpS38Dyn_realFree, Bool.and_true]

end Demo

#print axioms denseOpS38MT_fieldBound
#print axioms specialize_denseOpS38MT
#print axioms evArr_erase38
#print axioms ordArr_erase38
#print axioms stream37_overlay38
#print axioms opMem38_erase38
#print axioms denseOpS38Dyn_spec
#print axioms denseOpS38Dyn_realFree
#print axioms denseOpS38Dyn_safe
#print axioms denseOpS38Dyn_targetEvents
#print axioms denseOpS38Dyn_regroupReady
#print axioms opD38_low
#print axioms opRegion38_low
#print axioms opDesc38_or
#print axioms demoVals38_fit
#print axioms storeWords38_realFree
#print axioms opDynDemo38_spec
#print axioms opDynDemoA38_shape
#print axioms opDynDemoB38_shape
#print axioms opDynDemoA38_spec
#print axioms opDynDemoB38_spec
#print axioms opDynDemo38_safe

end BeyondImp038DynOp
