module

public import BeyondImp038DynamicWordAudit
public import BeyondImp038StepMachineAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DynOr
open BaselineAudit UDG.Ram ImproveAudit BeyondImp038Trie BeyondImp038PersistentOr
  BeyondImp038Dict BeyondImp038OrMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038Dyn

@[expose] public def cR (fC i : ℕ) : WordArg38 := .field (i + fC)

@[expose] public def addFieldCellT (dst a k : WordArg38) : TStmt38 :=
  .seq (loadT 0 7 a)
    (.seq (.word 1 k) (.seq (.prim (.wordBinary .add 0 0 1)) (storeT 0 7 dst)))

@[expose] public def trieAllocR (fC : ℕ) : TStmt38 :=
  .seq (copyWordCellT (cR fC 7) (cR fC 10))
  (.seq (storeWordDerefT (cR fC 15) (cR fC 10) 0)
  (.seq (storeWordDerefT (cR fC 15) (cR fC 10) 1)
  (.seq (storeWordDerefT (cR fC 15) (cR fC 10) 2)
  (.seq (storeWordDerefT (cR fC 15) (cR fC 10) 3)
  (.seq (addConstCellT (cR fC 7) (cR fC 7) 4)
    (storeWordDerefT (cR fC 10) (cR fC 12) 0))))))

@[expose] public def trieStepR (fC : ℕ) : TStmt38 :=
  .seq (wordOpCellsT .rem (cR fC 11) (cR fC 8) (cR fC 14))
  (.seq (wordOpCellsT .div (cR fC 8) (cR fC 8) (cR fC 14))
  (.seq (wordOpCellsT .add (cR fC 12) (cR fC 10) (cR fC 11))
  (.seq (derefWordCellT (cR fC 12) 0 (cR fC 13))
  (.seq (iteCellT (cR fC 13) (trieAllocR fC) (copyWordCellT (cR fC 13) (cR fC 10)))
    (subConstCellT (cR fC 9) (cR fC 9) 1)))))

@[expose] public def trieFieldR (fb fC t : ℕ) : TStmt38 :=
  .seq (copyWordCellT (cR fC t) (cR fC 8))
  (.seq (storeConstCellT (.field fb) (cR fC 9)) (whileCellT (cR fC 9) (trieStepR fC)))

@[expose] public def trieWalkR (fb fbase fC : ℕ) : TStmt38 :=
  .seq (storeConstCellT (.literal 2) (cR fC 14))
  (.seq (storeConstCellT (.literal 0) (cR fC 15))
  (.seq (storeConstCellT (.literal 1) (cR fC 16))
  (.seq (storeConstCellT (.field fbase) (cR fC 10))
  (.seq (trieFieldR fb fC 0)
  (.seq (trieFieldR fb fC 1)
  (.seq (trieFieldR fb fC 2) (trieFieldR fb fC 3)))))))

@[expose] public def trieLookR (fb fbase fC : ℕ) : TStmt38 :=
  .seq (trieWalkR fb fbase fC)
  (.seq (derefWordCellT (cR fC 10) 2 (cR fC 5)) (derefWordCellT (cR fC 10) 3 (cR fC 6)))

@[expose] public def trieSetR (fb fbase fC : ℕ) : TStmt38 :=
  .seq (trieWalkR fb fbase fC)
  (.seq (storeWordDerefT (cR fC 16) (cR fC 10) 2) (storeWordDerefT (cR fC 4) (cR fC 10) 3))

@[expose] public def trieLookupOrInsertR (fb fbase fC : ℕ) : TStmt38 :=
  .seq (storeConstCellT (.literal 2) (cR fC 14))
  (.seq (storeConstCellT (.literal 0) (cR fC 15))
  (.seq (storeConstCellT (.literal 1) (cR fC 16))
  (.seq (storeConstCellT (.field fbase) (cR fC 10))
  (.seq (trieFieldR fb fC 0)
  (.seq (trieFieldR fb fC 1)
  (.seq (trieFieldR fb fC 2)
  (.seq (trieFieldR fb fC 3)
  (.seq (derefWordCellT (cR fC 10) 2 (cR fC 5))
    (iteCellT (cR fC 5)
      (.seq (storeWordDerefT (cR fC 16) (cR fC 10) 2)
        (.seq (storeWordDerefT (cR fC 4) (cR fC 10) 3) (copyWordCellT (cR fC 4) (cR fC 6))))
      (derefWordCellT (cR fC 10) 3 (cR fC 6)))))))))))

public theorem trieLookupOrInsertR_reuse : trieLookupOrInsertT = trieLookupOrInsertR 0 1 6 := rfl

@[expose] public def orVals38 (L : DictLayout38) (W S : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then L.b else if i = 1 then L.Bd else if i < 19 then L.Cd + (i - 2)
  else if i = 19 then L.Bc else if i < 37 then L.Cc + (i - 20) else if i = 37 then L.inv
  else if i < 45 then L.X + (i - 38) else if i < 54 then W + (i - 45) else S

@[expose] public def wF (i : ℕ) : WordArg38 := .field (i + 45)

@[expose] public def xF (i : ℕ) : WordArg38 := .field (i + 38)

@[expose] public def dF (i : ℕ) : WordArg38 := cR 2 i

@[expose] public def ccF (i : ℕ) : WordArg38 := cR 20 i

@[expose] public def push38T : TStmt38 :=
  .seq (storeWordDerefT (wF 4) (wF 1) 0)
  (.seq (storeWordDerefT (wF 5) (wF 1) 1)
  (.seq (storeWordDerefT (wF 6) (wF 1) 2)
  (.seq (storeWordDerefT (wF 7) (wF 1) 3)
  (.seq (storeConstCellT (.literal 0) (wF 8))
  (.seq (storeWordDerefT (wF 8) (wF 1) 4)
  (.seq (addConstCellT (wF 1) (wF 1) 8) (addConstCellT (wF 0) (wF 0) 1)))))))

@[expose] public def pop38T : TStmt38 :=
  .seq (subConstCellT (wF 1) (wF 1) 8) (subConstCellT (wF 0) (wF 0) 1)

@[expose] public def internPair38T : TStmt38 :=
  .seq (wordOpCellsT .add (xF 1) (dF 2) (dF 3))
  (iteCellT (xF 1)
    (storeConstCellT (.literal 0) (dF 6))
    (.seq (copyWordCellT (xF 0) (dF 4))
    (.seq (trieLookupOrInsertR 0 1 2)
      (iteCellT (dF 5)
        (.seq (wordOpCellsT .add (xF 1) (xF 0) (xF 0))
        (.seq (addFieldCellT (xF 1) (xF 1) (.field 37))
        (.seq (storeWordDerefT (dF 2) (xF 1) 0)
        (.seq (storeWordDerefT (dF 3) (xF 1) 1) (addConstCellT (xF 0) (xF 0) 1)))))
        (storeConstCellT (.literal 0) (xF 2))))))

@[expose] public def kids38T : TStmt38 :=
  iteCellT (xF 3)
    (.seq (storeConstCellT (.literal 0) (xF 4)) (storeConstCellT (.literal 0) (xF 5)))
    (.seq (wordOpCellsT .add (xF 6) (xF 3) (xF 3))
    (.seq (addFieldCellT (xF 6) (xF 6) (.field 37))
    (.seq (derefWordCellT (xF 6) 0 (xF 4)) (derefWordCellT (xF 6) 1 (xF 5)))))

@[expose] public def orCacheLook38T : TStmt38 := trieLookR 0 19 20

@[expose] public def orCacheAdd38T : TStmt38 := trieSetR 0 19 20

@[expose] public def hit38T : TStmt38 := .seq (copyWordCellT (ccF 6) (wF 2)) pop38T

@[expose] public def leaf38T : TStmt38 :=
  .seq (wordOpCellsT .or (ccF 4) (ccF 2) (ccF 3))
  (.seq orCacheAdd38T (.seq (copyWordCellT (ccF 4) (wF 2)) pop38T))

@[expose] public def kidsSaveT (src dst : WordArg38) (off : ℕ) : TStmt38 :=
  .seq (copyWordCellT src (xF 3))
  (.seq kids38T
  (.seq (copyWordCellT (xF 4) dst) (storeWordDerefT (xF 5) (wF 3) off)))

@[expose] public def inner38T : TStmt38 :=
  .seq (kidsSaveT (ccF 2) (wF 6) 5)
  (.seq (kidsSaveT (ccF 3) (wF 7) 6)
  (.seq (storeConstCellT (.literal 1) (wF 8))
  (.seq (storeWordDerefT (wF 8) (wF 3) 4)
  (.seq (subConstCellT (wF 4) (ccF 0) 1)
  (.seq (wordOpCellsT .add (wF 5) (ccF 1) (ccF 1)) push38T)))))

@[expose] public def phase0T : TStmt38 :=
  .seq (derefWordCellT (wF 3) 0 (ccF 0))
  (.seq (derefWordCellT (wF 3) 1 (ccF 1))
  (.seq (derefWordCellT (wF 3) 2 (ccF 2))
  (.seq (derefWordCellT (wF 3) 3 (ccF 3))
  (.seq orCacheLook38T
  (iteCellT (ccF 5) (iteCellT (ccF 0) leaf38T inner38T) hit38T)))))

@[expose] public def phase1T : TStmt38 :=
  .seq (storeWordDerefT (wF 2) (wF 3) 7)
  (.seq (storeConstCellT (.literal 2) (wF 8))
  (.seq (storeWordDerefT (wF 8) (wF 3) 4)
  (.seq (derefWordCellT (wF 3) 0 (wF 4))
  (.seq (subConstCellT (wF 4) (wF 4) 1)
  (.seq (derefWordCellT (wF 3) 1 (wF 5))
  (.seq (wordOpCellsT .add (wF 5) (wF 5) (wF 5))
  (.seq (addConstCellT (wF 5) (wF 5) 1)
  (.seq (derefWordCellT (wF 3) 5 (wF 6))
  (.seq (derefWordCellT (wF 3) 6 (wF 7)) push38T)))))))))

@[expose] public def phase2T : TStmt38 :=
  .seq (derefWordCellT (wF 3) 0 (dF 0))
  (.seq (derefWordCellT (wF 3) 1 (dF 1))
  (.seq (derefWordCellT (wF 3) 7 (dF 2))
  (.seq (copyWordCellT (wF 2) (dF 3))
  (.seq internPair38T
  (.seq (derefWordCellT (wF 3) 0 (ccF 0))
  (.seq (derefWordCellT (wF 3) 1 (ccF 1))
  (.seq (derefWordCellT (wF 3) 2 (ccF 2))
  (.seq (derefWordCellT (wF 3) 3 (ccF 3))
  (.seq (copyWordCellT (dF 6) (ccF 4))
  (.seq orCacheAdd38T
  (.seq (copyWordCellT (ccF 4) (wF 2)) pop38T)))))))))))

@[expose] public def body38T : TStmt38 :=
  .seq (subConstCellT (wF 3) (wF 1) 8)
  (.seq (derefWordCellT (wF 3) 4 (wF 8))
  (iteCellT (wF 8) phase0T
    (.seq (subConstCellT (wF 8) (wF 8) 1) (iteCellT (wF 8) phase1T phase2T))))

@[expose] public def orRec38T : TStmt38 :=
  .seq (storeConstCellT (.literal 0) (wF 2))
  (.seq (storeConstCellT (.literal 0) (wF 0))
  (.seq (storeConstCellT (.field 54) (wF 1))
  (.seq push38T (whileCellT (wF 0) body38T))))

public theorem orRec38T_fieldBound : orRec38T.fieldBound = 55 := by decide

public theorem specialize_orRec38T (L : DictLayout38) (W S : ℕ) :
    specialize38 (orVals38 L W S) orRec38T = orRec38 L W S := rfl

@[expose] public def orRec38Dyn (D : ℕ) : Stmt := dynamic38 D orRec38T

section Dyn
variable {w : ℕ} {L : DictLayout38} {W S H : ℕ}

public theorem orDesc38_not_wr (lay : OrLay38 w L W S H) {D i : ℕ} (hD : D + 55 ≤ W)
    (hi : i < 55) : ¬ Wr38 L W (D + i) := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay
  unfold Wr38; omega

public theorem orDesc38_not_owned (lay : OrLay38 w L W S H) {D i : ℕ} (hD : D + 55 ≤ W)
    (hi : i < 55) : ¬ Owned38 L (D + i) := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay
  unfold Owned38; omega

public theorem orVals38_fit (lay : OrLay38 w L W S H) (i : ℕ) : orVals38 L W S i < 2 ^ w := by
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay
  have := Nat.lt_two_pow_self (n := w)
  unfold orVals38
  split_ifs <;> omega

public theorem orRec38Dyn_spec {D : ℕ} (lay : OrLay38 w L W S H) {m : Mem w} {P : List Call}
    {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (good : Good P st) {h k a b : ℕ}
    (hn : h ≤ H ∧ k < 2 ^ (H - h)) {x y : List Bool} (ha : Rep st.dict h k a x)
    (hb : Rep st.dict h k b y)
    (capD : cD + 12 * L.b * (orRec h k a b st).cnt ≤ L.capD)
    (capC : cC + 24 * L.b * (orRec h k a b st).cnt ≤ L.capC)
    (capI : st.fresh + 3 * (orRec h k a b st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) b)
    (desc : Desc38 D 55 (orVals38 L W S) m) (hD : D + 55 ≤ W) :
    MemSpec (orRec38Dyn D) m fun c m' ↦ ∃ cD' cC',
      Holds m' (W + 2) (orRec h k a b st).out ∧ DictRep38 L m' (orRec h k a b st).st cD' cC' ∧
      cD ≤ cD' ∧ cD' ≤ cD + 12 * L.b * (orRec h k a b st).cnt ∧ cC ≤ cC' ∧
      cC' ≤ cC + 24 * L.b * (orRec h k a b st).cnt ∧ Only (Wr38 L W) m m' ∧
      Desc38 D 55 (orVals38 L W S) m' ∧
      c ≤ 2 * ((2100 * L.b + 960) * (orRec h k a b st).cnt + 62) := by
  have lay' := lay
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay'
  have fitD : D + 55 ≤ 2 ^ w := by omega
  have rep' : DictRep38 L (erase38 D 55 m) st cD cC :=
    rep.congr lay.ok fun a fa ho ↦ erase38_off m fa (Or.inr (by unfold Owned38 at ho; omega))
  have hs := orRec38_spec lay rep' good hn ha hb capD capC capI
    (holds_erase38 c4 (by omega) (Or.inr (by omega)))
    (holds_erase38 c5 (by omega) (Or.inr (by omega)))
    (holds_erase38 c6 (by omega) (Or.inr (by omega)))
    (holds_erase38 c7 (by omega) (Or.inr (by omega)))
  rw [← specialize_orRec38T] at hs
  refine MemSpec.mono (dynamic38_memSpec fitD (by rw [orRec38T_fieldBound]) desc
    (MemSpec.mono hs fun c m₀ q ↦ ⟨q, by
      obtain ⟨-, -, -, -, -, -, -, -, o, -⟩ := q
      exact (erase38_absent fitD m).of_only fitD o fun i hi ↦ orDesc38_not_wr lay hD hi⟩)) ?_
  rintro c' m' ⟨c, m₀, ⟨cD', cC', out, rep₀, h1, h2, h3, h4, o, hc⟩, -, rfl, -, hc'⟩
  refine ⟨cD', cC', holds_overlay38 out (by omega) (Or.inr (by omega)),
    rep₀.congr lay.ok fun a fa ho ↦ overlay38_off _ _ fa (Or.inr (by unfold Owned38 at ho; omega)),
    h1, h2, h3, h4, only_overlay38 desc o, overlay38_desc _ _ fitD, by omega⟩

public theorem orRec38Dyn_realFree (D : ℕ) : (orRec38Dyn D).RealFree = true := by
  rw [orRec38Dyn, dynamic38_realFree_eq D (orVals38 orDemoL 0 9), specialize_orRec38T]
  exact orRec38_realFree orDemoL 0 9

public theorem orRec38Dyn_safe {D : ℕ} (U : Catalogue w) (lay : OrLay38 w L W S H) {m : Mem w}
    {P : List Call} {st : PState} {cD cC : ℕ} (rep : DictRep38 L m st cD cC) (good : Good P st)
    {h k a b : ℕ} (hn : h ≤ H ∧ k < 2 ^ (H - h)) {x y : List Bool} (ha : Rep st.dict h k a x)
    (hb : Rep st.dict h k b y)
    (capD : cD + 12 * L.b * (orRec h k a b st).cnt ≤ L.capD)
    (capC : cC + 24 * L.b * (orRec h k a b st).cnt ≤ L.capC)
    (capI : st.fresh + 3 * (orRec h k a b st).cnt < L.capI)
    (c4 : Holds m (W + 4) h) (c5 : Holds m (W + 5) k) (c6 : Holds m (W + 6) a)
    (c7 : Holds m (W + 7) b)
    (desc : Desc38 D 55 (orVals38 L W S) m) (hD : D + 55 ≤ W) :
    SafeAtG U (orRec38Dyn D) m :=
  SafeAtG.of_realFree_memSpec (orRec38Dyn_realFree D)
    (orRec38Dyn_spec lay rep good hn ha hb capD capC capI c4 c5 c6 c7 desc hD)

end Dyn

@[expose] public def orD38 : ℕ := 64

@[expose] public def nsOrVals38 (n t g b : ℕ) : ℕ → ℕ :=
  orVals38 (nsDictS38 n t g b) (nsW38 n t g) (nsS38 n t g)

section NsDyn
variable {n t g b : ℕ}

public theorem orD38_below (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) :
    orD38 + 55 ≤ nsW38 n t g := by
  obtain ⟨b1, -⟩ := nsBase38_bounds hn ht hg
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  unfold nsW38 orD38
  omega

public theorem orD38_lowBase (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n) :
    orD38 + 56 ≤ nsBase38 n t g := by
  obtain ⟨b1, -⟩ := nsBase38_bounds hn ht hg
  obtain ⟨e37, -, -, -, s256⟩ := seg38_facts n
  unfold orD38
  omega

public theorem nsOrRec38Dyn_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {H : ℕ} (hH : H ≤ Nat.clog 2 (n + 2)) {m : Mem (wordWidth 96 n)}
    {P : List Call} {st : PState} {cD cC Q : ℕ} (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (good : Good P st) (bud : NsBudget38 b Q cD cC st) {h k u v : ℕ}
    (hhk : h ≤ H ∧ k < 2 ^ (H - h)) {x y : List Bool} (hu : Rep st.dict h k u x)
    (hv : Rep st.dict h k v y) (hQ : Q + 3 * (orRec h k u v st).cnt ≤ 3 * zz38 n ^ 6)
    (c4 : Holds m (nsW38 n t g + 4) h) (c5 : Holds m (nsW38 n t g + 5) k)
    (c6 : Holds m (nsW38 n t g + 6) u) (c7 : Holds m (nsW38 n t g + 7) v)
    (desc : Desc38 orD38 55 (nsOrVals38 n t g b) m) :
    MemSpec (orRec38Dyn orD38) m fun c m' ↦
      ∃ cD' cC', Holds m' (nsW38 n t g + 2) (orRec h k u v st).out ∧
        DictRep38 (nsDictS38 n t g b) m' (orRec h k u v st).st cD' cC' ∧
        NsBudget38 b (Q + 3 * (orRec h k u v st).cnt) cD' cC' (orRec h k u v st).st ∧
        Only (InNs38 n t g) m m' ∧ Desc38 orD38 55 (nsOrVals38 n t g b) m' ∧
        c ≤ 2 * ((2100 * b + 960) * (orRec h k u v st).cnt + 62) := by
  have lay := nsSOrLay38 hn ht hg hb hH
  obtain ⟨cap1, cap2, cap3⟩ := nsCap38 (t := t) (g := g) hn hb.2 bud hQ
  refine MemSpec.mono (orRec38Dyn_spec lay rep good hhk hu hv cap1 cap2 cap3 c4 c5 c6 c7 desc
    (orD38_below hn ht hg)) ?_
  rintro c m' ⟨cD', cC', out, rep', -, hi1, -, hi2, only, desc', cost⟩
  have eb : (nsDictS38 n t g b).b = b := rfl
  rw [eb] at hi1 hi2 cost
  have fr := orRec_fresh_le h k u v st
  obtain ⟨d1, d2, d3⟩ := bud
  have f1 : 4 * b * (Q + 3 * (orRec h k u v st).cnt) =
      4 * b * Q + 12 * b * (orRec h k u v st).cnt := by ring
  have f2 : 8 * b * (Q + 3 * (orRec h k u v st).cnt) =
      8 * b * Q + 24 * b * (orRec h k u v st).cnt := by ring
  refine ⟨cD', cC', out, rep', ⟨by omega, by omega, by omega⟩, ?_, desc', cost⟩
  refine only.mono fun i hi ↦ nsStepWr38_inNs hn ht hg hb.2 (Or.inl ?_)
  unfold Wr38 at hi ⊢
  unfold nsW38 at hi
  unfold nsV38
  omega

end NsDyn

@[expose] public def nsOrDesc38 (n t g b : ℕ) : List ℕ := (List.range 55).map (nsOrVals38 n t g b)

@[expose] public def orDynDemo38 (n t g b : ℕ) : Stmt :=
  .seq (storeWords38 orD38 (nsOrDesc38 n t g b))
  (.seq (dictInit38 (nsDictS38 n t g b))
  (.seq (storeWords38 (nsW38 n t g + 4) [0, 0, 0, 1])
  (.seq (orRec38Dyn orD38)
  (.seq (copyWordCell (nsW38 n t g + 2) (orD38 + 55))
  (.seq (storeWords38 (nsW38 n t g + 4) [0, 0, 0, 1]) (orRec38Dyn orD38))))))

@[expose] public def orDynSt38 : PState := addCache 0 0 0 1 1 PState.empty

public theorem orDyn38_miss : cLook 0 0 0 1 PState.empty.cache = none ∧
    orRec 0 0 0 1 PState.empty = ⟨1, orDynSt38, 1⟩ := ⟨rfl, rfl⟩

public theorem orDyn38_hit : cLook 0 0 0 1 orDynSt38.cache = some 1 ∧
    orRec 0 0 0 1 orDynSt38 = ⟨1, orDynSt38, 1⟩ := ⟨rfl, rfl⟩

@[expose] public def orDynCall38 : Call := ⟨fun _ ↦ false, fun _ ↦ true⟩

public theorem orDynSt38_good : Good [orDynCall38] orDynSt38 := by
  have := (orRec_spec (List.mem_singleton_self orDynCall38) 0 0 0 1 PState.empty
    (PState.empty_good _) (by rw [blk_zero]; exact .leaf0 0)
    (by rw [blk_zero]; exact .leaf1 0)).1
  rwa [orDyn38_miss.2] at this

section Demo
variable {n t g b : ℕ}

public theorem orDynDemo38_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) (m : Mem (wordWidth 96 n)) :
    MemSpec (orDynDemo38 n t g b) m fun _ m' ↦
      Holds m' (orD38 + 55) 1 ∧ Holds m' (nsW38 n t g + 2) 1 ∧
      (∃ cD cC, DictRep38 (nsDictS38 n t g b) m' orDynSt38 cD cC ∧
        NsBudget38 b 6 cD cC orDynSt38) ∧
      Desc38 orD38 55 (nsOrVals38 n t g b) m' := by
  have lay := nsSOrLay38 (H := 0) hn ht hg hb (Nat.zero_le _)
  have ok := lay.ok
  obtain ⟨⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ws, sk, -⟩ := lay
  have low := orD38_lowBase hn ht hg
  have lowW := orD38_below hn ht hg
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, -, -, p11, -, -, p6⟩ := nsPow38 z
  obtain ⟨-, -, -, -, -, -, -, e3, -, -⟩ := nsNum38 hn ht hg hb.2
  have eW : nsW38 n t g = nsBase38 n t g + 2 * zz38 n := rfl
  unfold orDynDemo38

  refine MemSpec.bind (storeWords38_spec _ orD38 m (by simp [nsOrDesc38, orD38]; omega)
    fun v hv ↦ ?_) ?_
  · simp only [nsOrDesc38, List.mem_map, List.mem_range] at hv
    obtain ⟨j, -, rfl⟩ := hv
    exact orVals38_fit (nsSOrLay38 (H := 0) hn ht hg hb (Nat.zero_le _)) j
  rintro _ m0 ⟨hd0, -⟩
  have desc0 : Desc38 orD38 55 (nsOrVals38 n t g b) m0 := fun i hi ↦ by
    have := hd0 i (by simp [nsOrDesc38]; omega)
    simpa [nsOrDesc38] using this

  refine MemSpec.bind (dictInit38_spec ok (by simp only [nsDictS38, e3]; omega)
    (by simp only [nsDictS38, e3]; omega) (by simp only [nsDictS38]; omega)) ?_
  rintro _ m1 ⟨R1, same1, -, -⟩
  have desc1 : Desc38 orD38 55 (nsOrVals38 n t g b) m1 := fun i hi ↦
    (same1 (orD38 + i) (by omega) (by omega) (by omega)).trans (desc0 i hi)

  refine MemSpec.bind (storeWords38_spec [0, 0, 0, 1] (nsW38 n t g + 4) m1 (by simp; omega)
    fun v hv ↦ by simp at hv; omega) ?_
  rintro _ m2 ⟨hk2, fr2⟩
  simp only [List.length_cons, List.length_nil] at fr2
  have R2 : DictRep38 (nsDictS38 n t g b) m2 PState.empty 1 1 := R1.congr ok fun a fa ho ↦ fr2 a fa (Or.inr (by unfold Owned38 at ho; omega))
  have desc2 : Desc38 orD38 55 (nsOrVals38 n t g b) m2 := fun i hi ↦
    (fr2 (orD38 + i) (by omega) (Or.inl (by omega))).trans (desc1 i hi)
  have i4 : Holds m2 (nsW38 n t g + 4) 0 := by simpa using hk2 0 (by simp)
  have i5 : Holds m2 (nsW38 n t g + 5) 0 := by simpa using hk2 1 (by simp)
  have i6 : Holds m2 (nsW38 n t g + 6) 0 := by simpa using hk2 2 (by simp)
  have i7 : Holds m2 (nsW38 n t g + 7) 1 := by simpa using hk2 3 (by simp)

  refine MemSpec.bind (nsOrRec38Dyn_spec (P := [orDynCall38]) (Q := 0) (H := 0) (h := 0)
    (k := 0) (u := 0) (v := 1) hn ht hg hb (Nat.zero_le _) R2 (PState.empty_good _)
    (nsBudget38_init b) (by simp) (.leaf0 0) (.leaf1 0)
    (by rw [orDyn38_miss.2]; dsimp only; omega) i4 i5 i6 i7 desc2) ?_
  rintro _ m3 ⟨cD1, cC1, out1, R3, bud3, -, desc3, -⟩
  rw [orDyn38_miss.2] at out1 R3 bud3
  dsimp only at out1 R3 bud3

  mstep copyWordCell_spec out1
  refine MemSpec.bind (storeWords38_spec [0, 0, 0, 1] (nsW38 n t g + 4) _ (by simp; omega)
    fun v hv ↦ by simp at hv; omega) ?_
  rintro _ m5 ⟨hk5, fr5⟩
  simp only [List.length_cons, List.length_nil] at fr5
  have R5 : DictRep38 (nsDictS38 n t g b) m5 orDynSt38 cD1 cC1 := R3.congr ok fun a fa ho ↦ by
    unfold Owned38 at ho
    rw [fr5 a fa (Or.inr (by omega))]
    simp (disch := omega) only [cellUpdate_other]
  have desc5 : Desc38 orD38 55 (nsOrVals38 n t g b) m5 := fun i hi ↦ by
    simp only [Holds]
    rw [fr5 (orD38 + i) (by omega) (Or.inl (by omega))]
    simp (disch := omega) only [cellUpdate_other]
    exact desc3 i hi
  have s5 : Holds m5 (orD38 + 55) 1 := by
    simp only [Holds]
    rw [fr5 (orD38 + 55) (by omega) (Or.inl (by omega)), cellUpdate_same]
  have j4 : Holds m5 (nsW38 n t g + 4) 0 := by simpa using hk5 0 (by simp)
  have j5 : Holds m5 (nsW38 n t g + 5) 0 := by simpa using hk5 1 (by simp)
  have j6 : Holds m5 (nsW38 n t g + 6) 0 := by simpa using hk5 2 (by simp)
  have j7 : Holds m5 (nsW38 n t g + 7) 1 := by simpa using hk5 3 (by simp)

  refine MemSpec.mono (nsOrRec38Dyn_spec (P := [orDynCall38]) (Q := 0 + 3 * 1) (H := 0) (h := 0)
    (k := 0) (u := 0) (v := 1) hn ht hg hb (Nat.zero_le _) R5 orDynSt38_good bud3 (by simp)
    (.leaf0 0) (.leaf1 0) (by rw [orDyn38_hit.2]; dsimp only; omega) j4 j5 j6 j7 desc5) ?_
  rintro _ m' ⟨cD2, cC2, out2, R6, bud6, O6, desc6, -⟩
  rw [orDyn38_hit.2] at out2 R6 bud6
  dsimp only at out2 R6 bud6
  refine ⟨(O6 _ (by omega) fun h ↦ by unfold InNs38 at h; omega).trans s5, out2,
    ⟨cD2, cC2, R6, bud6⟩, desc6⟩

@[expose] public def orDynDemoA38 : Stmt := orDynDemo38 32 0 0 42

@[expose] public def orDynDemoB38 : Stmt := orDynDemo38 32 1 3 43

public theorem orDynDemoA38_shape : orDynDemoA38 =
    .seq (storeWords38 orD38 (nsOrDesc38 32 0 0 42))
    (.seq (dictInit38 (nsDictS38 32 0 0 42))
    (.seq (storeWords38 (nsW38 32 0 0 + 4) [0, 0, 0, 1])
    (.seq (orRec38Dyn orD38)
    (.seq (copyWordCell (nsW38 32 0 0 + 2) (orD38 + 55))
    (.seq (storeWords38 (nsW38 32 0 0 + 4) [0, 0, 0, 1]) (orRec38Dyn orD38)))))) := rfl

public theorem orDynDemoB38_shape : orDynDemoB38 =
    .seq (storeWords38 orD38 (nsOrDesc38 32 1 3 43))
    (.seq (dictInit38 (nsDictS38 32 1 3 43))
    (.seq (storeWords38 (nsW38 32 1 3 + 4) [0, 0, 0, 1])
    (.seq (orRec38Dyn orD38)
    (.seq (copyWordCell (nsW38 32 1 3 + 2) (orD38 + 55))
    (.seq (storeWords38 (nsW38 32 1 3 + 4) [0, 0, 0, 1]) (orRec38Dyn orD38)))))) := rfl

public theorem orD38_eq : orD38 = 64 := rfl

private theorem zz38_32 : zz38 32 = 64 := by decide

private theorem nsBits38_32_43 : NsBits38 32 43 := by
  have c : Nat.clog 2 (32 + 2) = 6 := by decide
  have ew := (zz38_facts (n := 32) (by norm_num)).2.2.2.2.1
  unfold NsBits38 keyBits38
  rw [ew, c]
  norm_num

public theorem orDynDemoA38_spec (m : Mem (wordWidth 96 32)) :
    MemSpec orDynDemoA38 m fun _ m' ↦
      Holds m' (orD38 + 55) 1 ∧ Holds m' (nsW38 32 0 0 + 2) 1 ∧
      (∃ cD cC, DictRep38 (nsDictS38 32 0 0 42) m' orDynSt38 cD cC ∧
        NsBudget38 42 6 cD cC orDynSt38) ∧
      Desc38 orD38 55 (nsOrVals38 32 0 0 42) m' :=
  orDynDemo38_spec (by norm_num) (by norm_num) (by rw [zz38_32]; norm_num)
    ns38_numeric.2.2.2.1 m

public theorem orDynDemoB38_spec (m : Mem (wordWidth 96 32)) :
    MemSpec orDynDemoB38 m fun _ m' ↦
      Holds m' (orD38 + 55) 1 ∧ Holds m' (nsW38 32 1 3 + 2) 1 ∧
      (∃ cD cC, DictRep38 (nsDictS38 32 1 3 43) m' orDynSt38 cD cC ∧
        NsBudget38 43 6 cD cC orDynSt38) ∧
      Desc38 orD38 55 (nsOrVals38 32 1 3 43) m' :=
  orDynDemo38_spec (by norm_num) (by norm_num) (by rw [zz38_32]; norm_num) nsBits38_32_43 m

end Demo

#print axioms trieLookupOrInsertR_reuse
#print axioms orRec38T_fieldBound
#print axioms specialize_orRec38T
#print axioms orVals38_fit
#print axioms orDesc38_not_wr
#print axioms orDesc38_not_owned
#print axioms orRec38Dyn_spec
#print axioms orRec38Dyn_realFree
#print axioms orRec38Dyn_safe
#print axioms orD38_below
#print axioms orD38_lowBase
#print axioms nsOrRec38Dyn_spec
#print axioms orDyn38_miss
#print axioms orDyn38_hit
#print axioms orDynSt38_good
#print axioms orDynDemo38_spec
#print axioms orDynDemoA38_shape
#print axioms orDynDemoB38_shape
#print axioms orDynDemoA38_spec
#print axioms orDynDemoB38_spec

end BeyondImp038DynOr
