module

public import BeyondImp038TaggedDescAudit
public import BeyondImp038CapacityAudit
public import BeyondImp037DecodeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038EventStream
open BaselineAudit UDG.Ram BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict
  BeyondImp038OrMachine BeyondImp038InternMachine BeyondImp038Arena BeyondImp038NsLayout
  BeyondImp038StepMachine BeyondImp038DenseOp BeyondImp038SrcMachine BeyondImp038DescMachine
  BeyondImp038OpMachine BeyondImp038TaggedDesc

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

public theorem tc38_snoc (l : List (List ℕ)) (r : List ℕ) :
    taggedChanges38 (l ++ [r]) = taggedChanges38 l ++ r.map fun i => (i, l.length) := by
  unfold taggedChanges38
  rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    rw [List.getD_append _ _ _ _ hj]
  · simp

public theorem tc38_length (l : List (List ℕ)) : (taggedChanges38 l).length = l.flatten.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih => rw [tc38_snoc]; simp [ih]

public theorem tc38_fst (l : List (List ℕ)) : (taggedChanges38 l).map Prod.fst = l.flatten := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l r ih => rw [tc38_snoc]; simp [ih, Function.comp_def]

theorem take_succ38 (rows : List (List ℕ)) {j : ℕ} (hj : j < rows.length) :
    rows.take (j + 1) = rows.take j ++ [rows[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl

theorem off_succ38 (rows : List (List ℕ)) {j : ℕ} (hj : j < rows.length) :
    (rows.take (j + 1)).flatten.length = (rows.take j).flatten.length + rows[j].length := by
  rw [take_succ38 rows hj, List.flatten_append, List.length_append]; simp

theorem tc38_take_left (rows : List (List ℕ)) {j k : ℕ} (hj : j < rows.length)
    (hk : k < (rows.take j).flatten.length) :
    (taggedChanges38 (rows.take (j + 1))).getD k (0, 0) =
      (taggedChanges38 (rows.take j)).getD k (0, 0) := by
  rw [take_succ38 rows hj, tc38_snoc, List.getD_append _ _ _ _ (by rw [tc38_length]; exact hk)]

theorem tc38_take_right (rows : List (List ℕ)) {j k : ℕ} (hj : j < rows.length)
    (hk1 : (rows.take j).flatten.length ≤ k) (hk2 : k < (rows.take (j + 1)).flatten.length) :
    ((taggedChanges38 (rows.take (j + 1))).getD k (0, 0)).2 = j := by
  rw [off_succ38 rows hj] at hk2
  rw [take_succ38 rows hj, tc38_snoc, List.getD_append_right _ _ _ _ (by rw [tc38_length]; exact hk1),
    tc38_length, List.getD_eq_getElem _ _ (by rw [List.length_map]; omega)]
  simp only [List.getElem_map, List.length_take]
  omega

@[expose] public def fillBody38 (X : ℕ) : Stmt :=
  .seq (storeWordDeref (X + 1) (X + 6) 0)
  (.seq (addConstCell (X + 6) (X + 6) 1) (subConstCell (X + 5) (X + 5) 1))

@[expose] public def fill38 (X : ℕ) : Stmt := whileCell (X + 5) (fillBody38 X)

section Fill
variable {w : ℕ}

set_option maxHeartbeats 4000000 in

public theorem fill38_spec {X p v c : ℕ} {m : Mem w} (hX : X + 7 ≤ 2 ^ w) (hp : p + c ≤ X)
    (h1 : Holds m (X + 1) v) (h5 : Holds m (X + 5) c) (h6 : Holds m (X + 6) p) :
    MemSpec (fill38 X) m fun k m' ↦
      (∀ i < c, Holds m' (p + i) v) ∧ Holds m' (X + 6) (p + c) ∧
      Only (fun x ↦ (p ≤ x ∧ x < p + c) ∨ x = X + 5 ∨ x = X + 6) m m' ∧ k ≤ 23 * c + 3 := by
  unfold fill38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun i m1 ↦ i ≤ c ∧ Holds m1 (X + 5) (c - i) ∧ Holds m1 (X + 6) (p + i) ∧
      (∀ i' < i, Holds m1 (p + i') v) ∧
      Only (fun x ↦ (p ≤ x ∧ x < p + c) ∨ x = X + 5 ∨ x = X + 6) m m1)
    (fun i ↦ c - i) (fun i ↦ 23 * (c - i)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using h5, by simpa using h6, fun i hi ↦ by omega,
      Only.refl _ _⟩) ?_
  · rintro i m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro i m1 u ⟨hi, a5, a6, aw, o⟩ hu hz
    have hlt : i < c := by
      by_contra hc
      rw [show c - i = 0 by omega] at a5
      rw [a5] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    have a1 : Holds m1 (X + 1) v := (o _ (by omega) (by omega)).trans h1
    unfold fillBody38
    mstep storeWordDeref_spec (p := p + i) (off := 0) a1 a6
    mstep addConstCell_spec (a := p + i) (k := 1) (by hread)
    mlast subConstCell_spec (a := c - i) (k := 1) (by hread)
    refine ⟨i + 1, ⟨by omega, ?_, ?_, fun i' hi' ↦ ?_, ?_⟩, by omega, by omega⟩
    · rw [show c - (i + 1) = c - i - 1 by omega]; hread
    · rw [show p + (i + 1) = p + i + 1 by omega]; hread
    · rcases Nat.lt_or_ge i' i with h | h
      · have := aw i' h
        hread
      · rw [show i' = i by omega]
        hread
    · refine Only.upd (Only.upd (Only.upd o ?_ ?_) ?_ ?_) ?_ ?_ <;> omega
  · rintro k m' ⟨i, ⟨hi, a5, a6, aw, o⟩, hz, hk⟩
    have ei : i = c := by
      by_contra hc'
      rw [a5] at hz
      exact ofNat_word_ne_zero (by omega : 0 < c - i) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ei
    exact ⟨aw, a6, o, by omega⟩

end Fill

@[expose] public def expandBody38 (X : ℕ) : Stmt :=
  .seq (derefWordCell (X + 2) 1 (X + 3))
  (.seq (derefWordCell (X + 2) 0 (X + 4))
  (.seq (subCells (X + 5) (X + 3) (X + 4))
  (.seq (fill38 X)
  (.seq (addConstCell (X + 1) (X + 1) 1)
  (.seq (addConstCell (X + 2) (X + 2) 1) (subConstCell X X 1))))))

@[expose] public def expandTags38 (X B OB np : ℕ) : Stmt :=
  .seq (storeConstCell np X)
  (.seq (storeConstCell 0 (X + 1))
  (.seq (storeConstCell B (X + 2))
  (.seq (storeConstCell OB (X + 6)) (whileCell X (expandBody38 X)))))

public theorem expandTags38_realFree (X B OB np : ℕ) : (expandTags38 X B OB np).RealFree = true :=
  rfl

public theorem subCells_eq_wordOpCells38 (dst a b : ℕ) : subCells dst a b = wordOpCells .sub dst a b :=
  rfl

@[expose] public def ExpWr38 (X OB T x : ℕ) : Prop := (OB ≤ x ∧ x < OB + T) ∨ (X ≤ x ∧ x < X + 7)

theorem off_le38 (rows : List (List ℕ)) (j : ℕ) :
    (rows.take j).flatten.length ≤ rows.flatten.length := by
  conv_rhs => rw [← List.take_append_drop j rows]
  rw [List.flatten_append, List.length_append]
  omega

section Expand
variable {w : ℕ}

set_option maxHeartbeats 8000000 in

public theorem expandTags38_spec {X B OB : ℕ} {rows : List (List ℕ)} {m : Mem w}
    (hBO : B + rows.length + 1 ≤ OB) (hOX : OB + rows.flatten.length ≤ X) (hX : X + 7 ≤ 2 ^ w)
    (hB : ∀ j ≤ rows.length, Holds m (B + j) (rows.take j).flatten.length) :
    MemSpec (expandTags38 X B OB rows.length) m fun k m' ↦
      (∀ k < rows.flatten.length,
        Holds m' (OB + k) ((taggedChanges38 rows).getD k (0, 0)).2) ∧
      Only (ExpWr38 X OB rows.flatten.length) m m' ∧
      k ≤ 46 * rows.length + 23 * rows.flatten.length + 15 := by
  set np := rows.length with hnp
  set T := rows.flatten.length with hT
  have offT : ∀ j, (rows.take j).flatten.length ≤ T := off_le38 rows
  unfold expandTags38
  mstep storeConstCell_spec (k := np) (dst := X)
  mstep storeConstCell_spec (k := 0) (dst := X + 1)
  mstep storeConstCell_spec (k := B) (dst := X + 2)
  mstep storeConstCell_spec (k := OB) (dst := X + 6)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun j m1 ↦ j ≤ np ∧ Holds m1 X (np - j) ∧ Holds m1 (X + 1) j ∧ Holds m1 (X + 2) (B + j) ∧
      Holds m1 (X + 6) (OB + (rows.take j).flatten.length) ∧
      (∀ k < (rows.take j).flatten.length,
        Holds m1 (OB + k) ((taggedChanges38 (rows.take j)).getD k (0, 0)).2) ∧
      Only (ExpWr38 X OB T) m m1)
    (fun j ↦ np - j) (fun j ↦ 46 * (np - j) + 23 * (T - (rows.take j).flatten.length))
    (by omega) ?_ ?_ (g := 0) ⟨Nat.zero_le _, by hread, by hread, by hread,
      by simp only [List.take_zero, List.flatten_nil, List.length_nil]; hread,
      fun k hk ↦ by simp at hk,
      Only.upd (Only.upd (Only.upd (Only.upd (Only.refl _ _) (by unfold ExpWr38; omega) (by omega))
        (by unfold ExpWr38; omega) (by omega)) (by unfold ExpWr38; omega) (by omega))
        (by unfold ExpWr38; omega) (by omega)⟩) ?_
  · rintro j m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro j m1 u ⟨hj, a0, a1, a2, a6, aw, o⟩ hu hz
    have hlt : j < np := by
      by_contra hc
      rw [show np - j = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    set o0 := (rows.take j).flatten.length with ho0
    set o1 := (rows.take (j + 1)).flatten.length with ho1
    have e1 : o1 = o0 + rows[j].length := off_succ38 rows hlt
    have t0 := offT j
    have t1 := offT (j + 1)
    have b0 : Holds m1 (B + j) o0 :=
      (o _ (by omega) (by unfold ExpWr38; omega)).trans (hB j (by omega))
    have b1 : Holds m1 (B + j + 1) o1 :=
      (o _ (by omega) (by unfold ExpWr38; omega)).trans (hB (j + 1) (by omega))
    unfold expandBody38
    mstep derefWordCell_spec (p := B + j) (off := 1) a2 b1
    mstep derefWordCell_spec (p := B + j) (off := 0) (by hread) (by hread)
    mstep subCells_spec (a := o1) (b := o0) (by hread) (by hread)
    refine MemSpec.bind (fill38_spec (p := OB + o0) (v := j) (c := o1 - o0) hX (by omega)
      (by hread) (by hread) (by hread)) ?_
    rintro kf mf ⟨fw, f6, fo, fk⟩
    have r1 : Holds mf (X + 1) j := (fo _ (by omega) (by omega)).trans (by hread)
    have r2 : Holds mf (X + 2) (B + j) := (fo _ (by omega) (by omega)).trans (by hread)
    have r0 : Holds mf X (np - j) := (fo _ (by omega) (by omega)).trans (by hread)
    mstep addConstCell_spec (a := j) (k := 1) r1
    mstep addConstCell_spec (a := B + j) (k := 1) (by hread)
    mlast subConstCell_spec (a := np - j) (k := 1) (by hread)
    refine ⟨j + 1, ⟨by omega, ?_, ?_, ?_, ?_, fun k hk ↦ ?_, ?_⟩, by omega, by omega⟩
    · rw [show np - (j + 1) = np - j - 1 by omega]; hread
    · hread
    · rw [show B + (j + 1) = B + j + 1 by omega]; hread
    · rw [show OB + o1 = OB + o0 + (o1 - o0) by omega]; hread
    · rcases Nat.lt_or_ge k o0 with h | h
      · rw [tc38_take_left rows hlt h]
        have h0 := aw k h
        have h3 : Holds mf (OB + k) ((taggedChanges38 (rows.take j)).getD k (0, 0)).2 :=
          (fo _ (by omega) (by omega)).trans (by hread)
        hread
      · rw [tc38_take_right rows hlt h hk]
        have h3 := fw (k - o0) (by omega)
        rw [show OB + o0 + (k - o0) = OB + k by omega] at h3
        hread
    · refine Only.upd (Only.upd (Only.upd (Only.trans (Only.upd (Only.upd (Only.upd o ?_ ?_)
        ?_ ?_) ?_ ?_) (fo.mono fun x hx ↦ ?_)) ?_ ?_) ?_ ?_) ?_ ?_ <;>
        first | omega | (unfold ExpWr38; omega)
  · rintro k m' ⟨j, ⟨hj, a0, -, -, -, aw, o⟩, hz, hk⟩
    have ej : j = np := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < np - j) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ej
    rw [hnp, List.take_length] at aw
    refine ⟨aw, o, ?_⟩
    simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.sub_zero] at hk
    omega

end Expand

public theorem stream37_of38 {w O OB : ℕ} {m : Mem w} {rows : List (List ℕ)}
    (hO : ∀ k < rows.flatten.length, Holds m (O + k) (rows.flatten.getD k 0))
    (hB : ∀ k < rows.flatten.length, Holds m (OB + k) ((taggedChanges38 rows).getD k (0, 0)).2) :
    BeyondImp037Level.Stream37 m O OB (taggedChanges38 rows) := by
  intro k hk
  have hk' : k < rows.flatten.length := by rwa [tc38_length] at hk
  refine ⟨?_, ?_⟩
  · have e : (taggedChanges38 rows)[k].1 = rows.flatten.getD k 0 := by
      rw [← tc38_fst rows, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    rw [e]; exact hO k hk'
  · have := hB k hk'
    rwa [List.getD_eq_getElem _ _ hk] at this

public theorem expandTags38_stream {w O X B OB : ℕ} {rows : List (List ℕ)} {m : Mem w}
    (hOB : O + rows.flatten.length ≤ B)
    (hBO : B + rows.length + 1 ≤ OB) (hOX : OB + rows.flatten.length ≤ X) (hX : X + 7 ≤ 2 ^ w)
    (hO : ∀ k < rows.flatten.length, Holds m (O + k) (rows.flatten.getD k 0))
    (hB : ∀ j ≤ rows.length, Holds m (B + j) (rows.take j).flatten.length) :
    MemSpec (expandTags38 X B OB rows.length) m fun k m' ↦
      BeyondImp037Level.Stream37 m' O OB (taggedChanges38 rows) ∧
      Only (ExpWr38 X OB rows.flatten.length) m m' ∧
      k ≤ 46 * rows.length + 23 * rows.flatten.length + 15 := by
  refine MemSpec.mono (expandTags38_spec hBO hOX hX hB) ?_
  rintro k m' ⟨hw, o, hk⟩
  refine ⟨stream37_of38 (fun j hj ↦ (o _ (by omega) (by unfold ExpWr38; omega)).trans (hO j hj))
    hw, o, hk⟩

public theorem expandTags38_safe {w X B OB : ℕ} (U : Catalogue w) {rows : List (List ℕ)}
    {m : Mem w} (hBO : B + rows.length + 1 ≤ OB) (hOX : OB + rows.flatten.length ≤ X)
    (hX : X + 7 ≤ 2 ^ w) (hB : ∀ j ≤ rows.length, Holds m (B + j) (rows.take j).flatten.length) :
    SafeAtG U (expandTags38 X B OB rows.length) m :=
  SafeAtG.of_realFree_memSpec (expandTags38_realFree _ _ _ _) (expandTags38_spec hBO hOX hX hB)

@[expose] public def opOB38 (n N H : ℕ) : ℕ := opB38 n N H + (N + 2)

@[expose] public def opX38 (n N H : ℕ) : ℕ := opOB38 n N H + (N + 1) * 2 ^ H

@[expose] public def denseOpS38M (n t g b H N EA nA EB nB OA OB OU : ℕ) : Stmt :=
  .seq (denseOpT38M n t g b H N EA nA EB nB OA OB OU)
    (expandTags38 (opX38 n N H) (opB38 n N H) (opOB38 n N H) (N + 1))

public theorem denseOpS38M_realFree (n t g b H N EA nA EB nB OA OB OU : ℕ) :
    (denseOpS38M n t g b H N EA nA EB nB OA OB OU).RealFree = true := rfl

public structure OpInS38 (n : ℕ) (q : DenseReq38) (EA EB OA OB OU : ℕ) : Prop where
  base : OpInT38 n q EA EB OA OB OU
  fitS : 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H + (q.N + 2) + (q.N + 1) * 2 ^ q.H + 7 ≤ stride38 n

public theorem rgHeaderFit38 {n N H : ℕ} (hn : 32 ≤ n) (hN : N ≤ zz38 n)
    (hH : H ≤ Nat.clog 2 (n + 2)) :
    4 * N + 18 + 10 * ((N + 1) * 2 ^ H) + 2 ^ H ≤ stride38 n := by
  obtain ⟨z, -⟩ := zz38_facts hn
  obtain ⟨-, hHZ, -⟩ := BeyondImp038Capacity.zz38_basic n hH
  set Z := zz38 n with hZ
  have m : (N + 1) * 2 ^ H ≤ (Z + 1) * Z := Nat.mul_le_mul (by omega) hHZ
  have e : (Z + 1) * Z = Z * Z + Z := by ring
  have zz : 64 * Z ≤ Z * Z := Nat.mul_le_mul_right _ z
  have p3 : Z * Z * Z = Z ^ 3 := by ring
  have z3 : Z * Z * 11 ≤ Z * Z * Z := Nat.mul_le_mul_left _ (by omega)
  have p16 : Z ^ 3 ≤ Z ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold stride38
  rw [← hZ]
  omega

public theorem opInS38_of {n : ℕ} {q : DenseReq38} {EA EB OA OB OU : ℕ} (hn : 32 ≤ n)
    (hN : q.N ≤ zz38 n) (hH : q.H ≤ Nat.clog 2 (n + 2)) (inp : OpInT38 n q EA EB OA OB OU) :
    OpInS38 n q EA EB OA OB OU :=
  ⟨inp, by have := rgHeaderFit38 hn hN hH; have := Nat.one_le_two_pow (n := q.H); omega⟩

section Op
variable {n t g b : ℕ}

set_option maxHeartbeats 16000000 in

public theorem denseOpS38M_spec (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ}
    (inp : OpInS38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B)
    {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState}
    (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    MemSpec (denseOpS38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦ ∃ cD' cC',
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
      k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (denseOp38 q st).rows.flatten.length + 15) := by
  obtain ⟨inpT, fitS⟩ := inp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrows, -⟩ := denseOp38_spec q A B st hok hP good
  have lU : q.ordU.length = q.N := by simpa using hok.permU.length_eq
  have hl : (denseOp38 q st).rows.length = q.N + 1 := by
    rw [hrows, adjChg38_length]; simp [ucols38, lU]
  have hcap : (denseOp38 q st).rows.flatten.length ≤ (q.N + 1) * 2 ^ q.H := by
    have := adjChg38_len q.H (zcol :: (ucols38 q A B ++ [zcol]))
    rw [← hrows] at this
    simpa [ucols38, lU] using this
  obtain ⟨n1, n2, n3, n4, n5, -, n7, n8, -, -, es, -⟩ := opNum38 hn ht hg hb hH
  have one : 1 ≤ 2 ^ q.H := Nat.one_le_two_pow
  set hd := segBase n arenaSeg38 with hhd
  set T := (denseOp38 q st).rows.flatten.length with hT
  have eO : opO38 n q.N = hd + 3 * q.N + 2 := rfl
  have eB : opB38 n q.N q.H = hd + 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H := rfl
  have eOB : opOB38 n q.N q.H = hd + 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H + (q.N + 2) := rfl
  have eX : opX38 n q.N q.H =
      hd + 3 * q.N + 2 + (q.N + 1) * 2 ^ q.H + (q.N + 2) + (q.N + 1) * 2 ^ q.H := rfl
  have eR0 : opR038 n q.N = hd + 2 * q.N := rfl
  have eW : nsW38 n t g = nsBase38 n t g + 2 * zz38 n := rfl
  have eV : nsV38 n t g = nsBase38 n t g := rfl
  rw [es] at fitS
  have nW : ∀ x, x < opOB38 n q.N q.H ∨ opX38 n q.N q.H + 7 ≤ x →
      ¬ ExpWr38 (opX38 n q.N q.H) (opOB38 n q.N q.H) T x := fun x hx h ↦ by
    unfold ExpWr38 at h; omega
  unfold denseOpS38M
  refine MemSpec.bind (denseOpT38M_spec hn ht hg hb hH inpT hok hP good mem rep bud hQ) ?_
  rintro k1 m1 ⟨cD', cC', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
  have hE := expandTags38_stream (O := opO38 n q.N) (X := opX38 n q.N q.H) (B := opB38 n q.N q.H)
    (OB := opOB38 n q.N q.H) (rows := (denseOp38 q st).rows) (m := m1)
    (by rw [eO, eB]; omega) (by rw [hl, eOB, eB]; omega) (by rw [eOB, eX]; omega)
    (by rw [eX]; omega) c2 (fun j hj ↦ by
      rcases j with _ | j
      · simpa using c4
      · rw [← Nat.add_assoc]; exact c5 j (by omega))
  rw [hl] at hE
  refine MemSpec.mono hE ?_
  rintro k2 m2 ⟨ev, o, hk⟩
  refine ⟨cD', cC', fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, ?_, fun j hj ↦ ?_, hcap, ev, ?_, c7, c8,
    fun r hr ↦ ?_, ?_, by omega⟩
  · exact (o _ (by rw [eR0]; omega) (nW _ (by rw [eR0, eOB]; omega))).trans (c1 j hj)
  · exact (o _ (by rw [eO]; omega) (nW _ (by rw [eO, eOB]; omega))).trans (c2 j hj)
  · exact (o _ (by rw [eW]; omega) (nW _ (by rw [eW, eX]; omega))).trans c3
  · exact (o _ (by rw [eB]; omega) (nW _ (by rw [eB, eOB]; omega))).trans c4
  · exact (o _ (by rw [eB]; omega) (nW _ (by rw [eB, eOB]; omega))).trans (c5 j hj)
  · refine dictRep38_congrNs (nsDictS38_ok hn ht hg hb) c6 fun a fa ho ↦ ?_
    have := nsSOwned38_inNs hn ht hg hb.2 ho
    unfold InNs38 at this
    exact o _ fa (nW _ (by rw [eX]; omega))
  · exact (o _ (by rw [eV]; omega) (nW _ (by rw [eV, eX]; omega))).trans (c9 r hr)
  · refine c10.trans (o.mono fun x hx ↦ Or.inr ?_)
    unfold ExpWr38 at hx; rw [eX, eOB] at hx
    unfold InHeader38; rw [es, ← hhd]; omega

end Op

public theorem denseOpS38M_safe {n t g b : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38}
    (hH : q.H ≤ Nat.clog 2 (n + 2)) {EA EB OA OB OU : ℕ} (inp : OpInS38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6) :
    SafeAtG U (denseOpS38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m :=
  SafeAtG.of_realFree_memSpec (denseOpS38M_realFree _ _ _ _ _ _ _ _ _ _ _ _ _)
    (denseOpS38M_spec hn ht hg hb hH inp hok hP good mem rep bud hQ)

public theorem denseOpS38M_targetEvents {n t g b : ℕ} (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2))
    {EA EB OA OB OU : ℕ} (inp : OpInS38 n q EA EB OA OB OU) {A B : ℕ → ℕ → Bool}
    (hok : ReqOK38 q A B) {P : List Call} (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P)
    {st : PState} (good : Good P st) {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)}
    (mem : OpMem38 m n t g q EA EB OA OB OU) (rep : DictRep38 (nsDictS38 n t g b) m st cD cC)
    (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6)
    {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = BeyondImp037ConvMath.bit R i (μ.getD j 0)) :
    MemSpec (denseOpS38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦
      BeyondImp037Level.Stream37 m' (opO38 n q.N) (opOB38 n q.N q.H)
        (BeyondImp037ConvMath.targetEvents R q.H μ) ∧
      (BeyondImp037ConvMath.targetEvents R q.H μ).length ≤ (q.N + 1) * 2 ^ q.H ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (BeyondImp037ConvMath.targetEvents R q.H μ).length + 15) := by
  have e := denseOp38_targetEvents hok hP good hR hl hc
  have el : (BeyondImp037ConvMath.targetEvents R q.H μ).length =
      (denseOp38 q st).rows.flatten.length := by rw [← e, tc38_length]
  refine MemSpec.mono (denseOpS38M_spec hn ht hg hb hH inp hok hP good mem rep bud hQ) ?_
  rintro k m' ⟨-, -, -, -, -, -, -, hcap, hs, -, -, -, -, ho, hk⟩
  rw [e] at hs
  exact ⟨hs, by rw [el]; exact hcap, ho, by rw [el]; exact hk⟩

@[expose] public def rgA38 (n N H : ℕ) : ℕ := opX38 n N H + 8

@[expose] public def rgB38 (n N H : ℕ) : ℕ := rgA38 n N H + (N + 1) * 2 ^ H + 3

@[expose] public def rgOut38 (n N H : ℕ) : ℕ := rgB38 n N H + (N + 1) * 2 ^ H + 2

@[expose] public def rgSout38 (n N H : ℕ) : ℕ := rgOut38 n N H + 3 * ((N + 1) * 2 ^ H)

public theorem rgLay38 {n N H : ℕ} (hn : 32 ≤ n) (hN : N ≤ zz38 n) (hH : H ≤ Nat.clog 2 (n + 2))
    {C K mr L : ℕ} (hC : C + 33 ≤ opO38 n N) (hK : K ≤ (N + 1) * 2 ^ H) (hmr : mr ≤ 2 ^ H)
    (hL : L ≤ (N + 1) * 2 ^ H) :
    BeyondImp037Decode.RgLay (wordWidth 96 n) C (opO38 n N) (opOB38 n N H) (rgA38 n N H)
      (rgB38 n N H) (rgOut38 n N H) (rgSout38 n N H) K mr L := by
  have fit := rgHeaderFit38 hn hN hH
  obtain ⟨e37, -, -, big, -⟩ := seg38_facts n
  obtain ⟨z, -, -, hs, -⟩ := zz38_facts hn
  have p : zz38 n ^ 16 ≤ zz38 n ^ 88 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold stride38 at fit
  unfold BeyondImp037Decode.RgLay rgSout38 rgOut38 rgB38 rgA38 opX38 opOB38 opB38 opO38
  rw [e37]
  refine ⟨by rw [opO38, e37] at hC; omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

public theorem rgRegion38_header {n N H : ℕ} (hn : 32 ≤ n) (hN : N ≤ zz38 n)
    (hH : H ≤ Nat.clog 2 (n + 2)) {x : ℕ} (h1 : opX38 n N H ≤ x)
    (h2 : x < rgSout38 n N H + 2 ^ H + 1 + 3 * ((N + 1) * 2 ^ H)) : InHeader38 n x := by
  have fit := rgHeaderFit38 hn hN hH
  unfold rgSout38 rgOut38 rgB38 rgA38 at h2
  unfold opX38 opOB38 opB38 opO38 at h1 h2
  unfold InHeader38
  omega

public theorem rgC38_low {n N C : ℕ} (hC : C + 33 ≤ segBase n arenaSeg38) : C + 33 ≤ opO38 n N := by
  unfold opO38; omega

public theorem rgC38_header_needs {n N C : ℕ} (h1 : segBase n arenaSeg38 ≤ C)
    (h2 : C + 33 ≤ opO38 n N) : 11 ≤ N := by
  unfold opO38 at h2; omega

public theorem denseOpS38M_regroupReady {n t g b : ℕ} (hn : 32 ≤ n) (ht : t < 36)
    (hg : g < zz38 n) (hb : NsBits38 n b) {q : DenseReq38} (hH : q.H ≤ Nat.clog 2 (n + 2))
    (hN : q.N ≤ zz38 n) {EA EB OA OB OU : ℕ} (inp : OpInT38 n q EA EB OA OB OU)
    {A B : ℕ → ℕ → Bool} (hok : ReqOK38 q A B) {P : List Call}
    (hP : ∀ c ∈ q.ordU, (⟨A c, B c⟩ : Call) ∈ P) {st : PState} (good : Good P st)
    {cD cC Q : ℕ} {m : Mem (wordWidth 96 n)} (mem : OpMem38 m n t g q EA EB OA OB OU)
    (rep : DictRep38 (nsDictS38 n t g b) m st cD cC) (bud : NsBudget38 b Q cD cC st)
    (hQ : Q + 3 * ((denseOp38 q st).workA + (denseOp38 q st).workB + (denseOp38 q st).workOr) ≤
      3 * zz38 n ^ 6)
    {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {mr : ℕ}
    (hpad : ∀ i, mr ≤ i → R i = []) (hm : mr ≤ 2 ^ q.H) {μ : List ℕ}
    (hl : q.ordU.length = μ.length)
    (hc : ∀ j < μ.length, ∀ i < 2 ^ q.H,
      orV (A (q.ordU.getD j 0)) (B (q.ordU.getD j 0)) i = BeyondImp037ConvMath.bit R i (μ.getD j 0))
    {C : ℕ} (hC : C + 33 ≤ opO38 n q.N) :
    MemSpec (denseOpS38M n t g b q.H q.N EA q.evA.length EB q.evB.length OA OB OU) m
      fun k m' ↦
      BeyondImp037Level.Stream37 m' (opO38 n q.N) (opOB38 n q.N q.H)
        (BeyondImp037ConvMath.targetEvents R q.H μ) ∧
      BeyondImp037Decode.RgLay (wordWidth 96 n) C (opO38 n q.N) (opOB38 n q.N q.H)
        (rgA38 n q.N q.H) (rgB38 n q.N q.H) (rgOut38 n q.N q.H) (rgSout38 n q.N q.H)
        (BeyondImp037ConvMath.targetEvents R q.H μ).length mr (BeyondImp037ConvMath.Lt R mr μ) ∧
      Only (fun x ↦ InNs38 n t g x ∨ InHeader38 n x) m m' ∧
      k ≤ opCost38 b q.H q.N q.evA.length q.evB.length (denseOp38 q st).workA
        (denseOp38 q st).workB (denseOp38 q st).workOr (denseOp38 q st).workDesc + 4 +
        (46 * (q.N + 1) + 23 * (BeyondImp037ConvMath.targetEvents R q.H μ).length + 15) := by
  have hK2 := BeyondImp037ConvMath.targetEvents_length hR hpad hm μ
  refine MemSpec.mono (denseOpS38M_targetEvents hn ht hg hb hH (opInS38_of hn hN hH inp) hok hP
    good mem rep bud hQ hR hl hc) ?_
  rintro k m' ⟨hs, hK, ho, hk⟩
  exact ⟨hs, rgLay38 hn hN hH hC hK hm (by omega), ho, hk⟩

@[expose] public def Refines38 (d d' : Stmt) : Prop :=
  ∀ {w : ℕ} (tape : BitTape) (σ : Store w) (c k : ℕ) (σ' : Store w) (c' : ℕ),
    Exec tape d' σ c k (.normal σ' c') → Exec tape d σ c k (.normal σ' c')

public theorem refines38_trans {d₁ d₂ d₃ : Stmt} (h₁ : Refines38 d₁ d₂) (h₂ : Refines38 d₂ d₃) :
    Refines38 d₁ d₃ := fun tape σ c k σ' c' e ↦ h₁ tape σ c k σ' c' (h₂ tape σ c k σ' c' e)

public theorem refines38_assoc (a b d : Stmt) : Refines38 (.seq a (.seq b d)) (.seq (.seq a b) d) := by
  intro w tape σ c k σ' c' h
  cases h with
  | seqNormal h1 h2 =>
    cases h1 with
    | seqNormal ha hb =>
      rw [Nat.add_assoc]; exact Exec.seqNormal ha (Exec.seqNormal hb h2)

public theorem refines38_seq (a : Stmt) {d d' : Stmt} (h : Refines38 d d') :
    Refines38 (.seq a d) (.seq a d') := by
  intro w tape σ c k σ' c' e
  cases e with
  | seqNormal h1 h2 => exact Exec.seqNormal h1 (h _ _ _ _ _ _ h2)

public theorem MemSpec.of_refines38 {w : ℕ} {d d' : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (h : Refines38 d d') (hs : MemSpec d' m Q) : MemSpec d m Q := fun tape cursor σ hσ ↦ by
  obtain ⟨k, out, e, q⟩ := hs tape cursor σ hσ
  exact ⟨k, out, h _ _ _ _ _ _ e, q⟩

@[expose] public def opDemoS38 (n t g : ℕ) : Stmt :=
  .seq (dictInit38 (nsDictS38 n t g (keyBits38 n)))
  (.seq (storeBlk38 (nsV38 n t g) 0 [0, 0, 0])
  (.seq (storeBlk38 (wsBase38 n) 0 opWords38.tail)
    (denseOpS38M n t g (keyBits38 n) 2 4 (wsBase38 n) 5 (wsBase38 n + 10) 6 (wsBase38 n + 22)
      (wsBase38 n + 26) (wsBase38 n + 30))))

public theorem opDemoS38_realFree (n t g : ℕ) : (opDemoS38 n t g).RealFree = true := by
  simp only [opDemoS38, Stmt.RealFree, storeBlk38_realFree, denseOpS38M_realFree, Bool.and_true]
  rfl

public theorem opDemoS38_refines (n t g : ℕ) :
    Refines38 (opDemoS38 n t g)
      (.seq (opDemoT38 n t g) (expandTags38 (opX38 n 4 2) (opB38 n 4 2) (opOB38 n 4 2) (4 + 1))) := by
  unfold opDemoS38 opDemoT38 denseOpS38M
  exact refines38_trans (refines38_seq _ (refines38_trans (refines38_seq _ (refines38_assoc _ _ _))
    (refines38_assoc _ _ _))) (refines38_assoc _ _ _)

@[expose] public def rowsDemo38 : List (List ℕ) := [[0, 1], [], [0, 1], [0, 2], [0, 2]]

public theorem demoS_rows38 :
    r1.rows = rowsDemo38 ∧
    taggedChanges38 rowsDemo38 =
      [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
    (taggedChanges38 rowsDemo38).map Prod.snd = [0, 0, 2, 2, 3, 3, 4, 4] ∧
    rowsDemo38.flatten = [0, 1, 0, 1, 0, 2, 0, 2] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

set_option maxHeartbeats 4000000 in

public theorem opDemoS38_spec {n t g : ℕ} (hn : 32 ≤ n) (ht : t < 36) (hg : g < zz38 n)
    (m : Mem (wordWidth 96 n)) :
    MemSpec (opDemoS38 n t g) m fun k m' ↦
      (∀ j < 8, Holds m' (opO38 n 4 + j) ([0, 1, 0, 1, 0, 2, 0, 2].getD j 0)) ∧
      (∀ j < 8, Holds m' (opOB38 n 4 2 + j) ([0, 0, 2, 2, 3, 3, 4, 4].getD j 0)) ∧
      BeyondImp037Level.Stream37 m' (opO38 n 4) (opOB38 n 4 2)
        [(0, 0), (1, 0), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)] ∧
      k ≤ 220 + opCost38 (keyBits38 n) 2 4 5 6 20 24 24 25 + 4 + 429 := by
  obtain ⟨-, tc, -, fl⟩ := demoS_rows38
  obtain ⟨e37, -, -, big, s256⟩ := seg38_facts n
  have eO : opO38 n 4 = segBase n arenaSeg38 + 14 := rfl
  have eB : opB38 n 4 2 = opO38 n 4 + 20 := rfl
  have eOB : opOB38 n 4 2 = opO38 n 4 + 26 := rfl
  have eX : opX38 n 4 2 = opO38 n 4 + 46 := rfl
  have offs : ∀ j ≤ 5, (rowsDemo38.take j).flatten.length = [0, 2, 2, 4, 6, 8].getD j 0 := by
    decide
  refine MemSpec.of_refines38 (opDemoS38_refines n t g) ?_
  refine MemSpec.bind (opDemoT38_spec hn ht hg m) ?_
  rintro k1 m1 ⟨-, h2, -, hB, -, -, -, hk⟩
  have hE := expandTags38_stream (O := opO38 n 4) (X := opX38 n 4 2) (B := opB38 n 4 2)
    (OB := opOB38 n 4 2) (rows := rowsDemo38) (m := m1)
    (by rw [fl, eB]; simp) (by rw [eOB, eB]; rfl) (by rw [fl, eX, eOB]; simp)
    (by rw [eX, eO, e37]; omega) (fun j hj ↦ by rw [fl] at hj ⊢; exact h2 j hj)
    (fun j hj ↦ by
      have hj' : j ≤ 5 := hj
      rw [offs j hj']; exact hB j (by omega))
  refine MemSpec.mono hE ?_
  rintro k2 m2 ⟨ev, o, hk2⟩
  rw [tc] at ev
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ev, ?_⟩
  · refine (o _ (by rw [eO, e37]; omega) ?_).trans (h2 j hj)
    unfold ExpWr38; rw [eX, eOB]; omega
  · interval_cases j <;> exact (ev _ (by decide)).2
  · have l5 : rowsDemo38.length = 5 := rfl
    have l8 : rowsDemo38.flatten.length = 8 := by rw [fl]; rfl
    rw [l5, l8] at hk2
    omega

public theorem opDemoS38_safe {n t g : ℕ} (U : Catalogue (wordWidth 96 n)) (hn : 32 ≤ n)
    (ht : t < 36) (hg : g < zz38 n) (m : Mem (wordWidth 96 n)) : SafeAtG U (opDemoS38 n t g) m :=
  SafeAtG.of_realFree_memSpec (opDemoS38_realFree n t g) (opDemoS38_spec hn ht hg m)

end BeyondImp038EventStream

#print axioms BeyondImp038EventStream.tc38_snoc
#print axioms BeyondImp038EventStream.tc38_length
#print axioms BeyondImp038EventStream.tc38_fst
#print axioms BeyondImp038EventStream.fill38_spec
#print axioms BeyondImp038EventStream.expandTags38_realFree
#print axioms BeyondImp038EventStream.subCells_eq_wordOpCells38
#print axioms BeyondImp038EventStream.expandTags38_spec
#print axioms BeyondImp038EventStream.stream37_of38
#print axioms BeyondImp038EventStream.expandTags38_stream
#print axioms BeyondImp038EventStream.expandTags38_safe
#print axioms BeyondImp038EventStream.denseOpS38M_realFree
#print axioms BeyondImp038EventStream.rgHeaderFit38
#print axioms BeyondImp038EventStream.opInS38_of
#print axioms BeyondImp038EventStream.denseOpS38M_spec
#print axioms BeyondImp038EventStream.denseOpS38M_safe
#print axioms BeyondImp038EventStream.denseOpS38M_targetEvents
#print axioms BeyondImp038EventStream.rgLay38
#print axioms BeyondImp038EventStream.rgRegion38_header
#print axioms BeyondImp038EventStream.rgC38_low
#print axioms BeyondImp038EventStream.rgC38_header_needs
#print axioms BeyondImp038EventStream.denseOpS38M_regroupReady
#print axioms BeyondImp038EventStream.refines38_assoc
#print axioms BeyondImp038EventStream.MemSpec.of_refines38
#print axioms BeyondImp038EventStream.opDemoS38_realFree
#print axioms BeyondImp038EventStream.opDemoS38_refines
#print axioms BeyondImp038EventStream.demoS_rows38
#print axioms BeyondImp038EventStream.opDemoS38_spec
#print axioms BeyondImp038EventStream.opDemoS38_safe
