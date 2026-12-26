module

public import BeyondImp033ExpectAudit
public import View74RowsAudit
public import CellOpsDerefRamAudit
public import IntervalScatterRamAudit
public import MemSpecLayoutAudit

namespace BeyondImp033Lsd

open BeyondImp033Order BeyondImp033Expect

section Pure

variable {X : Type*}

@[expose] public def stableFourPass (d : X → Fin 4) (xs : List X) : List X :=
  (List.finRange 4).flatMap fun a => xs.filter fun x => decide (d x = a)

public theorem stableFourPass_eq (d : X → Fin 4) (xs : List X) :
    stableFourPass d xs =
      xs.filter (fun x => decide (d x = 0)) ++ (xs.filter (fun x => decide (d x = 1)) ++
        (xs.filter (fun x => decide (d x = 2)) ++ xs.filter (fun x => decide (d x = 3)))) := by
  simp [stableFourPass, List.finRange_succ, List.flatMap]

public theorem stableFourPass_perm [DecidableEq X] (d : X → Fin 4) (xs : List X) :
    (stableFourPass d xs).Perm xs := by
  rw [List.perm_iff_count]
  intro y
  have key : ∀ a : Fin 4, (xs.filter fun x => decide (d x = a)).count y =
      if d y = a then xs.count y else 0 := by
    intro a
    split
    · exact List.count_filter (by simpa)
    · exact List.count_eq_zero.2 fun h => by simp_all
  rw [stableFourPass_eq]
  simp only [List.count_append, key]
  rcases (d y) with ⟨v, hv⟩
  interval_cases v <;> simp

public theorem stableFourPass_pairwise (d : X → Fin 4) {P : X → X → Prop} {xs : List X}
    (h : xs.Pairwise P) :
    (stableFourPass d xs).Pairwise fun x y => d x < d y ∨ (d x = d y ∧ P x y) := by
  rw [stableFourPass, List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine (h.filter _).imp_of_mem fun hx hy hp => Or.inr ⟨?_, hp⟩
    have := (List.mem_filter.1 hx).2
    have := (List.mem_filter.1 hy).2
    simp_all
  · refine (List.pairwise_lt_finRange 4).imp fun hab x hx y hy => Or.inl ?_
    have := (List.mem_filter.1 hx).2
    have := (List.mem_filter.1 hy).2
    simp_all

@[expose] public def lsdSort {R : Type*} (W : R → X → Fin 4) : {K : ℕ} → (Fin K → R) → List X →
    List X
  | 0, _, xs => xs
  | _ + 1, u, xs => stableFourPass (W (u 0)) (lsdSort W (Fin.tail u) xs)

public theorem lsdSort_perm [DecidableEq X] {R : Type*} (W : R → X → Fin 4) :
    ∀ {K : ℕ} (u : Fin K → R) (xs : List X), (lsdSort W u xs).Perm xs
  | 0, _, _ => List.Perm.refl _
  | _ + 1, u, xs => (stableFourPass_perm _ _).trans (lsdSort_perm W (Fin.tail u) xs)

public theorem sampleKey_succ {R : Type*} (W : R → X → Fin 4) {K : ℕ} (u : Fin (K + 1) → R)
    (x : X) : sampleKey W u x = W (u 0) x :: sampleKey W (Fin.tail u) x := by
  simp only [sampleKey, List.ofFn_succ, Fin.tail]

public theorem lsdSort_pairwise {R β : Type*} [LinearOrder β] (W : R → X → Fin 4) (t : X → β) :
    ∀ {K : ℕ} (u : Fin K → R) {xs : List X}, xs.Pairwise (fun x y => t x ≤ t y) →
      (lsdSort W u xs).Pairwise
        fun x y => toLex (sampleKey W u x, t x) ≤ toLex (sampleKey W u y, t y)
  | 0, u, xs, h => by
    refine h.imp fun hxy => ?_
    have e : ∀ z, sampleKey W u z = [] := fun z => by simp [sampleKey]
    rw [Prod.Lex.toLex_le_toLex, e, e]
    exact Or.inr ⟨rfl, hxy⟩
  | K + 1, u, xs, h => by
    refine (stableFourPass_pairwise _ (lsdSort_pairwise W t (Fin.tail u) h)).imp fun hxy => ?_
    rw [Prod.Lex.toLex_le_toLex, sampleKey_succ, sampleKey_succ]
    rcases hxy with hlt | ⟨heq, hle⟩
    · exact Or.inl (List.Lex.rel hlt)
    · rw [Prod.Lex.toLex_le_toLex] at hle
      rw [heq]
      rcases hle with hlt | ⟨hk, ht⟩
      · exact Or.inl (List.Lex.cons hlt)
      · exact Or.inr ⟨by simp only at hk ⊢; rw [hk], ht⟩

@[expose] public def lsdFrom {R : Type*} (W : R → X → Fin 4) {K : ℕ} (u : Fin K → R) (i : ℕ)
    (xs : List X) : List X :=
  if h : i < K then stableFourPass (W (u ⟨i, h⟩)) (lsdFrom W u (i + 1) xs) else xs
termination_by K - i

public theorem lsdFrom_step {R : Type*} (W : R → X → Fin 4) {K : ℕ} (u : Fin K → R) {i : ℕ}
    (hi : i < K) (xs : List X) :
    lsdFrom W u i xs = stableFourPass (W (u ⟨i, hi⟩)) (lsdFrom W u (i + 1) xs) := by
  rw [lsdFrom, dite_eq_left hi]

public theorem lsdFrom_of_le {R : Type*} (W : R → X → Fin 4) {K : ℕ} (u : Fin K → R) {i : ℕ}
    (hi : K ≤ i) (xs : List X) : lsdFrom W u i xs = xs := by
  rw [lsdFrom, dite_eq_right (by omega)]

public theorem lsdFrom_succ_tail {R : Type*} (W : R → X → Fin 4) (xs : List X) :
    ∀ (r : ℕ) {K : ℕ} (u : Fin (K + 1) → R) (i : ℕ), K - i = r →
      lsdFrom W u (i + 1) xs = lsdFrom W (Fin.tail u) i xs := by
  intro r
  induction r with
  | zero =>
    intro K u i hr
    rw [lsdFrom_of_le W u (by omega), lsdFrom_of_le W _ (by omega)]
  | succ r ih =>
    intro K u i hr
    rw [lsdFrom_step W u (by omega), lsdFrom_step W (Fin.tail u) (by omega),
      ih u (i + 1) (by omega)]
    rfl

public theorem lsdFrom_zero {R : Type*} (W : R → X → Fin 4) (xs : List X) :
    ∀ {K : ℕ} (u : Fin K → R), lsdFrom W u 0 xs = lsdSort W u xs
  | 0, u => lsdFrom_of_le W u le_rfl xs
  | K + 1, u => by
    rw [lsdFrom_step W u (Nat.succ_pos K), lsdFrom_succ_tail W xs _ u 0 rfl, lsdFrom_zero W xs]
    rfl

public theorem lsdSort_finRange {R : Type*} [Fintype R] {n : ℕ} (W : R → Fin n → Fin 4) {K : ℕ}
    (u : Fin K → R) : lsdSort W u (List.finRange n) = orderList W u := by
  refine List.Perm.eq_of_pairwise
    (le := fun x y => toLex (sampleKey W u x, x) ≤ toLex (sampleKey W u y, y)) ?_
    (lsdSort_pairwise W id u ((List.pairwise_lt_finRange n).imp le_of_lt))
    (orderList_sorted W u) ((lsdSort_perm W u _).trans (orderList_perm W u).symm)
  intro a b _ _ hab hba
  have := le_antisymm hab hba
  simpa using congrArg (fun p => (ofLex p).2) this

public theorem lsdFrom_zero_finRange {R : Type*} [Fintype R] {n : ℕ} (W : R → Fin n → Fin 4)
    {K : ℕ} (u : Fin K → R) : lsdFrom W u 0 (List.finRange n) = orderList W u := by
  rw [lsdFrom_zero, lsdSort_finRange]

public theorem lsdFrom_zero_order33 {n : ℕ} (ctx : BaselineAudit.Section74Context n) (j : ℕ)
    (v : View33 ctx.σ) {K : ℕ} (u : Fin K → Fin n) :
    lsdFrom (symbol33 ctx j v) u 0 (List.finRange n) = orderList33 ctx j v u ∧
      (List.finRange n).map (order33 ctx j v u).symm = lsdFrom (symbol33 ctx j v) u 0
        (List.finRange n) := by
  rw [lsdFrom_zero_finRange]
  exact ⟨rfl, order33_listing ctx j v u⟩

end Pure

section Ram

open BaselineAudit UDG.Ram

variable {n : ℕ}

@[expose] public def bcnt (d : Fin n → Fin 4) (ys : List (Fin n)) (a : Fin 4) : ℕ :=
  (ys.filter fun x => decide (d x = a)).length

@[expose] public def boff (c : Fin 4 → ℕ) (a : Fin 4) : ℕ :=
  if a.val = 0 then 0 else if a.val = 1 then c 0 else if a.val = 2 then c 0 + c 1
  else c 0 + c 1 + c 2

public theorem bcnt_take_succ (d : Fin n → Fin 4) (xs : List (Fin n)) {p : ℕ}
    (hp : p < xs.length) (a : Fin 4) :
    bcnt d (xs.take (p + 1)) a = bcnt d (xs.take p) a + if d xs[p] = a then 1 else 0 := by
  simp only [bcnt, List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some,
    List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
  split <;> simp_all

public theorem bcnt_take_le (d : Fin n → Fin 4) (xs : List (Fin n)) (p : ℕ) (a : Fin 4) :
    bcnt d (xs.take p) a ≤ bcnt d xs a :=
  ((List.take_prefix p xs).filter _).length_le

public theorem bcnt_sum (d : Fin n → Fin 4) (xs : List (Fin n)) :
    bcnt d xs 0 + bcnt d xs 1 + bcnt d xs 2 + bcnt d xs 3 = xs.length := by
  have := (stableFourPass_perm d xs).length_eq
  rw [stableFourPass_eq] at this
  simp only [List.length_append] at this
  simp only [bcnt]
  omega

public theorem bcnt_take_zero (d : Fin n → Fin 4) (xs : List (Fin n)) (a : Fin 4) :
    bcnt d (xs.take 0) a = 0 := by simp [bcnt]

public theorem boff_mk0 (c : Fin 4 → ℕ) (h : 0 < 4) : boff c ⟨0, h⟩ = 0 := rfl
public theorem boff_mk1 (c : Fin 4 → ℕ) (h : 1 < 4) : boff c ⟨1, h⟩ = c 0 := rfl
public theorem boff_mk2 (c : Fin 4 → ℕ) (h : 2 < 4) : boff c ⟨2, h⟩ = c 0 + c 1 := rfl
public theorem boff_mk3 (c : Fin 4 → ℕ) (h : 3 < 4) : boff c ⟨3, h⟩ = c 0 + c 1 + c 2 := rfl

public theorem boff_disjoint (c : Fin 4 → ℕ) {a b : Fin 4} (hab : a ≠ b) {j k : ℕ}
    (hj : j < c a) (hk : k < c b) : boff c a + j ≠ boff c b + k := by
  have := Fin.val_ne_of_ne hab
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  simp only at this
  interval_cases a <;> interval_cases b <;> simp_all [boff] <;> omega

public theorem boff_add_le (c : Fin 4 → ℕ) (a : Fin 4) :
    boff c a + c a ≤ c 0 + c 1 + c 2 + c 3 := by
  rcases a with ⟨a, ha⟩
  interval_cases a <;> simp [boff] <;> omega

@[expose] public def sfpCountBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 6))
  (.seq (bumpCell (C + 7) (C + 3) (C + 6) 1)
  (.seq (derefWordCell (C + 7) 0 (C + 8))
  (.seq (addConstCell (C + 9) (C + 8) (C + 11))
  (.seq (derefWordCell (C + 9) 0 (C + 10))
  (.seq (addConstCell (C + 10) (C + 10) 1)
  (.seq (storeWordDeref (C + 10) (C + 9) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1))))))))

@[expose] public def sfpScatterBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 6))
  (.seq (bumpCell (C + 7) (C + 3) (C + 6) 1)
  (.seq (derefWordCell (C + 7) 0 (C + 8))
  (.seq (addConstCell (C + 9) (C + 8) (C + 15))
  (.seq (derefWordCell (C + 9) 0 (C + 10))
  (.seq (storeWordDeref (C + 6) (C + 10) 0)
  (.seq (addConstCell (C + 10) (C + 10) 1)
  (.seq (storeWordDeref (C + 10) (C + 9) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1)))))))))

@[expose] public def sfpInit (C : ℕ) : Stmt :=
  .seq (subCells (C + 11) (C + 5) (C + 5))
  (.seq (subCells (C + 12) (C + 5) (C + 5))
  (.seq (subCells (C + 13) (C + 5) (C + 5))
  (.seq (subCells (C + 14) (C + 5) (C + 5))
  (.seq (copyWordCell (C + 5) C) (copyWordCell (C + 2) (C + 1))))))

@[expose] public def sfpPrefix (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 4) (C + 15))
  (.seq (bumpCell (C + 16) (C + 15) (C + 11) 1)
  (.seq (bumpCell (C + 17) (C + 16) (C + 12) 1)
  (.seq (bumpCell (C + 18) (C + 17) (C + 13) 1)
  (.seq (copyWordCell (C + 5) C) (copyWordCell (C + 2) (C + 1))))))

@[expose] public def sfpProgram (C : ℕ) : Stmt :=
  .seq (sfpInit C) (.seq (whileCell C (sfpCountBody C))
    (.seq (sfpPrefix C) (whileCell C (sfpScatterBody C))))

public structure SfpLayout (w C X D Y L n : ℕ) : Prop where
  cX : C + 19 ≤ X
  cD : C + 19 ≤ D
  cY : C + 19 ≤ Y
  xFit : X + L < 2 ^ w
  dFit : D + n < 2 ^ w
  yFit : Y + L < 2 ^ w
  xy : Y + L ≤ X ∨ X + L ≤ Y
  dy : Y + L ≤ D ∨ D + n ≤ Y

@[expose] public def sfpWrites (C Y L : ℕ) (i : ℕ) : Prop :=
  (C ≤ i ∧ i < C + 19) ∨ (Y ≤ i ∧ i < Y + L)

@[expose] public def SfpCntInv {w : ℕ} (C X D Y : ℕ) (d : Fin n → Fin 4) (xs : List (Fin n))
    (m₀ : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ xs.length ∧ Holds m C i ∧ Holds m (C + 1) (X + (xs.length - i)) ∧ Holds m (C + 2) X ∧
    Holds m (C + 3) D ∧ Holds m (C + 4) Y ∧ Holds m (C + 5) xs.length ∧
    (∀ a : Fin 4, Holds m (C + 11 + a) (bcnt d (xs.take (xs.length - i)) a)) ∧
    FrameOn (fun i => C ≤ i ∧ i < C + 19) m₀ m

public theorem sfpCountBody_spec {w C X D Y : ℕ} {d : Fin n → Fin 4} {xs : List (Fin n)}
    {m₀ m : Mem w} {i : ℕ} (lay : SfpLayout w C X D Y xs.length n)
    (hX : PositionWords X (xs.map Fin.val) m₀) (hD : ∀ x : Fin n, Holds m₀ (D + x) (d x))
    (inv : SfpCntInv C X D Y d xs m₀ (i + 1) m) :
    MemSpec (sfpCountBody C) m fun k m' => SfpCntInv C X D Y d xs m₀ i m' ∧ k ≤ 60 := by
  obtain ⟨hi, c0, c1, c2, c3, c4, c5, cc, F⟩ := inv
  obtain ⟨cX, cD, cY, xFit, dFit, yFit, -, -⟩ := lay
  have two : 2 < 2 ^ w := by omega
  have hp : xs.length - (i + 1) < xs.length := by omega
  set p := xs.length - (i + 1) with hpdef
  set x := xs[p] with hxdef
  set t := d x with htdef
  have xlt := x.isLt
  have tlt := t.isLt
  have rx : m (BitVec.ofNat w (X + p)) = some (.word (BitVec.ofNat w x)) := by
    rw [F.read (by omega) (by omega)]
    have := hX p (by simpa using hp)
    simpa [hxdef] using this
  have rd : m (BitVec.ofNat w (D + x)) = some (.word (BitVec.ofNat w t)) := by
    rw [F.read (by omega) (by omega)]
    exact hD x
  have rc : m (BitVec.ofNat w (t + (C + 11))) =
      some (.word (BitVec.ofNat w (bcnt d (xs.take p) t))) := by
    rw [show (t : ℕ) + (C + 11) = C + 11 + t by omega]
    exact cc t
  unfold Holds at c0 c1 c2 c3 c4 c5
  unfold sfpCountBody
  mstep derefWordCell_spec (p := X + p) c1 (by cell_read [rx])
  mstep bumpCell_spec (mult := 1) (a := D) (b := x) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := D + 1 * x) (by cell_read) (by cell_read [rd])
  mstep addConstCell_spec (dst := C + 9) (k := C + 11) (a := t) (by cell_read)
  mstep derefWordCell_spec (p := t + (C + 11)) (by cell_read) (by cell_read [rc])
  mstep addConstCell_spec (dst := C + 10) (k := 1) (by cell_read)
  mstep storeWordDeref_spec (p := t + (C + 11)) (off := 0) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 1) (k := 1) (by cell_read)
  mlast subConstCell_spec (dst := C) (k := 1) (by cell_read)
  have hL : xs.length - i = p + 1 := by omega
  refine ⟨⟨by omega, by vr_val, ?_, by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], ?_, ?_⟩, le_rfl⟩
  · rw [hL]; vr_val
  · intro a
    have ht' : d xs[p] = t := rfl
    rw [hL, bcnt_take_succ d xs hp a, ht']
    by_cases ha : t = a
    · rw [ite_eq_left ha, ← ha]
      have e : C + 11 + (t : ℕ) = t + (C + 11) + 0 := by omega
      rw [e]
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
    · rw [ite_eq_right ha, Nat.add_zero]
      have hv := Fin.val_ne_of_ne ha
      have := cc a
      have alt := a.isLt
      unfold Holds at this ⊢
      simp (disch := omega) only [cellUpdate_other, Nat.add_zero]
      exact this
  · vr_frame

public theorem filter_take_succ_getElem? (d : Fin n → Fin 4) (xs : List (Fin n)) {p : ℕ}
    (hp : p < xs.length) (a : Fin 4) (j : ℕ) (v : Fin n)
    (h : ((xs.take (p + 1)).filter fun y => decide (d y = a))[j]? = some v) :
    ((xs.take p).filter fun y => decide (d y = a))[j]? = some v ∨
      (d xs[p] = a ∧ j = bcnt d (xs.take p) a ∧ v = xs[p]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.filter_append,
    List.getElem?_append] at h
  split at h
  · exact Or.inl h
  · right
    rw [List.filter_cons, List.filter_nil] at h
    split at h
    · rename_i hj hd
      rw [List.getElem?_singleton] at h
      split at h
      · rename_i h0
        refine ⟨of_decide_eq_true hd, ?_, (Option.some.inj h).symm⟩
        simp only [bcnt]
        omega
      · simp at h
    · simp at h

@[expose] public def SfpScInv {w : ℕ} (C X D Y : ℕ) (d : Fin n → Fin 4) (xs : List (Fin n))
    (m₀ : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ xs.length ∧ Holds m C i ∧ Holds m (C + 1) (X + (xs.length - i)) ∧ Holds m (C + 2) X ∧
    Holds m (C + 3) D ∧ Holds m (C + 4) Y ∧ Holds m (C + 5) xs.length ∧
    (∀ a : Fin 4, Holds m (C + 15 + a)
      (Y + boff (bcnt d xs) a + bcnt d (xs.take (xs.length - i)) a)) ∧
    (∀ (a : Fin 4) (j : ℕ) (v : Fin n),
      ((xs.take (xs.length - i)).filter fun y => decide (d y = a))[j]? = some v →
        Holds m (Y + boff (bcnt d xs) a + j) v) ∧
    FrameOn (sfpWrites C Y xs.length) m₀ m

public theorem sfpScatterBody_spec {w C X D Y : ℕ} {d : Fin n → Fin 4} {xs : List (Fin n)}
    {m₀ m : Mem w} {i : ℕ} (lay : SfpLayout w C X D Y xs.length n)
    (hX : PositionWords X (xs.map Fin.val) m₀) (hD : ∀ x : Fin n, Holds m₀ (D + x) (d x))
    (inv : SfpScInv C X D Y d xs m₀ (i + 1) m) :
    MemSpec (sfpScatterBody C) m fun k m' => SfpScInv C X D Y d xs m₀ i m' ∧ k ≤ 67 := by
  obtain ⟨hi, c0, c1, c2, c3, c4, c5, cn, cb, F⟩ := inv
  obtain ⟨cX, cD, cY, xFit, dFit, yFit, xy, dy⟩ := lay
  have two : 2 < 2 ^ w := by omega
  have hp : xs.length - (i + 1) < xs.length := by omega
  set p := xs.length - (i + 1) with hpdef
  set x := xs[p] with hxdef
  set t := d x with htdef
  set q := bcnt d (xs.take p) t with hqdef
  have xlt := x.isLt
  have tlt := t.isLt
  have ht' : d xs[p] = t := rfl
  have hq1 : q + 1 ≤ bcnt d xs t := by
    have h1 := bcnt_take_le d xs (p + 1) t
    rw [bcnt_take_succ d xs hp t, ht', ite_eq_left rfl] at h1
    exact h1
  have hsum := bcnt_sum d xs
  have hoff := boff_add_le (bcnt d xs) t
  have hpos : boff (bcnt d xs) t + q < xs.length := by
    omega
  have rx : m (BitVec.ofNat w (X + p)) = some (.word (BitVec.ofNat w x)) := by
    rw [F.read (by omega) (by simp only [sfpWrites]; omega)]
    have := hX p (by simpa using hp)
    simpa [hxdef] using this
  have rd : m (BitVec.ofNat w (D + x)) = some (.word (BitVec.ofNat w t)) := by
    rw [F.read (by omega) (by simp only [sfpWrites]; omega)]
    exact hD x
  have rn : m (BitVec.ofNat w (t + (C + 15))) =
      some (.word (BitVec.ofNat w (Y + boff (bcnt d xs) t + q))) := by
    rw [show (t : ℕ) + (C + 15) = C + 15 + t by omega]
    exact cn t
  unfold Holds at c0 c1 c2 c3 c4 c5
  unfold sfpScatterBody
  mstep derefWordCell_spec (p := X + p) c1 (by cell_read [rx])
  mstep bumpCell_spec (mult := 1) (a := D) (b := x) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := D + 1 * x) (by cell_read) (by cell_read [rd])
  mstep addConstCell_spec (dst := C + 9) (k := C + 15) (a := t) (by cell_read)
  mstep derefWordCell_spec (p := t + (C + 15)) (by cell_read) (by cell_read [rn])
  mstep storeWordDeref_spec (p := Y + boff (bcnt d xs) t + q) (off := 0) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 10) (k := 1) (by cell_read)
  mstep storeWordDeref_spec (p := t + (C + 15)) (off := 0) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 1) (k := 1) (by cell_read)
  mlast subConstCell_spec (dst := C) (k := 1) (by cell_read)
  have hL : xs.length - i = p + 1 := by omega
  refine ⟨⟨by omega, by vr_val, ?_, by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], ?_, ?_, ?_⟩, le_rfl⟩
  · rw [hL]; vr_val
  · intro a
    rw [hL, bcnt_take_succ d xs hp a, ht']
    by_cases ha : t = a
    · rw [ite_eq_left ha, ← ha]
      have e : C + 15 + (t : ℕ) = t + (C + 15) + 0 := by omega
      rw [e]
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
      exact holds_word_congr (by omega)
    · rw [ite_eq_right ha, Nat.add_zero]
      have hv := Fin.val_ne_of_ne ha
      have := cn a
      have alt := a.isLt
      unfold Holds at this ⊢
      simp (disch := omega) only [cellUpdate_other, Nat.add_zero]
      exact this
  · intro a j v hjv
    rw [hL] at hjv
    have alt := a.isLt
    rcases filter_take_succ_getElem? d xs hp a j v hjv with hold | ⟨hda, hj, hv⟩
    · have hjlt : j < bcnt d (xs.take p) a := by
        obtain ⟨hh, -⟩ := List.getElem?_eq_some_iff.1 hold
        exact hh
      have hjc : j < bcnt d xs a := lt_of_lt_of_le hjlt (bcnt_take_le d xs p a)
      have hne : boff (bcnt d xs) a + j ≠ boff (bcnt d xs) t + q := by
        by_cases ha : a = t
        · subst ha; omega
        · exact boff_disjoint (bcnt d xs) ha hjc (by omega)
      have hoa := boff_add_le (bcnt d xs) a
      have := cb a j v hold
      unfold Holds at this ⊢
      simp (disch := omega) only [cellUpdate_other, Nat.add_zero]
      exact this
    · rw [ht'] at hda
      subst hda hv
      rw [hj, ← hqdef]
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
      rfl
  · repeat (refine FrameOn.update ?_ (by omega) (by simp only [sfpWrites]; omega))
    exact F

public theorem sfp_positionWords {w Y : ℕ} {d : Fin n → Fin 4} {xs : List (Fin n)} {m : Mem w}
    (h : ∀ (a : Fin 4) (j : ℕ) (v : Fin n),
      (xs.filter fun y => decide (d y = a))[j]? = some v →
        Holds m (Y + boff (bcnt d xs) a + j) v) :
    PositionWords Y ((stableFourPass d xs).map Fin.val) m := by
  have hb : ∀ (a : Fin 4) (base : ℕ), base = Y + boff (bcnt d xs) a →
      PositionWords base ((xs.filter fun y => decide (d y = a)).map Fin.val) m := by
    intro a base hbase j hj
    rw [List.length_map] at hj
    have := h a j _ (List.getElem?_eq_getElem hj)
    rw [hbase, List.getElem_map]
    exact this
  rw [stableFourPass_eq]
  simp only [List.map_append]
  refine positionWords_append (hb 0 Y (by simp [boff])) ?_
  refine positionWords_append (hb 1 _ (by simp [boff, bcnt])) ?_
  refine positionWords_append (hb 2 _ (by simp [boff, bcnt]; omega)) ?_
  exact hb 3 _ (by simp [boff, bcnt]; omega)

public theorem sfpInit_spec {w C X D Y : ℕ} {d : Fin n → Fin 4} {xs : List (Fin n)} {m : Mem w}
    (lay : SfpLayout w C X D Y xs.length n)
    (c2 : Holds m (C + 2) X) (c3 : Holds m (C + 3) D) (c4 : Holds m (C + 4) Y)
    (c5 : Holds m (C + 5) xs.length) :
    MemSpec (sfpInit C) m fun k m' => SfpCntInv C X D Y d xs m xs.length m' ∧ k ≤ 36 := by
  obtain ⟨cX, cD, cY, xFit, dFit, yFit, xy, dy⟩ := lay
  unfold Holds at c2 c3 c4 c5
  unfold sfpInit
  mstep subCells_spec (dst := C + 11) c5 c5
  mstep subCells_spec (dst := C + 12) (by cell_read) (by cell_read)
  mstep subCells_spec (dst := C + 13) (by cell_read) (by cell_read)
  mstep subCells_spec (dst := C + 14) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := C + 5) (dst := C) (by cell_read)
  mlast copyWordCell_spec (src := C + 2) (dst := C + 1) (by cell_read)
  refine ⟨⟨le_rfl, by cell_read [Holds], by vr_val, by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], ?_, ?_⟩, by omega⟩
  · intro a
    rw [Nat.sub_self, bcnt_take_zero]
    rcases a with ⟨a, ha⟩
    interval_cases a <;> vr_val
  · repeat (refine FrameOn.update ?_ (by omega) (by omega))
    exact FrameOn.refl _ _

public theorem sfpPrefix_spec {w C X D Y : ℕ} {d : Fin n → Fin 4} {xs : List (Fin n)}
    {m₀ m : Mem w} (lay : SfpLayout w C X D Y xs.length n)
    (inv : SfpCntInv C X D Y d xs m₀ 0 m) :
    MemSpec (sfpPrefix C) m fun k m' => SfpScInv C X D Y d xs m₀ xs.length m' ∧ k ≤ 36 := by
  obtain ⟨-, -, -, d2, d3, d4, d5, cc, F₁⟩ := inv
  obtain ⟨cX, cD, cY, xFit, dFit, yFit, xy, dy⟩ := lay
  have two : 2 < 2 ^ w := by omega
  rw [Nat.sub_zero, List.take_length] at cc
  have cc0 := cc 0
  have cc1 := cc 1
  have cc2 := cc 2
  unfold Holds at d2 d3 d4 d5 cc0 cc1 cc2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero] at cc0 cc1 cc2
  unfold sfpPrefix
  mstep copyWordCell_spec (src := C + 4) (dst := C + 15) d4
  mstep bumpCell_spec (dst := C + 16) (mult := 1) (a := Y) (b := bcnt d xs 0) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := C + 17) (mult := 1) (a := Y + 1 * bcnt d xs 0) (b := bcnt d xs 1)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := C + 18) (mult := 1)
    (a := Y + 1 * bcnt d xs 0 + 1 * bcnt d xs 1) (b := bcnt d xs 2) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := C + 5) (dst := C) (by cell_read)
  mlast copyWordCell_spec (src := C + 2) (dst := C + 1) (by cell_read)
  refine ⟨⟨le_rfl, by cell_read [Holds], by vr_val, by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], ?_, ?_, ?_⟩, by omega⟩
  · intro a
    rw [Nat.sub_self, bcnt_take_zero]
    rcases a with ⟨a, ha⟩
    interval_cases a <;> simp only [boff_mk0, boff_mk1, boff_mk2, boff_mk3] <;> vr_val
  · intro a j v h
    simp at h
  · repeat (refine FrameOn.update ?_ (by omega) (by simp only [sfpWrites]; omega))
    exact F₁.mono fun i hi => Or.inl hi

public theorem sfp_spec {w C X D Y : ℕ} {d : Fin n → Fin 4} {xs : List (Fin n)} {m : Mem w}
    (lay : SfpLayout w C X D Y xs.length n)
    (c2 : Holds m (C + 2) X) (c3 : Holds m (C + 3) D) (c4 : Holds m (C + 4) Y)
    (c5 : Holds m (C + 5) xs.length)
    (hX : PositionWords X (xs.map Fin.val) m) (hD : ∀ x : Fin n, Holds m (D + x) (d x)) :
    MemSpec (sfpProgram C) m fun k m' =>
      PositionWords Y ((stableFourPass d xs).map Fin.val) m' ∧
        FrameOn (sfpWrites C Y xs.length) m m' ∧ k ≤ 135 * xs.length + 78 := by
  have hC : C < 2 ^ w := by have := lay.cY; have := lay.yFit; omega
  unfold sfpProgram
  refine MemSpec.bind (sfpInit_spec (d := d) lay c2 c3 c4 c5) ?_
  rintro k₀ m₀ ⟨inv₀, hk₀⟩
  refine MemSpec.bind (MemSpec.countdown_const (c := 60) (SfpCntInv C X D Y d xs m) hC
    (fun i m' h => ⟨by have := h.1; have := lay.yFit; omega, h.2.1⟩)
    (fun i m' h => sfpCountBody_spec lay hX hD h) (N := xs.length) inv₀) ?_
  rintro k₁ m₁ ⟨inv₁, hk₁⟩
  refine MemSpec.bind (sfpPrefix_spec lay inv₁) ?_
  rintro k₂ m₂ ⟨inv₂, hk₂⟩
  refine MemSpec.mono (MemSpec.countdown_const (c := 67) (SfpScInv C X D Y d xs m) hC
    (fun i m' h => ⟨by have := h.1; have := lay.yFit; omega, h.2.1⟩)
    (fun i m' h => sfpScatterBody_spec lay hX hD h) (N := xs.length) inv₂) ?_
  rintro k₃ m₃ ⟨⟨-, -, -, -, -, -, -, -, cb, F₃⟩, hk₃⟩
  rw [Nat.sub_zero, List.take_length] at cb
  exact ⟨sfp_positionWords cb, F₃, by omega⟩

@[expose] public def StableFourPass33Spec (prog : ℕ → Stmt) (c : ℕ) : Prop :=
  ∀ {w n C X D Y : ℕ} (d : Fin n → Fin 4) (xs : List (Fin n)) (m : Mem w),
    xs.Nodup → xs.length = n → SfpLayout w C X D Y n n →
    Holds m (C + 2) X → Holds m (C + 3) D → Holds m (C + 4) Y → Holds m (C + 5) n →
    PositionWords X (xs.map Fin.val) m → (∀ x : Fin n, Holds m (D + x) (d x)) →
    MemSpec (prog C) m fun k m' =>
      PositionWords Y ((stableFourPass d xs).map Fin.val) m' ∧
      (stableFourPass d xs).Perm xs ∧ (stableFourPass d xs).Nodup ∧
      Same X (X + n) m m' ∧ Same D (D + n) m m' ∧
      FrameOn (sfpWrites C Y n) m m' ∧ k ≤ c * (n + 1)

public theorem stableFourPass33_spec : StableFourPass33Spec sfpProgram 135 := by
  intro w n C X D Y d xs m hnd hlen lay c2 c3 c4 c5 hX hD
  have lay' : SfpLayout w C X D Y xs.length n := by rw [hlen]; exact lay
  have c5' : Holds m (C + 5) xs.length := by rw [hlen]; exact c5
  refine MemSpec.mono (sfp_spec lay' c2 c3 c4 c5' hX hD) ?_
  rintro k m' ⟨hY, F, hk⟩
  rw [hlen] at F hk
  obtain ⟨cX, cD, cY, xFit, dFit, yFit, xy, dy⟩ := lay
  have hp := stableFourPass_perm d xs
  refine ⟨hY, hp, hp.nodup_iff.2 hnd, F.same fun i h1 h2 => ?_, F.same fun i h1 h2 => ?_, F,
    by omega⟩
  · simp only [sfpWrites]; omega
  · simp only [sfpWrites]; omega

end Ram

#print axioms stableFourPass_perm
#print axioms stableFourPass_pairwise
#print axioms lsdSort_perm
#print axioms lsdSort_pairwise
#print axioms lsdFrom_step
#print axioms lsdFrom_zero
#print axioms lsdSort_finRange
#print axioms lsdFrom_zero_finRange
#print axioms lsdFrom_zero_order33
#print axioms sfpCountBody_spec
#print axioms sfpScatterBody_spec
#print axioms sfp_spec
#print axioms stableFourPass33_spec

end BeyondImp033Lsd
