module

public import BeyondImp033LayoutAudit
public import Imp13OrderAudit
public import Round74ConvAudit

namespace BeyondImp033Ord

open BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout BeyondImp033Expect
  BeyondImp033Order

variable {n : ℕ}

public structure SymPar33 where
  nbrA : Bool
  loA : ℕ
  hiA : ℕ
  nbrB : Bool
  loB : ℕ
  hiB : ℕ
  gate : Bool

@[expose] public def symPar33 {σ : ℕ} : View33 σ → SymPar33
  | .initial => ⟨false, 0, σ, true, 0, 0, false⟩
  | .search t => ⟨false, t.val, t.val + 1, true, t.val, t.val + 1, false⟩
  | .cumulative t => ⟨true, 0, t.val + 1, true, 0, 0, false⟩
  | .auxiliary t => ⟨true, 0, t.val, true, t.val, t.val + 1, true⟩

@[expose] public def depth33 (ctx : Section74Context n) (j : ℕ) : ℕ := (ctx.radius j - 1).toNat

@[expose] public noncomputable def rowA33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ)
    (c : Fin n) : Fin n → Bool :=
  reportedRow ctx (symPar33 v).nbrA (symPar33 v).loA (symPar33 v).hiA (depth33 ctx j) c

@[expose] public noncomputable def rowB33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ)
    (c : Fin n) : Fin n → Bool :=
  reportedRow ctx (symPar33 v).nbrB (symPar33 v).loB (symPar33 v).hiB (depth33 ctx j) c

@[expose] public def symGate33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) (c : Fin n) :
    Prop :=
  (symPar33 v).gate = false ∨ ((∃ y, rowA33 ctx j v c y = true) ∧ (∃ y, rowB33 ctx j v c y = true))

public theorem reportedRow_family (ctx : Section74Context n) (j : ℕ) (f : RoundRowFamily)
    (c : Fin n) :
    reportedRow ctx (familyParams ctx.σ f).1 (familyParams ctx.σ f).2.1 (familyParams ctx.σ f).2.2
        (depth33 ctx j) c =
      fun v ↦ roundBallBit ctx.graph ctx.kind (ctx.radius j) f c v := by
  funext v
  have pos : 0 < ctx.radius j := by
    unfold Section74Context.radius Section74Context.r0
    omega
  have key : v ∈ roundBallRow ctx.graph ctx.kind (ctx.radius j) f c ↔
      seedDist ctx.graph (seedSet ctx.point ctx.kind (familyParams ctx.σ f).1
        (familyParams ctx.σ f).2.1 (familyParams ctx.σ f).2.2 c : Set (Fin n))
        (depth33 ctx j) v < n := by
    rw [roundBallRow_mem_iff_seedDist, seedSet_familyParams]
    simp [pos, depth33]
  rw [Bool.eq_iff_iff]
  simp only [reportedRow, roundBallBit, decide_eq_true_eq]
  exact key.symm

public theorem reportedRow_congr (ctx : Section74Context n) {nbr nbr' : Bool} {lo hi lo' hi' : ℕ}
    (k : ℕ) (c : Fin n)
    (h : seedSet ctx.point ctx.kind nbr lo hi c = seedSet ctx.point ctx.kind nbr' lo' hi' c) :
    reportedRow ctx nbr lo hi k c = reportedRow ctx nbr' lo' hi' k c := by
  funext v
  simp only [reportedRow, h]

public theorem reportedRow_empty (ctx : Section74Context n) (j : ℕ) (c y : Fin n) :
    reportedRow ctx true 0 0 (depth33 ctx j) c y = false := by
  have e := congrFun (reportedRow_family ctx j (.cumulative 0) c) y
  simp only [familyParams] at e
  rw [e]
  simp [roundBallBit]

public theorem reportedRow_search (ctx : Section74Context n) (j t : ℕ) (c y : Fin n) :
    reportedRow ctx false t (t + 1) (depth33 ctx j) c y =
      (decide (ctx.kind c + 1 = t + 1) &&
        roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull c y) := by
  by_cases hk : ctx.kind c = t
  · have hσ := ctx.cover c
    have e : seedSet ctx.point ctx.kind false t (t + 1) c =
        seedSet ctx.point ctx.kind false 0 ctx.σ c := by
      ext v
      have := mem_seedSet ctx.point ctx.kind false t (t + 1) c v
      have := mem_seedSet ctx.point ctx.kind false 0 ctx.σ c v
      simp only [Finset.mem_coe] at *
      constructor
      · intro h
        have h' := (by assumption : v ∈ seedSet ctx.point ctx.kind false t (t + 1) c ↔ _).1 h
        refine (by assumption : v ∈ seedSet ctx.point ctx.kind false 0 ctx.σ c ↔ _).2 ?_
        obtain ⟨⟨hv, -⟩, -⟩ := h'
        rcases hv with ⟨-, hf⟩ | rfl
        · exact absurd hf (by simp)
        · exact ⟨⟨Or.inr rfl, Nat.zero_le _⟩, hσ⟩
      · intro h
        have h' := (by assumption : v ∈ seedSet ctx.point ctx.kind false 0 ctx.σ c ↔ _).1 h
        refine (by assumption : v ∈ seedSet ctx.point ctx.kind false t (t + 1) c ↔ _).2 ?_
        obtain ⟨⟨hv, -⟩, -⟩ := h'
        rcases hv with ⟨-, hf⟩ | rfl
        · exact absurd hf (by simp)
        · exact ⟨⟨Or.inr rfl, by omega⟩, by omega⟩
    have r := congrFun (reportedRow_family ctx j .previousFull c) y
    simp only [familyParams] at r
    rw [reportedRow_congr ctx _ c e, r]
    simp [hk]
  · have e : seedSet ctx.point ctx.kind false t (t + 1) c =
        seedSet ctx.point ctx.kind true 0 0 c := by
      ext v
      have h1 := mem_seedSet ctx.point ctx.kind false t (t + 1) c v
      have h2 := mem_seedSet ctx.point ctx.kind true 0 0 c v
      simp only [Finset.mem_coe] at h1 h2
      rw [h1, h2]
      constructor
      · rintro ⟨⟨hv, h3⟩, h4⟩
        rcases hv with ⟨-, hf⟩ | rfl
        · exact absurd hf (by simp)
        · exact absurd (by omega : ctx.kind v = t) hk
      · rintro ⟨-, h4⟩
        omega
    rw [reportedRow_congr ctx _ c e, reportedRow_empty]
    simp [hk]

public theorem live_iff_exists_typedBall {V : Type*} (G : SimpleGraph V) (M : Set V) {r : ℤ}
    (hr : 0 < r) (s : V) :
    BeyondImp033D.Live G M s ↔ ∃ y, y ∈ signedTypedBall G M r s := by
  rw [BeyondImp033D.Live]
  simp only [BeyondAudit.signedTypedBall_eq_iUnion G M hr s, Set.mem_iUnion, Set.mem_inter_iff,
    Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, hw, hws⟩
    refine ⟨w, w, ⟨hw, hws⟩, ?_⟩
    simp [signedBall]
    omega
  · rintro ⟨y, w, ⟨hw, hws⟩, -⟩
    exact ⟨w, hw, hws⟩

open Classical in

public theorem pair33_eq_rows (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) (c x : Fin n) :
    pair33 ctx j v c x =
      if symGate33 ctx j v c then (rowA33 ctx j v c x, rowB33 ctx j v c x) else (false, false) := by
  have pos : 0 < ctx.radius j := by
    unfold Section74Context.radius Section74Context.r0
    omega
  cases v with
  | initial =>
    have e := congrFun (reportedRow_family ctx j .previousFull c) x
    simp only [familyParams] at e
    have hg : symGate33 ctx j .initial c := Or.inl rfl
    rw [if_pos hg]
    simp only [pair33, rowA33, rowB33, symPar33, e, reportedRow_empty]
  | search t =>
    have hg : symGate33 ctx j (.search t) c := Or.inl rfl
    have e := congrFun (reportedRow_family ctx j (.typed (t.val + 1)) c) x
    simp only [familyParams, Nat.add_sub_cancel] at e
    rw [if_pos hg]
    simp only [pair33, rowA33, rowB33, symPar33, e, reportedRow_search]
  | cumulative t =>
    have hg : symGate33 ctx j (.cumulative t) c := Or.inl rfl
    have e := congrFun (reportedRow_family ctx j (.cumulative (t.val + 1)) c) x
    simp only [familyParams] at e
    rw [if_pos hg]
    simp only [pair33, rowA33, rowB33, symPar33, e, reportedRow_empty]
  | auxiliary t =>
    have eA := reportedRow_family ctx j (.cumulative t.val) c
    have eB := reportedRow_family ctx j (.typed (t.val + 1)) c
    simp only [familyParams, Nat.add_sub_cancel] at eA eB
    have hA : rowA33 ctx j (.auxiliary t) c =
        fun y ↦ roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative t.val) c y := eA
    have hB : rowB33 ctx j (.auxiliary t) c =
        fun y ↦ roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) c y := eB
    have l1 := live_iff_exists_typedBall ctx.graph {w | ctx.kind w < t.val + 1 - 1} pos c
    have l2 := live_iff_exists_typedBall ctx.graph {w | ctx.kind w + 1 = t.val + 1} pos c
    have gate : symGate33 ctx j (.auxiliary t) c ↔
        BeyondImp033D.Live ctx.graph {w | ctx.kind w < t.val + 1 - 1} c ∧
          BeyondImp033D.Live ctx.graph {w | ctx.kind w + 1 = t.val + 1} c := by
      rw [l1, l2]
      have e1 : ∀ y, roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative t.val) c y =
          true ↔ y ∈ signedTypedBall ctx.graph {w | ctx.kind w < t.val + 1 - 1} (ctx.radius j) c :=
        fun y ↦ by unfold roundBallBit roundBallRow; exact decide_eq_true_iff
      have e2 : ∀ y, roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) c y =
          true ↔ y ∈ signedTypedBall ctx.graph {w | ctx.kind w + 1 = t.val + 1} (ctx.radius j) c :=
        fun y ↦ by unfold roundBallBit roundBallRow; exact decide_eq_true_iff
      simp only [symGate33, symPar33, hA, hB, Bool.true_eq_false, false_or, e1, e2]
    simp only [pair33, pairSymbol, BeyondImp033S4.auxWord]
    by_cases hg : symGate33 ctx j (.auxiliary t) c
    · rw [if_pos hg, if_pos (gate.1 hg), hA, hB]
      simp only [roundBallBit, roundBallRow, Nat.add_sub_cancel]
      congr 1
    · rw [if_neg hg, if_neg (fun h ↦ hg (gate.2 h))]

open Classical in

public theorem symbol33_val_eq (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ)
    (c x : Fin n) :
    (symbol33 ctx j v c x : ℕ) =
      if symGate33 ctx j v c then 2 * (rowA33 ctx j v c x).toNat + (rowB33 ctx j v c x).toNat
      else 0 := by
  rw [symbol33, pair33_eq_rows]
  split_ifs <;> simp [sym4]

public theorem gate_iff {A B : Fin n → Bool} {g0 : Bool} {cA cB : ℕ}
    (hA : cA = 0 ↔ g0 = true ∧ ∀ y, A y = false) (hB : cB = 0 ↔ g0 = true ∧ ∀ y, B y = false) :
    (cA ≠ 0 ∧ cB ≠ 0) ↔ (g0 = false ∨ ((∃ y, A y = true) ∧ (∃ y, B y = true))) := by
  rw [ne_eq, ne_eq, hA, hB]
  cases g0 <;> simp

section Scan

variable {w : ℕ}

public theorem ord_iteWord {slot k : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (cell : Holds m slot k) (kLt : k < 2 ^ w) (fits : slot < 2 ^ w)
    (hx : k = 0 → MemSpec x m (fun c m' ↦ Q (c + 4) m'))
    (hy : k ≠ 0 → MemSpec y m (fun c m' ↦ Q (c + 3) m')) : MemSpec (iteCell slot x y) m Q := by
  by_cases h : k = 0
  · subst h
    exact MemSpec.iteCell_zero cell (hx rfl) fits
  · exact MemSpec.iteCell_nonzero cell (ofNat_word_ne_zero (Nat.pos_of_ne_zero h) kLt) (hy h) fits

@[expose] public def symCountBody : Stmt :=
  .seq (derefWordCell 101 0 105)
  (.seq (derefWordCell 102 0 106)
  (.seq (bumpCell 103 103 105 1)
  (.seq (bumpCell 104 104 106 1)
  (.seq (addConstCell 101 101 1)
  (.seq (addConstCell 102 102 1) (subConstCell 100 100 1))))))

@[expose] public def symCount : Stmt :=
  .seq (derefWordCell 147 6 103)
  (.seq (derefWordCell 147 6 104)
  (.seq (derefWordCell 147 13 100)
  (.seq (derefWordCell 147 8 101)
  (.seq (derefWordCell 147 9 102) (whileCell 100 symCountBody)))))

@[expose] public def CntInv33 {n : ℕ} (PA PB : ℕ) (A B : Fin n → Bool) (g0 : Bool) (m₀ : Mem w)
    (i : ℕ) (m : Mem w) : Prop :=
  i ≤ n ∧ Holds m 100 i ∧ Holds m 101 (PA + (n - i)) ∧ Holds m 102 (PB + (n - i)) ∧
    (∃ cA, Holds m 103 cA ∧ cA ≤ n - i + 1 ∧
      (cA = 0 ↔ g0 = true ∧ ∀ y : Fin n, y.val < n - i → A y = false)) ∧
    (∃ cB, Holds m 104 cB ∧ cB ≤ n - i + 1 ∧
      (cB = 0 ↔ g0 = true ∧ ∀ y : Fin n, y.val < n - i → B y = false)) ∧
    FrameOn (fun a ↦ 100 ≤ a ∧ a < 110) m₀ m

public theorem cnt33_step {n : ℕ} {f : Fin n → Bool} {g0 : Bool} {p : ℕ} (hp : p < n)
    {c : ℕ} (hc : c = 0 ↔ g0 = true ∧ ∀ y : Fin n, y.val < p → f y = false) :
    c + 1 * (f ⟨p, hp⟩).toNat = 0 ↔ g0 = true ∧ ∀ y : Fin n, y.val < p + 1 → f y = false := by
  constructor
  · intro h
    have h1 : c = 0 := by omega
    have h2 : (f ⟨p, hp⟩).toNat = 0 := by omega
    obtain ⟨g, hy⟩ := hc.1 h1
    refine ⟨g, fun y hy' ↦ ?_⟩
    rcases Nat.lt_or_ge y.val p with lt | ge
    · exact hy y lt
    · have : y = ⟨p, hp⟩ := Fin.ext (by simp; omega)
      subst this
      simpa using h2
  · rintro ⟨g, hy⟩
    have h1 : c = 0 := hc.2 ⟨g, fun y h ↦ hy y (by omega)⟩
    have h2 : f ⟨p, hp⟩ = false := hy _ (by simp)
    simp [h1, h2]

set_option maxHeartbeats 1000000 in
public theorem symCountBody_spec {n PA PB : ℕ} {A B : Fin n → Bool} {g0 : Bool} {m₀ m : Mem w}
    {i : ℕ} (hw : 256 ≤ 2 ^ w) (lA : 110 ≤ PA) (lB : 110 ≤ PB) (fA : PA + n < 2 ^ w)
    (fB : PB + n < 2 ^ w) (hA : ∀ x : Fin n, Holds m₀ (PA + x) (A x).toNat)
    (hB : ∀ x : Fin n, Holds m₀ (PB + x) (B x).toNat)
    (inv : CntInv33 PA PB A B g0 m₀ (i + 1) m) :
    MemSpec symCountBody m fun k m' ↦ CntInv33 PA PB A B g0 m₀ i m' ∧ k ≤ 48 := by
  obtain ⟨hi, c0, c1, c2, ⟨cA, hcA, cAle, cAiff⟩, ⟨cB, hcB, cBle, cBiff⟩, F⟩ := inv
  have hp : n - (i + 1) < n := by omega
  have e : n - i = n - (i + 1) + 1 := by omega
  generalize n - (i + 1) = p at *
  unfold CntInv33
  rw [e]
  have rA : Holds m (PA + p + 0) (A ⟨p, hp⟩).toNat := by
    rw [Nat.add_zero]
    exact go31_holds_frame (hA ⟨p, hp⟩) F (by show PA + p < 2 ^ w; omega)
      (by show ¬ (100 ≤ PA + p ∧ PA + p < 110); omega)
  have rB : Holds m (PB + p + 0) (B ⟨p, hp⟩).toNat := by
    rw [Nat.add_zero]
    exact go31_holds_frame (hB ⟨p, hp⟩) F (by show PB + p < 2 ^ w; omega)
      (by show ¬ (100 ≤ PB + p ∧ PB + p < 110); omega)
  have tA : (A ⟨p, hp⟩).toNat ≤ 1 := Bool.toNat_le _
  have tB : (B ⟨p, hp⟩).toNat ≤ 1 := Bool.toNat_le _
  unfold symCountBody
  mstep derefWordCell_spec (p := PA + p) (off := 0) (dst := 105) c1 rA
  mstep derefWordCell_spec (p := PB + p) (off := 0) (dst := 106) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 103) (mult := 1) (a := cA) (b := (A ⟨p, hp⟩).toNat) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 104) (mult := 1) (a := cB) (b := (B ⟨p, hp⟩).toNat) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (dst := 101) (k := 1) (a := PA + p) (by cell_read)
  mstep addConstCell_spec (dst := 102) (k := 1) (a := PB + p) (by cell_read)
  mlast subConstCell_spec (dst := 100) (k := 1) (a := i + 1) (by cell_read)
  refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ⟨_, by cell_read [Holds], by omega,
    cnt33_step hp cAiff⟩, ⟨_, by cell_read [Holds], by omega, cnt33_step hp cBiff⟩, by vr_frame⟩,
    by omega⟩

set_option maxHeartbeats 1000000 in

public theorem symCount_spec {n Pb PA PB : ℕ} {A B : Fin n → Bool} {g0 : Bool} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (lA : 110 ≤ PA) (lB : 110 ≤ PB) (lP : 256 ≤ Pb) (fA : PA + n < 2 ^ w)
    (fB : PB + n < 2 ^ w) (fP : Pb + 14 < 2 ^ w)
    (c147 : Holds m 147 Pb) (p6 : Holds m (Pb + 6) (if g0 then 0 else 1)) (p8 : Holds m (Pb + 8) PA)
    (p9 : Holds m (Pb + 9) PB) (p13 : Holds m (Pb + 13) n)
    (hA : ∀ x : Fin n, Holds m (PA + x) (A x).toNat)
    (hB : ∀ x : Fin n, Holds m (PB + x) (B x).toNat) :
    MemSpec symCount m fun k m' ↦
      (∃ cA, Holds m' 103 cA ∧ cA ≤ n + 1 ∧ (cA = 0 ↔ g0 = true ∧ ∀ y, A y = false)) ∧
      (∃ cB, Holds m' 104 cB ∧ cB ≤ n + 1 ∧ (cB = 0 ↔ g0 = true ∧ ∀ y, B y = false)) ∧
      FrameOn (fun a ↦ 100 ≤ a ∧ a < 110) m m' ∧ k ≤ 52 * n + 38 := by
  have hc0 : (if g0 then 0 else 1) ≤ 1 := by split <;> omega
  unfold symCount
  mstep derefWordCell_spec (p := Pb) (off := 6) (dst := 103) c147 p6
  mstep derefWordCell_spec (p := Pb) (off := 6) (dst := 104) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 13) (dst := 100) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 8) (dst := 101) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 9) (dst := 102) (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 48) (CntInv33 PA PB A B g0 m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ symCountBody_spec hw lA lB fA fB hA hB h) (N := n) ?_) ?_
  · unfold CntInv33
    simp only [Nat.sub_self, Nat.add_zero]
    refine ⟨le_rfl, by vr_read, by vr_read, by vr_read,
      ⟨_, by vr_read, by omega, ?_⟩, ⟨_, by vr_read, by omega, ?_⟩, by vr_frame⟩
    · cases g0 <;> simp
    · cases g0 <;> simp
  · rintro k m' ⟨⟨-, -, -, -, ⟨cA, h3, l3, i3⟩, ⟨cB, h4, l4, i4⟩, F⟩, hk⟩
    simp only [Nat.sub_zero] at l3 l4 i3 i4
    refine ⟨⟨cA, h3, l3, ?_⟩, ⟨cB, h4, l4, ?_⟩, F, by omega⟩
    · rw [i3]; simp
    · rw [i4]; simp

@[expose] public def symGateProg : Stmt :=
  iteCell 103 (storeConstCell 0 107) (iteCell 104 (storeConstCell 0 107) (storeConstCell 1 107))

public theorem symGateProg_spec {cA cB : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w)
    (h3 : Holds m 103 cA) (h4 : Holds m 104 cB) (f3 : cA < 2 ^ w) (f4 : cB < 2 ^ w) :
    MemSpec symGateProg m fun k m' ↦
      Holds m' 107 (if cA ≠ 0 ∧ cB ≠ 0 then 1 else 0) ∧ FrameOn (fun a ↦ a = 107) m m' ∧
        k ≤ 10 := by
  unfold symGateProg
  refine ord_iteWord h3 f3 (by omega) (fun hA ↦ ?_) (fun hA ↦ ?_)
  · mlast storeConstCell_spec (k := 0) (dst := 107)
    refine ⟨?_, by vr_frame, by omega⟩
    rw [if_neg (by omega)]
    vr_read
  · refine ord_iteWord h4 f4 (by omega) (fun hB ↦ ?_) (fun hB ↦ ?_)
    · mlast storeConstCell_spec (k := 0) (dst := 107)
      refine ⟨?_, by vr_frame, by omega⟩
      rw [if_neg (by omega)]
      vr_read
    · mlast storeConstCell_spec (k := 1) (dst := 107)
      refine ⟨?_, by vr_frame, by omega⟩
      rw [if_pos ⟨hA, hB⟩]
      vr_read

@[expose] public def digitVal (G : Prop) [Decidable G] (a b : Bool) : ℕ :=
  if G then 2 * a.toNat + b.toNat else 0

@[expose] public def symDigitBody : Stmt :=
  .seq (iteCell 107 (storeConstCell 0 109)
      (.seq (derefWordCell 101 0 105) (.seq (derefWordCell 102 0 106) (bumpCell 109 106 105 2))))
  (.seq (storeWordDeref 109 108 0)
  (.seq (addConstCell 101 101 1)
  (.seq (addConstCell 102 102 1)
  (.seq (addConstCell 108 108 1) (subConstCell 100 100 1)))))

@[expose] public def symDigits : Stmt :=
  .seq (derefWordCell 147 13 100)
  (.seq (derefWordCell 147 8 101)
  (.seq (derefWordCell 147 9 102)
  (.seq (derefWordCell 147 10 108) (whileCell 100 symDigitBody))))

@[expose] public def DigInv33 {n : ℕ} (PA PB PD : ℕ) (A B : Fin n → Bool) (G : Prop) [Decidable G]
    (m₀ : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ n ∧ Holds m 100 i ∧ Holds m 101 (PA + (n - i)) ∧ Holds m 102 (PB + (n - i)) ∧
    Holds m 108 (PD + (n - i)) ∧ Holds m 107 (if G then 1 else 0) ∧
    (∀ y : Fin n, y.val < n - i → Holds m (PD + y) (digitVal G (A y) (B y))) ∧
    FrameOn (fun a ↦ (100 ≤ a ∧ a < 110) ∨ (PD ≤ a ∧ a < PD + n)) m₀ m

set_option maxHeartbeats 2000000 in
public theorem symDigitBody_spec {n PA PB PD : ℕ} {A B : Fin n → Bool} {G : Prop} [Decidable G]
    {m₀ m : Mem w} {i : ℕ} (hw : 256 ≤ 2 ^ w) (lA : 110 ≤ PA) (lB : 110 ≤ PB) (lD : 110 ≤ PD)
    (fA : PA + n < 2 ^ w) (fB : PB + n < 2 ^ w) (fD : PD + n < 2 ^ w)
    (dA : PD + n ≤ PA ∨ PA + n ≤ PD) (dB : PD + n ≤ PB ∨ PB + n ≤ PD)
    (hA : ∀ x : Fin n, Holds m₀ (PA + x) (A x).toNat)
    (hB : ∀ x : Fin n, Holds m₀ (PB + x) (B x).toNat)
    (inv : DigInv33 PA PB PD A B G m₀ (i + 1) m) :
    MemSpec symDigitBody m fun k m' ↦ DigInv33 PA PB PD A B G m₀ i m' ∧ k ≤ 57 := by
  obtain ⟨hi, c0, c1, c2, c8, c7, done, F⟩ := inv
  have hp : n - (i + 1) < n := by omega
  have e : n - i = n - (i + 1) + 1 := by omega
  generalize n - (i + 1) = p at *
  unfold DigInv33
  rw [e]
  have rA : Holds m (PA + p + 0) (A ⟨p, hp⟩).toNat := by
    rw [Nat.add_zero]
    exact go31_holds_frame (hA ⟨p, hp⟩) F (by show PA + p < 2 ^ w; omega)
      (by show ¬ ((100 ≤ PA + p ∧ PA + p < 110) ∨ (PD ≤ PA + p ∧ PA + p < PD + n)); omega)
  have rB : Holds m (PB + p + 0) (B ⟨p, hp⟩).toNat := by
    rw [Nat.add_zero]
    exact go31_holds_frame (hB ⟨p, hp⟩) F (by show PB + p < 2 ^ w; omega)
      (by show ¬ ((100 ≤ PB + p ∧ PB + p < 110) ∨ (PD ≤ PB + p ∧ PB + p < PD + n)); omega)
  have tA : (A ⟨p, hp⟩).toNat ≤ 1 := Bool.toNat_le _
  have tB : (B ⟨p, hp⟩).toNat ≤ 1 := Bool.toNat_le _
  have dv : digitVal G (A ⟨p, hp⟩) (B ⟨p, hp⟩) ≤ 3 := by
    unfold digitVal; split <;> omega

  have hite : MemSpec (iteCell 107 (storeConstCell 0 109)
      (.seq (derefWordCell 101 0 105) (.seq (derefWordCell 102 0 106) (bumpCell 109 106 105 2)))) m
      fun k m' ↦ Holds m' 109 (digitVal G (A ⟨p, hp⟩) (B ⟨p, hp⟩)) ∧
        FrameOn (fun a ↦ a = 105 ∨ a = 106 ∨ a = 109) m m' ∧ k ≤ 26 := by
    refine ord_iteWord c7 (by split <;> omega) (by omega) (fun h0 ↦ ?_) (fun h1 ↦ ?_)
    · have hG : ¬ G := fun g ↦ by simp [g] at h0
      mlast storeConstCell_spec (k := 0) (dst := 109)
      refine ⟨?_, by vr_frame, by omega⟩
      unfold digitVal
      rw [if_neg hG]
      vr_read
    · have hG : G := by by_contra g; simp [g] at h1
      mstep derefWordCell_spec (p := PA + p) (off := 0) (dst := 105) c1 rA
      mstep derefWordCell_spec (p := PB + p) (off := 0) (dst := 106) (by cell_read) (by cell_read)
      mlast bumpCell_spec (dst := 109) (mult := 2) (a := (B ⟨p, hp⟩).toNat)
        (b := (A ⟨p, hp⟩).toNat) (by cell_read) (by cell_read)
      refine ⟨?_, by vr_frame, by omega⟩
      unfold digitVal
      rw [if_pos hG]
      simp (disch := omega) only [Holds, cellUpdate_same]
      exact holds_word_congr (by omega)
  unfold symDigitBody
  refine MemSpec.bind hite ?_
  rintro k₁ m₁ ⟨d9, f1, hk1⟩
  have r1 : ∀ a v, Holds m a v → a < 2 ^ w → a ≠ 105 → a ≠ 106 → a ≠ 109 → Holds m₁ a v :=
    fun a v h fa n5 n6 n9 ↦ go31_holds_frame h f1 fa (by omega)
  have e0 := r1 _ _ c0 (by omega) (by omega) (by omega) (by omega)
  have e1 := r1 _ _ c1 (by omega) (by omega) (by omega) (by omega)
  have e2 := r1 _ _ c2 (by omega) (by omega) (by omega) (by omega)
  have e8 := r1 _ _ c8 (by omega) (by omega) (by omega) (by omega)
  mstep storeWordDeref_spec (src := 109) (ptrSlot := 108) (off := 0) (p := PD + p) d9 e8
  mstep addConstCell_spec (dst := 101) (k := 1) (a := PA + p) (by cell_read)
  mstep addConstCell_spec (dst := 102) (k := 1) (a := PB + p) (by cell_read)
  mstep addConstCell_spec (dst := 108) (k := 1) (a := PD + p) (by cell_read)
  mlast subConstCell_spec (dst := 100) (k := 1) (a := i + 1) (by cell_read)
  refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, ?_, fun y hy ↦ ?_, ?_⟩, by omega⟩
  · simp (disch := omega) only [Holds, cellUpdate_other]
    exact r1 _ _ c7 (by omega) (by omega) (by omega) (by omega)
  · have hyl := y.isLt
    by_cases hyp : y.val = p
    · have : y = ⟨p, hp⟩ := Fin.ext hyp
      subst this
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
    · simp (disch := omega) only [Holds, cellUpdate_other, Nat.add_zero]
      exact r1 _ _ (done y (by omega)) (by omega) (by omega) (by omega) (by omega)
  · have f1' : FrameOn (fun a ↦ (100 ≤ a ∧ a < 110) ∨ (PD ≤ a ∧ a < PD + n)) m m₁ :=
      f1.mono fun a h ↦ by omega
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.update ?_ (by omega) (by omega)
    exact F.trans f1'

set_option maxHeartbeats 1000000 in

public theorem symDigits_spec {n Pb PA PB PD : ℕ} {A B : Fin n → Bool} {G : Prop} [Decidable G]
    {m : Mem w} (hw : 256 ≤ 2 ^ w) (lA : 110 ≤ PA) (lB : 110 ≤ PB) (lD : 110 ≤ PD)
    (lP : 256 ≤ Pb) (fA : PA + n < 2 ^ w) (fB : PB + n < 2 ^ w) (fD : PD + n < 2 ^ w)
    (fP : Pb + 14 < 2 ^ w) (dA : PD + n ≤ PA ∨ PA + n ≤ PD) (dB : PD + n ≤ PB ∨ PB + n ≤ PD)
    (c147 : Holds m 147 Pb) (c107 : Holds m 107 (if G then 1 else 0)) (p8 : Holds m (Pb + 8) PA)
    (p9 : Holds m (Pb + 9) PB) (p10 : Holds m (Pb + 10) PD) (p13 : Holds m (Pb + 13) n)
    (hA : ∀ x : Fin n, Holds m (PA + x) (A x).toNat)
    (hB : ∀ x : Fin n, Holds m (PB + x) (B x).toNat) :
    MemSpec symDigits m fun k m' ↦
      (∀ x : Fin n, Holds m' (PD + x) (digitVal G (A x) (B x))) ∧
      FrameOn (fun a ↦ (100 ≤ a ∧ a < 110) ∨ (PD ≤ a ∧ a < PD + n)) m m' ∧
      k ≤ 61 * n + 31 := by
  unfold symDigits
  mstep derefWordCell_spec (p := Pb) (off := 13) (dst := 100) c147 p13
  mstep derefWordCell_spec (p := Pb) (off := 8) (dst := 101) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 9) (dst := 102) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 10) (dst := 108) (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 57) (DigInv33 PA PB PD A B G m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ symDigitBody_spec hw lA lB lD fA fB fD dA dB hA hB h) (N := n) ?_) ?_
  · unfold DigInv33
    simp only [Nat.sub_self, Nat.add_zero]
    refine ⟨le_rfl, by vr_read, by vr_read, by vr_read, by vr_read, ?_, fun y hy ↦ by omega,
      by vr_frame⟩
    simp (disch := omega) only [Holds, cellUpdate_other]
    exact c107
  · rintro k m' ⟨⟨-, -, -, -, -, -, done, F⟩, hk⟩
    exact ⟨fun x ↦ done x (by have := x.isLt; omega), F, by omega⟩

@[expose] public def symScan : Stmt := .seq symCount (.seq symGateProg symDigits)

open Classical in
set_option maxHeartbeats 1000000 in

public theorem symScan_spec {n Pb PA PB PD : ℕ} {A B : Fin n → Bool} {g0 : Bool} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (lA : 110 ≤ PA) (lB : 110 ≤ PB) (lD : 110 ≤ PD) (lP : 256 ≤ Pb)
    (fA : PA + n < 2 ^ w) (fB : PB + n < 2 ^ w) (fD : PD + n < 2 ^ w) (fP : Pb + 14 < 2 ^ w)
    (dA : PD + n ≤ PA ∨ PA + n ≤ PD) (dB : PD + n ≤ PB ∨ PB + n ≤ PD)
    (c147 : Holds m 147 Pb) (p6 : Holds m (Pb + 6) (if g0 then 0 else 1))
    (p8 : Holds m (Pb + 8) PA) (p9 : Holds m (Pb + 9) PB) (p10 : Holds m (Pb + 10) PD)
    (p13 : Holds m (Pb + 13) n)
    (hA : ∀ x : Fin n, Holds m (PA + x) (A x).toNat)
    (hB : ∀ x : Fin n, Holds m (PB + x) (B x).toNat) :
    MemSpec symScan m fun k m' ↦
      (∀ x : Fin n, Holds m' (PD + x)
        (if g0 = false ∨ ((∃ y, A y = true) ∧ (∃ y, B y = true)) then 2 * (A x).toNat + (B x).toNat
          else 0)) ∧
      FrameOn (fun a ↦ (100 ≤ a ∧ a < 110) ∨ (PD ≤ a ∧ a < PD + n)) m m' ∧ k ≤ 113 * n + 79 := by
  unfold symScan
  refine MemSpec.bind (symCount_spec hw lA lB lP fA fB fP c147 p6 p8 p9 p13 hA hB) ?_
  rintro k₁ m₁ ⟨⟨cA, h3, l3, i3⟩, ⟨cB, h4, l4, i4⟩, f1, hk1⟩
  have r1 : ∀ a v, Holds m a v → a < 2 ^ w → (a < 100 ∨ 110 ≤ a) → Holds m₁ a v :=
    fun a v h fa ha ↦ go31_holds_frame h f1 fa (by omega)
  refine MemSpec.bind (symGateProg_spec hw h3 h4 (by omega) (by omega)) ?_
  rintro k₂ m₂ ⟨h7, f2, hk2⟩
  have r2 : ∀ a v, Holds m a v → a < 2 ^ w → (a < 100 ∨ 110 ≤ a) → Holds m₂ a v :=
    fun a v h fa ha ↦ go31_holds_frame (r1 a v h fa ha) f2 fa (by omega)
  have hA2 : ∀ x : Fin n, Holds m₂ (PA + x) (A x).toNat := fun x ↦
    r2 _ _ (hA x) (by have := x.isLt; omega) (by omega)
  have hB2 : ∀ x : Fin n, Holds m₂ (PB + x) (B x).toNat := fun x ↦
    r2 _ _ (hB x) (by have := x.isLt; omega) (by omega)
  refine MemSpec.mono (symDigits_spec (G := cA ≠ 0 ∧ cB ≠ 0) hw lA lB lD lP fA fB fD fP dA dB
    (r2 _ _ c147 (by omega) (by omega)) h7 (r2 _ _ p8 (by omega) (by omega))
    (r2 _ _ p9 (by omega) (by omega)) (r2 _ _ p10 (by omega) (by omega))
    (r2 _ _ p13 (by omega) (by omega)) hA2 hB2) ?_
  rintro k₃ m₃ ⟨dig, f3, hk3⟩
  have gi := gate_iff (A := A) (B := B) i3 i4
  refine ⟨fun x ↦ ?_, ?_, by omega⟩
  · refine (dig x).trans (holds_word_congr ?_)
    unfold digitVal
    exact if_congr gi rfl rfl
  · have f1' : FrameOn (fun a ↦ (100 ≤ a ∧ a < 110) ∨ (PD ≤ a ∧ a < PD + n)) m m₁ :=
      f1.mono fun a h ↦ Or.inl h
    have f2' : FrameOn (fun a ↦ (100 ≤ a ∧ a < 110) ∨ (PD ≤ a ∧ a < PD + n)) m₁ m₂ :=
      f2.mono fun a h ↦ Or.inl (by omega)
    exact (f1'.trans f2').trans f3

end Scan

section Sym

variable {w : ℕ}

@[expose] public def symSetA : Stmt :=
  .seq (derefWordCell 147 11 100)
  (.seq (bumpCell 101 100 148 1)
  (.seq (derefWordCell 101 0 102)
  (.seq (derefWordCell 147 12 103)
  (.seq (bumpCell 136 103 102 2)
  (.seq (derefWordCell 147 8 129)
  (.seq (derefWordCell 147 7 130)
  (.seq (derefWordCell 147 0 131)
  (.seq (derefWordCell 147 1 132)
  (.seq (derefWordCell 147 2 133) (storeConstCell 0 137))))))))))

@[expose] public def symSetB : Stmt :=
  .seq (derefWordCell 147 9 129)
  (.seq (derefWordCell 147 3 131)
  (.seq (derefWordCell 147 4 132) (derefWordCell 147 5 133)))

set_option maxHeartbeats 1000000 in
public theorem symSetA_spec {Pb DR IN PA k s us lo hi : ℕ} {nbr : BitVec w} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (lP : 256 ≤ Pb) (fP : Pb + 14 < 2 ^ w) (lD : 256 ≤ DR)
    (fD : DR + s < 2 ^ w)
    (c147 : Holds m 147 Pb) (c148 : Holds m 148 s)
    (q0 : m (BitVec.ofNat w (Pb + 0)) = some (.word nbr)) (q1 : Holds m (Pb + 1) lo)
    (q2 : Holds m (Pb + 2) hi) (q7 : Holds m (Pb + 7) k) (q8 : Holds m (Pb + 8) PA)
    (q11 : Holds m (Pb + 11) DR) (q12 : Holds m (Pb + 12) IN) (du : Holds m (DR + s) us) :
    MemSpec symSetA m fun c m' ↦
      Holds m' 129 PA ∧ Holds m' 130 k ∧ m' (BitVec.ofNat w 131) = some (.word nbr) ∧
      Holds m' 132 lo ∧ Holds m' 133 hi ∧ Holds m' 136 (IN + 2 * us) ∧ Holds m' 137 0 ∧
      FrameOn (fun a ↦ 100 ≤ a ∧ a < 147) m m' ∧ c ≤ 76 := by
  unfold symSetA
  mstep derefWordCell_spec (p := Pb) (off := 11) (dst := 100) c147 q11
  mstep bumpCell_spec (dst := 101) (mult := 1) (a := DR) (b := s) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := DR + 1 * s) (off := 0) (dst := 102)
    (v := BitVec.ofNat w us) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 12) (dst := 103) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 136) (mult := 2) (a := IN) (b := us) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 8) (dst := 129) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 7) (dst := 130) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 0) (dst := 131) (v := nbr) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 1) (dst := 132) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 2) (dst := 133) (by cell_read) (by cell_read)
  mlast storeConstCell_spec (k := 0) (dst := 137)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read,
    by vr_frame, by omega⟩

set_option maxHeartbeats 1000000 in
public theorem symSetB_spec {Pb PB lo hi : ℕ} {nbr : BitVec w} {m : Mem w}
    (hw : 256 ≤ 2 ^ w) (lP : 256 ≤ Pb) (fP : Pb + 14 < 2 ^ w) (c147 : Holds m 147 Pb)
    (q3 : m (BitVec.ofNat w (Pb + 3)) = some (.word nbr)) (q4 : Holds m (Pb + 4) lo)
    (q5 : Holds m (Pb + 5) hi) (q9 : Holds m (Pb + 9) PB) :
    MemSpec symSetB m fun c m' ↦
      Holds m' 129 PB ∧ m' (BitVec.ofNat w 131) = some (.word nbr) ∧
      Holds m' 132 lo ∧ Holds m' 133 hi ∧
      FrameOn (fun a ↦ a = 129 ∨ (131 ≤ a ∧ a < 134)) m m' ∧ c ≤ 28 := by
  unfold symSetB
  mstep derefWordCell_spec (p := Pb) (off := 9) (dst := 129) c147 q9
  mstep derefWordCell_spec (p := Pb) (off := 3) (dst := 131) (v := nbr) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 4) (dst := 132) (by cell_read) (by cell_read)
  mlast derefWordCell_spec (p := Pb) (off := 5) (dst := 133) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

public theorem ord33_facts (n : ℕ) :
    regionBase n .bfsWork = 4 * seg n ∧ regionBase n .labels = 5 * seg n ∧
    lay33BitA n = 6 * seg n ∧ lay33BitB n = 6 * seg n + n ∧ lay33Digit n = 28 * seg n + 2 * n ∧
    lay33OrdCtl n = 28 * seg n + 3 * n ∧ lay33X n = 28 * seg n ∧ lay33Y n = 28 * seg n + n ∧
    lay33Draws n = 27 * seg n ∧ segBase n 27 = 27 * seg n ∧ segBase n 28 = 28 * seg n ∧
    segBase n 29 = 29 * seg n ∧ lay33Route n = 28 * seg n + 3 * n + 64 ∧
    512 * n + 1024 ≤ seg n ∧ 37 * seg n < 2 ^ wordWidth 96 n ∧ regionBase n .input = seg n ∧
    lay31Ord n = 29 * seg n := by
  have F := lay33_facts n
  obtain ⟨-, -, -, -, bL⟩ := static74_bases n
  obtain ⟨bI, -⟩ := static74_bases n
  refine ⟨?_, bL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bI, ?_⟩ <;> omega

public theorem holds_of_posWords {P n : ℕ} {g : Fin n → ℕ} {m : Mem w}
    (h : PositionWords P ((List.finRange n).map g) m) (x : Fin n) : Holds m (P + x) (g x) := by
  have := h x.val (by simp)
  simpa using this

@[expose] public def SymCells33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) (s : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m 147 (lay33OrdCtl n) ∧ Holds m 148 s ∧
    m (BitVec.ofNat _ (lay33OrdCtl n + 0)) = some (.word (bitWord _ (symPar33 v).nbrA)) ∧
    Holds m (lay33OrdCtl n + 1) (symPar33 v).loA ∧ Holds m (lay33OrdCtl n + 2) (symPar33 v).hiA ∧
    m (BitVec.ofNat _ (lay33OrdCtl n + 3)) = some (.word (bitWord _ (symPar33 v).nbrB)) ∧
    Holds m (lay33OrdCtl n + 4) (symPar33 v).loB ∧ Holds m (lay33OrdCtl n + 5) (symPar33 v).hiB ∧
    Holds m (lay33OrdCtl n + 6) (if (symPar33 v).gate then 0 else 1) ∧
    Holds m (lay33OrdCtl n + 7) (depth33 ctx j) ∧
    Holds m (lay33OrdCtl n + 8) (lay33BitA n) ∧ Holds m (lay33OrdCtl n + 9) (lay33BitB n) ∧
    Holds m (lay33OrdCtl n + 10) (lay33Digit n) ∧ Holds m (lay33OrdCtl n + 11) (lay33Draws n) ∧
    Holds m (lay33OrdCtl n + 12) (regionBase n .input + 1) ∧ Holds m (lay33OrdCtl n + 13) n

public theorem SymCells33.of_frame {ctx : Section74Context n} {j : ℕ} {v : View33 ctx.σ} {s : ℕ}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SymCells33 ctx j v s m) (f : FrameOn W m m')
    (hW : ∀ a, (a = 147 ∨ a = 148 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) → ¬ W a) :
    SymCells33 ctx j v s m' := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, -, -, -, -, -, hseg, hw37, -⟩ := ord33_facts n
  obtain ⟨c147, c148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := h
  have R : ∀ a v, Holds m a v → (a = 147 ∨ a = 148 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) →
      Holds m' a v := fun a v h ha ↦ go31_holds_frame h f (by omega) (hW a ha)
  refine ⟨R _ _ c147 (by omega), R _ _ c148 (by omega),
    (f.read (by omega) (hW _ (by omega))).trans q0, R _ _ q1 (by omega), R _ _ q2 (by omega),
    (f.read (by omega) (hW _ (by omega))).trans q3, R _ _ q4 (by omega), R _ _ q5 (by omega),
    R _ _ q6 (by omega), R _ _ q7 (by omega), R _ _ q8 (by omega), R _ _ q9 (by omega),
    R _ _ q10 (by omega), R _ _ q11 (by omega), R _ _ q12 (by omega), R _ _ q13 (by omega)⟩

@[expose] public def sym33Program (bfs : Stmt) : Stmt :=
  .seq symSetA (.seq (rowReport bfs 128) (.seq symSetB (.seq (rowReport bfs 128) symScan)))

@[expose] public def sym33W (n a : ℕ) : Prop :=
  a < 147 ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (lay33BitA n ≤ a ∧ a < lay33BitA n + 2 * n) ∨ (lay33Digit n ≤ a ∧ a < lay33Digit n + n)

public theorem sym33W_sub (n a : ℕ) (h : sym33W n a) : symbol33Writes n a := by
  unfold sym33W at h
  unfold symbol33Writes ctl33Sfp cstackBase
  omega

@[expose] public def symCost33 (T : ℕ → ℕ) (n : ℕ) : ℕ := 2 * rowSteps T 153 n + 230 * (n + 1)

public theorem symPar33_le {σ : ℕ} (hσ : σ = 36) (v : View33 σ) :
    (symPar33 v).loA ≤ 37 ∧ (symPar33 v).hiA ≤ 37 ∧ (symPar33 v).loB ≤ 37 ∧
      (symPar33 v).hiB ≤ 37 := by
  subst hσ
  cases v with
  | initial => simp only [symPar33]; omega
  | search t => have := t.isLt; simp only [symPar33]; omega
  | cumulative t => have := t.isLt; simp only [symPar33]; omega
  | auxiliary t => have := t.isLt; simp only [symPar33]; omega

set_option maxHeartbeats 4000000 in

public theorem sym33_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (u : Draws33 ctx) (j : ℕ) (v : View33 ctx.σ)
    (s : Fin (ctx.Δ ^ 2)) (st : Static74 m ctx L) (ready : Ready n ctx m)
    (draws : DrawsAt33 ctx u m) (hk : depth33 ctx j < 2 ^ wordWidth 96 n)
    (cells : SymCells33 ctx j v s m) :
    MemSpec (sym33Program bfs) m fun k m' ↦
      (∀ x : Fin n, Holds m' (lay33Digit n + x) (symbol33 ctx j v (u s) x)) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧ FrameOn (sym33W n) m m' ∧
      k ≤ symCost33 T n := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, eDr, e27, e28, -, -, hseg, hw37, eIn, -⟩ :=
    ord33_facts n
  have cells0 := cells
  obtain ⟨c147, c148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := cells
  obtain ⟨pA1, pA2, pB1, pB2⟩ := symPar33_le st.sigma_eq v
  have hs := s.isLt
  have draws0 := draws
  obtain ⟨cap, dr⟩ := draws
  have du := dr s
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have hsW : ∀ a, (a < 192 ∨ regionBase n .labels ≤ a) → a < 192 ∨ regionBase n .labels ≤ a :=
    fun _ h ↦ h
  unfold sym33Program

  refine MemSpec.bind (symSetA_spec (Pb := lay33OrdCtl n) (DR := lay33Draws n)
    (IN := regionBase n .input + 1) (s := s.val) hW (by omega) (by omega) (by omega) (by omega)
    c147 c148 q0 q1 q2 q7 q8 q11 q12 du) ?_
  rintro k1 m1 ⟨a129, a130, a131, a132, a133, a136, a137, f1, hk1⟩
  have st1 : Static74 m1 ctx L := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 : Ready n ctx m1 := go31_ready_of_frame hbfs ready (f1.mono fun a h ↦ by omega)

  refine MemSpec.bind (rowReport_spec hbfs (C := 128) (P := lay33BitA n) (r := 0)
    (k := depth33 ctx j) (lo := (symPar33 v).loA) (hi := (symPar33 v).hiA)
    (nbr := (symPar33 v).nbrA) (u s) st1 rd1 (by norm_num) (by norm_num) (by omega) (by omega) hk
    (by omega) (by omega) a129 a130 a131 a132 a133 a136 a137) ?_
  rintro k2 m2 ⟨wA, -, r2, rd2, st2, f2, hk2⟩
  have fT2 : FrameOn (sym33W n) m m2 :=
    (f1.mono fun a h ↦ by unfold sym33W; omega).trans (f2.mono fun a h ↦ by unfold sym33W; omega)
  have R2 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ sym33W n a → Holds m2 a v :=
    fun a v h fa wa ↦ go31_holds_frame h fT2 fa wa
  have b130 : Holds m2 130 (depth33 ctx j) := go31_holds_frame a130 f2 (by omega) (by omega)
  have b136 : Holds m2 136 (regionBase n .input + 1 + 2 * (u s : ℕ)) :=
    go31_holds_frame a136 f2 (by omega) (by omega)

  refine MemSpec.bind (symSetB_spec (Pb := lay33OrdCtl n) hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by unfold sym33W; omega))
    ((fT2.read (by omega) (by unfold sym33W; omega)).trans q3)
    (R2 _ _ q4 (by omega) (by unfold sym33W; omega)) (R2 _ _ q5 (by omega) (by unfold sym33W; omega))
    (R2 _ _ q9 (by omega) (by unfold sym33W; omega))) ?_
  rintro k3 m3 ⟨c129, c131, c132, c133, f3, hk3⟩
  have st3 : Static74 m3 ctx L := go31_static_of_frame st2 (f3.mono fun a h ↦ by omega)
  have rd3 : Ready n ctx m3 := go31_ready_of_frame hbfs rd2 (f3.mono fun a h ↦ by omega)

  refine MemSpec.bind (rowReport_spec hbfs (C := 128) (P := lay33BitB n) (r := 0 + 1)
    (k := depth33 ctx j) (lo := (symPar33 v).loB) (hi := (symPar33 v).hiB)
    (nbr := (symPar33 v).nbrB) (u s) st3 rd3 (by norm_num) (by norm_num) (by omega) (by omega) hk
    (by omega) (by omega) c129 (go31_holds_frame b130 f3 (by omega) (by omega)) c131 c132 c133
    (go31_holds_frame b136 f3 (by omega) (by omega))
    (go31_holds_frame r2 f3 (by omega) (by omega))) ?_
  rintro k4 m4 ⟨wB, -, -, rd4, st4, f4, hk4⟩
  have fT4 : FrameOn (sym33W n) m m4 :=
    (fT2.trans (f3.mono fun a h ↦ by unfold sym33W; omega)).trans
      (f4.mono fun a h ↦ by unfold sym33W; omega)
  have R4 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ sym33W n a → Holds m4 a v :=
    fun a v h fa wa ↦ go31_holds_frame h fT4 fa wa
  have hA4 : ∀ x : Fin n, Holds m4 (lay33BitA n + x) (rowA33 ctx j v (u s) x).toNat := by
    intro x
    have hx := x.isLt
    have h2 := holds_of_posWords wA x
    exact go31_holds_frame (go31_holds_frame h2 f3 (by omega) (by omega)) f4 (by omega)
      (by omega)
  have hB4 : ∀ x : Fin n, Holds m4 (lay33BitB n + x) (rowB33 ctx j v (u s) x).toNat :=
    fun x ↦ holds_of_posWords wB x

  refine MemSpec.mono (symScan_spec (Pb := lay33OrdCtl n) (g0 := (symPar33 v).gate) hW
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (R4 _ _ c147 (by omega) (by unfold sym33W; omega)) (R4 _ _ q6 (by omega) (by unfold sym33W; omega))
    (R4 _ _ q8 (by omega) (by unfold sym33W; omega)) (R4 _ _ q9 (by omega) (by unfold sym33W; omega))
    (R4 _ _ q10 (by omega) (by unfold sym33W; omega))
    (R4 _ _ q13 (by omega) (by unfold sym33W; omega)) hA4 hB4) ?_
  rintro k5 m5 ⟨dig, f5, hk5⟩
  have fT5 : FrameOn (sym33W n) m m5 :=
    fT4.trans (f5.mono fun a h ↦ by unfold sym33W; omega)
  refine ⟨fun x ↦ (dig x).trans (holds_word_congr ?_),
    go31_static_of_frame st4 (f5.mono fun a h ↦ by omega),
    go31_ready_of_frame hbfs rd4 (f5.mono fun a h ↦ by omega),
    draws0.of_frame fT5 fun a h1 h2 ↦ by unfold sym33W; omega, fT5, ?_⟩
  · rw [symbol33_val_eq]
    unfold symGate33
    split_ifs <;> rfl
  · unfold symCost33
    omega

public theorem SymCells33.of_frame' {ctx : Section74Context n} {j : ℕ} {v : View33 ctx.σ}
    {s s' : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SymCells33 ctx j v s m)
    (f : FrameOn W m m')
    (hW : ∀ a, (a = 147 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) → ¬ W a)
    (h148 : Holds m' 148 s') : SymCells33 ctx j v s' m' := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, -, -, -, -, -, hseg, hw37, -⟩ := ord33_facts n
  obtain ⟨c147, -, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := h
  have R : ∀ a v, Holds m a v → (a = 147 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 14)) →
      Holds m' a v := fun a v h ha ↦ go31_holds_frame h f (by omega) (hW a ha)
  exact ⟨R _ _ c147 (by omega), h148,
    (f.read (by omega) (hW _ (by omega))).trans q0, R _ _ q1 (by omega), R _ _ q2 (by omega),
    (f.read (by omega) (hW _ (by omega))).trans q3, R _ _ q4 (by omega), R _ _ q5 (by omega),
    R _ _ q6 (by omega), R _ _ q7 (by omega), R _ _ q8 (by omega), R _ _ q9 (by omega),
    R _ _ q10 (by omega), R _ _ q11 (by omega), R _ _ q12 (by omega), R _ _ q13 (by omega)⟩

@[expose] public def Symbol33Spec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (T : ℕ → ℕ)
    (prog : Stmt) (c : ℕ) : Prop :=
  ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (u : Draws33 ctx) (j : ℕ) (v : View33 ctx.σ) (s : Fin (ctx.Δ ^ 2)),
    Static74 m ctx L → Ready n ctx m → DrawsAt33 ctx u m → depth33 ctx j < 2 ^ wordWidth 96 n →
    SymCells33 ctx j v s m →
    MemSpec prog m fun k m' ↦
      (∀ x : Fin n, Holds m' (lay33Digit n + x.val) (symbol33 ctx j v (u s) x).val) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      FrameOn (symbol33Writes n) m m' ∧ k ≤ 2 * rowSteps T 153 n + c * (n + 1)

public theorem symbol33Spec_holds
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) : Symbol33Spec Ready T (sym33Program bfs) 230 := by
  intro n ctx L m u j v s st rd dw hk sc
  refine MemSpec.mono (sym33_spec hbfs u j v s st rd dw hk sc) ?_
  rintro k m' ⟨d, st', rd', dw', f, hk'⟩
  exact ⟨d, st', rd', dw', f.mono (sym33W_sub n), hk'⟩

end Sym

section Build

variable {w : ℕ}

public theorem lsdFrom_perm {R X : Type*} [DecidableEq X] (W : R → X → Fin 4) {K : ℕ}
    (u : Fin K → R) (xs : List X) (i : ℕ) : (lsdFrom W u i xs).Perm xs := by
  induction h : K - i generalizing i with
  | zero => rw [lsdFrom_of_le W u (by omega)]
  | succ r ih =>
    rw [lsdFrom_step W u (by omega : i < K)]
    exact (stableFourPass_perm _ _).trans (ih (i + 1) (by omega))

@[expose] public def OrdCells33 (n K out : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m (lay33OrdCtl n + 14) (lay33X n) ∧ Holds m (lay33OrdCtl n + 15) (lay33Y n) ∧
    Holds m (lay33OrdCtl n + 16) out ∧ Holds m (lay33OrdCtl n + 17) (out + n) ∧
    Holds m (lay33OrdCtl n + 18) K

public theorem OrdCells33.of_frame {K out : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : OrdCells33 n K out m) (f : FrameOn W m m')
    (hW : ∀ a, lay33OrdCtl n + 14 ≤ a → a < lay33OrdCtl n + 19 → ¬ W a) : OrdCells33 n K out m' := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, -, -, -, -, -, hseg, hw37, -⟩ := ord33_facts n
  obtain ⟨q14, q15, q16, q17, q18⟩ := h
  exact ⟨go31_holds_frame q14 f (by omega) (hW _ (by omega) (by omega)),
    go31_holds_frame q15 f (by omega) (hW _ (by omega) (by omega)),
    go31_holds_frame q16 f (by omega) (hW _ (by omega) (by omega)),
    go31_holds_frame q17 f (by omega) (hW _ (by omega) (by omega)),
    go31_holds_frame q18 f (by omega) (hW _ (by omega) (by omega))⟩

@[expose] public def ordPre : Stmt := .seq (subConstCell 171 171 1) (copyWordCell 171 148)

public theorem ordPre_spec {i : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w)
    (c171 : Holds m 171 (i + 1)) :
    MemSpec ordPre m fun c m' ↦ Holds m' 171 i ∧ Holds m' 148 i ∧
      FrameOn (fun a ↦ a = 171 ∨ a = 148) m m' ∧ c ≤ 10 := by
  unfold ordPre
  mstep subConstCell_spec (dst := 171) (k := 1) (a := i + 1) c171
  mlast copyWordCell_spec (src := 171) (dst := 148) (by cell_read)
  exact ⟨by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def ordSfpSet : Stmt :=
  .seq (copyWordCell 172 154)
  (.seq (derefWordCell 147 10 155)
  (.seq (copyWordCell 173 156) (derefWordCell 147 13 157)))

public theorem ordSfpSet_spec {Pb D N bx bz : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w) (lP : 256 ≤ Pb)
    (fP : Pb + 14 < 2 ^ w) (c147 : Holds m 147 Pb) (p10 : Holds m (Pb + 10) D)
    (p13 : Holds m (Pb + 13) N) (c172 : Holds m 172 bx) (c173 : Holds m 173 bz) :
    MemSpec ordSfpSet m fun c m' ↦ Holds m' 154 bx ∧ Holds m' 155 D ∧ Holds m' 156 bz ∧
      Holds m' 157 N ∧ FrameOn (fun a ↦ 154 ≤ a ∧ a < 158) m m' ∧ c ≤ 22 := by
  unfold ordSfpSet
  mstep copyWordCell_spec (src := 172) (dst := 154) c172
  mstep derefWordCell_spec (p := Pb) (off := 10) (dst := 155) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 173) (dst := 156) (by cell_read)
  mlast derefWordCell_spec (p := Pb) (off := 13) (dst := 157) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def ordSwap : Stmt :=
  .seq (copyWordCell 172 174) (.seq (copyWordCell 173 172) (copyWordCell 174 173))

public theorem ordSwap_spec {bx bz : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w) (c172 : Holds m 172 bx)
    (c173 : Holds m 173 bz) :
    MemSpec ordSwap m fun c m' ↦ Holds m' 172 bz ∧ Holds m' 173 bx ∧
      FrameOn (fun a ↦ 172 ≤ a ∧ a < 175) m m' ∧ c ≤ 12 := by
  unfold ordSwap
  mstep copyWordCell_spec (src := 172) (dst := 174) c172
  mstep copyWordCell_spec (src := 173) (dst := 172) (by cell_read)
  mlast copyWordCell_spec (src := 174) (dst := 173) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def ordInitA : Stmt := .seq (derefWordCell 147 13 128) (derefWordCell 147 14 129)

public theorem ordInitA_spec {Pb N X : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w) (lP : 256 ≤ Pb)
    (fP : Pb + 19 < 2 ^ w) (c147 : Holds m 147 Pb) (p13 : Holds m (Pb + 13) N)
    (p14 : Holds m (Pb + 14) X) :
    MemSpec ordInitA m fun c m' ↦ Holds m' 128 N ∧ Holds m' 129 X ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 130) m m' ∧ c ≤ 14 := by
  unfold ordInitA
  mstep derefWordCell_spec (p := Pb) (off := 13) (dst := 128) c147 p13
  mlast derefWordCell_spec (p := Pb) (off := 14) (dst := 129) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def ordInitB : Stmt :=
  .seq (derefWordCell 147 14 172) (.seq (derefWordCell 147 15 173) (derefWordCell 147 18 171))

public theorem ordInitB_spec {Pb X Y K : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w) (lP : 256 ≤ Pb)
    (fP : Pb + 19 < 2 ^ w) (c147 : Holds m 147 Pb) (p14 : Holds m (Pb + 14) X)
    (p15 : Holds m (Pb + 15) Y) (p18 : Holds m (Pb + 18) K) :
    MemSpec ordInitB m fun c m' ↦ Holds m' 172 X ∧ Holds m' 173 Y ∧ Holds m' 171 K ∧
      FrameOn (fun a ↦ 171 ≤ a ∧ a < 174) m m' ∧ c ≤ 21 := by
  unfold ordInitB
  mstep derefWordCell_spec (p := Pb) (off := 14) (dst := 172) c147 p14
  mstep derefWordCell_spec (p := Pb) (off := 15) (dst := 173) (by cell_read) (by cell_read)
  mlast derefWordCell_spec (p := Pb) (off := 18) (dst := 171) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def ordOutSet : Stmt :=
  .seq (derefWordCell 147 13 128)
  (.seq (copyWordCell 172 129)
  (.seq (derefWordCell 147 16 130)
  (.seq (storeConstCell 0 131) (derefWordCell 147 17 134))))

public theorem ordOutSet_spec {Pb N O O' bx : ℕ} {m : Mem w} (hw : 256 ≤ 2 ^ w) (lP : 256 ≤ Pb)
    (fP : Pb + 19 < 2 ^ w) (c147 : Holds m 147 Pb) (p13 : Holds m (Pb + 13) N)
    (p16 : Holds m (Pb + 16) O) (p17 : Holds m (Pb + 17) O') (c172 : Holds m 172 bx) :
    MemSpec ordOutSet m fun c m' ↦ Holds m' 128 N ∧ Holds m' 129 bx ∧ Holds m' 130 O ∧
      Holds m' 131 0 ∧ Holds m' 134 O' ∧ FrameOn (fun a ↦ 128 ≤ a ∧ a < 135) m m' ∧ c ≤ 28 := by
  unfold ordOutSet
  mstep derefWordCell_spec (p := Pb) (off := 13) (dst := 128) c147 p13
  mstep copyWordCell_spec (src := 172) (dst := 129) (by cell_read)
  mstep derefWordCell_spec (p := Pb) (off := 16) (dst := 130) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 131)
  mlast derefWordCell_spec (p := Pb) (off := 17) (dst := 134) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

public theorem orderWords31_of_out {O : ℕ} {o : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (h : ∀ r (hr : r < ((List.finRange n).map fun r ↦ (o.symm r).val).length),
      Holds m (O + r) ((List.finRange n).map fun r ↦ (o.symm r).val)[r] ∧
      Holds m (O + n + ((List.finRange n).map fun r ↦ (o.symm r).val)[r]) r) :
    OrderWords31 m O o := by
  refine ⟨fun r ↦ ?_, fun x ↦ ?_⟩
  · have := (h r.val (by simp)).1
    simpa using this
  · have := (h (o x).val (by simp)).2
    simpa using this

@[expose] public def ord33Body (bfs : Stmt) : Stmt :=
  .seq ordPre (.seq (sym33Program bfs) (.seq ordSfpSet (.seq (sfpProgram ctl33Sfp) ordSwap)))

@[expose] public def OrdInv33 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) (v : View33 ctx.σ) (u : Draws33 ctx)
    (k : ℕ) (m₀ : Mem (wordWidth 96 n)) (i : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  i ≤ ctx.Δ ^ 2 ∧ Holds m 171 i ∧
    (∃ bx bz : ℕ, ((bx = lay33X n ∧ bz = lay33Y n) ∨ (bx = lay33Y n ∧ bz = lay33X n)) ∧
      Holds m 172 bx ∧ Holds m 173 bz ∧
      PositionWords bx ((lsdFrom (symbol33 ctx j v) u i (List.finRange n)).map Fin.val) m) ∧
    Static74 m ctx L ∧ Ready n ctx m ∧ DrawsAt33 ctx u m ∧ (∃ s, SymCells33 ctx j v s m) ∧
    OrdCells33 n (ctx.Δ ^ 2) (lay31OrdSlot n k) m ∧ FrameOn (build33Writes n k) m₀ m

@[expose] public def ordBodyCost33 (T : ℕ → ℕ) (n : ℕ) : ℕ := symCost33 T n + 135 * (n + 1) + 44

set_option maxHeartbeats 8000000 in
public theorem ord33Body_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} (u : Draws33 ctx) (j : ℕ) (v : View33 ctx.σ) {k : ℕ} (hk180 : k ≤ 180)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) {m₀ m : Mem (wordWidth 96 n)} {i : ℕ}
    (inv : OrdInv33 Ready ctx L j v u k m₀ (i + 1) m) :
    MemSpec (ord33Body bfs) m fun c m' ↦
      OrdInv33 Ready ctx L j v u k m₀ i m' ∧ c ≤ ordBodyCost33 T n := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨hiK, c171, ⟨bx, bz, hxz, c172, c173, wX⟩, st, rd, dw, ⟨s0, sc⟩, oc, F⟩ := inv
  obtain ⟨eS, bS⟩ := slot33_bounds n hk180
  have hi : i < ctx.Δ ^ 2 := by omega
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have hxz' : (bx = 28 * seg n ∧ bz = 28 * seg n + n) ∨ (bx = 28 * seg n + n ∧ bz = 28 * seg n) := by
    rw [eX, eY] at hxz; exact hxz
  have hperm := lsdFrom_perm (symbol33 ctx j v) u (List.finRange n) (i + 1)
  have hlen : (lsdFrom (symbol33 ctx j v) u (i + 1) (List.finRange n)).length = n := by
    rw [hperm.length_eq, List.length_finRange]
  have hnd : (lsdFrom (symbol33 ctx j v) u (i + 1) (List.finRange n)).Nodup :=
    hperm.nodup_iff.2 (List.nodup_finRange n)
  have hlenX : ((lsdFrom (symbol33 ctx j v) u (i + 1) (List.finRange n)).map Fin.val).length = n := by
    rw [List.length_map, hlen]
  have hcap := dw.1
  have hK : ctx.Δ ^ 2 < 2 ^ wordWidth 96 n := by omega
  unfold ord33Body

  refine MemSpec.bind (ordPre_spec (i := i) hW c171) ?_
  rintro c1 m1 ⟨d171, d148, f1, hc1⟩
  have st1 : Static74 m1 ctx L := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 : Ready n ctx m1 := go31_ready_of_frame hbfs rd (f1.mono fun a h ↦ by omega)
  have dw1 : DrawsAt33 ctx u m1 := dw.of_frame f1 fun a h1 h2 ↦ by omega
  have sc1 : SymCells33 ctx j v i m1 := sc.of_frame' f1 (fun a h ↦ by omega) d148

  refine MemSpec.bind (sym33_spec hbfs u j v ⟨i, hi⟩ st1 rd1 dw1 hd sc1) ?_
  rintro c2 m2 ⟨dig, st2, rd2, dw2, f2, hc2⟩
  have sc2 : SymCells33 ctx j v i m2 := sc1.of_frame f2 fun a h ↦ by unfold sym33W; omega
  have sc2' := sc2
  obtain ⟨g147, -, -, -, -, -, -, -, -, -, -, -, g10, -, -, g13⟩ := sc2'
  have e172 : Holds m2 172 bx := go31_holds_frame (go31_holds_frame c172 f1 (by omega) (by omega))
    f2 (by omega) (by unfold sym33W; omega)
  have e173 : Holds m2 173 bz := go31_holds_frame (go31_holds_frame c173 f1 (by omega) (by omega))
    f2 (by omega) (by unfold sym33W; omega)
  have wX2 : PositionWords bx
      ((lsdFrom (symbol33 ctx j v) u (i + 1) (List.finRange n)).map Fin.val) m2 := by
    refine posWords_frame f2 (posWords_frame f1 wX (by omega) fun a h1 h2 ↦ by omega)
      (by omega) fun a h1 h2 ↦ ?_
    unfold sym33W; omega

  refine MemSpec.bind (ordSfpSet_spec hW (by omega) (by omega) g147 g10 g13 e172 e173) ?_
  rintro c3 m3 ⟨h154, h155, h156, h157, f3, hc3⟩
  have wX3 : PositionWords bx
      ((lsdFrom (symbol33 ctx j v) u (i + 1) (List.finRange n)).map Fin.val) m3 :=
    posWords_frame f3 wX2 (by omega) fun a h1 h2 ↦ by omega
  have dig3 : ∀ x : Fin n, Holds m3 (lay33Digit n + x) (symbol33 ctx j v (u ⟨i, hi⟩) x) :=
    fun x ↦ go31_holds_frame (dig x) f3 (by have := x.isLt; omega) (by have := x.isLt; omega)
  have lay : SfpLayout (wordWidth 96 n) ctl33Sfp bx (lay33Digit n) bz n n := by
    obtain ⟨l1, l2⟩ := (layout33Ok n).sfpLay
    rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact l1
    · exact l2

  refine MemSpec.bind (stableFourPass33_spec (symbol33 ctx j v (u ⟨i, hi⟩))
    (lsdFrom (symbol33 ctx j v) u (i + 1) (List.finRange n)) m3 hnd hlen lay h154 h155 h156 h157
    wX3 dig3) ?_
  rintro c4 m4 ⟨wY, -, -, -, -, fS, hc4⟩
  rw [← lsdFrom_step (symbol33 ctx j v) u hi] at wY
  have fS' : FrameOn (fun a ↦ (152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) m3 m4 :=
    fS.mono fun a h ↦ by unfold sfpWrites ctl33Sfp at h; omega

  refine MemSpec.mono (ordSwap_spec hW
    (go31_holds_frame (go31_holds_frame e172 f3 (by omega) (by omega)) fS' (by omega) (by omega))
    (go31_holds_frame (go31_holds_frame e173 f3 (by omega) (by omega)) fS' (by omega) (by omega)))
    ?_
  rintro c5 m5 ⟨h172, h173, f5, hc5⟩

  have fB : FrameOn (fun a ↦ a = 171 ∨ a = 148 ∨ sym33W n a ∨ (154 ≤ a ∧ a < 158) ∨
      ((152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) ∨ (172 ≤ a ∧ a < 175)) m m5 :=
    (((f1.mono fun a h ↦ by omega).trans (f2.mono fun a h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      ((f3.mono fun a h ↦ by omega).trans
        ((fS'.mono fun a h ↦ by omega).trans (f5.mono fun a h ↦ by omega))))
  have f25 : FrameOn (fun a ↦ (154 ≤ a ∧ a < 158) ∨
      ((152 ≤ a ∧ a < 171) ∨ (bz ≤ a ∧ a < bz + n)) ∨ (172 ≤ a ∧ a < 175)) m2 m5 :=
    (f3.mono fun a h ↦ by omega).trans ((fS'.mono fun a h ↦ by omega).trans (f5.mono fun a h ↦ by omega))
  refine ⟨⟨by omega, ?_, ⟨bz, bx, by omega, h172, h173, ?_⟩, ?_, ?_, ?_, ⟨i, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact go31_holds_frame (go31_holds_frame d171 f2 (by omega) (by unfold sym33W; omega)) f25
      (by omega) (by omega)
  · refine posWords_frame f5 wY ?_ fun a h1 h2 ↦ ?_
    · have := (lsdFrom_perm (symbol33 ctx j v) u (List.finRange n) i).length_eq
      simp only [List.length_map, List.length_finRange] at this ⊢
      omega
    · have := (lsdFrom_perm (symbol33 ctx j v) u (List.finRange n) i).length_eq
      simp only [List.length_map, List.length_finRange] at this h2
      omega
  · exact go31_static_of_frame st2 (f25.mono fun a h ↦ by omega)
  · exact go31_ready_of_frame hbfs rd2 (f25.mono fun a h ↦ by omega)
  · exact dw2.of_frame f25 fun a h1 h2 ↦ by omega
  · exact sc2.of_frame f25 fun a h ↦ by omega
  · exact oc.of_frame fB fun a h1 h2 ↦ by unfold sym33W; omega
  · refine F.trans (fB.mono fun a h ↦ ?_)
    unfold sym33W at h
    unfold build33Writes cstackBase
    omega
  · unfold ordBodyCost33
    omega

@[expose] public def ord33Program (bfs : Stmt) : Stmt :=
  .seq ordInitA (.seq go31IotaProgram (.seq ordInitB
    (.seq (whileCell 171 (ord33Body bfs)) (.seq ordOutSet go31OutProgram))))

@[expose] public def ordCost33 (T : ℕ → ℕ) (n K : ℕ) : ℕ :=
  K * (ordBodyCost33 T n + 4) + 90 * (n + 1)

set_option maxHeartbeats 8000000 in

public theorem ord33_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (u : Draws33 ctx) (j : ℕ) (v : View33 ctx.σ)
    {k : ℕ} (hk180 : k ≤ 180) (st : Static74 m ctx L) (ready : Ready n ctx m)
    (draws : DrawsAt33 ctx u m) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (cells : ∃ s, SymCells33 ctx j v s m) (ocells : OrdCells33 n (ctx.Δ ^ 2) (lay31OrdSlot n k) m) :
    MemSpec (ord33Program bfs) m fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n k) (order33 ctx j v u) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      FrameOn (build33Writes n k) m m' ∧ c ≤ ordCost33 T n (ctx.Δ ^ 2) := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨eS, bS⟩ := slot33_bounds n hk180
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have hcap := draws.1
  have hK : ctx.Δ ^ 2 < 2 ^ wordWidth 96 n := by omega
  obtain ⟨s0, sc⟩ := cells
  have sc' := sc
  obtain ⟨c147, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c13⟩ := sc'
  have oc' := ocells
  obtain ⟨c14, c15, c16, c17, c18⟩ := oc'
  unfold ord33Program

  refine MemSpec.bind (ordInitA_spec hW (by omega) (by omega) c147 c13 c14) ?_
  rintro k1 m1 ⟨d128, d129, f1, hk1⟩
  refine MemSpec.bind (go31Iota_spec (K := n) (A := lay33X n) hW (by omega) (by omega) d128 d129) ?_
  rintro k2 m2 ⟨iota, f2, hk2⟩
  have f12 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n)) m m2 :=
    (f1.mono fun a h ↦ by omega).trans f2
  have R2 : ∀ a val, Holds m a val → a < 2 ^ wordWidth 96 n → (a < 128 ∨ 131 ≤ a) →
      (a < lay33X n ∨ lay33X n + n ≤ a) → Holds m2 a val :=
    fun a val h fa h1 h2 ↦ go31_holds_frame h f12 fa (by omega)
  refine MemSpec.bind (ordInitB_spec hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by omega) (by omega)) (R2 _ _ c14 (by omega) (by omega) (by omega))
    (R2 _ _ c15 (by omega) (by omega) (by omega)) (R2 _ _ c18 (by omega) (by omega) (by omega))) ?_
  rintro k3 m3 ⟨d172, d173, d171, f3, hk3⟩
  have f13 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n) ∨
      (171 ≤ a ∧ a < 174)) m m3 :=
    (f12.mono fun a h ↦ by omega).trans (f3.mono fun a h ↦ by omega)
  have wX3 : PositionWords (lay33X n)
      ((lsdFrom (symbol33 ctx j v) u (ctx.Δ ^ 2) (List.finRange n)).map Fin.val) m3 := by
    rw [lsdFrom_of_le _ u le_rfl]
    refine posWords_frame f3 (posWords_of_fin (g := Fin.val) fun x ↦ iota x.val x.isLt) ?_
      fun a h1 h2 ↦ ?_
    · simp only [List.length_map, List.length_finRange]; omega
    · simp only [List.length_map, List.length_finRange] at h2; omega
  have inv0 : OrdInv33 Ready ctx L j v u k m (ctx.Δ ^ 2) m3 := by
    refine ⟨le_rfl, d171, ⟨lay33X n, lay33Y n, Or.inl ⟨rfl, rfl⟩, d172, d173, wX3⟩,
      go31_static_of_frame st (f13.mono fun a h ↦ by omega),
      go31_ready_of_frame hbfs ready (f13.mono fun a h ↦ by omega),
      draws.of_frame f13 fun a h1 h2 ↦ by omega,
      ⟨s0, sc.of_frame f13 fun a h ↦ by omega⟩, ocells.of_frame f13 fun a h1 h2 ↦ by omega,
      f13.mono fun a h ↦ by unfold build33Writes; omega⟩

  refine MemSpec.bind (MemSpec.countdown_const (c := ordBodyCost33 T n)
    (OrdInv33 Ready ctx L j v u k m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ord33Body_spec hbfs u j v hk180 hd h) (N := ctx.Δ ^ 2) inv0) ?_
  rintro k4 m4 ⟨⟨-, -, ⟨bx, bz, hxz, e172, -, wX⟩, st4, rd4, dw4, ⟨s4, sc4⟩, oc4, F4⟩, hk4⟩
  rw [(lsdFrom_zero_order33 ctx j v u).1] at wX
  have hxz' : bx = 28 * seg n ∨ bx = 28 * seg n + n := by rw [eX, eY] at hxz; omega
  have sc4' := sc4
  obtain ⟨g147, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g13⟩ := sc4'
  obtain ⟨g14, g15, g16, g17, g18⟩ := oc4

  refine MemSpec.bind (ordOutSet_spec hW (by omega) (by omega) g147 g13 g16 g17 e172) ?_
  rintro k5 m5 ⟨h128, h129, h130, h131, h134, f5, hk5⟩
  have hl : ((orderList33 ctx j v u).map Fin.val).length = n := by
    rw [List.length_map, orderList33_length]
  have wX5 : PositionWords bx ((orderList33 ctx j v u).map Fin.val) m5 :=
    posWords_frame f5 wX (by omega) fun a h1 h2 ↦ by omega
  refine MemSpec.mono (go31Out_spec (T := bx) (OUT := lay31OrdSlot n k) hW (by omega) (by omega)
    (by omega) (by omega) hl ((orderList33_nodup ctx j v u).map Fin.val_injective)
    (fun x hx ↦ by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.isLt) h128 h129 h130 h131 h134 wX5) ?_
  rintro k6 m6 ⟨out, f6, hk6⟩
  have f46 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 135) ∨
      (lay31OrdSlot n k ≤ a ∧ a < lay31OrdSlot n k + 2 * n)) m4 m6 :=
    (f5.mono fun a h ↦ by omega).trans f6
  refine ⟨orderWords31_of_out ?_, go31_static_of_frame st4 (f46.mono fun a h ↦ by omega),
    go31_ready_of_frame hbfs rd4 (f46.mono fun a h ↦ by omega),
    dw4.of_frame f46 fun a h1 h2 ↦ by omega,
    F4.trans (f46.mono fun a h ↦ by unfold build33Writes; omega), ?_⟩
  · rw [← order33_listing, List.map_map] at out
    exact out
  · unfold ordCost33
    have : (ordBodyCost33 T n + 4) * ctx.Δ ^ 2 = ctx.Δ ^ 2 * (ordBodyCost33 T n + 4) := by ring
    omega

public theorem ordCost33_eq (T : ℕ → ℕ) (n K : ℕ) :
    ordCost33 T n K = K * (2 * rowSteps T 153 n + 365 * (n + 1) + 48) + 90 * (n + 1) := by
  unfold ordCost33 ordBodyCost33 symCost33
  ring

@[expose] public def BuildOrder33Spec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (prog : Stmt)
    (cost : ℕ → ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (u : Draws33 ctx) (j : ℕ) (v : View33 ctx.σ) {k : ℕ}, k ≤ 180 →
    Static74 m ctx L → Ready n ctx m → DrawsAt33 ctx u m → depth33 ctx j < 2 ^ wordWidth 96 n →
    (∃ s, SymCells33 ctx j v s m) → OrdCells33 n (ctx.Δ ^ 2) (lay31OrdSlot n k) m →
    MemSpec prog m fun c m' ↦
      OrderWords31 m' (lay31OrdSlot n k) (order33 ctx j v u) ∧
      Static74 m' ctx L ∧ Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      FrameOn (build33Writes n k) m m' ∧ c ≤ cost n (ctx.Δ ^ 2)

public theorem buildOrder33Spec_holds
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) :
    BuildOrder33Spec Ready (ord33Program bfs) (ordCost33 T) := by
  intro n ctx L m u j v k hk st rd dw hd sc oc
  exact ord33_spec hbfs u j v hk st rd dw hd sc oc

end Build

end BeyondImp033Ord

#print axioms BeyondImp033Ord.reportedRow_family
#print axioms BeyondImp033Ord.reportedRow_search
#print axioms BeyondImp033Ord.live_iff_exists_typedBall
#print axioms BeyondImp033Ord.pair33_eq_rows
#print axioms BeyondImp033Ord.symbol33_val_eq
#print axioms BeyondImp033Ord.symCount_spec
#print axioms BeyondImp033Ord.symDigits_spec
#print axioms BeyondImp033Ord.symScan_spec
#print axioms BeyondImp033Ord.sym33_spec
#print axioms BeyondImp033Ord.symbol33Spec_holds
#print axioms BeyondImp033Ord.lsdFrom_perm
#print axioms BeyondImp033Ord.ord33Body_spec
#print axioms BeyondImp033Ord.ord33_spec
#print axioms BeyondImp033Ord.ordCost33_eq
#print axioms BeyondImp033Ord.buildOrder33Spec_holds
