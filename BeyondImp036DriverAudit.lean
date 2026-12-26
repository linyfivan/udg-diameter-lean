module

public import BeyondImp036PieceAudit
public import BeyondImp036SparseAudit
public import BeyondImp035DriverAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Driver

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp033Selw BeyondImp033Piece
  BeyondImp033Views BeyondImp033Charge BeyondImp033Classify BeyondImp033Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035DriverRd BeyondImp035Spec
  BeyondImp035Flags BeyondImp035Driver31 BeyondImp035Driver
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp036Call BeyondImp036Type
  BeyondImp036RoundType BeyondImp036Piece BeyondImp036Sparse

@[expose] public def round36DriverOf (viewsProg bfs pieceProg : Stmt) : Stmt :=
  .seq viewsProg (.seq (sparseCache36 bfs)
    (.seq rdInit (.seq (whileCell 179 (dr35Body pieceProg)) dr31Handoff)))

@[expose] public def round36Driver : Stmt := round36DriverOf (round33Views bfs74) bfs74 (piece36 bfs74)

@[expose] public def rounds36 : Stmt := rounds31Of round36Driver

public theorem round36Driver_eq : round36Driver = .seq (round33Views bfs74)
    (.seq (sparseCache36 bfs74) (.seq rdInit
      (.seq (whileCell 179 (dr35Body (piece36 bfs74))) dr31Handoff))) := rfl

public theorem round36DriverOf_swap (viewsProg bfs pieceProg : Stmt) : ∃ R : Stmt,
    round35DriverOf viewsProg pieceProg = .seq viewsProg R ∧
      round36DriverOf viewsProg bfs pieceProg = .seq viewsProg (.seq (sparseCache36 bfs) R) :=
  ⟨_, rfl, rfl⟩

section Writes

variable {n : ℕ}

public abbrev RoundState36
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  RoundState35 Ready ctx L raw u j ans m

public theorem depth36_of_state
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (rs : RoundState36 Ready ctx L raw u j ans m) (npos : 0 < n) :
    depth33 ctx j < 2 ^ wordWidth 96 n := by
  rw [show depth33 ctx j = ctx.E - 4 * ctx.Δ + j from radius_sub_one_toNat ctx j]
  exact (vw31_hk rs.static rs.bits npos j).1

public theorem cur36_glue {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur36 Ready ctx L raw padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n)) :
    Cur36 Ready ctx L raw padS u j m' := by
  have low := low_le_seg n
  exact cur36_of_parts c F (ready36_low hbfs c.ready F fun a h ↦ by have := hW a h; omega)
    (keep33_piece c.keep F fun a h ↦ by have := hW a h; omega) fun a h ↦ by have := hW a h; omega

@[expose] public def dr36LW (n j p c a : ℕ) : Prop := dr33LW n j p c a ∨ round36TypeWrites n a

@[expose] public def rdWL36 (n j a : ℕ) : Prop := rdWL33 n j a ∨ round36TypeWrites n a

public theorem r36W_off_bank (n k a : ℕ) (h : round36TypeWrites n a) :
    ¬ (regionBase n (bank74 k) ≤ a ∧ a < regionBase n (bank74 k) + seg n) := by
  have := r36W_num n a h
  have low := low_le_seg n
  rcases rd_banks n k with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega

public theorem piece36Writes_sub_dr36LW {j p c a : ℕ} (h : piece36Writes n j p c a) :
    dr36LW n j p c a := by
  rcases h with h | h
  · exact Or.inl (piece33Writes_sub_dr33LW h)
  · exact Or.inr h

public theorem dr36LW_sub {j p c a : ℕ} (hp : p < seg n) (h : dr36LW n j p c a) :
    rdWL36 n j a := by
  rcases h with h | h
  · exact Or.inl (dr33LW_sub hp h)
  · exact Or.inr h

public theorem dr36LW_ctl {j p c : ℕ} : ¬ dr36LW n j p c 178 ∧ ¬ dr36LW n j p c 179 := by
  have low := low_le_seg n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · exact dr33LW_ctl.1 h
    · have := r36W_num n _ h; omega
  · rcases h with h | h
    · exact dr33LW_ctl.2 h
    · have := r36W_num n _ h; omega

public theorem dr36LW_off_ptr {j p c q : ℕ} (hq : q < n) (hqp : q ≠ p) (hc : n + 1 ≤ c) :
    ¬ dr36LW n j p c (regionBase n (bank74 (j + 1)) + q) := by
  have low := low_le_seg n
  rintro (h | h)
  · exact dr33LW_off_ptr hq hqp hc h
  · exact r36W_off_bank n (j + 1) _ h ⟨by omega, by omega⟩

public theorem dr36LW_off_list {j p c a : ℕ} (hp : p < n)
    (hc : c ≤ seg n) (lo : regionBase n (bank74 (j + 1)) + (n + 1) ≤ a)
    (hi : a < regionBase n (bank74 (j + 1)) + c) :
    ¬ dr36LW n j p c a := by
  rintro (h | h)
  · exact dr33LW_off_list hp hc lo hi h
  · exact r36W_off_bank n (j + 1) _ h ⟨by omega, by omega⟩

public theorem rdWL36_off {j a : ℕ} (h : rdWL36 n j a) :
    ¬ (176 ≤ a ∧ a < 178) ∧ ¬ (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∧
      (0 < j → ¬ (regionBase n (bank74 j) ≤ a ∧ a < regionBase n (bank74 j) + seg n)) := by
  rcases h with h | h
  · have o := rdWL33_off h
    exact ⟨o.1, o.2.1, o.2.2.2.2⟩
  · have := r36W_num n a h
    have low := low_le_seg n
    exact ⟨by omega, by omega, fun _ ↦ r36W_off_bank n j a h⟩

public theorem rdWL36_sub_round31 {j a : ℕ} (h : rdWL36 n j a) : round31Writes n a := by
  rcases h with h | h
  · exact rdWL33_sub_round31 h
  · exact round36TypeWrites_round31 n a h

end Writes

section piece

variable {n : ℕ}

public structure Piece36Run (ctx : Section74Context n) where
  tr : Fin ctx.σ → Type36Run n
  o13 : Fin n → List (ℕ × ℕ)
  bdCost : Fin n → ℕ
  next : Fin n → List (ℕ × ℕ)

@[expose] public def Piece36Run.dummy (ctx : Section74Context n) : Piece36Run ctx :=
  ⟨fun _ ↦ pc36Empty, fun _ ↦ [], fun _ ↦ 0, fun _ ↦ []⟩

@[expose] public def Piece36Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece36Run ctx) : Prop :=
  (∀ t, Type36Rec K ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j p t
    (X.tr t)) ∧
  (∀ s ∈ L.piece p ∩ L.bd,
    RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (X.o13 s)) ∧
  (∀ s ∈ L.piece p ∩ L.bd, X.bdCost s ≤
    76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
    220 * (X.o13 s).length +
    570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
      (Nat.clog 2 (n + 2) + 1)) + 510) ∧
  (∀ v ∈ L.piece p \ L.bd, X.next v = (X.tr (lastType ctx)).cum v) ∧
  (∀ v ∈ L.piece p,
    RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (X.next v))

@[expose] public noncomputable def piece36Bound (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece36Run ctx) : ℕ :=
  piece36Cost cg T ctx L raw (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j p
    X.tr X.bdCost X.next

@[expose] public noncomputable def pieceCells36 {ctx : Section74Context n} (L : StaticData74 n)
    (p : Fin L.count) (X : Piece36Run ctx) : ℕ :=
  rowListCells (L.pieceRows74 p X.next)

set_option maxHeartbeats 4000000 in

public theorem dr36Large_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round36PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    (npos : 0 < n) (hΔ : ctx.Δ ^ 2 ≤ n) (hdep : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hp : p ∈ selected35 ctx L) (cur : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m)
    (hbank : 0 < (j : ℕ) → BankRows35 ctx L m (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n) :
    MemSpec (dr31Large pieceProg) m fun k m' ↦ ∃ X : Piece36Run ctx,
      Piece36Ok (Kof n) ctx L u j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p X.next) ∧
      Holds m' 180 (c + pieceCells36 L p X) ∧
      Holds m' 208 (max ans (pieceReadout74 ctx L j p)) ∧
      Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m' ∧
      FrameOn (dr36LW n j p c) m m' ∧
      k ≤ piece36Bound cgP T ctx L raw u j p X +
        ((if (j : ℕ) = 0 then 185 * (L.piece p).card + 36 * n + 200 else 0) + 133 * n + 600) := by
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have nv : regionBase n .next = 10 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s37 : segBase n 37 = 37 * seg n := rfl
  have pc := p.isLt
  have K := cur.keep
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  unfold dr31Large
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  ·
    have c0 : Holds m 176 0 := by
      have h := h176
      rw [hj0] at h
      exact h
    set ord := prevOrder33 ctx u j with hord
    have ow : OrderWords31 m (lay31OrdSlot n 0) ord := K.orders.1
    set W0 : ℕ → Prop := fun a ↦ (a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) ∨
        (regionBase n .views + n ≤ a ∧ a < regionBase n .views + n + n) with hW0
    refine MemSpec.bind (rd_ite_zero (Q := fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' ctx L ∧
      FrameOn W0 m m' ∧ k ≤ 169 * n + 185 * (L.piece p).card + 618) c0 ?_ (by omega)) ?_
    · refine MemSpec.bind (dr31PrevCopy_spec st K.dir ow) ?_
      rintro k₁ m₁ ⟨pw, F₁, ck₁⟩
      have st₁ := pc_static st F₁ (fun a h ↦ by omega)
      refine MemSpec.mono (dr_rdStart_spec35 st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · simp only [hW0]; omega
      · simp only [hW0]; omega
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, -, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p ord (pieceGround74 ctx L p) ctx.E ctx.Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ W0 a := fun a ha ↦ by
      simp only [hW0]; omega
    have cur₁ : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m₁ := cur36_glue hbfs cur F₁ fun a h ↦ by
      simp only [hW0] at h; omega
    refine MemSpec.mono (hP hbfs ha ctx L raw (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ) m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp hp hΔ hdep
      (fun _ ↦ rfl) cur₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts35 st hp j hj0 ord v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega)))) ?_
    rintro k m' ⟨tr, o13, bd, next, h1, h2, h3, h4, h5, h6, h7, h8, h9, cur', h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, cur', ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (h15.mono fun a h ↦ piece36Writes_sub_dr36LW h)
      simp only [hW0] at h
      left
      left
      unfold dr31LW
      omega
    · rw [ite_eq_left hj0]
      have : k ≤ piece36Bound cgP T ctx L raw u j p ⟨tr, o13, bd, next⟩ := h16
      omega
  ·
    have hjw : (j : ℕ) < 2 ^ wordWidth 96 n := by
      have := j.isLt
      have hΔ' := selected35_delta_le_n st.valid.bd_inj hp
      have hr : ctx.rounds = 5 * ctx.Δ + 1 := rfl
      omega
    obtain ⟨o, row, hptr, oLo, oHi, lst, facts⟩ := hbank hjpos p hp
    obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
    have d233 : Holds m 233 (regionBase n .persist) := dB .persist
    have d234 : Holds m 234 (regionBase n .next) := dB .next
    have bj := rd_bankBase n j
    unfold bankTable74 at oLo
    refine MemSpec.bind (rd_ite_nonzero (Q := fun k m' ↦
      Holds m' 181 ((if (j : ℕ) % 2 = 0 then regionBase n .persist else regionBase n .next) + o) ∧
      FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 159) ∨ a = 181) m m' ∧ k ≤ 70) h176 hjpos hjw
      (rdLoad_spec (o := o) (by omega) hjw (by omega) (by omega) (by omega)
        (by omega) h176 h178 d233 d234 (by rw [← bj]; exact hptr)) (by omega)) ?_
    rintro k₁ m₁ ⟨k₀, rfl, h181, F₁, ck₁⟩
    rw [← bj] at h181
    have lst₁ := lst.of_same (F₁.same fun a l u ↦ by omega)
    have cur₁ : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m₁ := cur36_glue hbfs cur F₁ fun a h ↦ by
      omega
    refine MemSpec.mono (hP hbfs ha ctx L raw (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n (bank74 j) + o) c ans row m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp hp hΔ hdep (fun _ ↦ rfl)
      cur₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega))) ?_
    rintro k m' ⟨tr, o13, bd, next, h1, h2, h3, h4, h5, h6, h7, h8, h9, cur', h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, cur', ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (h15.mono fun a h ↦ piece36Writes_sub_dr36LW h)
      left
      left
      unfold dr31LW
      omega
    · rw [ite_eq_right (by omega)]
      have : k ≤ piece36Bound cgP T ctx L raw u j p ⟨tr, o13, bd, next⟩ := h16
      omega

end piece

section loop

variable {n : ℕ}

@[expose] public noncomputable def rdOff36 {ctx : Section74Context n} {L : StaticData74 n}
    (D : Fin L.count → Piece36Run ctx) (k : ℕ) : ℕ :=
  bankTable74 n + ∑ q ∈ donePieces35 ctx L k, pieceCells36 L q (D q)

@[expose] public def RdDone36 (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) (k : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ q ∈ donePieces35 ctx L k, Piece36Ok K ctx L u j q (D q) ∧
    Holds m (regionBase n (bank74 (j + 1)) + q) (rdOff36 D q) ∧
    RowList74 m (regionBase n (bank74 (j + 1)) + rdOff36 D q) (L.pieceRows74 q (D q).next)

@[expose] public def RdInv36 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cgP : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (ans : ℕ) (mv : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  r ≤ L.count ∧ Holds m 179 r ∧ Holds m 178 (L.count - r) ∧
  Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m ∧ FrameOn (rdWL36 n j) mv m ∧
  ∃ D : Fin L.count → Piece36Run ctx,
    RdDone36 (Kof n) ctx L u j D (L.count - r) m ∧
    Holds m 180 (rdOff36 D (L.count - r)) ∧
    Holds m 208 (max ans ((donePieces35 ctx L (L.count - r)).sup (pieceReadout74 ctx L j))) ∧
    a ≤ ∑ q ∈ donePieces35 ctx L (L.count - r),
      (piece36Bound cgP T ctx L raw u j q (D q) + rdGlue31 L j q) + 101 * (L.count - r)

variable {ctx : Section74Context n} {L : StaticData74 n}

public theorem rd_off_le36 {D : Fin L.count → Piece36Run ctx} {k : ℕ} {q : Fin L.count}
    (hq : q ∈ donePieces35 ctx L k) : rdOff36 D q + pieceCells36 L q (D q) ≤ rdOff36 D k := by
  unfold rdOff36
  have hsub : insert q (donePieces35 ctx L q) ⊆ donePieces35 ctx L k := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hq
    · obtain ⟨h1, h2⟩ := rd_mem_done35.mp hx
      exact rd_mem_done35.mpr ⟨h1, by have := (rd_mem_done35.mp hq).2; omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun x ↦ pieceCells36 L x (D x)) hsub
  rw [Finset.sum_insert (rd_not_mem_done_self35 q)] at this
  omega

public theorem rd_off_congr36 {D D' : Fin L.count → Piece36Run ctx} {k : ℕ}
    (h : ∀ q ∈ donePieces35 ctx L k, D' q = D q) : rdOff36 D' k = rdOff36 D k := by
  unfold rdOff36
  rw [Finset.sum_congr rfl fun q hq ↦ by rw [h q hq]]

public theorem rd_done_frame36 {K : RoundConsts74} {u : Draws33 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece36Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone36 K ctx L u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hB : regionBase n (bank74 (j + 1)) + seg n ≤ 2 ^ wordWidth 96 n)
    (hoff : rdOff36 D k ≤ seg n)
    (hWp : ∀ q ∈ donePieces35 ctx L k, ¬ W (regionBase n (bank74 (j + 1)) + q))
    (hWl : ∀ a, regionBase n (bank74 (j + 1)) + bankTable74 n ≤ a →
      a < regionBase n (bank74 (j + 1)) + rdOff36 D k → ¬ W a) :
    RdDone36 K ctx L u j D k m' := by
  intro q hq
  obtain ⟨ok, hh, lst⟩ := h q hq
  have le := rd_off_le36 (D := D) hq
  have qlt := q.isLt
  have lo : bankTable74 n ≤ rdOff36 D q := Nat.le_add_right _ _
  unfold bankTable74 at lo hWl
  refine ⟨ok, rd_hold F hh (by omega) (hWp q hq), lst.of_same (F.same fun a l u ↦ hWl a
    (by omega) (by unfold pieceCells36 at le; omega))⟩

public theorem rd_done_low36 {K : RoundConsts74} {u : Draws33 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece36Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone36 K ctx L u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hoff : rdOff36 D k ≤ seg n) (hW : ∀ a, W a → a < 256) :
    RdDone36 K ctx L u j D k m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have banks := rd_banks n j
  refine rd_done_frame36 h F cN (by omega) hoff (fun q _ hw ↦ ?_) (fun a l _ hw ↦ ?_)
  · have := hW _ hw
    omega
  · have := hW _ hw
    omega

set_option maxHeartbeats 4000000 in

public theorem dr36Body_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round36PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hΔn : ctx.Δ ≤ n) (hdep : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv36 Ready Kof cgP T ctx L raw u j ans mv (r + 1) m a) :
    MemSpec (dr35Body pieceProg) m fun k m' ↦
      RdInv36 Ready Kof cgP T ctx L raw u j ans mv r m' (a + k + 4) := by
  obtain ⟨hr, h179, h178, cur, F, D, done, h180, h208, hacc⟩ := inv
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s37 : segBase n 37 = 37 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have K := cur.keep
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = L.count - (r + 1) := ⟨_, rfl⟩
  rw [← hp0] at h178 done h180 h208 hacc
  have hp0lt : p0 < L.count := by omega
  obtain ⟨p, pp⟩ : ∃ p : Fin L.count, (p : ℕ) = p0 := ⟨⟨p0, hp0lt⟩, rfl⟩
  have e1 : L.count - r = p0 + 1 := by omega
  have c178 : Holds m 178 (p : ℕ) := by rw [pp]; exact h178
  have h176 : Holds m 176 j := rd_hold F v176 (by omega) fun h ↦ (rdWL36_off h).1 (by omega)
  have hcells : ∀ q ∈ donePieces35 ctx L p0, pieceCells36 L q (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid ctx q _ fun v hv ↦
      ⟨((done q hq).1.2.2.2.2 v hv).1, ((done q hq).1.2.2.2.2 v hv).2.1⟩
  have notp : p ∉ donePieces35 ctx L p0 := pp ▸ rd_not_mem_done_self35 p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces35 ctx L p0) notp
    (fun q ↦ pieceCells36 L q (D q)) hcells (c := rdOff36 D p0) rfl
  unfold bankTable74 at cLo
  unfold dr35Body
  refine MemSpec.bind (rdFlag35_spec st hΔn p c178) ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  have cur₁ : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m₁ := cur36_glue hbfs cur F₁ fun a h ↦ by
    omega
  have FW₁ : FrameOn (rdWL36 n j) mv m₁ :=
    F.trans (F₁.mono fun a h ↦ Or.inl (Or.inl (by unfold rdWL31; omega)))
  by_cases hl : p ∈ selected35 ctx L
  ·
    rw [ite_eq_left hl] at h150
    have ans' := rd_ans_lt35 st npos j hans (donePieces35 ctx L p0)
      (fun q hq ↦ (rd_mem_done35.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows35 ctx L m₁ (bank74 j) (prevOrder33 ctx u j)
        (fun p v ↦ clipRow74 ctx L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame35 (vbank hj) FW₁
        (fun a l u h ↦ (rdWL36_off h).2.2 hj ⟨l, u⟩) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine MemSpec.bind (rd_ite_nonzero h150 one_pos (by omega)
      (dr36Large_spec hP hbfs ha npos hΔ hdep hl cur₁ bank₁ (by unfold bankTable74; omega) cHi
        (rd_hold F₁ h176 (by omega) (by omega)) g178
        (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans')
      (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, X, ok, hptr, lst, h180₂, h208₂, cur₂, F₂, ck₂⟩
    have h178₂ : Holds m₂ 178 p0 :=
      rd_hold F₂ (rd_hold F₁ h178 (by omega) (by omega)) (by omega) dr36LW_ctl.1
    have h179₂ : Holds m₂ 179 (r + 1) :=
      rd_hold F₂ (rd_hold F₁ h179 (by omega) (by omega)) (by omega) dr36LW_ctl.2
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega) h178₂ h179₂) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have eqD : ∀ q ∈ donePieces35 ctx L p0, Function.update D p X q = D q := fun q hq ↦
      Function.update_of_ne (f := D) (v := X) (fun e : q = p ↦ notp (e ▸ hq))
    have eX : Function.update D p X p = X := Function.update_self (f := D) p X
    have doneEq : donePieces35 ctx L (L.count - r) = insert p (donePieces35 ctx L p0) := by
      rw [e1, ← pp]
      exact rd_done_succ_large35 hl
    have off1 : rdOff36 (Function.update D p X) (L.count - r) =
        rdOff36 D p0 + pieceCells36 L p X := by
      unfold rdOff36
      rw [doneEq, Finset.sum_insert notp, eX, Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq]]
      omega
    have pn : (p : ℕ) < seg n := by have := low_le_seg n; omega
    have FW₃ : FrameOn (rdWL36 n j) mv m₃ := (FW₁.trans (F₂.mono fun a h ↦
      dr36LW_sub pn h)).trans (F₃.mono fun a h ↦ Or.inl (Or.inl (by unfold rdWL31; omega)))
    have cur₃ : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m₃ := cur36_glue hbfs cur₂ F₃
      fun a h ↦ by omega
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, cur₃, FW₃, Function.update D p X,
      ?_, ?_, ?_, ?_⟩
    ·
      have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨
          dr36LW n j p (rdOff36 D p0) a ∨ a = 178 ∨ a = 179) m m₃ :=
        ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
          (F₃.mono fun a h ↦ Or.inr (Or.inr h))
      have bigB : 256 ≤ regionBase n (bank74 (j + 1)) := by
        have := low_le_seg n
        omega
      have old := rd_done_frame36 done W13 cN (by omega) (by omega)
        (fun q hq h ↦ by
          have hq1 := (rd_mem_done35.mp hq).2
          have hq2 := q.isLt
          rcases h with h | h | h
          · omega
          · exact dr36LW_off_ptr (by omega) (fun e ↦ by rw [e] at hq1; omega) cLo h
          · omega)
        (fun a l u h ↦ by
          unfold bankTable74 at l
          rcases h with h | h | h
          · omega
          · exact dr36LW_off_list (by omega) (by omega) l u h
          · omega)
      intro q hq
      rw [doneEq, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have offEq : rdOff36 (Function.update D q X) q = rdOff36 D p0 := by
          rw [pp]
          exact rd_off_congr36 eqD
        rw [eX, offEq]
        have := q.isLt
        exact ⟨ok, rd_hold F₃ hptr (by omega) (by omega),
          lst.of_same (F₃.same fun a l u ↦ by omega)⟩
      · obtain ⟨ok', hh, ls⟩ := old q hq
        have sub : ∀ q' ∈ donePieces35 ctx L q, Function.update D p X q' = D q' := fun q' hq' ↦
          eqD q' (rd_mem_done35.mpr ⟨(rd_mem_done35.mp hq').1, by
            have := (rd_mem_done35.mp hq').2
            have := (rd_mem_done35.mp hq).2
            omega⟩)
        rw [rd_off_congr36 sub, eqD q hq]
        exact ⟨ok', hh, ls⟩
    · rw [off1]
      exact rd_hold F₃ h180₂ (by omega) (by omega)
    · rw [doneEq, Finset.sup_insert]
      have e : max ans (pieceReadout74 ctx L j p ⊔ (donePieces35 ctx L p0).sup
          (pieceReadout74 ctx L j)) = max (max ans ((donePieces35 ctx L p0).sup
          (pieceReadout74 ctx L j))) (pieceReadout74 ctx L j p) := by omega
      rw [e]
      exact rd_hold F₃ h208₂ (by omega) (by omega)
    · rw [doneEq, Finset.sum_insert notp, eX,
        Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq], e1]
      have gp : rdGlue31 L j p = (if (j : ℕ) = 0 then 185 * (L.piece p).card + 36 * n + 200
          else 0) + 133 * n + 700 := rfl
      omega
  ·
    rw [ite_eq_right hl] at h150
    refine MemSpec.bind (rd_ite_zero h150 (skipStmt_spec m₁) (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, rfl, rfl⟩
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega)
      (rd_hold F₁ h178 (by omega) (by omega)) (rd_hold F₁ h179 (by omega) (by omega))) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have doneEq : donePieces35 ctx L (L.count - r) = donePieces35 ctx L p0 := by
      rw [e1, ← pp]
      exact rd_done_succ_small35 hl
    have offEq : rdOff36 D (L.count - r) = rdOff36 D p0 := by
      unfold rdOff36
      rw [doneEq]
    have FW₃ : FrameOn (rdWL36 n j) mv m₃ :=
      FW₁.trans (F₃.mono fun a h ↦ Or.inl (Or.inl (by unfold rdWL31; omega)))
    have cur₃ : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m₃ := cur36_glue hbfs cur₁ F₃
      fun a h ↦ by omega
    have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨ a = 178 ∨ a = 179)
        m m₃ := (F₁.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ Or.inr h)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, cur₃, FW₃, D, ?_, ?_, ?_, ?_⟩
    · have old := rd_done_low36 done W13 cN (le_trans (Nat.le_add_right _ _) cHi)
        (fun a h ↦ by rcases h with (h | h | h | h) | h | h <;> omega)
      unfold RdDone36 at old ⊢
      rw [doneEq]
      exact old
    · rw [offEq]
      exact rd_hold W13 h180 (by omega) (by omega)
    · rw [doneEq]
      exact rd_hold W13 h208 (by omega) (by omega)
    · rw [doneEq]
      omega

public theorem dr36Loop_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round36PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hΔn : ctx.Δ ≤ n) (hdep : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {m : Mem (wordWidth 96 n)}
    (inv0 : RdInv36 Ready Kof cgP T ctx L raw u j ans mv L.count m 0) :
    MemSpec (whileCell 179 (dr35Body pieceProg)) m fun k m' ↦
      ∃ a', RdInv36 Ready Kof cgP T ctx L raw u j ans mv 0 m' a' ∧ a' + 3 = 0 + k := by
  have hbig := word_big n
  exact MemSpec.whileCell_acc (RdInv36 Ready Kof cgP T ctx L raw u j ans mv) (by omega)
    (fun i m' a h ↦ ⟨by have := h.2.2.2.1.keep.static.valid.count_le; have := h.1; omega,
      h.2.1⟩)
    (fun i m' a h ↦ dr36Body_spec hP hbfs ha npos hΔ hΔn hdep hans v176 vbank h) inv0

end loop

section main

variable {n : ℕ}

@[expose] public noncomputable def sparseCache36Cost (T : ℕ → ℕ) (ctx : Section74Context n) : ℕ :=
  112 * ctx.Δ ^ 2 + 111 + 35 * (ordCost33 T n (ctx.Δ ^ 2) + 320)

@[expose] public noncomputable def round36MachineCost (cgV cgP : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) : ℕ :=
  views33Charge T cgV ctx raw j + sparseCache36Cost T ctx +
    ∑ p ∈ selected35 ctx L, (piece36Bound cgP T ctx L raw u j p (D p) + rdGlue31 L j p) +
    (101 * L.count + 72 * n + 216)

end main

section Specs

@[expose] public def Round36DriverSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    32 ≤ n → ctx.Δ ^ 2 ≤ n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState36 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState36 Ready ctx L raw u j' (max ans (roundReadout35 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧ FrameOn (round31Writes n) m m' ∧
      ∃ D : Fin L.count → Piece36Run ctx,
        (∀ p ∈ selected35 ctx L, Piece36Ok (Kof n) ctx L u j p (D p)) ∧
        k ≤ round36MachineCost cgV cgP T ctx L raw u j D

end Specs

section main2

variable {n : ℕ}

set_option maxHeartbeats 8000000 in

public theorem round36DriverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hV : Round35ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round36PieceSpec Ready bfs T pieceProg Kof cgP) :
    Round36DriverSpecAt Ready bfs T Kof (round36DriverOf viewsProg bfs pieceProg) cgV cgP := by
  intro hbfs hR n ctx L raw u j j' ans m h32 hΔ hj hj' h176 hans rs
  have npos : 0 < n := by omega
  have hΔn : ctx.Δ ≤ n := delta_le_of_sq_le hΔ
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s1 : segBase n 1 = 1 * seg n := rfl
  have s4 : segBase n 4 = 4 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  have o29 : lay31Ord n = 29 * seg n := rfl
  have e208 : dir74Ans = 208 := rfl
  have dr33 : lay33Draws n = 27 * seg n := rfl
  have top := dr_top n
  have banks := rd_banks n j
  have hd := depth36_of_state rs npos
  unfold round36DriverOf

  refine MemSpec.bind (hV hbfs ctx L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, ordV, repV, selV, FV, ckV⟩
  have K0 : Keep33 ctx L raw u j mv := keep35_of_views rsV ordV repV selV
  have cN := rsV.static.valid.count_le
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)

  refine MemSpec.bind (sparseCache36_spec hbfs rsV.ready K0 rsV.draws v176 hd hΔ h32) ?_
  rintro kC mc ⟨curC, -, -, -, keepC, FC, -, ckC⟩
  have stC := curC.keep.static
  obtain ⟨dN, -, -, -, -⟩ := stC.dirs.dir
  have d204 : Holds mc 204 L.count := stC.dirs.pieces
  have d193 : Holds mc 193 n := dN
  have c176 : Holds mc 176 j := keepC 176 j le_rfl (by norm_num) (by norm_num) (by norm_num) v176
  have c208 : Holds mc 208 ans :=
    keepC 208 ans (by norm_num) (by norm_num) (by norm_num) (by norm_num) rsV.answer
  have bankC : 0 < (j : ℕ) → BankRows35 ctx L mc (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v) := fun hjp ↦
    rd_bankRows_frame35 (rsV.persist hjp) FC
      (fun a l u h ↦ (sparseCache36Writes_facts h).2.2.2.2.1 ⟨by omega, by omega⟩) (by omega) cN

  refine MemSpec.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (rdWL36 n j) mc mI :=
    FI.mono fun a h ↦ Or.inl (Or.inl (by unfold rdWL31; omega))
  have curI : Cur36 Ready ctx L raw (fun _ _ ↦ []) u j mI := cur36_glue hbfs curC FI fun a h ↦ by
    omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI c208 (by omega) (by omega)
  have inv0 : RdInv36 Ready Kof cgP T ctx L raw u j ans mc L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, curI, FWI,
      fun _ ↦ Piece36Run.dummy ctx, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [Nat.sub_self, rd_done_zero35] at hq
      simp at hq
    · rw [Nat.sub_self]
      unfold rdOff36
      rw [rd_done_zero35, Finset.sum_empty, Nat.add_zero]
      exact i180
    · rw [Nat.sub_self, rd_done_zero35, Finset.sup_empty]
      have e : max ans (⊥ : ℕ) = ans := by simp
      rw [e]
      exact a208
    · simp

  refine MemSpec.bind (dr36Loop_spec hP hbfs hR npos hΔ hΔn hd hans c176 bankC inv0) ?_
  rintro kL mL ⟨a', ⟨-, -, -, curL, FL, D, done, -, h208L, ha⟩, ha'⟩
  rw [Nat.sub_zero, rd_done_count35] at h208L ha
  have KL := curL.keep
  have stL := KL.static
  have hσ := stL.sigma_eq
  have done' : ∀ p ∈ selected35 ctx L, Piece36Ok (Kof n) ctx L u j p (D p) ∧
      Holds mL (regionBase n (bank74 (j + 1)) + p) (rdOff36 D p) ∧
      RowList74 mL (regionBase n (bank74 (j + 1)) + rdOff36 D p)
        (L.pieceRows74 p (D p).next) := fun p hp ↦
    done p (by rw [Nat.sub_zero, rd_done_count35]; exact hp)

  have owL : OrderWords31 mL (lay31OrdSlot n 72) (order33 ctx j (lastView33 ctx) u) := by
    have h := (KL.orders.2 (lastType ctx)).2.1
    rw [lay33Ord_last hσ] at h
    exact h

  have bankL : BankRows35 ctx L mL (bank74 j') (prevOrder33 ctx u j')
      (fun p v ↦ clipRow74 ctx L j' p .previousFull v) := by
    intro p hp
    obtain ⟨ok, hptr, lst⟩ := done' p hp
    have hcells : ∀ q ∈ donePieces35 ctx L p, pieceCells36 L q (D q) ≤
        (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
      round74Piece_out_cells_le stL.valid ctx q _ fun v hv ↦
        ⟨((done' q (rd_mem_done35.mp hq).1).1.2.2.2.2 v hv).1,
          ((done' q (rd_mem_done35.mp hq).1).1.2.2.2.2 v hv).2.1⟩
    obtain ⟨fit1, fit2⟩ := bankRows74_entry_fit stL.valid cN ctx (donePieces35 ctx L p)
      (rd_not_mem_done_self35 p) (fun q ↦ pieceCells36 L q (D q)) hcells (o := rdOff36 D p) rfl
      (D p).next fun v hv ↦ ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1⟩
    have bj' : bank74 (j' : ℕ) = bank74 ((j : ℕ) + 1) := by rw [hj']
    rw [bj']
    refine ⟨rdOff36 D p, (D p).next, hptr, fit1, fit2, lst, fun v hv ↦
      ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1, ?_⟩⟩
    rw [hj', prevOrder33_succ_ordC33]
    beta_reduce
    rw [rd_clip_handoff35 stL hp j hv]
    exact (ok.2.2.2.2 v hv).2.2

  refine MemSpec.mono (prev33Handoff_spec u j stL KL.dir owL) ?_
  rintro kH mF ⟨owF, FH, ckH⟩
  have F31 : FrameOn (round31Writes n) mc mF := (FL.mono fun a h ↦ rdWL36_sub_round31 h).trans
    (FH.mono fun a h ↦ by unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase; omega)
  have FC31 : FrameOn (round31Writes n) mv mc :=
    FC.mono fun a h ↦ (sparseCache36Writes_facts h).1
  have FA : FrameOn (round31Writes n) mv mF := FC31.trans F31
  have offA : ∀ a, (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∨ (seg n ≤ a ∧ a < 4 * seg n) ∨
      (27 * seg n ≤ a ∧ a < 28 * seg n) → ¬ round31Writes n a := fun a h ↦
    (writes31_keep n a (by
      show (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∨ (segBase n 1 ≤ a ∧ a < segBase n 4) ∨
        (segBase n 27 ≤ a ∧ a < segBase n 28)
      omega)).1
  refine ⟨⟨pc_static stL FH (fun a h ↦ by omega),
    ready36_low hbfs curL.ready FH (fun a h ↦ by omega), ⟨rsV.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same KL.dir (FH.same fun a l u h ↦ by omega) le_rfl le_rfl (by omega),
    curL.draws.of_frame FH (fun a l u h ↦ by omega),
    dr_clean_frame KL.posClean FH (fun a l u ↦ by omega),
    rd_hold FH h208L (by omega) (by omega),
    fun _ ↦ by rw [hj']; exact owF,
    fun _ ↦ rd_bankRows_frame35 bankL FH (fun a l u ↦ by
      rcases rd_banks n (j' : ℕ) with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega) (by
      rcases rd_banks n (j' : ℕ) with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega) cN⟩, ?_, ?_, ?_⟩
  ·
    have hb := rsV.bits.1
    have := x.isLt
    rw [FA.read (by omega) (offA _ (by omega))]
    exact rsV.bits.2 x
  ·
    show Same 176 178 m mF
    refine (FV.same fun a l u ↦ by
      unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega).trans
      ((FC.same fun a l u h ↦ (sparseCache36Writes_facts h).2.2.1
        ⟨l, by omega, by omega, by omega⟩).trans
      ((FL.same fun a l u h ↦ (rdWL36_off h).1 ⟨l, u⟩).trans (FH.same fun a l u ↦ by omega)))
  ·
    refine (FV.mono fun a h ↦ ?_).trans FA
    unfold views31Writes ctl74Item ctl74ItemLeft cstackBase at h
    unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
    omega
  ·
    refine ⟨D, fun p hp ↦ (done' p hp).1, ?_⟩
    have ckC' := ckC.trans (sparseCache36_cost_le T L u)
    unfold round36MachineCost sparseCache36Cost
    omega

public theorem round36MachineCost_reconcile {point : Fin n → ℝ × ℝ} (cgV cgP : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) :
    round36MachineCost cgV cgP T ctx L raw u j D ≤
      views33Charge T cgV ctx raw j + sparseCache36Cost T ctx +
        ∑ p ∈ selected35 ctx L,
          (piece36Calls ctx L ctx.Δ u j p
              (fun t b ↦ pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
                (fun _ _ _ ↦ []) j b u)
              (fun f I so ta ↦ conv33Charge (cgP + 3400) ctx L raw j p f I so ta) +
            piece36Extra cgP T ctx L u j p (D p).tr (D p).bdCost (D p).next) +
        ∑ p ∈ selected35 ctx L, rdGlue31 L j p + (101 * L.count + 72 * n + 216) := by
  have h : ∑ p ∈ selected35 ctx L, (piece36Bound cgP T ctx L raw u j p (D p) + rdGlue31 L j p) ≤
      ∑ p ∈ selected35 ctx L,
          (piece36Calls ctx L ctx.Δ u j p
              (fun t b ↦ pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
                (fun _ _ _ ↦ []) j b u)
              (fun f I so ta ↦ conv33Charge (cgP + 3400) ctx L raw j p f I so ta) +
            piece36Extra cgP T ctx L u j p (D p).tr (D p).bdCost (D p).next) +
        ∑ p ∈ selected35 ctx L, rdGlue31 L j p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p _ ↦ Nat.add_le_add_right
      (piece36_reconcile cgP T ctx L hv raw _ _ _ u j p (D p).tr (D p).bdCost (D p).next) _
  unfold round36MachineCost
  omega

public theorem round36_glue_le (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) :
    ∑ q ∈ selected35 ctx L, rdGlue31 L j q ≤ (selected35 ctx L).card * (1000 * (n + 1)) :=
  dr_glue_sum_le35 ctx L j

end main2

section rounds

variable {n : ℕ}

@[expose] public def Rounds36LoopSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 Ready ctx L raw u j0 ans0 m →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (loop31Writes n) m m' ∧
      ∃ Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx,
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds →
          ∀ p ∈ selected35 ctx L, Piece36Ok (Kof n) ctx L u j p (Ds j p)) ∧
        k ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round36MachineCost cgV cgP T ctx L raw u j (Ds j) else 0) + cg * (ctx.activeRounds + 1)

@[expose] public def RlInv36 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cgV cgP : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (ans0 : ℕ) (m0 : Mem (wordWidth 96 n)) (i : ℕ) (m : Mem (wordWidth 96 n))
    (a : ℕ) : Prop :=
  ∃ d, d + i = ctx.activeRounds ∧ Holds m 177 i ∧ Holds m 176 d ∧
    (∀ jj : Fin ctx.rounds, (jj : ℕ) = d →
      RoundState36 Ready ctx L raw u jj (answerAfter35 ctx L ans0 d) m) ∧
    answerAfter35 ctx L ans0 d < 2 ^ wordWidth 96 n ∧
    FrameOn (loop31Writes n) m0 m ∧
    ∃ Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx,
      (∀ jj : Fin ctx.rounds, (jj : ℕ) < d →
        ∀ p ∈ selected35 ctx L, Piece36Ok (Kof n) ctx L u jj p (Ds jj p)) ∧
      a ≤ ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < d then
        round36MachineCost cgV cgP T ctx L raw u jj (Ds jj) else 0) + 16 * d

set_option maxHeartbeats 4000000 in

public theorem rl_step36
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hD : Round36DriverSpecAt Ready bfs T Kof drv cgV cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (hR : ReadyAnsFrame74 Ready)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx} {ans0 : ℕ}
    {m0 : Mem (wordWidth 96 n)} (h32 : 32 ≤ n) (hΔ : ctx.Δ ^ 2 ≤ n) {i : ℕ}
    {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv36 Ready Kof cgV cgP T ctx L raw u ans0 m0 (i + 1) m a) :
    MemSpec (rlBody drv) m fun k m' ↦
      RlInv36 Ready Kof cgV cgP T ctx L raw u ans0 m0 i m' (a + k + 4) := by
  obtain ⟨d, hd, h177, h176, hst, hlt, F0, Ds, hDs, ha⟩ := h
  have hbig := word_big n
  have hr := ctx.activeRounds_succ_le_rounds
  obtain ⟨jd, hjd⟩ : ∃ jd : Fin ctx.rounds, (jd : ℕ) = d := ⟨⟨d, by omega⟩, rfl⟩
  subst hjd
  obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin ctx.rounds, (jd' : ℕ) = jd + 1 := ⟨⟨jd + 1, by omega⟩, rfl⟩
  have S := hst jd rfl
  have c176 : ctl74Round = 176 := rfl
  have c178 : ctl74Piece = 178 := rfl
  unfold rlBody
  refine MemSpec.bind (hD hbfs hR ctx L raw u jd jd' (answerAfter35 ctx L ans0 jd) m h32 hΔ
    (by omega) hjd' h176 hlt S) ?_
  rintro kD mD ⟨S', same, FD, D, hD', ck⟩
  have d176 : Holds mD 176 jd := Holds.of_same h176 same (by omega) (by omega) (by omega)
  have d177 : Holds mD 177 (i + 1) := Holds.of_same h177 same (by omega) (by omega) (by omega)
  refine MemSpec.mono (rlTail_spec (by omega) d176 d177) ?_
  rintro kT mT ⟨t176, t177, FT, ckT⟩
  have e2 : answerAfter35 ctx L ans0 ((jd : ℕ) + 1) =
      max (answerAfter35 ctx L ans0 jd) (roundReadout35 ctx L jd) := by
    rw [answerAfter35]
  refine ⟨(jd : ℕ) + 1, by omega, t177, t176, ?_, ?_, ?_, Function.update Ds jd D, ?_, ?_⟩
  · intro jj hjj
    have e : jj = jd' := Fin.ext (hjj.trans hjd'.symm)
    subst e
    rw [e2]
    exact rl_state_frame35 hR S' FT
  · rw [e2]
    exact rd_ans_lt35 S.static (by omega) jd hlt (selected35 ctx L) (Finset.Subset.refl _)
  · exact F0.trans ((FD.mono rl_sub_drv31).trans (FT.mono rl_sub_tail31))
  · intro jj hjj p hp
    by_cases e : jj = jd
    · rw [e, Function.update_self]
      exact hD' p hp
    · rw [Function.update_of_ne e]
      have : (jj : ℕ) ≠ jd := fun h ↦ e (Fin.ext h)
      exact hDs jj (by omega) p hp
  · have upd := rl_sum_update31
      (fun jj ↦ round36MachineCost cgV cgP T ctx L raw u jj (Function.update Ds jd D jj)) jd
    have same' : ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < (jd : ℕ) then
          round36MachineCost cgV cgP T ctx L raw u jj (Function.update Ds jd D jj) else 0) =
        ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < (jd : ℕ) then
          round36MachineCost cgV cgP T ctx L raw u jj (Ds jj) else 0) := by
      refine Finset.sum_congr rfl fun jj _ ↦ ?_
      by_cases hl : (jj : ℕ) < (jd : ℕ)
      · have ne : jj ≠ jd := fun e ↦ by rw [e] at hl; omega
        rw [ite_eq_left hl, ite_eq_left hl, Function.update_of_ne ne]
      · rw [ite_eq_right hl, ite_eq_right hl]
    have last : Function.update Ds jd D jd = D := Function.update_self jd D Ds
    beta_reduce at upd
    rw [last, same'] at upd
    rw [upd]
    omega

public theorem rounds36Of_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hD : Round36DriverSpecAt Ready bfs T Kof drv cgV cgP) (hcg : 16 ≤ cg) :
    Rounds36LoopSpecAt Ready bfs T Kof (rounds31Of drv) cgV cgP cg := by
  intro hbfs hR n ctx L raw u j0 ans0 m h32 hj0 hans hΔ2 rs
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt ctx hΔ
  have hr := ctx.activeRounds_succ_le_rounds
  have d203 : Holds m 203 ctx.activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine MemSpec.bind (rlInit_spec (by omega) d203) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv36 Ready Kof cgV cgP T ctx L raw u ans0 m ctx.activeRounds mI 0 := by
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono rl_sub_tail31,
      fun _ _ ↦ Piece36Run.dummy ctx, fun jj h ↦ absurd h (by omega), Nat.zero_le _⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame35 hR rs FI
  refine MemSpec.mono (MemSpec.whileCell_acc
    (RlInv36 Ready Kof cgV cgP T ctx L raw u ans0 m) (by omega)
    (fun i m' a h ↦ by
      obtain ⟨d, hd, h177, -⟩ := h
      exact ⟨by omega, h177⟩)
    (fun i m' a h ↦ rl_step36 hD hbfs hR h32 hΔ2 h) inv0) ?_
  rintro kL mL ⟨a', ⟨d, hd, -, -, hst, -, FL, Ds, hDs, ha⟩, ha'⟩
  have hdA : d = ctx.activeRounds := by omega
  subst hdA
  have SA := hst ⟨ctx.activeRounds, by omega⟩ rfl
  have big16 : 16 * (ctx.activeRounds + 1) ≤ cg * (ctx.activeRounds + 1) :=
    Nat.mul_le_mul_right (ctx.activeRounds + 1) hcg
  exact ⟨SA.answer, SA.static, FL, Ds, hDs, by omega⟩

public theorem rounds36_driverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hV : Round35ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round36PieceSpec Ready bfs T pieceProg Kof cgP) (hcg : 16 ≤ cg) :
    Rounds36LoopSpecAt Ready bfs T Kof (rounds31Of (round36DriverOf viewsProg bfs pieceProg))
      cgV cgP cg :=
  rounds36Of_spec (round36DriverOf_spec hV hP) hcg

end rounds

section concrete

public theorem round36Driver_spec {cgP : ℕ} (hcg : c31Const 450 300 ≤ cgP) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Round36DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) round36Driver cgV33 cgP :=
  round36DriverOf_spec (round35ViewsSpec_of_33 (round33Views_spec_of_le le_rfl))
    (piece36_spec hcg rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74 (bfsSteps74 bs74CB))

public theorem rounds36_spec {cgP cg : ℕ} (hcg : c31Const 450 300 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds36LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds36 cgV33 cgP cg :=
  rounds36Of_spec (round36Driver_spec hcg rep Cpos C1pos lin) h16

end concrete

end BeyondImp036Driver

#print axioms BeyondImp036Driver.round36Driver_eq
#print axioms BeyondImp036Driver.round36DriverOf_swap
#print axioms BeyondImp036Driver.depth36_of_state
#print axioms BeyondImp036Driver.cur36_glue
#print axioms BeyondImp036Driver.r36W_off_bank
#print axioms BeyondImp036Driver.piece36Writes_sub_dr36LW
#print axioms BeyondImp036Driver.dr36LW_sub
#print axioms BeyondImp036Driver.dr36LW_ctl
#print axioms BeyondImp036Driver.dr36LW_off_ptr
#print axioms BeyondImp036Driver.dr36LW_off_list
#print axioms BeyondImp036Driver.rdWL36_off
#print axioms BeyondImp036Driver.rdWL36_sub_round31
#print axioms BeyondImp036Driver.dr36Large_spec
#print axioms BeyondImp036Driver.rd_off_le36
#print axioms BeyondImp036Driver.rd_off_congr36
#print axioms BeyondImp036Driver.rd_done_frame36
#print axioms BeyondImp036Driver.rd_done_low36
#print axioms BeyondImp036Driver.dr36Body_spec
#print axioms BeyondImp036Driver.dr36Loop_spec
#print axioms BeyondImp036Driver.round36DriverOf_spec
#print axioms BeyondImp036Driver.round36MachineCost_reconcile
#print axioms BeyondImp036Driver.round36_glue_le
#print axioms BeyondImp036Driver.rl_step36
#print axioms BeyondImp036Driver.rounds36Of_spec
#print axioms BeyondImp036Driver.rounds36_driverOf_spec
#print axioms BeyondImp036Driver.round36Driver_spec
#print axioms BeyondImp036Driver.rounds36_spec
