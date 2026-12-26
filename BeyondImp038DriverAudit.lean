module

public import BeyondImp038PieceAudit
public import BeyondImp038NsInitAudit
public import BeyondImp037DriverAudit
public import BeyondImp037NPDriverSafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038Driver

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp033Selw BeyondImp033Piece
  BeyondImp033Views BeyondImp033Charge BeyondImp033Classify BeyondImp033Driver
  BeyondImp035Partition BeyondImp035RoundSpec BeyondImp035DriverRd BeyondImp035Spec
  BeyondImp035Flags BeyondImp035Driver31 BeyondImp035Driver
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp036Call BeyondImp036Type
  BeyondImp036RoundType BeyondImp036Piece BeyondImp036Sparse BeyondImp036Driver
  BeyondImp037Call BeyondImp037Views BeyondImp037Ledger BeyondImp037ConvCharge BeyondImp037Batch
  BeyondImp037Sparse BeyondImp037RoundType BeyondImp037Piece BeyondImp037Driver
  BeyondImp038Arena BeyondImp038NsLayout BeyondImp038DenseCallSpec BeyondImp038DenseCand
  BeyondImp038Type BeyondImp038Piece BeyondImp038NsInit

@[expose] public def round38DriverOf (viewsProg bfs pieceProg : Stmt) : Stmt :=
  round37DriverOf viewsProg bfs pieceProg

@[expose] public def round38Driver : Stmt := round38DriverOf (round37Views bfs74) bfs74 piece38

@[expose] public def rounds38 : Stmt := rounds31Of round38Driver

public theorem round38Driver_eq :
    round38Driver = round37DriverOf (round37Views bfs74) bfs74 piece38 ∧
    round37Driver = round37DriverOf (round37Views bfs74) bfs74 (piece37 bfs74) ∧
    rounds38 = rounds31Of (round37DriverOf (round37Views bfs74) bfs74 piece38) :=
  ⟨rfl, rfl, rfl⟩

section Family

variable {n : ℕ}

public theorem ownedDisj38 {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p q : Fin L.count} {g : ℕ}
    (hp : L.pieceGrpStart p ≤ g ∧ g < L.pieceGrpStart p + L.pieceGrpCount p)
    (hq : L.pieceGrpStart q ≤ g ∧ g < L.pieceGrpStart q + L.pieceGrpCount q) : q = p := by
  have hG := hv.pieceGrp_le p
  have mp : (⟨g, by omega⟩ : Fin L.G) ∈ q5PieceGroups L p := by
    simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp
  have mq : (⟨g, by omega⟩ : Fin L.G) ∈ q5PieceGroups L q := by
    simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq
  exact q5_owner_unique38 hv mp mq

@[expose] public def RoundTouch38 (L : StaticData74 n) (F₀ F : CacheFamily38)
    (S : Finset (Fin L.count)) : Prop :=
  ∀ t g, F t g = F₀ t g ∨ ((∃ q ∈ S, L.pieceGrpStart q ≤ g ∧
    g < L.pieceGrpStart q + L.pieceGrpCount q) ∧ (F t g).a = (F₀ t g).a + 1)

public theorem RoundTouch38.refl (L : StaticData74 n) (F : CacheFamily38)
    (S : Finset (Fin L.count)) : RoundTouch38 L F F S :=
  fun _ _ ↦ Or.inl rfl

public theorem RoundTouch38.step {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {F₀ F F' : CacheFamily38} {S : Finset (Fin L.count)}
    {p : Fin L.count} {σ : ℕ} (h : RoundTouch38 L F₀ F S) (hp : p ∉ S)
    (h' : PieceTouch38 L F F' p σ) : RoundTouch38 L F₀ F' (insert p S) := by
  intro t g
  rcases h' t g with e | ⟨-, l, u, a⟩
  · rw [e]
    rcases h t g with e1 | ⟨⟨q, hq, lq, uq⟩, a1⟩
    · exact Or.inl e1
    · exact Or.inr ⟨⟨q, Finset.mem_insert_of_mem hq, lq, uq⟩, a1⟩
  · rcases h t g with e1 | ⟨⟨q, hq, lq, uq⟩, -⟩
    · exact Or.inr ⟨⟨p, Finset.mem_insert_self p S, l, u⟩, by rw [a, e1]⟩
    · exact absurd ((ownedDisj38 hv ⟨l, u⟩ ⟨lq, uq⟩) ▸ hq) hp

public theorem RoundTouch38.congr {L : StaticData74 n} {F₀ F : CacheFamily38}
    {S S' : Finset (Fin L.count)} (h : RoundTouch38 L F₀ F S) (e : S = S') :
    RoundTouch38 L F₀ F S' := e ▸ h

public theorem RoundTouch38.calls_le {L : StaticData74 n} {F₀ F : CacheFamily38}
    {S : Finset (Fin L.count)} {c : ℕ} (h : RoundTouch38 L F₀ F S)
    (h₀ : ∀ t g, (F₀ t g).a ≤ c) : ∀ t g, (F t g).a ≤ c + 1 := by
  intro t g
  rcases h t g with e | ⟨-, e⟩
  · rw [e]; exact (h₀ t g).trans (Nat.le_succ c)
  · rw [e]; exact Nat.succ_le_succ (h₀ t g)

@[expose] public def potR38 (L : StaticData74 n) (σ : ℕ) (F : CacheFamily38) : ℕ :=
  ∑ p : Fin L.count, potP38 L p σ F

public theorem potR38_step {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {σ : ℕ} {F F' : CacheFamily38} {k c : ℕ}
    (h : PieceTouch38 L F F' p σ) (hk : k + potP38 L p σ F ≤ c + potP38 L p σ F') :
    k + potR38 L σ F ≤ c + potR38 L σ F' := by
  unfold potR38
  have hm : p ∈ (Finset.univ : Finset (Fin L.count)) := Finset.mem_univ p
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have e : ∑ x ∈ Finset.univ.erase p, potP38 L x σ F' = ∑ x ∈ Finset.univ.erase p, potP38 L x σ F :=
    Finset.sum_congr rfl fun x hx ↦ potP38_other_piece h fun g hg hin ↦ by
      have mp : g ∈ q5PieceGroups L p := by
        simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hin
      exact Finset.ne_of_mem_erase hx (q5_owner_unique38 hv mp hg)
  rw [e]
  omega

public theorem potR38_init (L : StaticData74 n) (σ : ℕ) : potR38 L σ CacheFamily38.init = 0 := by
  simp [potR38, potP38, pot38, CacheFamily38.init, nsPot38,
    BeyondImp038PotentialBridge.realEntries38, BeyondImp038PersistentOr.PState.empty]

end Family

section Rec

variable {n : ℕ}

@[expose] public def Piece38Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece36Run ctx) : Prop :=
  (∀ t, Type38Rec K ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j p t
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

@[expose] public noncomputable def piece38Bound (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (X : Piece36Run ctx) : ℕ :=
  piece38Cost cg ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j p
    X.tr X.bdCost X.next

@[expose] public def RdDone38 (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) (k : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ q ∈ donePieces35 ctx L k, Piece38Ok K ctx L u j q (D q) ∧
    Holds m (regionBase n (bank74 (j + 1)) + q) (rdOff36 D q) ∧
    RowList74 m (regionBase n (bank74 (j + 1)) + rdOff36 D q) (L.pieceRows74 q (D q).next)

variable {ctx : Section74Context n} {L : StaticData74 n}

public theorem rd_done_frame38 {K : RoundConsts74} {u : Draws33 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece36Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone38 K ctx L u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hB : regionBase n (bank74 (j + 1)) + seg n ≤ 2 ^ wordWidth 96 n)
    (hoff : rdOff36 D k ≤ seg n)
    (hWp : ∀ q ∈ donePieces35 ctx L k, ¬ W (regionBase n (bank74 (j + 1)) + q))
    (hWl : ∀ a, regionBase n (bank74 (j + 1)) + bankTable74 n ≤ a →
      a < regionBase n (bank74 (j + 1)) + rdOff36 D k → ¬ W a) :
    RdDone38 K ctx L u j D k m' := by
  intro q hq
  obtain ⟨ok, hh, lst⟩ := h q hq
  have le := rd_off_le36 (D := D) hq
  have qlt := q.isLt
  have lo : bankTable74 n ≤ rdOff36 D q := Nat.le_add_right _ _
  unfold bankTable74 at lo hWl
  refine ⟨ok, rd_hold F hh (by omega) (hWp q hq), lst.of_same (F.same fun a l u ↦ hWl a
    (by omega) (by unfold pieceCells36 at le; omega))⟩

public theorem rd_done_low38 {K : RoundConsts74} {u : Draws33 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece36Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone38 K ctx L u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hoff : rdOff36 D k ≤ seg n) (hW : ∀ a, W a → a < 256) :
    RdDone38 K ctx L u j D k m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have banks := rd_banks n j
  refine rd_done_frame38 h F cN (by omega) hoff (fun q _ hw ↦ ?_) (fun a l _ hw ↦ ?_)
  · have := hW _ hw
    omega
  · have := hW _ hw
    omega

public theorem round31_low38 {a : ℕ} (h : round31Writes n a) : a < segBase n arenaSeg38 := by
  by_contra hc
  exact (arena38_not_037 (n := n) (by omega)).2.1 h

public theorem loop31_low38 {a : ℕ} (h : loop31Writes n a) : a < segBase n arenaSeg38 := by
  by_contra hc
  exact (arena38_not_037 (n := n) (by omega)).1 h

public theorem arenaW38_iff {a : ℕ} : arenaW38 n a ↔ 37 * seg n ≤ a ∧ a < 39 * seg n := by
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have e39 : segBase n (wsSeg38 + 1) = 39 * seg n := rfl
  unfold arenaW38
  rw [e37, e39]

@[expose] public def dr38W0 (n a : ℕ) : Prop :=
  (a < 176 ∨ a = 181 ∨ (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
    (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) ∨
    (regionBase n .views + n ≤ a ∧ a < regionBase n .views + n + n)

end Rec

section piece

variable {n : ℕ}

set_option maxHeartbeats 1000000 in

public theorem dr38Large_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {ctx : Section74Context n}
    {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    {F₀ : CacheFamily38}
    (npos : 0 < n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hp : p ∈ selected35 ctx L) (cur : Cur37 Ready ctx L (fun _ _ ↦ []) u j m)
    (hbank : 0 < (j : ℕ) → BankRows35 ctx L m (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec (dr31Large pieceProg) m fun k m' ↦ ∃ (X : Piece36Run ctx) (F : CacheFamily38),
      Piece38Ok (Kof n) ctx L u j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p X.next) ∧
      Holds m' 180 (c + pieceCells36 L p X) ∧
      Holds m' 208 (max ans (pieceReadout74 ctx L j p)) ∧
      Cur37 Ready ctx L (fun _ _ ↦ []) u j m' ∧
      CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧
      FrameOn (fun a ↦ dr36LW n j p c a ∨ arenaW38 n a) m m' ∧
      k + potP38 L p ctx.σ F₀ ≤ piece38Bound cgP ctx L u j p X +
        ((if (j : ℕ) = 0 then 185 * (L.piece p).card + 36 * n + 200 else 0) + 133 * n + 600) +
        potP38 L p ctx.σ F := by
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
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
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
    have ow : OrderWords31 m (lay31OrdSlot n 0) (prevOrder33 ctx u j) := K.orders.1
    refine MemSpec.bind (rd_ite_zero (Q := fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 (prevOrder33 ctx u j) (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' ctx L ∧
      FrameOn (dr38W0 n) m m' ∧ k ≤ 169 * n + 185 * (L.piece p).card + 618) c0 ?_ (by omega)) ?_
    · refine MemSpec.bind (dr31PrevCopy_spec st K.dir ow) ?_
      rintro k₁ m₁ ⟨pw, F₁, ck₁⟩
      have st₁ := pc_static st F₁ (fun a h ↦ by omega)
      refine MemSpec.mono (dr_rdStart_spec35 st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · unfold dr38W0; omega
      · unfold dr38W0; omega
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, -, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p (prevOrder33 ctx u j) (pieceGround74 ctx L p) ctx.E ctx.Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ dr38W0 n a := fun a ha ↦ by
      unfold dr38W0; omega
    have cur₁ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₁ := cur37_glue hbfs cur F₁ fun a h ↦ by
      unfold dr38W0 at h; omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by unfold dr38W0 at h; omega
    refine MemSpec.mono (hP hbfs ha ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 (prevOrder33 ctx u j) (pieceGround74 ctx L p) ctx.E ctx.Δ) F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp hΔ cur₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts35 st hp j hj0 (prevOrder33 ctx u j) v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega))) cache₁ calls) ?_
    rintro k m' ⟨tr, o13, bd, next, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, cur', cache', touch',
      h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, F, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, cur', cache', touch',
      ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans
        (h15.mono fun a h ↦ h.imp_left fun h ↦ piece36Writes_sub_dr36LW h)
      unfold dr38W0 at h
      left
      left
      left
      unfold dr31LW
      omega
    · rw [ite_eq_left hj0]
      have : k + potP38 L p ctx.σ F₀ ≤ piece38Bound cgP ctx L u j p ⟨tr, o13, bd, next⟩ +
          potP38 L p ctx.σ F := h16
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
    have cur₁ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₁ := cur37_glue hbfs cur F₁ fun a h ↦ by
      omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
    refine MemSpec.mono (hP hbfs ha ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n (bank74 j) + o) c ans row F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp hΔ
      cur₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega)) cache₁ calls) ?_
    rintro k m' ⟨tr, o13, bd, next, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, cur', cache', touch',
      h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, F, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, cur', cache', touch',
      ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans
        (h15.mono fun a h ↦ h.imp_left fun h ↦ piece36Writes_sub_dr36LW h)
      left
      left
      left
      unfold dr31LW
      omega
    · rw [ite_eq_right (by omega)]
      have : k + potP38 L p ctx.σ F₀ ≤ piece38Bound cgP ctx L u j p ⟨tr, o13, bd, next⟩ +
          potP38 L p ctx.σ F := h16
      omega

end piece

section loop

variable {n : ℕ}

@[expose] public def RdInv38 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cgP : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (ans : ℕ) (mv : Mem (wordWidth 96 n))
    (F₀ : CacheFamily38) (r : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  r ≤ L.count ∧ Holds m 179 r ∧ Holds m 178 (L.count - r) ∧
  Cur37 Ready ctx L (fun _ _ ↦ []) u j m ∧ FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m ∧
  ∃ (D : Fin L.count → Piece36Run ctx) (F : CacheFamily38),
    RdDone38 (Kof n) ctx L u j D (L.count - r) m ∧
    Holds m 180 (rdOff36 D (L.count - r)) ∧
    Holds m 208 (max ans ((donePieces35 ctx L (L.count - r)).sup (pieceReadout74 ctx L j))) ∧
    CacheFamilyOK38 ctx L F m ∧ RoundTouch38 L F₀ F (donePieces35 ctx L (L.count - r)) ∧
    a + potR38 L ctx.σ F₀ ≤ ∑ q ∈ donePieces35 ctx L (L.count - r),
      (piece38Bound cgP ctx L u j q (D q) + rdGlue31 L j q) + 101 * (L.count - r) +
      potR38 L ctx.σ F

variable {ctx : Section74Context n} {L : StaticData74 n}

set_option maxHeartbeats 1000000 in

public theorem dr38Body_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38}
    (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hΔn : ctx.Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv38 Ready Kof cgP ctx L u j ans mv F₀ (r + 1) m a) :
    MemSpec (dr35Body pieceProg) m fun k m' ↦
      RdInv38 Ready Kof cgP ctx L u j ans mv F₀ r m' (a + k + 4) := by
  obtain ⟨hr, h179, h178, cur, Fm, D, F, done, h180, h208, cache, touch, hacc⟩ := inv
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
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have K := cur.keep
  have st := K.static
  have hv := st.valid
  have cN := st.valid.count_le
  have banks := rd_banks n j
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = L.count - (r + 1) := ⟨_, rfl⟩
  rw [← hp0] at h178 done h180 h208 hacc touch
  have hp0lt : p0 < L.count := by omega
  obtain ⟨p, pp⟩ : ∃ p : Fin L.count, (p : ℕ) = p0 := ⟨⟨p0, hp0lt⟩, rfl⟩
  have e1 : L.count - r = p0 + 1 := by omega
  have c178 : Holds m 178 (p : ℕ) := by rw [pp]; exact h178
  have h176 : Holds m 176 j := rd_hold Fm v176 (by omega) fun h ↦ h.elim
    (fun h ↦ (rdWL36_off h).1 (by omega)) (fun h ↦ by rw [arenaW38_iff] at h; omega)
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
  have cur₁ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₁ := cur37_glue hbfs cur F₁ fun a h ↦ by
    omega
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
  have FW₁ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₁ :=
    Fm.trans (F₁.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
  by_cases hl : p ∈ selected35 ctx L
  ·
    rw [ite_eq_left hl] at h150
    have ans' := rd_ans_lt35 st npos j hans (donePieces35 ctx L p0)
      (fun q hq ↦ (rd_mem_done35.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows35 ctx L m₁ (bank74 j) (prevOrder33 ctx u j)
        (fun p v ↦ clipRow74 ctx L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame35 (vbank hj) FW₁
        (fun a l u h ↦ h.elim (fun h ↦ (rdWL36_off h).2.2 hj ⟨l, u⟩)
          (fun h ↦ by rw [arenaW38_iff] at h; omega)) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    have calls : ∀ t g : ℕ, (F t g).a ≤ 5 * zz38 n := fun t g ↦
      calls38_of_round (j := j) (touch.calls_le hcalls t g) hΔ h32
    refine MemSpec.bind (rd_ite_nonzero h150 one_pos (by omega)
      (dr38Large_spec hP hbfs ha npos hΔ hl cur₁ bank₁ (by unfold bankTable74; omega) cHi
        (rd_hold F₁ h176 (by omega) (by omega)) g178
        (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans'
        cache₁ calls)
      (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, X, F', ok, hptr, lst, h180₂, h208₂, cur₂, cache₂, ptouch, F₂, ck₂⟩
    have nA : ∀ a, a < 36 * seg n → ¬ arenaW38 n a := fun a h ha ↦ by
      rw [arenaW38_iff] at ha; omega
    have h178₂ : Holds m₂ 178 p0 :=
      rd_hold F₂ (rd_hold F₁ h178 (by omega) (by omega)) (by omega)
        fun h ↦ h.elim dr36LW_ctl.1 (nA _ (by omega))
    have h179₂ : Holds m₂ 179 (r + 1) :=
      rd_hold F₂ (rd_hold F₁ h179 (by omega) (by omega)) (by omega)
        fun h ↦ h.elim dr36LW_ctl.2 (nA _ (by omega))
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
    have pn : (p : ℕ) < seg n := by omega
    have FW₃ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₃ :=
      (FW₁.trans (F₂.mono fun a h ↦ h.imp_left (dr36LW_sub pn))).trans
        (F₃.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
    have cur₃ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₃ := cur37_glue hbfs cur₂ F₃
      fun a h ↦ by omega
    have cache₃ := cacheFamilyOK38_frame_low cache₂ F₃ fun a h ↦ by omega
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, cur₃, FW₃, Function.update D p X, F',
      ?_, ?_, ?_, cache₃, ?_, ?_⟩
    ·
      have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨
          (dr36LW n j p (rdOff36 D p0) a ∨ arenaW38 n a) ∨ a = 178 ∨ a = 179) m m₃ :=
        ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
          (F₃.mono fun a h ↦ Or.inr (Or.inr h))
      have bigB : 256 ≤ regionBase n (bank74 (j + 1)) := by omega
      have old := rd_done_frame38 done W13 cN (by omega) (by omega)
        (fun q hq h ↦ by
          have hq1 := (rd_mem_done35.mp hq).2
          have hq2 := q.isLt
          rcases h with h | (h | h) | h
          · omega
          · exact dr36LW_off_ptr (by omega) (fun e ↦ by rw [e] at hq1; omega) cLo h
          · exact nA _ (by omega) h
          · omega)
        (fun a l u h ↦ by
          unfold bankTable74 at l
          rcases h with h | (h | h) | h
          · omega
          · exact dr36LW_off_list (by omega) (by omega) l u h
          · exact nA _ (by omega) h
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
    · rw [doneEq]
      exact touch.step hv notp ptouch
    · have hR := potR38_step hv ptouch ck₂
      rw [doneEq, Finset.sum_insert notp, eX,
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
    have FW₃ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₃ :=
      FW₁.trans (F₃.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
    have cur₃ : Cur37 Ready ctx L (fun _ _ ↦ []) u j m₃ := cur37_glue hbfs cur₁ F₃
      fun a h ↦ by omega
    have cache₃ := cacheFamilyOK38_frame_low cache₁ F₃ fun a h ↦ by omega
    have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨ a = 178 ∨ a = 179)
        m m₃ := (F₁.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ Or.inr h)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, cur₃, FW₃, D, F, ?_, ?_, ?_, cache₃, ?_,
      ?_⟩
    · have old := rd_done_low38 done W13 cN (le_trans (Nat.le_add_right _ _) cHi)
        (fun a h ↦ by rcases h with (h | h | h | h) | h | h <;> omega)
      unfold RdDone38 at old ⊢
      rw [doneEq]
      exact old
    · rw [offEq]
      exact rd_hold W13 h180 (by omega) (by omega)
    · rw [doneEq]
      exact rd_hold W13 h208 (by omega) (by omega)
    · rw [doneEq]; exact touch
    · rw [doneEq]
      omega

public theorem dr38Loop_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38}
    (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hΔn : ctx.Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {m : Mem (wordWidth 96 n)}
    (inv0 : RdInv38 Ready Kof cgP ctx L u j ans mv F₀ L.count m 0) :
    MemSpec (whileCell 179 (dr35Body pieceProg)) m fun k m' ↦
      ∃ a', RdInv38 Ready Kof cgP ctx L u j ans mv F₀ 0 m' a' ∧ a' + 3 = 0 + k := by
  have hbig := word_big n
  exact MemSpec.whileCell_acc (RdInv38 Ready Kof cgP ctx L u j ans mv F₀) (by omega)
    (fun i m' a h ↦ ⟨by have := h.2.2.2.1.keep.static.valid.count_le; have := h.1; omega,
      h.2.1⟩)
    (fun i m' a h ↦ dr38Body_spec hP hbfs ha npos h32 hΔ hΔn hans v176 vbank hcalls h) inv0

end loop

section main

variable {n : ℕ}

@[expose] public noncomputable def round38MachineCost (cgV cgP : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) : ℕ :=
  views37Det T cgV ctx j + sparseCache36Cost T ctx +
    ∑ p ∈ selected35 ctx L, (piece38Bound cgP ctx L u j p (D p) + rdGlue31 L j p) +
    (101 * L.count + 72 * n + 216)

public theorem views31_round31_38 {a : ℕ} (h : views31Writes n a) : round31Writes n a := by
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have vv : regionBase n .views = 8 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  unfold views31Writes ctl74Item ctl74ItemLeft cstackBase at h
  unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
  omega

end main

section Specs

@[expose] public def Round38DriverSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → ctx.Δ ^ 2 ≤ n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState36 Ready ctx L raw u j ans m →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ j) →
    MemSpec prog m fun k m' ↦
      RoundState36 Ready ctx L raw u j' (max ans (roundReadout35 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧
      FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (D : Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (D p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ RoundTouch38 L F₀ F (selected35 ctx L) ∧
        k + potR38 L ctx.σ F₀ ≤ round38MachineCost cgV cgP T ctx L u j D + potR38 L ctx.σ F

end Specs

section main2

variable {n : ℕ}

set_option maxHeartbeats 1000000 in

public theorem round38DriverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hV : Round37ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) :
    Round38DriverSpecAt Ready bfs T Kof (round38DriverOf viewsProg bfs pieceProg) cgV cgP := by
  intro hbfs hR n ctx L raw u j j' ans F₀ m h32 hΔ hj hj' h176 hans rs cache hcalls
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
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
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
  have nA : ∀ a, a < 36 * seg n → ¬ arenaW38 n a := fun a h ha ↦ by
    rw [arenaW38_iff] at ha; omega
  unfold round38DriverOf round37DriverOf

  refine MemSpec.bind (hV hbfs ctx L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, K0, FV, ckV⟩
  have cN := rsV.static.valid.count_le
  have hv := rsV.static.valid
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)
  have cacheV := cacheFamilyOK38_frame_low cache FV fun a h ↦
    round31_low38 (views31_round31_38 h)

  refine MemSpec.bind (sparseCache37_spec hbfs rsV.ready K0 rsV.draws v176 hd hΔ h32) ?_
  rintro kC mc ⟨curC, -, -, -, keepC, FC, -, ckC⟩
  have cacheC := cacheFamilyOK38_frame_low cacheV FC fun a h ↦
    round31_low38 (sparseCache36Writes_facts h).1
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
  have FWI : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mc mI :=
    FI.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega)))
  have curI : Cur37 Ready ctx L (fun _ _ ↦ []) u j mI := cur37_glue hbfs curC FI fun a h ↦ by
    omega
  have cacheI := cacheFamilyOK38_frame_low cacheC FI fun a h ↦ by omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI c208 (by omega) (by omega)
  have inv0 : RdInv38 Ready Kof cgP ctx L u j ans mc F₀ L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, curI, FWI,
      fun _ ↦ Piece36Run.dummy ctx, F₀, ?_, ?_, ?_, cacheI, RoundTouch38.refl _ _ _, ?_⟩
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
    · rw [Nat.sub_self, rd_done_zero35, Finset.sum_empty]

  refine MemSpec.bind (dr38Loop_spec hP hbfs hR npos h32 hΔ hΔn hans c176 bankC hcalls inv0) ?_
  rintro kL mL ⟨a', ⟨-, -, -, curL, FL, D, F, done, -, h208L, cacheL, touchL, ha⟩, ha'⟩
  rw [Nat.sub_zero, rd_done_count35] at h208L ha touchL
  have KL := curL.keep
  have stL := KL.static
  have hσ := stL.sigma_eq
  have done' : ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (D p) ∧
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
  have FH31 : FrameOn (round31Writes n) mL mF :=
    FH.mono fun a h ↦ by unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase; omega
  have cacheF := cacheFamilyOK38_frame_low cacheL FH31 fun a h ↦ round31_low38 h
  have F31 : FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) mc mF :=
    (FL.mono fun a h ↦ h.imp_left rdWL36_sub_round31).trans (FH31.mono fun a h ↦ Or.inl h)
  have FC31 : FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) mv mc :=
    FC.mono fun a h ↦ Or.inl (sparseCache36Writes_facts h).1
  have FA : FrameOn (fun a ↦ round31Writes n a ∨ arenaW38 n a) mv mF := FC31.trans F31
  have offA : ∀ a, (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∨ (seg n ≤ a ∧ a < 4 * seg n) ∨
      (27 * seg n ≤ a ∧ a < 28 * seg n) → ¬ (round31Writes n a ∨ arenaW38 n a) :=
    fun a h hw ↦ hw.elim (writes31_keep n a (by
      show (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∨ (segBase n 1 ≤ a ∧ a < segBase n 4) ∨
        (segBase n 27 ≤ a ∧ a < segBase n 28)
      omega)).1 (nA a (by omega))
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
      ((FL.same fun a l u h ↦ h.elim (fun h ↦ (rdWL36_off h).1 ⟨l, u⟩) (nA a (by omega))).trans
        (FH.same fun a l u ↦ by omega)))
  ·
    exact (FV.mono fun a h ↦ Or.inl (views31_round31_38 h)).trans FA
  ·
    refine ⟨D, F, fun p hp ↦ (done' p hp).1, cacheF, touchL, ?_⟩
    have ckC' := ckC.trans (sparseCache36_cost_le T L u)
    unfold round38MachineCost sparseCache36Cost
    omega

end main2

section rounds

variable {n : ℕ}

@[expose] public def Rounds38LoopSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cgV cgP cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState36 Ready ctx L raw u j0 ans0 m →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a = 0) →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds →
          ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u j p (Ds j p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) ∧
        k + potR38 L ctx.σ F₀ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV cgP T ctx L u j (Ds j) else 0) + cg * (ctx.activeRounds + 1) +
          potR38 L ctx.σ F

@[expose] public def RlInv38 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cgV cgP : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (ans0 : ℕ) (F₀ : CacheFamily38) (m0 : Mem (wordWidth 96 n)) (i : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ d, d + i = ctx.activeRounds ∧ Holds m 177 i ∧ Holds m 176 d ∧
    (∀ jj : Fin ctx.rounds, (jj : ℕ) = d →
      RoundState36 Ready ctx L raw u jj (answerAfter35 ctx L ans0 d) m) ∧
    answerAfter35 ctx L ans0 d < 2 ^ wordWidth 96 n ∧
    FrameOn (fun a ↦ loop31Writes n a ∨ arenaW38 n a) m0 m ∧
    ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
      (∀ jj : Fin ctx.rounds, (jj : ℕ) < d →
        ∀ p ∈ selected35 ctx L, Piece38Ok (Kof n) ctx L u jj p (Ds jj p)) ∧
      CacheFamilyOK38 ctx L F m ∧ (∀ t g : ℕ, (F t g).a ≤ d) ∧
      a + potR38 L ctx.σ F₀ ≤ ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < d then
        round38MachineCost cgV cgP T ctx L u jj (Ds jj) else 0) + 16 * d + potR38 L ctx.σ F

set_option maxHeartbeats 400000 in

public theorem rl_step38
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hD : Round38DriverSpecAt Ready bfs T Kof drv cgV cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (hR : ReadyAnsFrame74 Ready)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx} {ans0 : ℕ}
    {F₀ : CacheFamily38}
    {m0 : Mem (wordWidth 96 n)} (h32 : 32 ≤ n) (hΔ : ctx.Δ ^ 2 ≤ n) {i : ℕ}
    {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv38 Ready Kof cgV cgP T ctx L raw u ans0 F₀ m0 (i + 1) m a) :
    MemSpec (rlBody drv) m fun k m' ↦
      RlInv38 Ready Kof cgV cgP T ctx L raw u ans0 F₀ m0 i m' (a + k + 4) := by
  obtain ⟨d, hd, h177, h176, hst, hlt, F0, Ds, F, hDs, cache, hcalls, ha⟩ := h
  have hbig := word_big n
  have hr := ctx.activeRounds_succ_le_rounds
  obtain ⟨jd, hjd⟩ : ∃ jd : Fin ctx.rounds, (jd : ℕ) = d := ⟨⟨d, by omega⟩, rfl⟩
  subst hjd
  obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin ctx.rounds, (jd' : ℕ) = jd + 1 := ⟨⟨jd + 1, by omega⟩, rfl⟩
  have S := hst jd rfl
  have c176 : ctl74Round = 176 := rfl
  have c178 : ctl74Piece = 178 := rfl
  unfold rlBody
  refine MemSpec.bind (hD hbfs hR ctx L raw u jd jd' (answerAfter35 ctx L ans0 jd) F m h32 hΔ
    (by omega) hjd' h176 hlt S cache hcalls) ?_
  rintro kD mD ⟨S', same, FD, D, F', hD', cacheD, touchD, ck⟩
  have d176 : Holds mD 176 jd := Holds.of_same h176 same (by omega) (by omega) (by omega)
  have d177 : Holds mD 177 (i + 1) := Holds.of_same h177 same (by omega) (by omega) (by omega)
  refine MemSpec.mono (rlTail_spec (by omega) d176 d177) ?_
  rintro kT mT ⟨t176, t177, FT, ckT⟩
  have e2 : answerAfter35 ctx L ans0 ((jd : ℕ) + 1) =
      max (answerAfter35 ctx L ans0 jd) (roundReadout35 ctx L jd) := by
    rw [answerAfter35]
  refine ⟨(jd : ℕ) + 1, by omega, t177, t176, ?_, ?_, ?_, Function.update Ds jd D, F', ?_,
    cacheFamilyOK38_frame_low cacheD FT fun a h ↦ loop31_low38 (rl_sub_tail31 a h),
    touchD.calls_le hcalls, ?_⟩
  · intro jj hjj
    have e : jj = jd' := Fin.ext (hjj.trans hjd'.symm)
    subst e
    rw [e2]
    exact rl_state_frame35 hR S' FT
  · rw [e2]
    exact rd_ans_lt35 S.static (by omega) jd hlt (selected35 ctx L) (Finset.Subset.refl _)
  · exact F0.trans ((FD.mono fun a h ↦ h.imp_left (rl_sub_drv31 a)).trans
      (FT.mono fun a h ↦ Or.inl (rl_sub_tail31 a h)))
  · intro jj hjj p hp
    by_cases e : jj = jd
    · rw [e, Function.update_self]
      exact hD' p hp
    · rw [Function.update_of_ne e]
      have : (jj : ℕ) ≠ jd := fun h ↦ e (Fin.ext h)
      exact hDs jj (by omega) p hp
  · have upd := rl_sum_update31
      (fun jj ↦ round38MachineCost cgV cgP T ctx L u jj (Function.update Ds jd D jj)) jd
    have same' : ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < (jd : ℕ) then
          round38MachineCost cgV cgP T ctx L u jj (Function.update Ds jd D jj) else 0) =
        ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < (jd : ℕ) then
          round38MachineCost cgV cgP T ctx L u jj (Ds jj) else 0) := by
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

public theorem rounds38Of_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hD : Round38DriverSpecAt Ready bfs T Kof drv cgV cgP) (hcg : 16 ≤ cg) :
    Rounds38LoopSpecAt Ready bfs T Kof (rounds31Of drv) cgV cgP cg := by
  intro hbfs hR n ctx L raw u j0 ans0 F₀ m h32 hj0 hans hΔ2 rs cache h0
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt ctx hΔ
  have hr := ctx.activeRounds_succ_le_rounds
  have d203 : Holds m 203 ctx.activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine MemSpec.bind (rlInit_spec (by omega) d203) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv38 Ready Kof cgV cgP T ctx L raw u ans0 F₀ m ctx.activeRounds mI 0 := by
    have z : ∑ jj : Fin ctx.rounds, (if (jj : ℕ) < 0 then
        round38MachineCost cgV cgP T ctx L u jj ((fun _ _ ↦ Piece36Run.dummy ctx) jj) else 0) =
        0 := Finset.sum_eq_zero fun jj _ ↦ by simp
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono fun a h ↦ Or.inl (rl_sub_tail31 a h),
      fun _ _ ↦ Piece36Run.dummy ctx, F₀, fun jj h ↦ absurd h (by omega),
      cacheFamilyOK38_frame_low cache FI fun a h ↦ loop31_low38 (rl_sub_tail31 a h),
      fun t g ↦ (h0 t g).le, by rw [z]⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame35 hR rs FI
  refine MemSpec.mono (MemSpec.whileCell_acc
    (RlInv38 Ready Kof cgV cgP T ctx L raw u ans0 F₀ m) (by omega)
    (fun i m' a h ↦ by
      obtain ⟨d, hd, h177, -⟩ := h
      exact ⟨by omega, h177⟩)
    (fun i m' a h ↦ rl_step38 hD hbfs hR h32 hΔ2 h) inv0) ?_
  rintro kL mL ⟨a', ⟨d, hd, -, -, hst, -, FL, Ds, F, hDs, cacheL, callsL, ha⟩, ha'⟩
  have hdA : d = ctx.activeRounds := by omega
  subst hdA
  have SA := hst ⟨ctx.activeRounds, by omega⟩ rfl
  have big16 : 16 * (ctx.activeRounds + 1) ≤ cg * (ctx.activeRounds + 1) :=
    Nat.mul_le_mul_right (ctx.activeRounds + 1) hcg
  refine ⟨SA.answer, SA.static, FL, Ds, F,
    hDs, cacheL, callsL, by omega⟩

public theorem rounds38_driverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hV : Round37ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) (hcg : 16 ≤ cg) :
    Rounds38LoopSpecAt Ready bfs T Kof (rounds31Of (round38DriverOf viewsProg bfs pieceProg))
      cgV cgP cg :=
  rounds38Of_spec (round38DriverOf_spec hV hP) hcg

end rounds

section concrete

variable {n : ℕ}

public theorem round38Driver_spec {cgP : ℕ} (hcg : 2000 ≤ cgP) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Round38DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) round38Driver cgV33 cgP :=
  round38DriverOf_spec (round37Views_meets (by unfold cgV33; omega))
    (piece38_spec hcg rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74 (bfsSteps74 bs74CB))

public theorem rounds38_spec {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    Rounds38LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds38 cgV33 cgP cg :=
  rounds38Of_spec (round38Driver_spec hcg rep Cpos C1pos lin) h16

public theorem nsInit_rounds38 {cgP cg : ℕ} (hcg : 2000 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)) (hn : 32 ≤ n)
    (hj : (j0 : ℕ) = 0) (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : ctx.Δ ^ 2 ≤ n)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m) :
    MemSpec (.seq nsInitAll38 rounds38) m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ NsInitW38 n a ∨ loop31Writes n a ∨ arenaW38 n a) m m' ∧
      ∃ (Ds : Fin ctx.rounds → Fin L.count → Piece36Run ctx) (F : CacheFamily38),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
          Piece38Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (Ds j p)) ∧
        CacheFamilyOK38 ctx L F m' ∧ (∀ t g : ℕ, (F t g).a ≤ ctx.activeRounds) ∧
        k ≤ nsInitCost38 n L ctx.Δ + ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round38MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds j) else 0) +
          cg * (ctx.activeRounds + 1) + potR38 L ctx.σ F := by
  refine MemSpec.bind (nsInitAll38_spec hn hΔ rs.static) ?_
  rintro k1 m1 ⟨ok, -, F1, hk1⟩
  refine MemSpec.mono (rounds38_spec hcg h16 rep Cpos C1pos lin bfs74_seeds bfsReady74_ansFrame
    ctx L raw u j0 ans0 CacheFamily38.init m1 hn hj hans hΔ (roundState36_nsInit38 hn hj rs F1)
    ok fun _ _ ↦ rfl) ?_
  rintro k2 m2 ⟨hans2, st2, F2, Ds, F, hDs, ok2, calls2, hk2⟩
  rw [potR38_init] at hk2
  exact ⟨hans2, st2, (F1.mono fun a h ↦ Or.inl h).trans (F2.mono fun a h ↦ Or.inr h), Ds, F,
    hDs, ok2, calls2, by omega⟩

end concrete

section Safe

variable {n : ℕ}
open UDG.Spec BeyondImp037Param BeyondImp037NPDriverSafe BeyondImp037NPSparseSafe

@[expose] public def Round38PieceSafe
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (main37Ctx point L)) (j : Fin (main37Ctx point L).rounds) (p : Fin L.count)
    (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 (main37Ctx point L) L → (main37Ctx point L).Δ ^ 2 ≤ n →
    Cur37 Ready (main37Ctx point L) L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main37Ctx point L) u j)
      (pieceGround74 (main37Ctx point L) L p)
      (clipRow74 (main37Ctx point L) L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    CacheFamilyOK38 (main37Ctx point L) L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    SafeAtG (BaselineEntry37 point) prog m

@[expose] public def Round38DriverSafe (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    (u : Draws33 (main37Ctx point L)) (j j' : Fin (main37Ctx point L).rounds) (ans : ℕ)
    (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (main37Ctx point L).Δ ^ 2 ≤ n → (j : ℕ) < (main37Ctx point L).activeRounds →
    (j' : ℕ) = j + 1 → Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L raw u j ans m →
    CacheFamilyOK38 (main37Ctx point L) L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ j) →
    SafeAtG (BaselineEntry37 point) prog m

@[expose] public def Rounds38LoopSafe (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    (u : Draws33 (main37Ctx point L)) (j0 : Fin (main37Ctx point L).rounds) (ans0 : ℕ)
    (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → (main37Ctx point L).Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L raw u j0 ans0 m →
    CacheFamilyOK38 (main37Ctx point L) L F₀ m → (∀ t g : ℕ, (F₀ t g).a = 0) →
    SafeAtG (BaselineEntry37 point) prog m

public theorem round38PieceSafe_piece38 {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) : Round38PieceSafe Ready bfs T piece38 := by
  intro hbfs n point L padS u j p Sb c ans prow F₀ m c176 hans npos hp hΔ cur bLo bHi plist
    pfacts cLo cHi c178 c181 c180 c208 cache calls
  exact piece38_safe rep Cpos C1pos lin Tq hbfs c176 hans npos hp hΔ cur bLo bHi plist pfacts
    cLo cHi c178 c181 c180 c208 cache calls

set_option maxHeartbeats 1000000 in

public theorem dr38Large_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (hS : Round38PieceSafe Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ} {F₀ : CacheFamily38}
    (npos : 0 < n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hp : p ∈ selected35 (main37Ctx point L) L)
    (cur : Cur37 Ready (main37Ctx point L) L (fun _ _ ↦ []) u j m)
    (hbank : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L m (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n)
    (cache : CacheFamilyOK38 (main37Ctx point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (BaselineEntry37 point) (dr31Large pieceProg) m := by
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have nv : regionBase n .next = 10 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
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
    have ow : OrderWords31 m (lay31OrdSlot n 0) (prevOrder33 (main37Ctx point L) u j) :=
      K.orders.1
    have hI : MemSpec (iteCell 176 (.seq dr31PrevCopy rdStart) rdLoad) m fun k m' ↦
        ∃ k₀, k = k₀ + 4 ∧ (RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
          (startRow74 (prevOrder33 (main37Ctx point L) u j) (pieceGround74 (main37Ctx point L) L p)
            (main37Ctx point L).E (main37Ctx point L).Δ)) ∧
        Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' (main37Ctx point L) L ∧
        FrameOn (dr38W0 n) m m' ∧ k₀ ≤ 169 * n + 185 * (L.piece p).card + 618) := by
      refine rd_ite_zero c0 ?_ (by omega)
      refine MemSpec.bind (dr31PrevCopy_spec st K.dir ow) ?_
      rintro k₁ m₁ ⟨pw, F₁, ck₁⟩
      have st₁ := pc_static st F₁ (fun a h ↦ by omega)
      refine MemSpec.mono (dr_rdStart_spec35 st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · unfold dr38W0; omega
      · unfold dr38W0; omega
    refine SafeAtG.bind hI (SafeAtG.of_realFree_memSpec rfl hI) ?_
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, st₁, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p (prevOrder33 (main37Ctx point L) u j)
      (pieceGround74 (main37Ctx point L) L p) (main37Ctx point L).E (main37Ctx point L).Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ dr38W0 n a := fun a ha ↦ by
      unfold dr38W0; omega
    have cur₁ : Cur37 Ready (main37Ctx point L) L (fun _ _ ↦ []) u j m₁ :=
      cur37_glue hbfs cur F₁ fun a h ↦ by unfold dr38W0 at h; omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by unfold dr38W0 at h; omega
    exact hS hbfs point L (fun _ _ ↦ []) u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 (prevOrder33 (main37Ctx point L) u j) (pieceGround74 (main37Ctx point L) L p)
        (main37Ctx point L).E (main37Ctx point L).Δ) F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp hΔ cur₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts35 st hp j hj0 (prevOrder33 (main37Ctx point L) u j) v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega))) cache₁ calls
  ·
    have hjw : (j : ℕ) < 2 ^ wordWidth 96 n := by
      have := j.isLt
      have hΔ' := selected35_delta_le_n st.valid.bd_inj hp
      have hr : (main37Ctx point L).rounds = 5 * (main37Ctx point L).Δ + 1 := rfl
      omega
    obtain ⟨o, row, hptr, oLo, oHi, lst, facts⟩ := hbank hjpos p hp
    obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
    have d233 : Holds m 233 (regionBase n .persist) := dB .persist
    have d234 : Holds m 234 (regionBase n .next) := dB .next
    have bj := rd_bankBase n j
    unfold bankTable74 at oLo
    have hI : MemSpec (iteCell 176 (.seq dr31PrevCopy rdStart) rdLoad) m fun k m' ↦
        ∃ k₀, k = k₀ + 3 ∧ (Holds m' 181
          ((if (j : ℕ) % 2 = 0 then regionBase n .persist else regionBase n .next) + o) ∧
        FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 159) ∨ a = 181) m m' ∧ k₀ ≤ 70) :=
      rd_ite_nonzero h176 hjpos hjw
        (rdLoad_spec (o := o) (by omega) hjw (by omega) (by omega) (by omega)
          (by omega) h176 h178 d233 d234 (by rw [← bj]; exact hptr)) (by omega)
    refine SafeAtG.bind hI (SafeAtG.of_realFree_memSpec rfl hI) ?_
    rintro k₁ m₁ ⟨k₀, rfl, h181, F₁, ck₁⟩
    rw [← bj] at h181
    have lst₁ := lst.of_same (F₁.same fun a l u ↦ by omega)
    have cur₁ : Cur37 Ready (main37Ctx point L) L (fun _ _ ↦ []) u j m₁ :=
      cur37_glue hbfs cur F₁ fun a h ↦ by omega
    have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
    exact hS hbfs point L (fun _ _ ↦ []) u j p (regionBase n (bank74 j) + o) c ans row F₀ m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp hΔ
      cur₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega)) cache₁ calls

set_option maxHeartbeats 1000000 in

public theorem dr38Body_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hbfs : BfsSeeds74 Ready bfs T) (hS : Round38PieceSafe Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38} (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) (hΔn : (main37Ctx point L).Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L mv (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv38 Ready Kof cgP (main37Ctx point L) L u j ans mv F₀ (r + 1) m a) :
    SafeAtG (BaselineEntry37 point) (dr35Body pieceProg) m := by
  obtain ⟨hr, h179, h178, cur, Fm, D, F, done, h180, h208, cache, touch, -⟩ := inv
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have K := cur.keep
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = L.count - (r + 1) := ⟨_, rfl⟩
  rw [← hp0] at h178 done h180 h208 touch
  have hp0lt : p0 < L.count := by omega
  obtain ⟨p, pp⟩ : ∃ p : Fin L.count, (p : ℕ) = p0 := ⟨⟨p0, hp0lt⟩, rfl⟩
  have c178 : Holds m 178 (p : ℕ) := by rw [pp]; exact h178
  have h176 : Holds m 176 j := rd_hold Fm v176 (by omega) fun h ↦ h.elim
    (fun h ↦ (rdWL36_off h).1 (by omega)) (fun h ↦ by rw [arenaW38_iff] at h; omega)
  have hcells : ∀ q ∈ donePieces35 (main37Ctx point L) L p0, pieceCells36 L q (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid (main37Ctx point L) q _ fun v hv ↦
      ⟨((done q hq).1.2.2.2.2 v hv).1, ((done q hq).1.2.2.2.2 v hv).2.1⟩
  have notp : p ∉ donePieces35 (main37Ctx point L) L p0 := pp ▸ rd_not_mem_done_self35 p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces35 (main37Ctx point L) L p0) notp
    (fun q ↦ pieceCells36 L q (D q)) hcells (c := rdOff36 D p0) rfl
  unfold bankTable74 at cLo
  unfold dr35Body
  refine SafeAtG.bind (rdFlag35_spec st hΔn p c178) rdFlag35_safe ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  refine SafeAtG.seq ?_ (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)
  have cur₁ : Cur37 Ready (main37Ctx point L) L (fun _ _ ↦ []) u j m₁ :=
    cur37_glue hbfs cur F₁ fun a h ↦ by omega
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ by omega
  have FW₁ : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mv m₁ :=
    Fm.trans (F₁.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega))))
  by_cases hl : p ∈ selected35 (main37Ctx point L) L
  · rw [ite_eq_left hl] at h150
    have ans' := rd_ans_lt35 st npos j hans (donePieces35 (main37Ctx point L) L p0)
      (fun q hq ↦ (rd_mem_done35.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L m₁ (bank74 j)
        (prevOrder33 (main37Ctx point L) u j)
        (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame35 (vbank hj) FW₁
        (fun a l u h ↦ h.elim (fun h ↦ (rdWL36_off h).2.2 hj ⟨l, u⟩)
          (fun h ↦ by rw [arenaW38_iff] at h; omega)) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine SafeAtG.iteCell (by omega) h150 (fun _ ↦ SafeAtG.of_realFree_check rfl (by decide))
      fun _ ↦ ?_
    exact dr38Large_safe hbfs hS npos hΔ hl cur₁ bank₁ (by unfold bankTable74; omega) cHi
      (rd_hold F₁ h176 (by omega) (by omega)) g178
      (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans'
      cache₁ fun t g ↦ calls38_of_round (j := j) (touch.calls_le hcalls t g) hΔ h32
  · rw [ite_eq_right hl] at h150
    exact SafeAtG.iteCell (by omega) h150 (fun _ ↦ SafeAtG.of_realFree_check rfl (by decide))
      fun h ↦ (h (by simp)).elim

public theorem dr38Loop_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round38PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) (hS : Round38PieceSafe Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} {F₀ : CacheFamily38} (npos : 0 < n) (h32 : 32 ≤ n)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) (hΔn : (main37Ctx point L).Δ ≤ n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L mv (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v))
    (hcalls : ∀ t g : ℕ, (F₀ t g).a ≤ j)
    {m : Mem (wordWidth 96 n)}
    (inv0 : RdInv38 Ready Kof cgP (main37Ctx point L) L u j ans mv F₀ L.count m 0) :
    SafeAtG (BaselineEntry37 point) (whileCell 179 (dr35Body pieceProg)) m := by
  have hbig := word_big n
  have pos : ∀ {r a m'} {v : BitVec (wordWidth 96 n)},
      RdInv38 Ready Kof cgP (main37Ctx point L) L u j ans mv F₀ r m' a →
      m' (BitVec.ofNat _ 179) = some (.word v) → v ≠ 0 → ∃ r', r = r' + 1 := by
    intro r a m' v h cell nz
    refine ⟨r - 1, ?_⟩
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      rw [h.2.1] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · omega
  refine SafeAtG.whileCell
    (Inv := fun m' ↦ ∃ r a, RdInv38 Ready Kof cgP (main37Ctx point L) L u j ans mv F₀ r m' a)
    (by omega) (fun m' ⟨r, a, h⟩ ↦ ⟨_, h.2.1⟩) ?_ ?_ ⟨_, _, inv0⟩
  · rintro m' v ⟨r, a, h⟩ cell nz
    obtain ⟨r', rfl⟩ := pos h cell nz
    exact (PostOn.of_memSpec (dr38Body_spec hP hbfs ha npos h32 hΔ hΔn hans v176 vbank hcalls
      h)).mono fun _ ⟨k, h'⟩ ↦ ⟨r', _, h'⟩
  · rintro m' v ⟨r, a, h⟩ cell nz
    obtain ⟨r', rfl⟩ := pos h cell nz
    exact dr38Body_safe hbfs hS npos h32 hΔ hΔn hans v176 vbank hcalls h

set_option maxHeartbeats 1000000 in

public theorem round38DriverOf_safe {viewsProg pieceProg : Stmt} {T : ℕ → ℕ}
    {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hV : Round37ViewsSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T viewsProg cgV)
    (hP : Round38PieceSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T pieceProg Kof cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hVS : Round37ViewsSafe viewsProg)
    (hPS : Round38PieceSafe (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T pieceProg) :
    Round38DriverSafe (round38DriverOf viewsProg bfs74 pieceProg) := by
  intro n point L raw u j j' ans F₀ m h32 hΔ hj hj' h176 hans rs cache hcalls
  have npos : 0 < n := by omega
  have hΔn : (main37Ctx point L).Δ ≤ n := delta_le_of_sq_le hΔ
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have low := low_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have banks := rd_banks n j
  have hd := depth36_of_state rs npos
  unfold round38DriverOf round37DriverOf
  refine SafeAtG.bind (hV hbfs (main37Ctx point L) L raw u j ans m npos h176 rs)
    (hVS point L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, K0, FV, ckV⟩
  have cN := rsV.static.valid.count_le
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)
  have cacheV := cacheFamilyOK38_frame_low cache FV fun a h ↦
    round31_low38 (views31_round31_38 h)
  refine SafeAtG.bind (sparseCache37_spec hbfs rsV.ready K0 rsV.draws v176 hd hΔ h32)
    (sparseCache37_safe rsV.ready K0 rsV.draws v176 hd hΔ h32) ?_
  rintro kC mc ⟨curC, -, -, -, keepC, FC, -, ckC⟩
  have cacheC := cacheFamilyOK38_frame_low cacheV FC fun a h ↦
    round31_low38 (sparseCache36Writes_facts h).1
  have stC := curC.keep.static
  obtain ⟨dN, -, -, -, -⟩ := stC.dirs.dir
  have d204 : Holds mc 204 L.count := stC.dirs.pieces
  have d193 : Holds mc 193 n := dN
  have c176 : Holds mc 176 j := keepC 176 j le_rfl (by norm_num) (by norm_num) (by norm_num) v176
  have c208 : Holds mc 208 ans :=
    keepC 208 ans (by norm_num) (by norm_num) (by norm_num) (by norm_num) rsV.answer
  have bankC : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L mc (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v) := fun hjp ↦
    rd_bankRows_frame35 (rsV.persist hjp) FC
      (fun a l u h ↦ (sparseCache36Writes_facts h).2.2.2.2.1 ⟨by omega, by omega⟩) (by omega) cN
  refine SafeAtG.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204)
    (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (fun a ↦ rdWL36 n j a ∨ arenaW38 n a) mc mI :=
    FI.mono fun a h ↦ Or.inl (Or.inl (Or.inl (by unfold rdWL31; omega)))
  have curI : Cur37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L
      (fun _ _ ↦ []) u j mI := cur37_glue hbfs curC FI fun a h ↦ by omega
  have cacheI := cacheFamilyOK38_frame_low cacheC FI fun a h ↦ by omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI c208 (by omega) (by omega)
  have inv0 : RdInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgP (main37Ctx point L) L
      u j ans mc F₀ L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, curI, FWI,
      fun _ ↦ Piece36Run.dummy (main37Ctx point L), F₀, ?_, ?_, ?_, cacheI,
      RoundTouch38.refl _ _ _, ?_⟩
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
    · rw [Nat.sub_self, rd_done_zero35, Finset.sum_empty]
  exact SafeAtG.seq (dr38Loop_safe hP hbfs hR hPS npos h32 hΔ hΔn hans c176 bankC hcalls inv0)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem rounds38Of_safe {bfs drv : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74}
    {cgV cgP : ℕ}
    (hD : Round38DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T Kof drv cgV cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hDS : Round38DriverSafe drv) : Rounds38LoopSafe (rounds31Of drv) := by
  intro n point L raw u j0 ans0 F₀ m h32 hj0 hans hΔ2 rs cache h0
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt (main37Ctx point L) hΔ
  have hr := (main37Ctx point L).activeRounds_succ_le_rounds
  have d203 : Holds m 203 (main37Ctx point L).activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine SafeAtG.bind (rlInit_spec (by omega) d203) (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (main37Ctx point L) L
      raw u ans0 F₀ m (main37Ctx point L).activeRounds mI 0 := by
    have z : ∑ jj : Fin (main37Ctx point L).rounds, (if (jj : ℕ) < 0 then
        round38MachineCost cgV cgP T (main37Ctx point L) L u jj
          ((fun _ _ ↦ Piece36Run.dummy (main37Ctx point L)) jj) else 0) = 0 :=
      Finset.sum_eq_zero fun jj _ ↦ by simp
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono fun a h ↦ Or.inl (rl_sub_tail31 a h),
      fun _ _ ↦ Piece36Run.dummy _, F₀, fun jj h ↦ absurd h (by omega),
      cacheFamilyOK38_frame_low cache FI fun a h ↦ loop31_low38 (rl_sub_tail31 a h),
      fun t g ↦ (h0 t g).le, by rw [z]⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame35 hR rs FI
  have pos : ∀ {i a m'} {v : BitVec (wordWidth 96 n)},
      RlInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (main37Ctx point L) L raw u
        ans0 F₀ m i m' a →
      m' (BitVec.ofNat _ 177) = some (.word v) → v ≠ 0 → ∃ i', i = i' + 1 := by
    intro i a m' v h cell nz
    obtain ⟨d, -, h177, -⟩ := h
    refine ⟨i - 1, ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [h177] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · omega
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i a, RlInv38 (fun _ ctx m ↦ BfsReady74 ctx.point m)
      Kof cgV cgP T (main37Ctx point L) L raw u ans0 F₀ m i m' a)
    (by omega) (fun m' ⟨i, a, h⟩ ↦ ⟨_, h.choose_spec.2.1⟩) ?_ ?_ ⟨_, _, inv0⟩
  · rintro m' v ⟨i, a, h⟩ cell nz
    obtain ⟨i', rfl⟩ := pos h cell nz
    exact (PostOn.of_memSpec (rl_step38 hD hbfs hR h32 hΔ2 h)).mono
      fun _ ⟨k, h'⟩ ↦ ⟨i', _, h'⟩
  · rintro m' v ⟨i, a, h⟩ cell nz
    obtain ⟨i', rfl⟩ := pos h cell nz
    obtain ⟨d, hd, h177, h176, hst, hlt, -, Ds, F, -, cacheR, callsR, -⟩ := h
    obtain ⟨jd, hjd⟩ : ∃ jd : Fin (main37Ctx point L).rounds, (jd : ℕ) = d :=
      ⟨⟨d, by omega⟩, rfl⟩
    subst hjd
    obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin (main37Ctx point L).rounds, (jd' : ℕ) = jd + 1 :=
      ⟨⟨jd + 1, by omega⟩, rfl⟩
    unfold rlBody
    exact SafeAtG.seq (hDS point L raw u jd jd' _ F m' h32 hΔ2 (by omega) hjd' h176 hlt
      (hst jd rfl) cacheR callsR)
      (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
      fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem round38Driver_safe {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) : Round38DriverSafe round38Driver :=
  round38DriverOf_safe (round37Views_meets (cg := cgV33) (by unfold cgV33; omega))
    (piece38_spec cgP37_facts.1 rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74
      (bfsSteps74 bs74CB))
    bfs74_seeds bfsReady74_ansFrame round37Views_safe37
    (round38PieceSafe_piece38 rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74 (bfsSteps74 bs74CB))

public theorem rounds38_safe {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) : Rounds38LoopSafe rounds38 :=
  rounds38Of_safe (round38Driver_spec cgP37_facts.1 rep Cpos C1pos lin)
    bfs74_seeds bfsReady74_ansFrame (round38Driver_safe rep Cpos C1pos lin)

public theorem nsInit_rounds38_safe {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {point : Input n} {L : StaticData74 n}
    (raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    (u : Draws33 (main37Ctx point L)) (j0 : Fin (main37Ctx point L).rounds) (ans0 : ℕ)
    {m : Mem (wordWidth 96 n)} (hn : 32 ≤ n) (hj : (j0 : ℕ) = 0)
    (hans : ans0 < 2 ^ wordWidth 96 n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (rs : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L raw u j0
      ans0 m) :
    SafeAtG (BaselineEntry37 point) (.seq nsInitAll38 rounds38) m := by
  refine SafeAtG.bind (nsInitAll38_spec hn hΔ rs.static)
    (nsInitAll38_safe (BaselineEntry37 point) hn hΔ rs.static) ?_
  rintro k1 m1 ⟨ok, -, F1, -⟩
  exact rounds38_safe rep Cpos C1pos lin point L raw u j0 ans0 CacheFamily38.init m1 hn hj hans hΔ
    (roundState36_nsInit38 hn hj rs F1) ok fun _ _ ↦ rfl

end Safe

end BeyondImp038Driver

#print axioms BeyondImp038Driver.round38Driver_eq
#print axioms BeyondImp038Driver.ownedDisj38
#print axioms BeyondImp038Driver.RoundTouch38.refl
#print axioms BeyondImp038Driver.RoundTouch38.step
#print axioms BeyondImp038Driver.RoundTouch38.congr
#print axioms BeyondImp038Driver.RoundTouch38.calls_le
#print axioms BeyondImp038Driver.potR38_step
#print axioms BeyondImp038Driver.potR38_init
#print axioms BeyondImp038Driver.rd_done_frame38
#print axioms BeyondImp038Driver.rd_done_low38
#print axioms BeyondImp038Driver.round31_low38
#print axioms BeyondImp038Driver.loop31_low38
#print axioms BeyondImp038Driver.arenaW38_iff
#print axioms BeyondImp038Driver.dr38Large_spec
#print axioms BeyondImp038Driver.dr38Body_spec
#print axioms BeyondImp038Driver.dr38Loop_spec
#print axioms BeyondImp038Driver.views31_round31_38
#print axioms BeyondImp038Driver.round38DriverOf_spec
#print axioms BeyondImp038Driver.rl_step38
#print axioms BeyondImp038Driver.rounds38Of_spec
#print axioms BeyondImp038Driver.rounds38_driverOf_spec
#print axioms BeyondImp038Driver.round38Driver_spec
#print axioms BeyondImp038Driver.rounds38_spec
#print axioms BeyondImp038Driver.nsInit_rounds38
#print axioms BeyondImp038Driver.round38PieceSafe_piece38
#print axioms BeyondImp038Driver.dr38Large_safe
#print axioms BeyondImp038Driver.dr38Body_safe
#print axioms BeyondImp038Driver.dr38Loop_safe
#print axioms BeyondImp038Driver.round38DriverOf_safe
#print axioms BeyondImp038Driver.rounds38Of_safe
#print axioms BeyondImp038Driver.round38Driver_safe
#print axioms BeyondImp038Driver.rounds38_safe
#print axioms BeyondImp038Driver.nsInit_rounds38_safe
