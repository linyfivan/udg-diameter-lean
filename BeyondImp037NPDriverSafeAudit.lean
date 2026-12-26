module

public import BeyondImp037NPQ5SafeAudit
public import BeyondImp037NPSparseSafeAudit
public import BeyondImp037NPRestIfaceAudit
public import BeyondImp037DriverAudit
public import BeyondImp037StageAudit
public import BeyondImp036NPDriverSafeAudit

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace BeyondImp037NPDriverSafe

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec BeyondImp033Expect
  BeyondImp033Layout BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep
  BeyondImp033Ord BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp033Selw
  BeyondImp033Piece BeyondImp033Views BeyondImp033Charge BeyondImp033Classify BeyondImp033Driver
  BeyondImp034Stage BeyondImp035Param BeyondImp035Partition BeyondImp035RoundSpec
  BeyondImp035DriverRd BeyondImp035Spec BeyondImp035Flags BeyondImp035Driver31
  BeyondImp035Driver BeyondImp035Small
  BeyondImp036Param BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp036Call
  BeyondImp036Type BeyondImp036RoundType BeyondImp036Piece BeyondImp036Sparse BeyondImp036Driver
  BeyondImp036Prefix BeyondImp036Stage BeyondImp037Param BeyondImp037Views BeyondImp037Call
  BeyondImp037Batch BeyondImp037Sparse BeyondImp037RoundType BeyondImp037Piece BeyondImp037Driver
  BeyondImp037Prefix BeyondImp037Stage BeyondImp037NPQ5Safe BeyondImp037NPSparseSafe

@[expose] public def Round37ViewsSafe (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    (u : Draws33 (main37Ctx point L)) (j : Fin (main37Ctx point L).rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L raw u j ans m →
    SafeAtG (BaselineEntry37 point) prog m

@[expose] public def Round37PieceSafe
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (main37Ctx point L)) (j : Fin (main37Ctx point L).rounds) (p : Fin L.count)
    (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 (main37Ctx point L) L → p ∈ Ps j → (main37Ctx point L).Δ ^ 2 ≤ n →
    depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n → (∀ g, padD j g u = []) →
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
    SafeAtG (BaselineEntry37 point) prog m

@[expose] public def Round37DriverSafe (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    (u : Draws33 (main37Ctx point L)) (j j' : Fin (main37Ctx point L).rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    32 ≤ n → (main37Ctx point L).Δ ^ 2 ≤ n → (j : ℕ) < (main37Ctx point L).activeRounds →
    (j' : ℕ) = j + 1 → Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L raw u j ans m →
    SafeAtG (BaselineEntry37 point) prog m

@[expose] public def Rounds37LoopSafe (prog : Stmt) : Prop :=
  ∀ {n : ℕ} (point : Input n) (L : StaticData74 n)
    (raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    (u : Draws33 (main37Ctx point L)) (j0 : Fin (main37Ctx point L).rounds) (ans0 : ℕ)
    (m : Mem (wordWidth 96 n)),
    32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → (main37Ctx point L).Δ ^ 2 ≤ n →
    RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L raw u j0 ans0 m →
    SafeAtG (BaselineEntry37 point) prog m

public theorem round37Views_safe37 : Round37ViewsSafe (round37Views bfs74) := by
  intro n point L raw u j ans m hn jc rs
  have hσ := rs.static.sigma_eq
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  unfold round37Views
  refine SafeAtG.bind (vw33Init_spec bfs74_seeds hn (BeyondImp035Spec.RoundState35.toOld rs) jc)
    (BeyondImp037NPOrdSafe.vw33Init_safe36 hn rs jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, -⟩
  refine SafeAtG.bind (vw33Orders_spec bfs74_seeds hn hσ 36 le_rfl m₁ rs₁ jc₁)
    (BeyondImp037NPOrdSafe.vw33Orders_safe hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, -, -⟩
  exact SafeAtG.of_realFree_memSpec rfl (selw33Fill_spec rs₂.static rs₂.dir)

section piece

variable {n : ℕ}

public theorem dr37Large_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (hS : Round37PieceSafe Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    (npos : 0 < n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hdep : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hp : p ∈ selected35 (main37Ctx point L) L)
    (cur : Cur37 Ready (main37Ctx point L) L (fun _ _ ↦ []) u j m)
    (hbank : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L m (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n) :
    SafeAtG (BaselineEntry37 point) (dr31Large pieceProg) m := by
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
    set ord := prevOrder33 (main37Ctx point L) u j with hord
    have ow : OrderWords31 m (lay31OrdSlot n 0) ord := K.orders.1
    set W0 : ℕ → Prop := fun a ↦ (a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) ∨
        (regionBase n .views + n ≤ a ∧ a < regionBase n .views + n + n) with hW0
    have hI : MemSpec (iteCell 176 (.seq dr31PrevCopy rdStart) rdLoad) m fun k m' ↦
        ∃ k₀, k = k₀ + 4 ∧ (RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
          (startRow74 ord (pieceGround74 (main37Ctx point L) L p) (main37Ctx point L).E
            (main37Ctx point L).Δ)) ∧
        Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' (main37Ctx point L) L ∧
        FrameOn W0 m m' ∧ k₀ ≤ 169 * n + 185 * (L.piece p).card + 618) := by
      refine rd_ite_zero c0 ?_ (by omega)
      refine MemSpec.bind (dr31PrevCopy_spec st K.dir ow) ?_
      rintro k₁ m₁ ⟨pw, F₁, ck₁⟩
      have st₁ := pc_static st F₁ (fun a h ↦ by omega)
      refine MemSpec.mono (dr_rdStart_spec35 st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · simp only [hW0]; omega
      · simp only [hW0]; omega
    refine SafeAtG.bind hI (SafeAtG.of_realFree_memSpec rfl hI) ?_
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, st₁, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p ord (pieceGround74 (main37Ctx point L) L p)
      (main37Ctx point L).E (main37Ctx point L).Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ W0 a := fun a ha ↦ by
      simp only [hW0]; omega
    have cur₁ : Cur37 Ready (main37Ctx point L) L (fun _ _ ↦ []) u j m₁ :=
      cur37_glue hbfs cur F₁ fun a h ↦ by simp only [hW0] at h; omega

    exact hS hbfs point L (fun _ ↦ selected35 (main37Ctx point L) L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 ord (pieceGround74 (main37Ctx point L) L p) (main37Ctx point L).E
        (main37Ctx point L).Δ) m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp hp hΔ hdep
      (fun _ ↦ rfl) cur₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts35 st hp j hj0 ord v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega)))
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

    exact hS hbfs point L (fun _ ↦ selected35 (main37Ctx point L) L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p (regionBase n (bank74 j) + o) c ans row m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp hp hΔ hdep (fun _ ↦ rfl)
      cur₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega))

public theorem dr37Body_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hbfs : BfsSeeds74 Ready bfs T) (hS : Round37PieceSafe Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} (npos : 0 < n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hΔn : (main37Ctx point L).Δ ≤ n)
    (hdep : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L mv (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v))
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv37 Ready Kof cgP T (main37Ctx point L) L u j ans mv (r + 1) m a) :
    SafeAtG (BaselineEntry37 point) (dr35Body pieceProg) m := by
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
  have c178 : Holds m 178 (p : ℕ) := by rw [pp]; exact h178
  have h176 : Holds m 176 j := rd_hold F v176 (by omega) fun h ↦ (rdWL36_off h).1 (by omega)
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
  have FW₁ : FrameOn (rdWL36 n j) mv m₁ :=
    F.trans (F₁.mono fun a h ↦ Or.inl (Or.inl (by unfold rdWL31; omega)))
  by_cases hl : p ∈ selected35 (main37Ctx point L) L
  ·
    rw [ite_eq_left hl] at h150
    have ans' := rd_ans_lt35 st npos j hans (donePieces35 (main37Ctx point L) L p0)
      (fun q hq ↦ (rd_mem_done35.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L m₁ (bank74 j)
        (prevOrder33 (main37Ctx point L) u j)
        (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame35 (vbank hj) FW₁
        (fun a l u h ↦ (rdWL36_off h).2.2 hj ⟨l, u⟩) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine SafeAtG.iteCell (by omega) h150 (fun _ ↦ SafeAtG.of_realFree_check rfl (by decide))
      fun _ ↦ ?_
    exact dr37Large_safe hbfs hS npos hΔ hdep hl cur₁ bank₁ (by unfold bankTable74; omega) cHi
      (rd_hold F₁ h176 (by omega) (by omega)) g178
      (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans'
  ·
    rw [ite_eq_right hl] at h150
    exact SafeAtG.iteCell (by omega) h150 (fun _ ↦ SafeAtG.of_realFree_check rfl (by decide))
      fun h ↦ (h (by simp)).elim

public theorem dr37Loop_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs pieceProg : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round37PieceSpec Ready bfs T pieceProg Kof cgP) (hbfs : BfsSeeds74 Ready bfs T)
    (ha : ReadyAnsFrame74 Ready) (hS : Round37PieceSafe Ready bfs T pieceProg)
    {point : Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} (npos : 0 < n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hΔn : (main37Ctx point L).Δ ≤ n)
    (hdep : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows35 (main37Ctx point L) L mv (bank74 j)
      (prevOrder33 (main37Ctx point L) u j)
      (fun p v ↦ clipRow74 (main37Ctx point L) L j p .previousFull v))
    {m : Mem (wordWidth 96 n)}
    (inv0 : RdInv37 Ready Kof cgP T (main37Ctx point L) L u j ans mv L.count m 0) :
    SafeAtG (BaselineEntry37 point) (whileCell 179 (dr35Body pieceProg)) m := by
  have hbig := word_big n

  have pos : ∀ {r a m'} {v : BitVec (wordWidth 96 n)},
      RdInv37 Ready Kof cgP T (main37Ctx point L) L u j ans mv r m' a →
      m' (BitVec.ofNat _ 179) = some (.word v) → v ≠ 0 → ∃ r', r = r' + 1 := by
    intro r a m' v h cell nz
    refine ⟨r - 1, ?_⟩
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      rw [h.2.1] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · omega
  refine SafeAtG.whileCell
    (Inv := fun m' ↦ ∃ r a, RdInv37 Ready Kof cgP T (main37Ctx point L) L u j ans mv r m' a)
    (by omega) (fun m' ⟨r, a, h⟩ ↦ ⟨_, h.2.1⟩) ?_ ?_ ⟨_, _, inv0⟩
  · rintro m' v ⟨r, a, h⟩ cell nz
    obtain ⟨r', rfl⟩ := pos h cell nz
    exact (PostOn.of_memSpec (dr37Body_spec hP hbfs ha npos hΔ hΔn hdep hans v176 vbank h)).mono
      fun _ ⟨k, h'⟩ ↦ ⟨r', _, h'⟩
  · rintro m' v ⟨r, a, h⟩ cell nz
    obtain ⟨r', rfl⟩ := pos h cell nz
    exact dr37Body_safe hbfs hS npos hΔ hΔn hdep hans v176 vbank h

end piece

section driver

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem round37DriverOf_safe {viewsProg pieceProg : Stmt} {T : ℕ → ℕ}
    {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hV : Round37ViewsSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T viewsProg cgV)
    (hP : Round37PieceSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T pieceProg Kof cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hVS : Round37ViewsSafe viewsProg)
    (hPS : Round37PieceSafe (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 T pieceProg) :
    Round37DriverSafe (round37DriverOf viewsProg bfs74 pieceProg) := by
  intro n point L raw u j j' ans m h32 hΔ hj hj' h176 hans rs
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
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  have top := dr_top n
  have banks := rd_banks n j
  have hd := depth36_of_state rs npos
  unfold round37DriverOf

  refine SafeAtG.bind (hV hbfs (main37Ctx point L) L raw u j ans m npos h176 rs)
    (hVS point L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, K0, FV, ckV⟩
  have cN := rsV.static.valid.count_le
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)

  refine SafeAtG.bind (sparseCache37_spec hbfs rsV.ready K0 rsV.draws v176 hd hΔ h32)
    (sparseCache37_safe rsV.ready K0 rsV.draws v176 hd hΔ h32) ?_
  rintro kC mc ⟨curC, -, -, -, keepC, FC, -, ckC⟩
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
  have FWI : FrameOn (rdWL36 n j) mc mI :=
    FI.mono fun a h ↦ Or.inl (Or.inl (by unfold rdWL31; omega))
  have curI : Cur37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L
      (fun _ _ ↦ []) u j mI := cur37_glue hbfs curC FI fun a h ↦ by omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI c208 (by omega) (by omega)
  have inv0 : RdInv37 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgP T (main37Ctx point L) L
      u j ans mc L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, curI, FWI,
      fun _ ↦ Piece36Run.dummy (main37Ctx point L), ?_, ?_, ?_, ?_⟩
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

  exact SafeAtG.seq (dr37Loop_safe hP hbfs hR hPS npos hΔ hΔn hd hans c176 bankC inv0)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

end driver

section rounds

variable {n : ℕ}

public theorem rlBody37_safe {drv : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP : ℕ}
    (hDS : Round37DriverSafe drv)
    {point : Input n} {L : StaticData74 n}
    {raw : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool}
    {u : Draws33 (main37Ctx point L)} {ans0 : ℕ}
    {m0 : Mem (wordWidth 96 n)} (h32 : 32 ≤ n) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) {i : ℕ}
    {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv37 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (main37Ctx point L) L raw u
      ans0 m0 (i + 1) m a) :
    SafeAtG (BaselineEntry37 point) (rlBody drv) m := by
  obtain ⟨d, hd, h177, h176, hst, hlt, F0, -⟩ := h
  have hbig := word_big n
  have hr := (main37Ctx point L).activeRounds_succ_le_rounds
  obtain ⟨jd, hjd⟩ : ∃ jd : Fin (main37Ctx point L).rounds, (jd : ℕ) = d :=
    ⟨⟨d, by omega⟩, rfl⟩
  subst hjd
  obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin (main37Ctx point L).rounds, (jd' : ℕ) = jd + 1 :=
    ⟨⟨jd + 1, by omega⟩, rfl⟩
  have S := hst jd rfl
  unfold rlBody

  exact SafeAtG.seq (hDS point L raw u jd jd' _ m h32 hΔ (by omega) hjd' h176 hlt S)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem rounds74Of37_safe {bfs drv : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74}
    {cgV cgP : ℕ}
    (hD : Round37DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T Kof drv cgV cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hDS : Round37DriverSafe drv) : Rounds37LoopSafe (rounds74Of drv) := by
  intro n point L raw u j0 ans0 m h32 hj0 hans hΔ2 rs
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt (main37Ctx point L) hΔ
  have hr := (main37Ctx point L).activeRounds_succ_le_rounds
  have d203 : Holds m 203 (main37Ctx point L).activeRounds := rs.static.dirs.rounds
  unfold rounds74Of

  refine SafeAtG.bind (rlInit_spec (by omega) d203) (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv37 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (main37Ctx point L) L
      raw u ans0 m (main37Ctx point L).activeRounds mI 0 := by
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono rl_sub_tail31,
      fun _ _ ↦ Piece36Run.dummy _, fun jj h ↦ absurd h (by omega), Nat.zero_le _⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame35 hR rs FI

  have pos : ∀ {i a m'} {v : BitVec (wordWidth 96 n)},
      RlInv37 (fun _ ctx m ↦ BfsReady74 ctx.point m) Kof cgV cgP T (main37Ctx point L) L raw u
        ans0 m i m' a →
      m' (BitVec.ofNat _ 177) = some (.word v) → v ≠ 0 → ∃ i', i = i' + 1 := by
    intro i a m' v h cell nz
    obtain ⟨d, -, h177, -⟩ := h
    refine ⟨i - 1, ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [h177] at cell
      exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
    · omega
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i a, RlInv37 (fun _ ctx m ↦ BfsReady74 ctx.point m)
      Kof cgV cgP T (main37Ctx point L) L raw u ans0 m i m' a)
    (by omega) (fun m' ⟨i, a, h⟩ ↦ ⟨_, h.choose_spec.2.1⟩) ?_ ?_ ⟨_, _, inv0⟩
  · rintro m' v ⟨i, a, h⟩ cell nz
    obtain ⟨i', rfl⟩ := pos h cell nz
    exact (PostOn.of_memSpec (rl_step37 hD hbfs hR h32 hΔ2 h)).mono
      fun _ ⟨k, h'⟩ ↦ ⟨i', _, h'⟩
  · rintro m' v ⟨i, a, h⟩ cell nz
    obtain ⟨i', rfl⟩ := pos h cell nz
    exact rlBody37_safe hDS h32 hΔ2 h

public theorem rounds37Of_safe {bfs drv : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74}
    {cgV cgP : ℕ}
    (hD : Round37DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T Kof drv cgV cgP)
    (hbfs : BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T)
    (hR : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m))
    (hDS : Round37DriverSafe drv) : Rounds37LoopSafe (rounds31Of drv) :=
  rounds74Of37_safe hD hbfs hR hDS

end rounds

section concrete

variable {n : ℕ}

public theorem round37PieceSafe_piece37 {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) :
    Round37PieceSafe (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (piece37 bfs74) := by
  intro hbfs n point L Ps padS padD u j p Sb c ans prow m c176 hans npos hp hpP hΔ hdep hpad
    cur bLo bHi plist pfacts cLo cHi c178 c181 c180 c208
  exact piece37_safe rep Cpos C1pos lin Tq hbfs c176 hans npos hp hpP hΔ hdep hpad cur bLo bHi
    plist pfacts cLo cHi c178 c181 c180 c208

public theorem round37Driver_safe {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Round37DriverSafe round37Driver :=
  round37DriverOf_safe (round37Views_meets (cg := cgV33) (by unfold cgV33; omega))
    (piece37_spec cgP37_facts.1 rep Cpos C1pos lin (bfsSteps74 bs74CB) _ bfs74
      (bfsSteps74 bs74CB))
    bfs74_seeds bfsReady74_ansFrame round37Views_safe37
    (round37PieceSafe_piece37 rep Cpos C1pos lin (bfsSteps74 bs74CB))

public theorem rounds37_safe {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Rounds37LoopSafe rounds37 :=
  rounds37Of_safe (round37Driver_spec_cgP37 rep Cpos C1pos lin)
    bfs74_seeds bfsReady74_ansFrame (round37Driver_safe rep Cpos C1pos lin)

public theorem cont37Rest_safe {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (point : Input n) (L : StaticData74 n) (h32 : 32 ≤ n)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main37Ctx point L).rounds * ((2 * (main37Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main37Ctx point L) L t
      (max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
      σ1.memory) (z : Fin n)
    (l : List (Fin n)) (out : Store (wordWidth 96 n))
    (hlen : l.length = 1 * (main37Ctx point L).Δ ^ 2)
    (inv : SmpPreInv out.memory σ1.memory 128 (lay31Draws n) (1 * (main37Ctx point L).Δ ^ 2) l) :
    SafeAtG (BaselineEntry37 point) cont37Rest out.memory := by
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt33_cap (main37Ctx point L) (by have := delta_le_of_sq_le hΔ; omega)
  have eq : lay31Draws n = segBase n 27 := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have e33 : lay33Draws n = lay31Draws n := rfl

  have F1 : FrameOn (mn31W n) σ1.memory out.memory := by
    intro a fa wa
    unfold mn31W at wa
    exact inv.frame a fa (by omega) (by omega) (by omega) (by rw [hlen]; omega)
  have B1 := mn31_base_frame base F1 fun a h ↦ h
  have D1 := drawsAt34_of_smpArray (main37Ctx point L) cap inv.arr hlen z
  unfold cont37Rest

  have hF := fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1
  refine SafeAtG.bind hF (SafeAtG.of_realFree_memSpec rfl hF) ?_
  rintro k1 m1 ⟨clean, F2, hk1⟩
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := D1.of_frame F2 fun a h1 h2 ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2
  obtain ⟨h0, h1⟩ := main35_ans_le st
  have nl := lay31_n_lt n
  have RS : RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L t
      (draws33Of (smpReadTable out.memory (lay33Draws n) 1 ((main37Ctx point L).Δ ^ 2) z))
      ⟨0, rounds31_pos _⟩
      (max (main37Ctx point L).E (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ))
      m1 :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩

  exact SafeAtG.seq (rounds37_safe rep Cpos C1pos lin point L t _
      ⟨0, rounds31_pos _⟩ _ m1 h32 rfl (by omega) hΔ RS)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem cont37RestSafe_of_consts {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    BeyondImp037NPRest.Cont37RestSafe :=
  fun point _σ0 L M t m1 base l out hlen inv ↦
    cont37Rest_safe rep Cpos C1pos lin point L M.driver.1 M.sampler.2.1 t
      (σ1 := Store.erasedRegs m1) base ⟨0, M.sampler.1⟩ l (Store.erasedRegs out) hlen inv

end concrete

section negative

variable {n : ℕ} {point : Input n} {L : StaticData74 n}

private theorem ofNat_inj_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

public theorem selected35_of_q5EntryAt37 {m : Mem (wordWidth 96 n)} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (e : Q5EntryAt37 point m L i p ord prev rowS) :
    p ∈ selected35 (main37Ctx point L) L :=
  e.hp

public theorem not_q5EntryAt37_of_not_selected {m : Mem (wordWidth 96 n)} {i : ℕ}
    {p : Fin L.count} {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (hs : p ∉ selected35 (main37Ctx point L) L) :
    ¬ Q5EntryAt37 point m L i p ord prev rowS :=
  fun e ↦ hs e.hp

public theorem rdFlag37_excludes_q5 {m : Mem (wordWidth 96 n)}
    (st : Static74 m (main37Ctx point L) L) (hΔn : (main37Ctx point L).Δ ≤ n) (p : Fin L.count)
    (c178 : Holds m 178 p) (hs : p ∉ selected35 (main37Ctx point L) L) :
    PostOn rdFlag35 m fun m1 ↦ Holds m1 150 0 ∧
      ∀ (i : ℕ) (p' : Fin L.count) (ord : Fin n ≃ Fin n)
        (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
        ¬ Q5EntryAt37 point m1 L i p' ord prev rowS := by
  have cn := st.valid.count_le
  have hbig := word_big n
  refine (PostOn.of_memSpec (rdFlag35_spec st hΔn p c178)).mono ?_
  rintro m1 ⟨k, h150, F, -⟩
  rw [ite_eq_right hs] at h150
  refine ⟨h150, fun i p' ord prev rowS e ↦ ?_⟩
  have h178 : Holds m1 178 p := rd_hold F c178 (by omega) (by omega)
  have e178 := h178.symm.trans e.c178
  simp only [Option.some.injEq, Value.word.injEq] at e178
  have pp : (p : ℕ) = p' :=
    ofNat_inj_of_lt (by have := p.isLt; omega) (by have := p'.isLt; omega) e178
  obtain rfl : p = p' := Fin.ext pp
  exact hs e.hp

public theorem dr37Body_guard_excludes_q5
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {T : ℕ → ℕ}
    {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds} {ans : ℕ}
    {mv : Mem (wordWidth 96 n)} {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (hΔn : (main37Ctx point L).Δ ≤ n)
    (inv : RdInv37 Ready Kof cgP T (main37Ctx point L) L u j ans mv (r + 1) m a)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (r + 1))
    (hs : p ∉ selected35 (main37Ctx point L) L) :
    PostOn rdFlag35 m fun m1 ↦ Holds m1 150 0 ∧
      ∀ (i : ℕ) (p' : Fin L.count) (ord : Fin n ≃ Fin n)
        (prev : Fin L.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
        ¬ Q5EntryAt37 point m1 L i p' ord prev rowS := by
  obtain ⟨-, -, h178, cur, -⟩ := inv
  exact rdFlag37_excludes_q5 cur.keep.static hΔn p (by rw [hp]; exact h178) hs

public theorem baselineEntry37_q5_witness_ne {m : Mem (wordWidth 96 n)}
    (st : Static74 m (main37Ctx point L) L) (hΔn : (main37Ctx point L).Δ ≤ n) (p : Fin L.count)
    (c178 : Holds m 178 p) (hs : p ∉ selected35 (main37Ctx point L) L) :
    PostOn rdFlag35 m fun m1 ↦ ∀ σ : Store (wordWidth 96 n), σ.memory = m1 →
      BaselineEntry37 point q5TypedPiece74 σ →
      ∃ (L' : StaticData74 n) (i : ℕ) (p' : Fin L'.count) (ord : Fin n ≃ Fin n)
        (prev : Fin L'.count → Fin n → Set (Fin n)) (rowS : Fin n → List (ℕ × ℕ)),
        Q5EntryAt37 point m1 L' i p' ord prev rowS ∧ L' ≠ L := by
  refine (rdFlag37_excludes_q5 st hΔn p c178 hs).mono ?_
  rintro m1 ⟨-, no⟩ σ hσ hb
  obtain ⟨L', i, p', ord, prev, rowS, e⟩ := hb.q5_inv
  rw [hσ] at e
  refine ⟨L', i, p', ord, prev, rowS, e, ?_⟩
  rintro rfl
  exact no i p' ord prev rowS e

end negative

end BeyondImp037NPDriverSafe

#print axioms BeyondImp037NPDriverSafe.round37Views_safe37
#print axioms BeyondImp037NPDriverSafe.dr37Large_safe
#print axioms BeyondImp037NPDriverSafe.dr37Body_safe
#print axioms BeyondImp037NPDriverSafe.dr37Loop_safe
#print axioms BeyondImp037NPDriverSafe.round37DriverOf_safe
#print axioms BeyondImp037NPDriverSafe.rlBody37_safe
#print axioms BeyondImp037NPDriverSafe.rounds74Of37_safe
#print axioms BeyondImp037NPDriverSafe.rounds37Of_safe
#print axioms BeyondImp037NPDriverSafe.round37PieceSafe_piece37
#print axioms BeyondImp037NPDriverSafe.round37Driver_safe
#print axioms BeyondImp037NPDriverSafe.rounds37_safe
#print axioms BeyondImp037NPDriverSafe.cont37Rest_safe
#print axioms BeyondImp037NPDriverSafe.cont37RestSafe_of_consts
#print axioms BeyondImp037NPDriverSafe.selected35_of_q5EntryAt37
#print axioms BeyondImp037NPDriverSafe.not_q5EntryAt37_of_not_selected
#print axioms BeyondImp037NPDriverSafe.rdFlag37_excludes_q5
#print axioms BeyondImp037NPDriverSafe.dr37Body_guard_excludes_q5
#print axioms BeyondImp037NPDriverSafe.baselineEntry37_q5_witness_ne
