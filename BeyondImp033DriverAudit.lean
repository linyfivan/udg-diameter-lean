module

public import BeyondImp033ChargeAudit
public import BeyondImp033PieceAudit
public import BeyondImp033ViewsAudit
public import Imp13DriverAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Driver

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp033Selw BeyondImp033Piece
  BeyondImp033Views BeyondImp033Charge BeyondImp033Classify

@[expose] public def round33Driver : Stmt := round31DriverOf (round33Views bfs74) piece33

@[expose] public def rounds33 : Stmt := rounds31Of round33Driver

public theorem round33Driver_eq : round33Driver = .seq (round33Views bfs74)
    (.seq rdInit (.seq (whileCell 179 (dr31Body piece33)) dr31Handoff)) := rfl

section Writes

variable {n : ℕ}

@[expose] public def dr33LW (n j p c a : ℕ) : Prop :=
  dr31LW n j p c a ∨ classify33Writes n (lay33Route n) a ∨ stage33Writes n a

@[expose] public def rdWL33 (n j a : ℕ) : Prop :=
  rdWL31 n j a ∨ classify33Writes n (lay33Route n) a ∨ stage33Writes n a

public theorem ext33_addr {a : ℕ}
    (h : classify33Writes n (lay33Route n) a ∨ stage33Writes n a) :
    a < 176 ∨ a = 185 ∨ a = 186 ∨ (segBase n 28 ≤ a ∧ a < segBase n 30) := by
  have F := lay33_facts n
  rcases h with h | h
  · unfold classify33Writes at h; omega
  · unfold stage33Writes lay31OrdSlot slot33StageSrc slot33StageDst at h; omega

public theorem rdWL33_cases {j a : ℕ} (h : rdWL33 n j a) :
    rdWL31 n j a ∨ a < 176 ∨ a = 185 ∨ a = 186 ∨ (segBase n 28 ≤ a ∧ a < segBase n 30) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (ext33_addr h)

public theorem dr33LW_cases {j p c a : ℕ} (h : dr33LW n j p c a) :
    dr31LW n j p c a ∨ a < 176 ∨ a = 185 ∨ a = 186 ∨ (segBase n 28 ≤ a ∧ a < segBase n 30) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (ext33_addr h)

public theorem piece33Writes_sub_dr33LW {j p c a : ℕ} (h : piece33Writes n j p c a) :
    dr33LW n j p c a := by
  rcases h with h | h | h
  · left
    unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
      cstackBase at h
    unfold dr31LW
    omega
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

public theorem dr33LW_sub {j p c a : ℕ} (hp : p < seg n) (h : dr33LW n j p c a) :
    rdWL33 n j a := by
  rcases h with h | h
  · exact Or.inl (dr31LW_sub hp h)
  · exact Or.inr h

public theorem dr33LW_ctl {j p c : ℕ} : ¬ dr33LW n j p c 178 ∧ ¬ dr33LW n j p c 179 := by
  have F := lay33_facts n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases dr33LW_cases h with h | h
    · exact dr31LW_ctl.1 h
    · omega
  · rcases dr33LW_cases h with h | h
    · exact dr31LW_ctl.2 h
    · omega

public theorem dr33LW_off_ptr {j p c q : ℕ} (hq : q < n) (hqp : q ≠ p) (hc : n + 1 ≤ c) :
    ¬ dr33LW n j p c (regionBase n (bank74 (j + 1)) + q) := by
  have F := lay33_facts n
  have banks := rd_banks n j
  intro h
  rcases dr33LW_cases h with h | h
  · exact dr31LW_off_ptr hq hqp hc h
  · omega

public theorem dr33LW_off_list {j p c a : ℕ} (hp : p < n)
    (hc : c ≤ seg n) (lo : regionBase n (bank74 (j + 1)) + (n + 1) ≤ a)
    (hi : a < regionBase n (bank74 (j + 1)) + c) :
    ¬ dr33LW n j p c a := by
  have F := lay33_facts n
  have banks := rd_banks n j
  intro h
  rcases dr33LW_cases h with h | h
  · exact dr31LW_off_list hp hc lo hi h
  · omega

public theorem dr33LW_keep {j p c a : ℕ} (hp : p < seg n)
    (h : (∃ k, GlobalSlot33 k ∧ lay31OrdSlot n k ≤ a ∧ a < lay31OrdSlot n k + 2 * n) ∨
      (segBase n 30 ≤ a ∧ a < repIdBase31 n 73) ∨
      (lay33KW n ≤ a ∧ a < lay33KW n + n) ∨ (lay33BW n ≤ a ∧ a < lay33BW n + n)) :
    ¬ dr33LW n j p c a := by
  rcases h with ⟨k, hk, h1, h2⟩ | h | h
  · have O := orders33_keep n hk h1 h2
    rintro (w | w | w)
    · exact O.2.2.2.1 j p c hp w
    · exact O.1 j p c hp (Or.inr (Or.inl w))
    · exact O.1 j p c hp (Or.inr (Or.inr w))
  · have R := rep33_keep n a h.1 h.2
    rintro (w | w | w)
    · exact R.2.2.2.1 j p c hp w
    · exact R.1 j p c hp (Or.inr (Or.inl w))
    · exact R.1 j p c hp (Or.inr (Or.inr w))
  · obtain ⟨-, -, -, cls, -, -, stg, -, -, -, -, d31, -⟩ := selW33_keep n h
    rintro (w | w | w)
    · exact d31 j p c hp w
    · exact cls w
    · exact stg w

public theorem rdWL33_off {j a : ℕ} (h : rdWL33 n j a) :
    ¬ (176 ≤ a ∧ a < 178) ∧ ¬ (192 ≤ a ∧ a < 256 ∧ a ≠ 208) ∧ ¬ (seg n ≤ a ∧ a < 5 * seg n) ∧
      ¬ (segBase n 27 ≤ a ∧ a < segBase n 28) ∧
      (0 < j → ¬ (regionBase n (bank74 j) ≤ a ∧ a < regionBase n (bank74 j) + seg n)) := by
  have F := lay33_facts n
  have banks := rd_banks n j
  have low := low_le_seg n
  rcases rdWL33_cases h with h | h
  · unfold rdWL31 at h
    omega
  · omega

public theorem rdWL33_sub_round31 {j a : ℕ} (h : rdWL33 n j a) : round31Writes n a := by
  have F := lay33_facts n
  have banks := rd_banks n j
  have low := low_le_seg n
  unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
  rcases rdWL33_cases h with h | h
  · unfold rdWL31 at h
    omega
  · omega

end Writes

section piece

variable {n : ℕ}

public structure Piece33Run (ctx : Section74Context n) where
  tr : Fin ctx.σ → Type33Run n
  o13 : Fin n → List (ℕ × ℕ)
  bdCost : Fin n → ℕ
  next : Fin n → List (ℕ × ℕ)

@[expose] public def Piece33Run.dummy (ctx : Section74Context n) : Piece33Run ctx :=
  ⟨fun _ ↦ ⟨fun _ ↦ [], ⟨0, 0, fun _ ↦ []⟩, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ [],
    fun _ ↦ 0, fun _ ↦ [], fun _ ↦ [], fun _ ↦ []⟩, fun _ ↦ [], fun _ ↦ 0, fun _ ↦ []⟩

@[expose] public def Piece33Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece33Run ctx) : Prop :=
  (∀ t, (X.tr t).Ok K ctx L u j p t) ∧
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

@[expose] public noncomputable def piece33Bound (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece33Run ctx) : ℕ :=
  ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (X.tr t) +
    conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
      (ordC33 ctx u j (lastType ctx)) +
    ∑ s ∈ L.piece p ∩ L.bd, X.bdCost s +
    cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (X.next v).length)

@[expose] public noncomputable def pieceCells33 {ctx : Section74Context n} (L : StaticData74 n)
    (p : Fin L.count) (X : Piece33Run ctx) : ℕ :=
  rowListCells (L.pieceRows74 p X.next)

public theorem dr33Large_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round33PieceSpec pieceProg Kof cgP) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L) (K : Keep33 ctx L raw u j m)
    (hbank : 0 < (j : ℕ) → BankRows74 ctx L m (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n) :
    MemSpec (dr31Large pieceProg) m fun k m' ↦ ∃ X : Piece33Run ctx,
      Piece33Ok (Kof n) ctx L u j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p X.next) ∧
      Holds m' 180 (c + pieceCells33 L p X) ∧
      Holds m' 208 (max ans (pieceReadout74 ctx L j p)) ∧
      Keep33 ctx L raw u j m' ∧
      FrameOn (dr33LW n j p c) m m' ∧
      k ≤ piece33Bound cgP ctx L raw u j p X +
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
      refine MemSpec.mono (dr_rdStart_spec st₁ pw hp
        (rd_hold F₁ h178 (by omega) (by omega))) ?_
      rintro k₂ m₂ ⟨lst, h181, st₂, F₂, ck₂⟩
      refine ⟨lst, h181, st₂, (F₁.mono fun a h ↦ ?_).trans (F₂.mono fun a h ↦ ?_), by omega⟩
      · simp only [hW0]; omega
      · simp only [hW0]; omega
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, st₁, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p ord (pieceGround74 ctx L p) ctx.E ctx.Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ W0 a := fun a ha ↦ by
      simp only [hW0]; omega
    have K₁ : Keep33 ctx L raw u j m₁ := keep33_piece K F₁ fun a h ↦ by
      simp only [hW0] at h; omega
    refine MemSpec.mono (hP ctx L raw u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ) m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp K₁
      (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts st hp j hj0 ord v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega)))) ?_
    rintro k m' ⟨tr, o13, bd, next, h1, h2, h3, h4, h5, h6, h7, h8, h9, K', h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, K', ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (h15.mono fun a h ↦ piece33Writes_sub_dr33LW h)
      simp only [hW0] at h
      left
      unfold dr31LW
      omega
    · rw [ite_eq_left hj0]
      have : k ≤ piece33Bound cgP ctx L raw u j p ⟨tr, o13, bd, next⟩ := h16
      omega
  ·
    have hjw : (j : ℕ) < 2 ^ wordWidth 96 n := by
      have := j.isLt
      have hΔ := delta_le_of_large ctx L hp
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
    have K₁ : Keep33 ctx L raw u j m₁ := keep33_piece K F₁ fun a h ↦ by omega
    refine MemSpec.mono (hP ctx L raw u j p (regionBase n (bank74 j) + o) c ans row m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp K₁
      (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega))) ?_
    rintro k m' ⟨tr, o13, bd, next, h1, h2, h3, h4, h5, h6, h7, h8, h9, K', h15, h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, K', ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (h15.mono fun a h ↦ piece33Writes_sub_dr33LW h)
      left
      unfold dr31LW
      omega
    · rw [ite_eq_right (by omega)]
      have : k ≤ piece33Bound cgP ctx L raw u j p ⟨tr, o13, bd, next⟩ := h16
      omega

end piece

section loop

variable {n : ℕ}

@[expose] public noncomputable def rdOff33 {ctx : Section74Context n} {L : StaticData74 n}
    (D : Fin L.count → Piece33Run ctx) (k : ℕ) : ℕ :=
  bankTable74 n + ∑ q ∈ donePieces74 ctx L k, pieceCells33 L q (D q)

@[expose] public def RdDone33 (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece33Run ctx) (k : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ q ∈ donePieces74 ctx L k, Piece33Ok K ctx L u j q (D q) ∧
    Holds m (regionBase n (bank74 (j + 1)) + q) (rdOff33 D q) ∧
    RowList74 m (regionBase n (bank74 (j + 1)) + rdOff33 D q) (L.pieceRows74 q (D q).next)

@[expose] public def RdInv33 (Kof : ℕ → RoundConsts74) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (ans : ℕ) (mv : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  r ≤ L.count ∧ Holds m 179 r ∧ Holds m 178 (L.count - r) ∧
  Keep33 ctx L raw u j m ∧ FrameOn (rdWL33 n j) mv m ∧
  ∃ D : Fin L.count → Piece33Run ctx,
    RdDone33 (Kof n) ctx L u j D (L.count - r) m ∧
    Holds m 180 (rdOff33 D (L.count - r)) ∧
    Holds m 208 (max ans ((donePieces74 ctx L (L.count - r)).sup (pieceReadout74 ctx L j))) ∧
    a ≤ ∑ q ∈ donePieces74 ctx L (L.count - r),
      (piece33Bound cgP ctx L raw u j q (D q) + rdGlue31 L j q) + 80 * (L.count - r)

variable {ctx : Section74Context n} {L : StaticData74 n}

public theorem rd_off_le33 {D : Fin L.count → Piece33Run ctx} {k : ℕ} {q : Fin L.count}
    (hq : q ∈ donePieces74 ctx L k) : rdOff33 D q + pieceCells33 L q (D q) ≤ rdOff33 D k := by
  unfold rdOff33
  have hsub : insert q (donePieces74 ctx L q) ⊆ donePieces74 ctx L k := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hq
    · obtain ⟨h1, h2⟩ := rd_mem_done.mp hx
      exact rd_mem_done.mpr ⟨h1, by have := (rd_mem_done.mp hq).2; omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun x ↦ pieceCells33 L x (D x)) hsub
  rw [Finset.sum_insert (rd_not_mem_done_self q)] at this
  omega

public theorem rd_off_congr33 {D D' : Fin L.count → Piece33Run ctx} {k : ℕ}
    (h : ∀ q ∈ donePieces74 ctx L k, D' q = D q) : rdOff33 D' k = rdOff33 D k := by
  unfold rdOff33
  rw [Finset.sum_congr rfl fun q hq ↦ by rw [h q hq]]

public theorem rd_done_frame33 {K : RoundConsts74} {u : Draws33 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece33Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone33 K ctx L u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hB : regionBase n (bank74 (j + 1)) + seg n ≤ 2 ^ wordWidth 96 n)
    (hoff : rdOff33 D k ≤ seg n)
    (hWp : ∀ q ∈ donePieces74 ctx L k, ¬ W (regionBase n (bank74 (j + 1)) + q))
    (hWl : ∀ a, regionBase n (bank74 (j + 1)) + bankTable74 n ≤ a →
      a < regionBase n (bank74 (j + 1)) + rdOff33 D k → ¬ W a) :
    RdDone33 K ctx L u j D k m' := by
  intro q hq
  obtain ⟨ok, hh, lst⟩ := h q hq
  have le := rd_off_le33 (D := D) hq
  have qlt := q.isLt
  have lo : bankTable74 n ≤ rdOff33 D q := Nat.le_add_right _ _
  unfold bankTable74 at lo hWl
  refine ⟨ok, rd_hold F hh (by omega) (hWp q hq), lst.of_same (F.same fun a l u ↦ hWl a
    (by omega) (by unfold pieceCells33 at le; omega))⟩

public theorem rd_done_low33 {K : RoundConsts74} {u : Draws33 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece33Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone33 K ctx L u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hoff : rdOff33 D k ≤ seg n) (hW : ∀ a, W a → a < 256) :
    RdDone33 K ctx L u j D k m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have banks := rd_banks n j
  refine rd_done_frame33 h F cN (by omega) hoff (fun q _ hw ↦ ?_) (fun a l _ hw ↦ ?_)
  · have := hW _ hw
    omega
  · have := hW _ hw
    omega

public theorem dr33Body_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round33PieceSpec pieceProg Kof cgP)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows74 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv33 Kof cgP ctx L raw u j ans mv (r + 1) m a) :
    MemSpec (dr31Body pieceProg) m fun k m' ↦
      RdInv33 Kof cgP ctx L raw u j ans mv r m' (a + k + 4) := by
  obtain ⟨hr, h179, h178, K, F, D, done, h180, h208, ha⟩ := inv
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
  have st := K.static
  have cN := st.valid.count_le
  have banks := rd_banks n j
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = L.count - (r + 1) := ⟨_, rfl⟩
  rw [← hp0] at h178 done h180 h208 ha
  have hp0lt : p0 < L.count := by omega
  obtain ⟨p, pp⟩ : ∃ p : Fin L.count, (p : ℕ) = p0 := ⟨⟨p0, hp0lt⟩, rfl⟩
  have e1 : L.count - r = p0 + 1 := by omega
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have d227 : Holds m 227 (regionBase n .staticData) := dB .staticData
  have d193 : Holds m 193 n := dN
  obtain ⟨fle, fiff⟩ := rd_flag_iff (ctx := ctx) p
  have flag : Holds m (regionBase n .staticData + 12 * (n + 1) + p0 + 16)
      (L.pieceFlags ctx p) := by
    have := st.pFlags p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 12 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 12 * (n + 1) + p0 + 16 by omega] at this
  have h176 : Holds m 176 j := rd_hold F v176 (by omega) fun h ↦ (rdWL33_off h).1 (by omega)
  have hcells : ∀ q ∈ donePieces74 ctx L p0, pieceCells33 L q (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid ctx q _ fun v hv ↦
      ⟨((done q hq).1.2.2.2.2 v hv).1, ((done q hq).1.2.2.2.2 v hv).2.1⟩
  have notp : p ∉ donePieces74 ctx L p0 := pp ▸ rd_not_mem_done_self p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces74 ctx L p0) notp
    (fun q ↦ pieceCells33 L q (D q)) hcells (c := rdOff33 D p0) rfl
  unfold bankTable74 at cLo
  unfold dr31Body
  refine MemSpec.bind (rdFlag_spec (by omega) (by omega) (by omega) (by omega) d193 d227 h178
    flag) ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  have K₁ : Keep33 ctx L raw u j m₁ := keep33_piece K F₁ fun a h ↦ by omega
  have FW₁ : FrameOn (rdWL33 n j) mv m₁ :=
    F.trans (F₁.mono fun a h ↦ Or.inl (by unfold rdWL31; omega))
  by_cases hl : p ∈ largePieces74 ctx L
  ·
    have h3 : 3 ≤ L.pieceFlags ctx p := fiff.mpr hl
    rw [ite_eq_left h3] at h150
    have ans' := rd_ans_lt st npos j hans (donePieces74 ctx L p0)
      (fun q hq ↦ (rd_mem_done.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows74 ctx L m₁ (bank74 j) (prevOrder33 ctx u j)
        (fun p v ↦ clipRow74 ctx L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame (vbank hj) FW₁
        (fun a l u h ↦ (rdWL33_off h).2.2.2.2 hj ⟨l, u⟩) (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine MemSpec.bind (rd_ite_nonzero h150 one_pos (by omega)
      (dr33Large_spec hP npos hl K₁ bank₁ (by unfold bankTable74; omega) cHi
        (rd_hold F₁ h176 (by omega) (by omega)) g178
        (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans')
      (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, X, ok, hptr, lst, h180₂, h208₂, K₂, F₂, ck₂⟩
    have h178₂ : Holds m₂ 178 p0 :=
      rd_hold F₂ (rd_hold F₁ h178 (by omega) (by omega)) (by omega) dr33LW_ctl.1
    have h179₂ : Holds m₂ 179 (r + 1) :=
      rd_hold F₂ (rd_hold F₁ h179 (by omega) (by omega)) (by omega) dr33LW_ctl.2
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega) h178₂ h179₂) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have eqD : ∀ q ∈ donePieces74 ctx L p0, Function.update D p X q = D q := fun q hq ↦
      Function.update_of_ne (f := D) (v := X) (fun e : q = p ↦ notp (e ▸ hq))
    have eX : Function.update D p X p = X := Function.update_self (f := D) p X
    have doneEq : donePieces74 ctx L (L.count - r) = insert p (donePieces74 ctx L p0) := by
      rw [e1, ← pp]
      exact rd_done_succ_large hl
    have off1 : rdOff33 (Function.update D p X) (L.count - r) =
        rdOff33 D p0 + pieceCells33 L p X := by
      unfold rdOff33
      rw [doneEq, Finset.sum_insert notp, eX, Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq]]
      omega
    have pn : (p : ℕ) < seg n := by have := low_le_seg n; omega
    have FW₃ : FrameOn (rdWL33 n j) mv m₃ := (FW₁.trans (F₂.mono fun a h ↦
      dr33LW_sub pn h)).trans (F₃.mono fun a h ↦ Or.inl (by unfold rdWL31; omega))
    have K₃ : Keep33 ctx L raw u j m₃ := keep33_piece K₂ F₃ fun a h ↦ by omega
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, K₃, FW₃, Function.update D p X,
      ?_, ?_, ?_, ?_⟩
    ·
      have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨
          dr33LW n j p (rdOff33 D p0) a ∨ a = 178 ∨ a = 179) m m₃ :=
        ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
          (F₃.mono fun a h ↦ Or.inr (Or.inr h))
      have bigB : 256 ≤ regionBase n (bank74 (j + 1)) := by
        have := low_le_seg n
        omega
      have old := rd_done_frame33 done W13 cN (by omega) (by omega)
        (fun q hq h ↦ by
          have hq1 := (rd_mem_done.mp hq).2
          have hq2 := q.isLt
          rcases h with h | h | h
          · omega
          · exact dr33LW_off_ptr (by omega) (fun e ↦ by rw [e] at hq1; omega) cLo h
          · omega)
        (fun a l u h ↦ by
          unfold bankTable74 at l
          rcases h with h | h | h
          · omega
          · exact dr33LW_off_list (by omega) (by omega) l u h
          · omega)
      intro q hq
      rw [doneEq, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have offEq : rdOff33 (Function.update D q X) q = rdOff33 D p0 := by
          rw [pp]
          exact rd_off_congr33 eqD
        rw [eX, offEq]
        have := q.isLt
        exact ⟨ok, rd_hold F₃ hptr (by omega) (by omega),
          lst.of_same (F₃.same fun a l u ↦ by omega)⟩
      · obtain ⟨ok', hh, ls⟩ := old q hq
        have sub : ∀ q' ∈ donePieces74 ctx L q, Function.update D p X q' = D q' := fun q' hq' ↦
          eqD q' (rd_mem_done.mpr ⟨(rd_mem_done.mp hq').1, by
            have := (rd_mem_done.mp hq').2
            have := (rd_mem_done.mp hq).2
            omega⟩)
        rw [rd_off_congr33 sub, eqD q hq]
        exact ⟨ok', hh, ls⟩
    · rw [off1]
      exact rd_hold F₃ h180₂ (by omega) (by omega)
    · rw [doneEq, Finset.sup_insert]
      have e : max ans (pieceReadout74 ctx L j p ⊔ (donePieces74 ctx L p0).sup
          (pieceReadout74 ctx L j)) = max (max ans ((donePieces74 ctx L p0).sup
          (pieceReadout74 ctx L j))) (pieceReadout74 ctx L j p) := by omega
      rw [e]
      exact rd_hold F₃ h208₂ (by omega) (by omega)
    · rw [doneEq, Finset.sum_insert notp, eX,
        Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq], e1]
      have gp : rdGlue31 L j p = (if (j : ℕ) = 0 then 185 * (L.piece p).card + 36 * n + 200
          else 0) + 133 * n + 700 := rfl
      omega
  ·
    have h3 : ¬ 3 ≤ L.pieceFlags ctx p := fun h ↦ hl (fiff.mp h)
    rw [ite_eq_right h3] at h150
    refine MemSpec.bind (rd_ite_zero h150 (skipStmt_spec m₁) (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, rfl, rfl⟩
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega)
      (rd_hold F₁ h178 (by omega) (by omega)) (rd_hold F₁ h179 (by omega) (by omega))) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have doneEq : donePieces74 ctx L (L.count - r) = donePieces74 ctx L p0 := by
      rw [e1, ← pp]
      exact rd_done_succ_small hl
    have offEq : rdOff33 D (L.count - r) = rdOff33 D p0 := by
      unfold rdOff33
      rw [doneEq]
    have FW₃ : FrameOn (rdWL33 n j) mv m₃ :=
      FW₁.trans (F₃.mono fun a h ↦ Or.inl (by unfold rdWL31; omega))
    have K₃ : Keep33 ctx L raw u j m₃ := keep33_piece K₁ F₃ fun a h ↦ by omega
    have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨ a = 178 ∨ a = 179)
        m m₃ := (F₁.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ Or.inr h)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, K₃, FW₃, D, ?_, ?_, ?_, ?_⟩
    · have old := rd_done_low33 done W13 cN (le_trans (Nat.le_add_right _ _) cHi)
        (fun a h ↦ by rcases h with (h | h | h | h) | h | h <;> omega)
      unfold RdDone33 at old ⊢
      rw [doneEq]
      exact old
    · rw [offEq]
      exact rd_hold W13 h180 (by omega) (by omega)
    · rw [doneEq]
      exact rd_hold W13 h208 (by omega) (by omega)
    · rw [doneEq]
      omega

public theorem dr33Loop_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round33PieceSpec pieceProg Kof cgP)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows74 ctx L mv (bank74 j) (prevOrder33 ctx u j)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {m : Mem (wordWidth 96 n)} (inv0 : RdInv33 Kof cgP ctx L raw u j ans mv L.count m 0) :
    MemSpec (whileCell 179 (dr31Body pieceProg)) m fun k m' ↦
      ∃ a', RdInv33 Kof cgP ctx L raw u j ans mv 0 m' a' ∧ a' + 3 = 0 + k := by
  have hbig := word_big n
  exact MemSpec.whileCell_acc (RdInv33 Kof cgP ctx L raw u j ans mv) (by omega)
    (fun i m' a h ↦ ⟨by have := h.2.2.2.1.static.valid.count_le; have := h.1; omega, h.2.1⟩)
    (fun i m' a h ↦ dr33Body_spec hP npos hans v176 vbank h) inv0

end loop

section main

variable {n : ℕ}

public theorem lay33Ord_last {ctx : Section74Context n} (hσ : ctx.σ = 36) :
    lay33Ord n (.cum (((lastType ctx : Fin ctx.σ) : ℕ) + 1)) = lay31OrdSlot n 72 := by
  unfold lay33Ord ord33Slot lastType
  congr 1
  simp only
  omega

public theorem round33DriverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hV : Round33ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round33PieceSpec pieceProg Kof cgP)
    (hcg : 3 * cgP + 1646 ≤ cg) (hcgV : cgV ≤ cg) :
    Round33DriverSpecAt Ready bfs T Kof (round31DriverOf viewsProg pieceProg) cg := by
  intro hbfs hT hR n ctx L raw u j j' ans m npos hj hj' h176 hans rs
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
  unfold round31DriverOf

  refine MemSpec.bind (hV hbfs ctx L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, ordV, repV, selV, FV, ckV⟩
  have K0 : Keep33 ctx L raw u j mv := keep33_of_views rsV ordV repV selV
  have st := rsV.static
  have hσ := st.sigma_eq
  have cN := st.valid.count_le
  obtain ⟨dN, -, -, -, -⟩ := st.dirs.dir
  have d204 : Holds mv 204 L.count := st.dirs.pieces
  have d193 : Holds mv 193 n := dN
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)

  refine MemSpec.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (rdWL33 n j) mv mI := FI.mono fun a h ↦ Or.inl (by unfold rdWL31; omega)
  have KI : Keep33 ctx L raw u j mI := keep33_piece K0 FI fun a h ↦ by omega
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI rsV.answer (by omega) (by omega)
  have inv0 : RdInv33 Kof cgP ctx L raw u j ans mv L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, KI, FWI,
      fun _ ↦ Piece33Run.dummy ctx, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [Nat.sub_self, rd_done_zero] at hq
      simp at hq
    · rw [Nat.sub_self]
      unfold rdOff33
      rw [rd_done_zero, Finset.sum_empty, Nat.add_zero]
      exact i180
    · rw [Nat.sub_self, rd_done_zero, Finset.sup_empty]
      have e : max ans (⊥ : ℕ) = ans := by simp
      rw [e]
      exact a208
    · simp

  refine MemSpec.bind (dr33Loop_spec hP npos hans v176 (fun hjp ↦ rsV.persist hjp) inv0) ?_
  rintro kL mL ⟨a', ⟨-, -, -, KL, FL, D, done, -, h208L, ha⟩, ha'⟩
  rw [Nat.sub_zero, rd_done_count] at h208L ha
  have stL := KL.static
  have done' : ∀ p ∈ largePieces74 ctx L, Piece33Ok (Kof n) ctx L u j p (D p) ∧
      Holds mL (regionBase n (bank74 (j + 1)) + p) (rdOff33 D p) ∧
      RowList74 mL (regionBase n (bank74 (j + 1)) + rdOff33 D p)
        (L.pieceRows74 p (D p).next) := fun p hp ↦
    done p (by rw [Nat.sub_zero, rd_done_count]; exact hp)

  have owL : OrderWords31 mL (lay31OrdSlot n 72) (order33 ctx j (lastView33 ctx) u) := by
    have h := (KL.orders.2 (lastType ctx)).2.1
    rw [lay33Ord_last hσ] at h
    exact h

  have bankL : BankRows74 ctx L mL (bank74 j') (prevOrder33 ctx u j')
      (fun p v ↦ clipRow74 ctx L j' p .previousFull v) := by
    intro p hp
    obtain ⟨ok, hptr, lst⟩ := done' p hp
    have hcells : ∀ q ∈ donePieces74 ctx L p, pieceCells33 L q (D q) ≤
        (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
      round74Piece_out_cells_le stL.valid ctx q _ fun v hv ↦
        ⟨((done' q (rd_mem_done.mp hq).1).1.2.2.2.2 v hv).1,
          ((done' q (rd_mem_done.mp hq).1).1.2.2.2.2 v hv).2.1⟩
    obtain ⟨fit1, fit2⟩ := bankRows74_entry_fit stL.valid cN ctx (donePieces74 ctx L p)
      (rd_not_mem_done_self p) (fun q ↦ pieceCells33 L q (D q)) hcells (o := rdOff33 D p) rfl
      (D p).next fun v hv ↦ ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1⟩
    have bj' : bank74 (j' : ℕ) = bank74 ((j : ℕ) + 1) := by rw [hj']
    rw [bj']
    refine ⟨rdOff33 D p, (D p).next, hptr, fit1, fit2, lst, fun v hv ↦
      ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1, ?_⟩⟩
    rw [hj', prevOrder33_succ_ordC33]
    beta_reduce
    rw [rd_clip_handoff stL hp j hv]
    exact (ok.2.2.2.2 v hv).2.2

  refine MemSpec.mono (prev33Handoff_spec u j stL KL.dir owL) ?_
  rintro kH mF ⟨owF, FH, ckH⟩
  set WE : ℕ → Prop := fun a ↦ rdWL33 n j a ∨ (128 ≤ a ∧ a < 132) ∨
    (segBase n 29 ≤ a ∧ a < segBase n 30) with hWE
  have FE : FrameOn WE mv mF := (FL.mono fun a h ↦ Or.inl h).trans
    (FH.mono fun a h ↦ Or.inr (by omega))
  have offE : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) ∨
      (segBase n 27 ≤ a ∧ a < segBase n 28) → a ≠ 208 → ¬ WE a := fun a ha hne h ↦ by
    simp only [hWE] at h
    rcases h with h | h | h
    · have := rdWL33_off h
      omega
    · omega
    · omega
  refine ⟨⟨pc_static stL FH (fun a h ↦ by omega), ?_, ⟨rsV.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same rsV.dir (FE.same fun a l u ↦ offE a (by omega) (by omega)) le_rfl le_rfl
      (by omega),
    ⟨rsV.draws.1, fun i ↦ ?_⟩,
    dr_clean_frame KL.posClean FH (fun a l u ↦ by omega),
    rd_hold FH h208L (by omega) (by omega),
    fun _ ↦ by rw [hj']; exact owF,
    fun _ ↦ rd_bankRows_frame bankL FH (fun a l u ↦ by
      rcases rd_banks n (j' : ℕ) with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega) (by
      rcases rd_banks n (j' : ℕ) with ⟨b, -, -⟩ | ⟨b, -, -⟩ <;> omega) cN⟩, ?_, ?_, ?_⟩
  ·
    have e := bp74Static_eq n
    refine hR ctx mv mF rsV.ready (FE.same fun a l u ↦ offE a ?_ ?_)
      (FE.same fun a l u ↦ offE a ?_ ?_) (FE.same fun a l u ↦ offE a ?_ ?_)
      (FE.same fun a l u ↦ offE a ?_ ?_) (FE.same fun a l u ↦ offE a ?_ ?_)
    all_goals (try simp only [low74Dir, dir74Ans, cstackBase, bfsPrivate74] at l u)
    all_goals omega
  ·
    have hb := rsV.bits.1
    have := x.isLt
    rw [FE.read (by omega) (offE _ (by omega) (by omega))]
    exact rsV.bits.2 x
  ·
    have hd := rsV.draws.1
    have := i.isLt
    exact rd_hold FE (rsV.draws.2 i) (by omega) (offE _ (by omega) (by omega))
  ·
    show Same 176 178 m mF
    refine ((FV.same fun a l u ↦ by
      unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega).trans
      (FL.same fun a l u h ↦ (rdWL33_off h).1 ⟨l, u⟩)).trans (FH.same fun a l u ↦ by omega)
  ·
    refine ((FV.mono fun a h ↦ ?_).trans (FL.mono fun a h ↦ rdWL33_sub_round31 h)).trans
      (FH.mono fun a h ↦ ?_)
    · unfold views31Writes ctl74Item ctl74ItemLeft cstackBase at h
      unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
      omega
    · unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
      omega
  ·
    have hkV : kV ≤ views33Charge (Kof n).T cgV ctx raw j := by rw [hT n]; exact ckV
    have hG := dr_glue_sum_le ctx L (j : ℕ)
    have hkD := dr_cost_glue (l := lg31 n) (σ := ctx.σ) ckI ckH hG cN
    have adq := round33Charge_adequate' (Kof n) (cg := cg) (cgP := cgP) (cgV := cgV)
      (cgD := 1000) (by omega) hcgV ctx L raw u j (fun p ↦ (D p).tr)
      (fun p ↦ (D p).o13) (fun p ↦ (D p).bdCost) (fun p ↦ (D p).next)
      (fun p ↦ piece33Bound cgP ctx L raw u j p (D p)) kV
      (kI + 3 + kH + ∑ q ∈ largePieces74 ctx L, rdGlue31 L j q + 80 * L.count)
      (fun p hp ↦ (done' p hp).1.1) (fun p hp ↦ (done' p hp).1.2.1)
      (fun p hp ↦ (done' p hp).1.2.2.1) (fun p hp ↦ (done' p hp).1.2.2.2.1)
      (fun p hp ↦ (done' p hp).1.2.2.2.2) (fun p hp ↦ le_rfl) hkV hkD
    rw [Finset.sum_add_distrib] at ha
    omega

end main

section rounds

variable {n : ℕ}

public theorem draws33_frame {ctx : Section74Context n} {u : Draws33 ctx}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : DrawsAt33 ctx u m) (F : FrameOn W m m')
    (hW : ∀ a, segBase n 27 ≤ a → a < segBase n 28 → ¬ W a) : DrawsAt33 ctx u m' := by
  have F0 := lay33_facts n
  refine ⟨h.1, fun i ↦ ?_⟩
  have hi := i.isLt
  have c := h.1
  exact rd_hold F (h.2 i) (by omega) (hW _ (by omega) (by omega))

public theorem rl_state_frame33
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (hR : ReadyAnsFrame74 Ready) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : RoundState33 Ready ctx L raw u j ans m) (F : FrameOn (fun a ↦ a = 176 ∨ a = 177) m m') :
    RoundState33 Ready ctx L raw u j ans m' := by
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have nW : ∀ a, a < 176 ∨ 177 < a → ¬ (a = 176 ∨ a = 177) := fun a h ↦ by omega
  have e1 : low74Dir = 192 := rfl
  have e2 : dir74Ans = 208 := rfl
  have e3 : cstackBase = 256 := rfl
  have e4 : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s33 : segBase n 33 = 33 * seg n := rfl
  refine ⟨pc_static h.static F (fun a ha ↦ Or.inl (by rcases ha with ha | ha <;> omega)), ?_,
    ⟨h.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same h.dir (F.same fun a l u ↦ nW a (by omega)) le_rfl le_rfl (by omega),
    draws33_frame h.draws F (fun a l u ↦ nW a (by omega)),
    dr_clean_frame h.posClean F (fun a l u ↦ nW a (by omega)),
    rd_hold F h.answer (by omega) (nW _ (by omega)),
    fun hj ↦ dr_orderWords_frame (k := 0) (by norm_num) (h.prev hj) F
      (fun a l u ↦ nW a (by omega)), fun hj ↦ ?_⟩
  · exact hR ctx m m' h.ready (F.same fun a l u ↦ nW a (by omega))
      (F.same fun a l u ↦ nW a (by omega)) (F.same fun a l u ↦ nW a (by omega))
      (F.same fun a l u ↦ nW a (by omega)) (F.same fun a l u ↦ nW a (by omega))
  · have hb := h.bits.1
    have := x.isLt
    exact (F.read (i := regionBase n .table + (x : ℕ)) (by omega) (nW _ (by omega))).trans
      (h.bits.2 x)
  · have cN := h.static.valid.count_le
    rcases rd_banks n (j : ℕ) with ⟨b1, -, -⟩ | ⟨b1, -, -⟩
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u ↦ nW a (by omega)) (by omega) cN
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u ↦ nW a (by omega)) (by omega) cN

@[expose] public def RlInv33 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) (ans0 : ℕ)
    (m0 : Mem (wordWidth 96 n)) (i : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ d, d + i = ctx.activeRounds ∧ Holds m 177 i ∧ Holds m 176 d ∧
    (∀ jj : Fin ctx.rounds, (jj : ℕ) = d →
      RoundState33 Ready ctx L raw u jj (answerAfter74 ctx L ans0 d) m) ∧
    answerAfter74 ctx L ans0 d < 2 ^ wordWidth 96 n ∧
    FrameOn (loop31Writes n) m0 m ∧
    a ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < d then
      round33Charge (Kof n) cg ctx L raw u j else 0) + 16 * d

public theorem rl_step33
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hD : Round33DriverSpecAt Ready bfs T Kof drv cg) (hbfs : BfsSeeds74 Ready bfs T)
    (hT : ∀ n, (Kof n).T = T) (hR : ReadyAnsFrame74 Ready)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx} {ans0 : ℕ}
    {m0 : Mem (wordWidth 96 n)} (npos : 0 < n) {i : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv33 Ready Kof cg ctx L raw u ans0 m0 (i + 1) m a) :
    MemSpec (rlBody drv) m fun k m' ↦ RlInv33 Ready Kof cg ctx L raw u ans0 m0 i m' (a + k + 4) := by
  obtain ⟨d, hd, h177, h176, hst, hlt, F0, ha⟩ := h
  have hbig := word_big n
  have hr := ctx.activeRounds_succ_le_rounds
  obtain ⟨jd, hjd⟩ : ∃ jd : Fin ctx.rounds, (jd : ℕ) = d := ⟨⟨d, by omega⟩, rfl⟩
  subst hjd
  obtain ⟨jd', hjd'⟩ : ∃ jd' : Fin ctx.rounds, (jd' : ℕ) = jd + 1 := ⟨⟨jd + 1, by omega⟩, rfl⟩
  have S := hst jd rfl
  have c176 : ctl74Round = 176 := rfl
  have c178 : ctl74Piece = 178 := rfl
  unfold rlBody
  refine MemSpec.bind (hD hbfs hT hR ctx L raw u jd jd' (answerAfter74 ctx L ans0 jd) m npos
    (by omega) hjd' h176 hlt S) ?_
  rintro kD mD ⟨S', same, FD, ck⟩
  have d176 : Holds mD 176 jd := Holds.of_same h176 same (by omega) (by omega) (by omega)
  have d177 : Holds mD 177 (i + 1) := Holds.of_same h177 same (by omega) (by omega) (by omega)
  refine MemSpec.mono (rlTail_spec (by omega) d176 d177) ?_
  rintro kT mT ⟨t176, t177, FT, ckT⟩
  have e2 : answerAfter74 ctx L ans0 ((jd : ℕ) + 1) =
      max (answerAfter74 ctx L ans0 jd) (roundReadout74 ctx L jd) := by
    rw [answerAfter74]
  refine ⟨(jd : ℕ) + 1, by omega, t177, t176, ?_, ?_, ?_, ?_⟩
  · intro jj hjj
    have e : jj = jd' := Fin.ext (hjj.trans hjd'.symm)
    subst e
    rw [e2]
    exact rl_state_frame33 hR S' FT
  · rw [e2]
    exact rd_ans_lt S.static npos jd hlt (largePieces74 ctx L) (Finset.Subset.refl _)
  · exact F0.trans ((FD.mono rl_sub_drv31).trans (FT.mono rl_sub_tail31))
  · rw [rl_sum_update31 (fun j ↦ round33Charge (Kof n) cg ctx L raw u j) jd]
    omega

public theorem rounds33Of_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hD : Round33DriverSpecAt Ready bfs T Kof drv cg) (hcg : 16 ≤ cg) :
    Rounds33LoopSpecAt Ready bfs T Kof (rounds31Of drv) cg := by
  intro hbfs hT hR n ctx L raw u j0 ans0 m npos hj0 hans hΔ2 rs
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt ctx hΔ
  have hr := ctx.activeRounds_succ_le_rounds
  have d203 : Holds m 203 ctx.activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine MemSpec.bind (rlInit_spec (by omega) d203) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv33 Ready Kof cg ctx L raw u ans0 m ctx.activeRounds mI 0 := by
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono rl_sub_tail31, Nat.zero_le _⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame33 hR rs FI
  refine MemSpec.mono (MemSpec.whileCell_acc (RlInv33 Ready Kof cg ctx L raw u ans0 m) (by omega)
    (fun i m' a h ↦ by
      obtain ⟨d, hd, h177, -⟩ := h
      exact ⟨by omega, h177⟩)
    (fun i m' a h ↦ rl_step33 hD hbfs hT hR npos h) inv0) ?_
  rintro kL mL ⟨a', ⟨d, hd, -, -, hst, -, FL, ha⟩, ha'⟩
  have hdA : d = ctx.activeRounds := by omega
  subst hdA
  have SA := hst ⟨ctx.activeRounds, by omega⟩ rfl
  have big16 : 16 * (ctx.activeRounds + 1) ≤ cg * (ctx.activeRounds + 1) :=
    Nat.mul_le_mul_right (ctx.activeRounds + 1) hcg
  exact ⟨SA.answer, SA.static, FL, by omega⟩

public theorem rounds33_driverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hV : Round33ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round33PieceSpec pieceProg Kof cgP)
    (hcg : 3 * cgP + 1646 ≤ cg) (hcgV : cgV ≤ cg) :
    Rounds33LoopSpecAt Ready bfs T Kof (rounds31Of (round31DriverOf viewsProg pieceProg)) cg :=
  rounds33Of_spec (round33DriverOf_spec hV hP hcg hcgV) (by omega)

end rounds

section concrete

@[expose] public def cgDrv33 : ℕ := 3 * c31Const 450 300 + 1646

public theorem cgDrv33_eq : cgDrv33 = 279146 := rfl

public theorem queryConsts74_T (T : ℕ → ℕ) (C C1 ε : ℝ) :
    ∀ n, (queryConsts74 T C C1 ε n 1000).T = T := fun _ ↦ rfl

public theorem round33Driver_spec {cg : ℕ} (hcg : cgDrv33 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Round33DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) round33Driver cg :=
  round33DriverOf_spec (round33Views_spec_of_le (cg := cgV33) le_rfl)
    (round33Piece_spec (cg := c31Const 450 300) le_rfl rep Cpos C1pos lin _) hcg
    (by unfold cgDrv33 c31Const at hcg; unfold cgV33; omega)

public theorem rounds33_spec {cg : ℕ} (hcg : cgDrv33 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds33 cg :=
  rounds33Of_spec (round33Driver_spec hcg rep Cpos C1pos lin)
    (by unfold cgDrv33 c31Const at hcg; omega)

public theorem rounds33_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ cg : ℕ, cgDrv33 ≤ cg →
      Round33DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
        (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) round33Driver cg ∧
      Rounds33LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
        (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds33 cg := by
  obtain ⟨C, C1, Cpos, C1pos, h⟩ := round33Piece_constants ε hε
  refine ⟨C, C1, Cpos, C1pos, fun cg hcg ↦ ?_⟩
  have hd : Round33DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) round33Driver cg :=
    round33DriverOf_spec (round33Views_spec_of_le (cg := cgV33) le_rfl)
      (h (bfsSteps74 bs74CB) (c31Const 450 300) le_rfl) hcg
      (by unfold cgDrv33 c31Const at hcg; unfold cgV33; omega)
  exact ⟨hd, rounds33Of_spec hd (by unfold cgDrv33 c31Const at hcg; omega)⟩

end concrete

end BeyondImp033Driver

#print axioms BeyondImp033Driver.round33Driver_eq
#print axioms BeyondImp033Driver.ext33_addr
#print axioms BeyondImp033Driver.rdWL33_cases
#print axioms BeyondImp033Driver.dr33LW_cases
#print axioms BeyondImp033Driver.piece33Writes_sub_dr33LW
#print axioms BeyondImp033Driver.dr33LW_sub
#print axioms BeyondImp033Driver.dr33LW_ctl
#print axioms BeyondImp033Driver.dr33LW_off_ptr
#print axioms BeyondImp033Driver.dr33LW_off_list
#print axioms BeyondImp033Driver.dr33LW_keep
#print axioms BeyondImp033Driver.rdWL33_off
#print axioms BeyondImp033Driver.rdWL33_sub_round31
#print axioms BeyondImp033Driver.dr33Large_spec
#print axioms BeyondImp033Driver.rd_off_le33
#print axioms BeyondImp033Driver.rd_off_congr33
#print axioms BeyondImp033Driver.rd_done_frame33
#print axioms BeyondImp033Driver.rd_done_low33
#print axioms BeyondImp033Driver.dr33Body_spec
#print axioms BeyondImp033Driver.dr33Loop_spec
#print axioms BeyondImp033Driver.lay33Ord_last
#print axioms BeyondImp033Driver.round33DriverOf_spec
#print axioms BeyondImp033Driver.draws33_frame
#print axioms BeyondImp033Driver.rl_state_frame33
#print axioms BeyondImp033Driver.rl_step33
#print axioms BeyondImp033Driver.rounds33Of_spec
#print axioms BeyondImp033Driver.rounds33_driverOf_spec
#print axioms BeyondImp033Driver.cgDrv33_eq
#print axioms BeyondImp033Driver.queryConsts74_T
#print axioms BeyondImp033Driver.round33Driver_spec
#print axioms BeyondImp033Driver.rounds33_spec
#print axioms BeyondImp033Driver.rounds33_constants
