module

public import Imp13RoundSpecAudit
public import Imp13ChargeAudit

namespace ImproveAudit

open Finset BaselineAudit UDG.Ram

@[expose] public def dr31PrevCopy : Stmt :=
  .seq (copyWordCell 193 128) (.seq (copyWordCell 215 129)
    (.seq (order74OpCells .add 130 232 193) (moveWordsDown 128)))

@[expose] public def dr31Handoff : Stmt :=
  .seq (order74OpCells .add 128 193 193) (.seq (bumpCell 129 215 193 144)
    (.seq (copyWordCell 215 130) (moveWordsDown 128)))

@[expose] public def dr31Large (pieceProg : Stmt) : Stmt :=
  .seq (iteCell 176 (.seq dr31PrevCopy rdStart) rdLoad) pieceProg

@[expose] public def dr31Body (pieceProg : Stmt) : Stmt :=
  .seq rdFlag (.seq (iteCell 150 skipStmt (dr31Large pieceProg))
    (.seq (addConstCell 178 178 1) (subConstCell 179 179 1)))

@[expose] public def round31DriverOf (viewsProg pieceProg : Stmt) : Stmt :=
  .seq viewsProg (.seq rdInit (.seq (whileCell 179 (dr31Body pieceProg)) dr31Handoff))

@[expose] public def rounds31Of (drv : Stmt) : Stmt := rounds74Of drv

section frames
variable {n : ℕ}

public theorem dr_top (n : ℕ) : segBase n 37 < 2 ^ wordWidth 96 n := (lay31_end_le n .draws).2

@[expose] public def Ext31 (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) (j : Fin ctx.rounds)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Dir31Extra m n ∧ DrawsAt31 ctx u m ∧ OrdersReady31 ctx raw u j m ∧ RepReady31 ctx raw j m

public theorem dr_orderWords_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {k : ℕ}
    (hk : k ≤ 72) {ord : Fin n ≃ Fin n} (h : OrderWords31 m (lay31OrdSlot n k) ord)
    (F : FrameOn W m m') (hW : ∀ a, segBase n 29 ≤ a → a < segBase n 30 → ¬ W a) :
    OrderWords31 m' (lay31OrdSlot n k) ord := by
  obtain ⟨-, r2⟩ := lay31_ordSlot_range (n := n) (N := n) hk le_rfl
  have lo : segBase n 29 ≤ lay31OrdSlot n k := by unfold lay31OrdSlot lay31Ord; omega
  have t := dr_top n
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  refine ⟨fun r ↦ ?_, fun x ↦ ?_⟩
  · have := r.isLt
    exact rd_hold F (h.1 r) (by omega) (hW _ (by omega) (by omega))
  · have := x.isLt
    exact rd_hold F (h.2 x) (by omega) (hW _ (by omega) (by omega))

public theorem dr_repReady_frame {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (hσ : ctx.σ ≤ 36) (h : RepReady31 ctx raw j m)
    (F : FrameOn W m m') (hW : ∀ a, segBase n 30 ≤ a → a < segBase n 32 → ¬ W a) :
    RepReady31 ctx raw j m' := by
  intro leg hleg
  obtain ⟨h1, h2, h3, h4⟩ := h leg hleg
  have hf : famIdx31 ctx.σ leg.family < 73 := by have := famIdx31_lt leg; omega
  obtain ⟨i1, i2⟩ := repIdBase31_fits n hf
  obtain ⟨-, t2⟩ := repTabBase31_fits n hf
  have t1 : segBase n 30 ≤ repTabBase31 n (famIdx31 ctx.σ leg.family) := by
    unfold repTabBase31 lay31RepTable lay31RepTab; omega
  have hq := repQ31_le ctx raw j leg.family
  have t := dr_top n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  refine ⟨fun x ↦ ?_, fun a ↦ ?_, ?_, fun a s ↦ ?_⟩
  · have := x.isLt
    exact rd_hold F (h1 x) (by omega) (hW _ (by omega) (by omega))
  · have := a.isLt
    exact rd_hold F (h2 a) (by omega) (hW _ (by omega) (by omega))
  · exact rd_hold F h3 (by omega) (hW _ (by omega) (by omega))
  · have ha := a.isLt
    have hs := s.isLt
    have : (a : ℕ) * n + s < n * n := by nlinarith
    exact rd_hold F (h4 a s) (by omega) (hW _ (by omega) (by omega))

public theorem dr_draws_frame {ctx : Section74Context n} {u : Draws31 ctx}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : DrawsAt31 ctx u m) (F : FrameOn W m m')
    (hW : ∀ a, segBase n 27 ≤ a → a < segBase n 28 → ¬ W a) : DrawsAt31 ctx u m' := by
  refine ⟨h.1, fun r s ↦ ?_⟩
  have hi := (finProdFinEquiv (r, s)).isLt
  have c := h.1
  have t := dr_top n
  have e : lay31Draws n = segBase n 27 := rfl
  have e28 : segBase n 28 = 28 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  exact rd_hold F (h.2 r s) (by omega) (hW _ (by omega) (by omega))

public theorem dr_clean_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : CleanWords (lay31Pos n) n n m) (F : FrameOn W m m')
    (hW : ∀ a, segBase n 32 ≤ a → a < segBase n 33 → ¬ W a) : CleanWords (lay31Pos n) n n m' := by
  intro p hp
  have e : lay31Pos n = segBase n 32 := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have t := dr_top n
  have e33 : segBase n 33 = 33 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  have ls := low_le_seg n
  rw [F.read (by omega) (hW _ (by omega) (by omega))]
  exact h p hp

public theorem dr_ext_frame {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx} {j : Fin ctx.rounds}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (hσ : ctx.σ ≤ 36) (h : Ext31 ctx raw u j m)
    (F : FrameOn W m m') (hD : ∀ a, 211 ≤ a → a < 221 → ¬ W a)
    (hR : ∀ a, segBase n 27 ≤ a → a < repIdBase31 n 73 → ¬ W a) : Ext31 ctx raw u j m' := by
  have e27 : segBase n 27 = 27 * seg n := rfl
  have e28 : segBase n 28 = 28 * seg n := rfl
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have top := repIdTop31 n
  have hb := word_big n
  refine ⟨Dir31Extra.of_same h.1 (F.same fun a l u ↦ hD a l u) le_rfl le_rfl (by omega),
    dr_draws_frame h.2.1 F (fun a l u ↦ hR a l (by omega)),
    fun o ↦ dr_orderWords_frame (ordSlot31_le hσ o) (h.2.2.1 o) F
      (fun a l u ↦ hR a (by omega) (by omega)),
    RepReady31.of_frame hσ h.2.2.2 F (fun a l u ↦ hR a (by omega) u)⟩

end frames

section copies
variable {n : ℕ}

public theorem dr_orderWords_getD (ord : Fin n ≃ Fin n) {j : ℕ} (hj : j < n) :
    (orderWords ord).getD j 0 = (ord.symm ⟨j, hj⟩ : ℕ) := by
  unfold orderWords
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

public theorem dr31PrevCopy_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {ord : Fin n ≃ Fin n} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ow : OrderWords31 m (lay31OrdSlot n 0) ord) :
    MemSpec dr31PrevCopy m fun k m' ↦
      PositionWords (regionBase n .views + n) (orderWords ord) m' ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨
        (regionBase n .views + n ≤ a ∧ a < regionBase n .views + n + n)) m m' ∧
      k ≤ 36 * n + 18 := by
  have hbig := word_big n
  have t := dr_top n
  have ls := low_le_seg n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have vv : regionBase n .views = 8 * seg n := rfl
  have e29 : lay31Ord n = 29 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dN
  have d232 : Holds m 232 (regionBase n .views) := dB .views
  have d215 : Holds m 215 (lay31Ord n) := dx.2.2.2.2.1
  have e0 : lay31OrdSlot n 0 = lay31Ord n := by unfold lay31OrdSlot; simp
  rw [e0] at ow
  unfold dr31PrevCopy
  mstep copyWordCell_spec (src := 193) (dst := 128) (v := BitVec.ofNat _ n) d193
  mstep copyWordCell_spec (src := 215) (dst := 129) (v := BitVec.ofNat _ (lay31Ord n))
    (by cell_read)
  mstep order74AddCells_spec (dst := 130) (aSlot := 232) (bSlot := 193)
    (a := regionBase n .views) (b := n) (by cell_read) (by cell_read)
  refine MemSpec.mono (moveWordsDown_spec (C := 128) (src := lay31Ord n)
    (dst := regionBase n .views + n) (len := n)
    (v := fun j ↦ BitVec.ofNat _ ((orderWords ord).getD j 0)) (by omega) (by omega) (by omega)
    (by cell_read) (by cell_read) (by cell_read) (fun j hj ↦ ?_)) ?_
  · have h := ow.1 ⟨j, hj⟩
    rw [dr_orderWords_getD ord hj]
    simp (disch := omega) only [cellUpdate_other]
    exact h
  · rintro k m' ⟨pos, keeps, same, ck⟩
    have F := FrameOn.of_move74 keeps same
    refine ⟨fun j hj ↦ ?_, ?_, by omega⟩
    · have hj' : j < n := by simpa [orderWords] using hj
      have := pos j hj'
      rwa [List.getD_eq_getElem _ _ hj] at this
    · intro i fi wi
      rw [F i fi (fun h ↦ wi (by omega))]
      simp (disch := omega) only [cellUpdate_other]

@[expose] public def drSlotWord (ord : Fin n ≃ Fin n) (j : ℕ) : ℕ :=
  if h : j < n then (ord.symm ⟨j, h⟩ : ℕ) else if h' : j - n < n then (ord ⟨j - n, h'⟩ : ℕ) else 0

public theorem dr31Handoff_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {ord : Fin n ≃ Fin n} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ow : OrderWords31 m (lay31OrdSlot n 72) ord) :
    MemSpec dr31Handoff m fun k m' ↦
      OrderWords31 m' (lay31OrdSlot n 0) ord ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨ (lay31Ord n ≤ a ∧ a < lay31Ord n + (n + n))) m m' ∧
      k ≤ 72 * n + 200 := by
  have hbig := word_big n
  have t := dr_top n
  have ls := low_le_seg n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 146 * n + 300 ≤ seg n := by nlinarith
  have e29 : lay31Ord n = 29 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  obtain ⟨dN, -, -, -, -⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dN
  have d215 : Holds m 215 (lay31Ord n) := dx.2.2.2.2.1
  have e0 : lay31OrdSlot n 0 = lay31Ord n := by unfold lay31OrdSlot; simp
  have e72 : lay31OrdSlot n 72 = lay31Ord n + 144 * n := by unfold lay31OrdSlot; ring
  rw [e72] at ow
  rw [e0]
  unfold dr31Handoff
  mstep order74AddCells_spec (dst := 128) (aSlot := 193) (bSlot := 193) (a := n) (b := n) d193 d193
  mstep bumpCell_spec (dst := 129) (aSlot := 215) (bSlot := 193) (mult := 144) (a := lay31Ord n)
    (b := n) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 215) (dst := 130) (v := BitVec.ofNat _ (lay31Ord n))
    (by cell_read)
  refine MemSpec.mono (moveWordsDown_spec (C := 128) (src := lay31Ord n + 144 * n)
    (dst := lay31Ord n) (len := n + n) (v := fun j ↦ BitVec.ofNat _ (drSlotWord ord j))
    (by omega) (by omega) (by omega) (by cell_read) (by cell_read) (by cell_read)
    (fun j hj ↦ ?_)) ?_
  · simp (disch := omega) only [cellUpdate_other]
    by_cases h : j < n
    · have hv := ow.1 ⟨j, h⟩
      simp only [drSlotWord, h, ↓reduceDIte]
      exact hv
    · have h' : j - n < n := by omega
      have hv := ow.2 ⟨j - n, h'⟩
      simp only [drSlotWord, h, ↓reduceDIte, h']
      rw [show lay31Ord n + 144 * n + j = lay31Ord n + 144 * n + n + (j - n) by omega]
      exact hv
  · rintro k m' ⟨pos, keeps, same, ck⟩
    have F := FrameOn.of_move74 keeps same
    refine ⟨⟨fun r ↦ ?_, fun x ↦ ?_⟩, ?_, by omega⟩
    · have := pos r (by omega)
      simp only [drSlotWord, r.isLt, ↓reduceDIte, Fin.eta] at this
      exact this
    · have hx := x.isLt
      have := pos (n + x) (by omega)
      have h1 : ¬ n + (x : ℕ) < n := by omega
      have h2 : n + (x : ℕ) - n < n := by omega
      simp only [drSlotWord, h1, ↓reduceDIte, h2] at this
      rw [show lay31Ord n + n + (x : ℕ) = lay31Ord n + (n + x) by omega]
      simp only [Holds]
      rw [this]
      congr 4
      exact Fin.ext (by simp)
    · intro i fi wi
      rw [F i fi (fun h ↦ wi (by omega))]
      simp (disch := omega) only [cellUpdate_other]

end copies

section start
variable {n : ℕ}

public theorem dr_rdStart_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {p : Fin L.count} {ord : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (ow : PositionWords (regionBase n .views + n) (orderWords ord) m)
    (hp : p ∈ largePieces74 ctx L) (c178 : Holds m 178 p) :
    MemSpec rdStart m fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) m m' ∧
      k ≤ 133 * n + 185 * (L.piece p).card + 600 := by
  have hbig := word_big n
  have q := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at q
  have nS : 6 * n + 300 ≤ seg n := by nlinarith
  have hΔ := delta_le_of_large ctx L hp
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have bw : regionBase n .bfsWork = 4 * seg n := rfl
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dN
  have d235 : Holds m 235 (regionBase n .piece) := dB .piece
  have d232 : Holds m 232 (regionBase n .views) := dB .views
  have d233 : Holds m 233 (regionBase n .persist) := dB .persist
  have pc := p.isLt
  have cN := st.valid.count_le
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set W : ℕ → Prop := fun a ↦ a < 176 ∨ a = 181 ∨
    (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
    (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n) with hW
  unfold rdStart
  mstep copyWordCell_spec (src := 178) (dst := 160) c178
  mstep copyWordCell_spec (src := 235) (dst := 161) (by cell_read)
  refine rd_named fun m₁ hm₁ ↦ ?_
  have F₁ : FrameOn W m m₁ := by rw [hm₁]; vr_frame
  have st₁ := pc_static st F₁ (fun a h ↦ by simp only [hW] at h; omega)
  refine MemSpec.bind (piece74RestrictGround_spec (memBase := regionBase n .piece) st₁ p
    (by omega) (by omega) (by omega) (by omega) (by rw [hm₁]; vr_read)
    (by rw [hm₁]; vr_read)) ?_
  rintro k₂ m₂ ⟨mem₂, -, s₂, kp₂, -, ck₂⟩
  have F₂ : FrameOn W m m₂ := F₁.trans ((rd_frame_keeps kp₂).mono fun a h ↦ by
    simp only [hW]; omega)
  have h161 : Holds m₂ 161 (regionBase n .piece) :=
    holds_of_same74 s₂ (by rw [hm₁]; vr_read) (by omega) (by norm_num) (by norm_num)
  have e193 : Holds m₂ 193 n := rd_hold F₂ d193 (by omega) (by simp only [hW]; omega)
  have e232 : Holds m₂ 232 (regionBase n .views) :=
    rd_hold F₂ d232 (by omega) (by simp only [hW]; omega)
  have e235 : Holds m₂ 235 (regionBase n .piece) :=
    rd_hold F₂ d235 (by omega) (by simp only [hW]; omega)
  mstep order74AddCells_spec (dst := 162) (aSlot := 232) (bSlot := 193)
    (a := regionBase n .views) (b := n) e232 e193
  mstep order74AddCells_spec (dst := 164) (aSlot := 235) (bSlot := 193)
    (a := regionBase n .piece) (b := n) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 165) (aSlot := 164) (bSlot := 193) (mult := 1)
    (a := regionBase n .piece + n) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 165) (aSlot := 165) (k := 1)
    (a := regionBase n .piece + n + 1 * n) (by cell_read)
  refine rd_named fun m₃ hm₃ ↦ ?_
  have F₃ : FrameOn W m₂ m₃ := by rw [hm₃]; vr_frame
  have F₃' := F₂.trans F₃
  refine MemSpec.bind (piece74RestrictRanks_spec (w := wordWidth 96 n)
    (order := ord) (ground := pieceGround74 ctx L p)
    (ordSlot := 162) (outSlot := 164) (rankSlot := 165) (ordBase := regionBase n .views + n)
    (outBase := regionBase n .piece + n) (memBase := regionBase n .piece)
    (rankBase := regionBase n .piece + n + 1 * n + 1) (m := m₃) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (rd_hold (a := 193) F₃' d193 (by omega) (by simp only [hW]; omega))
    (by rw [hm₃]; vr_read) (by rw [hm₃]; vr_read)
    (by rw [hm₃]; vr_read h161)
    (by rw [hm₃]; vr_read)
    (fun i hi ↦ by
      have hi' : i < n := by simpa [orderWords] using hi
      exact (F₃'.read (by omega) (by simp only [hW]; omega)).trans (ow i hi))
    (fun x ↦ by have := x.isLt; rw [hm₃]; vr_read (mem₂ x))) ?_
  rintro k₄ m₄ ⟨-, ranks₄, s₄, kp₄, ck₄⟩
  have F₄ : FrameOn W m m₄ := F₃'.trans ((rd_frame_keeps kp₄).mono fun a h ↦ by
    simp only [hW]; omega)
  have mem₄ : ∀ x : Fin n, Holds m₄ (regionBase n .piece + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0) := fun x ↦ by
    have := x.isLt
    refine (kp₄.read (by omega) (by omega) (Or.inl (by omega))).trans ?_
    rw [hm₃]
    vr_read (mem₂ x)
  have f165 : Holds m₄ 165 (regionBase n .piece + n + 1 * n + 1) :=
    holds_of_same74 s₄ (by rw [hm₃]; vr_read) (by omega) (by norm_num) (by norm_num)
  have f193 : Holds m₄ 193 n := rd_hold F₄ d193 (by omega) (by simp only [hW]; omega)
  have f233 : Holds m₄ 233 (regionBase n .persist) :=
    rd_hold F₄ d233 (by omega) (by simp only [hW]; omega)
  have f235 : Holds m₄ 235 (regionBase n .piece) :=
    rd_hold F₄ d235 (by omega) (by simp only [hW]; omega)
  have f178 : Holds m₄ 178 p := rd_hold F₄ c178 (by omega) (by simp only [hW]; omega)
  mstep addConstCell_spec (dst := 157) (aSlot := 193) (k := 1) (a := n) f193
  mstep order74AddCells_spec (dst := 181) (aSlot := 233) (bSlot := 157)
    (a := regionBase n .persist) (b := n + 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 181) (dst := 132) (by cell_read)
  mstep copyWordCell_spec (src := 178) (dst := 140) (by cell_read)
  mstep copyWordCell_spec (src := 235) (dst := 141) (by cell_read)
  mstep copyWordCell_spec (src := 165) (dst := 142) (by cell_read)
  refine rd_named fun m₅ hm₅ ↦ ?_
  have F₅ : FrameOn W m₄ m₅ := by rw [hm₅]; vr_frame
  have F₅' := F₄.trans F₅
  have st₅ := pc_static st F₅' (fun a h ↦ by simp only [hW] at h; omega)
  have cells := start74_cells_le L p ord (pieceGround74 ctx L p) ctx.E ctx.Δ
  refine MemSpec.mono (start74Table_persistRegion (a := n + 1)
    (memBase := regionBase n .piece) (rankBase := regionBase n .piece + n + 1 * n + 1) st₅ p
    ord hΔ (by omega) le_rfl (by omega) (by omega) (by omega)
    (by rw [hm₅]; vr_read) (by rw [hm₅]; vr_read) (by rw [hm₅]; vr_read)
    (by rw [hm₅]; vr_read)
    (fun x ↦ by have := x.isLt; rw [hm₅]; vr_read (mem₄ x))
    (fun x ↦ by
      have := x.isLt
      have h := ranks₄ x
      rw [hm₅]
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact h)) ?_
  rintro k₆ m₆ ⟨lst, kp₆, s0₆, s160₆, st₆, ck₆⟩
  have F₆ : FrameOn W m m₆ := F₅'.trans ((rd_frame_keeps_same kp₆ s0₆).mono fun a h ↦ by
    simp only [hW]; unfold pieceGround74 at cells; omega)
  exact ⟨lst, holds_of_same74 s160₆ (by rw [hm₅]; vr_read) (by omega) (by norm_num)
    (by norm_num), st₆, F₆, by omega⟩

end start

section piece
variable {n : ℕ}

public structure Piece31Run (ctx : Section74Context n) where
  tr : Fin ctx.σ → Type31Run n
  o13 : Fin n → List (ℕ × ℕ)
  bdCost : Fin n → ℕ
  next : Fin n → List (ℕ × ℕ)

@[expose] public def Piece31Run.dummy (ctx : Section74Context n) : Piece31Run ctx :=
  ⟨fun _ ↦ ⟨fun _ ↦ [], ⟨0, 0, fun _ ↦ []⟩, fun _ ↦ [], fun _ ↦ [], fun _ ↦ 0, fun _ ↦ []⟩,
    fun _ ↦ [], fun _ ↦ 0, fun _ ↦ []⟩

@[expose] public def Piece31Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) (j : Fin ctx.rounds)
    (p : Fin L.count) (X : Piece31Run ctx) : Prop :=
  (∀ t, (X.tr t).Ok K ctx L raw u j p t) ∧
  (∀ s ∈ L.piece p ∩ L.bd,
    RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (X.o13 s)) ∧
  (∀ s ∈ L.piece p ∩ L.bd, X.bdCost s ≤
    76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
    220 * (X.o13 s).length +
    570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
      (Nat.clog 2 (n + 2) + 1)) + 510) ∧
  (∀ v ∈ L.piece p \ L.bd, X.next v = (X.tr (lastType ctx)).cum v) ∧
  (∀ v ∈ L.piece p,
    RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (X.next v))

@[expose] public noncomputable def piece31Bound (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece31Run ctx) : ℕ :=
  ∑ t : Fin ctx.σ, type31Cost cg ctx L raw u j p t (X.tr t) +
    conv31Charge cg ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd, X.bdCost s +
    cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (X.next v).length)

@[expose] public noncomputable def pieceCells31 {ctx : Section74Context n} (L : StaticData74 n)
    (p : Fin L.count) (X : Piece31Run ctx) : ℕ :=
  rowListCells (L.pieceRows74 p X.next)

@[expose] public def dr31LW (n j p c a : ℕ) : Prop :=
  a < 176 ∨ (180 ≤ a ∧ a ≤ 191) ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨
  (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
  (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨ (repIdBase31 n 73 ≤ a ∧ a < segBase n 37) ∨
  a = regionBase n (bank74 (j + 1)) + p ∨
  (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
  (j = 0 ∧ regionBase n .views ≤ a ∧ a < regionBase n .persist + seg n)

public theorem dr_piece_glue_ext {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx} {j : Fin ctx.rounds}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (hσ : ctx.σ ≤ 36)
    (h : Ext31 ctx raw u j m) (hc : CleanWords (lay31Pos n) n n m) (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ (256 ≤ a ∧ a < segBase n 27)) :
    Ext31 ctx raw u j m' ∧ CleanWords (lay31Pos n) n n m' := by
  have e27 : segBase n 27 = 27 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have e33 : segBase n 33 = 33 * seg n := rfl
  have ls := low_le_seg n
  exact ⟨dr_ext_frame hσ h F (fun a l u w ↦ by have := hW a w; omega)
      (fun a l u w ↦ by have := hW a w; omega),
    dr_clean_frame hc F (fun a l u w ↦ by have := hW a w; omega)⟩

public theorem dr31Large_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round31PieceSpec pieceProg Kof cgP) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws31 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L)
    (ext : Ext31 ctx raw u j m) (clean : CleanWords (lay31Pos n) n n m)
    (hbank : 0 < (j : ℕ) → BankRows74 ctx L m (bank74 j)
      (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n) :
    MemSpec (dr31Large pieceProg) m fun k m' ↦ ∃ X : Piece31Run ctx,
      Piece31Ok (Kof n) ctx L raw u j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p X.next) ∧
      Holds m' 180 (c + pieceCells31 L p X) ∧
      Holds m' 208 (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ CleanWords (lay31Pos n) n n m' ∧
      FrameOn (dr31LW n j p c) m m' ∧
      k ≤ piece31Bound cgP ctx L raw u j p X +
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
  have cN := st.valid.count_le
  have hσ := st.sigma_eq
  have banks := rd_banks n j
  unfold dr31Large
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  ·
    have c0 : Holds m 176 0 := by
      have h := h176
      rw [hj0] at h
      exact h
    set ord := gordOrder31 ctx raw u (roundSlot31 ctx j .prev) with hord
    have ow : OrderWords31 m (lay31OrdSlot n 0) ord := ext.2.2.1 .prev
    set W0 : ℕ → Prop := fun a ↦ (a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) ∨
        (regionBase n .views + n ≤ a ∧ a < regionBase n .views + n + n) with hW0
    refine MemSpec.bind (rd_ite_zero (Q := fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧ Static74 m' ctx L ∧
      FrameOn W0 m m' ∧ k ≤ 169 * n + 185 * (L.piece p).card + 618) c0 ?_ (by omega)) ?_
    · refine MemSpec.bind (dr31PrevCopy_spec st ext.1 ow) ?_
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
    obtain ⟨ext₁, clean₁⟩ := dr_piece_glue_ext hσ.le ext clean F₁ (fun a h ↦ by
      simp only [hW0] at h; omega)
    refine MemSpec.mono (hP ctx L raw u j p (regionBase n .persist + (n + 1)) c ans
      (startRow74 ord (pieceGround74 ctx L p) ctx.E ctx.Δ) m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans npos hp st₁ ext₁.1
      ext₁.2.2.1 ext₁.2.2.2 clean₁ (by rw [bj]; unfold bankTable74; omega)
      (by rw [bj]; unfold bankTable74 at *; omega) lst
      (fun v hv ↦ rd_start_facts st hp j hj0 ord v hv) cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega))) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)))
      (rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega)))) ?_
    rintro k m' ⟨tr, o13, bd, next, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -, h14, h15,
      h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h14, ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (h15.mono fun a h ↦ ?_)
      · simp only [hW0] at h; unfold dr31LW; omega
      · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg
          dir74Ans cstackBase at h
        unfold dr31LW; omega
    · rw [ite_eq_left hj0]
      have : k ≤ piece31Bound cgP ctx L raw u j p ⟨tr, o13, bd, next⟩ := h16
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
    have st₁ := pc_static st F₁ (fun a h ↦ by omega)
    have lst₁ := lst.of_same (F₁.same fun a l u ↦ by omega)
    obtain ⟨ext₁, clean₁⟩ := dr_piece_glue_ext hσ.le ext clean F₁ (fun a h ↦ by omega)
    refine MemSpec.mono (hP ctx L raw u j p (regionBase n (bank74 j) + o) c ans row m₁
      (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans npos hp st₁ ext₁.1
      ext₁.2.2.1 ext₁.2.2.2 clean₁ (by unfold bankTable74; omega) (by omega) lst₁ facts cLo cHi
      (rd_hold (a := 178) F₁ h178 (by omega) (by omega)) h181
      (rd_hold (a := 180) F₁ h180 (by omega) (by omega))
      (rd_hold (a := 208) F₁ h208 (by omega) (by omega))) ?_
    rintro k m' ⟨tr, o13, bd, next, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -, h14, h15,
      h16⟩
    refine ⟨⟨tr, o13, bd, next⟩, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h14, ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (h15.mono fun a h ↦ ?_)
      · unfold dr31LW; omega
      · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg
          dir74Ans cstackBase at h
        unfold dr31LW; omega
    · rw [ite_eq_right (by omega)]
      have : k ≤ piece31Bound cgP ctx L raw u j p ⟨tr, o13, bd, next⟩ := h16
      omega

end piece

section loop
variable {n : ℕ}

@[expose] public noncomputable def rdOff31 {ctx : Section74Context n} {L : StaticData74 n}
    (D : Fin L.count → Piece31Run ctx) (k : ℕ) : ℕ :=
  bankTable74 n + ∑ q ∈ donePieces74 ctx L k, pieceCells31 L q (D q)

@[expose] public def rdGlue31 (L : StaticData74 n) (j : ℕ) (q : Fin L.count) : ℕ :=
  (if j = 0 then 185 * (L.piece q).card + 36 * n + 200 else 0) + 133 * n + 700

@[expose] public def rdWL31 (n j a : ℕ) : Prop :=
  a < 176 ∨ (178 ≤ a ∧ a ≤ 191) ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨
  (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
  (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨ (repIdBase31 n 73 ≤ a ∧ a < segBase n 37) ∨
  (regionBase n (bank74 (j + 1)) ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
  (j = 0 ∧ regionBase n .views ≤ a ∧ a < regionBase n .persist + seg n)

@[expose] public def RdDone31 (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece31Run ctx) (k : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ q ∈ donePieces74 ctx L k, Piece31Ok K ctx L raw u j q (D q) ∧
    Holds m (regionBase n (bank74 (j + 1)) + q) (rdOff31 D q) ∧
    RowList74 m (regionBase n (bank74 (j + 1)) + rdOff31 D q) (L.pieceRows74 q (D q).next)

@[expose] public def RdInv31 (Kof : ℕ → RoundConsts74) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (ans : ℕ) (mv : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  r ≤ L.count ∧ Holds m 179 r ∧ Holds m 178 (L.count - r) ∧
  Static74 m ctx L ∧ CleanWords (lay31Pos n) n n m ∧ FrameOn (rdWL31 n j) mv m ∧
  ∃ D : Fin L.count → Piece31Run ctx,
    RdDone31 (Kof n) ctx L raw u j D (L.count - r) m ∧
    Holds m 180 (rdOff31 D (L.count - r)) ∧
    Holds m 208 (max ans ((donePieces74 ctx L (L.count - r)).sup (pieceReadout74 ctx L j))) ∧
    a ≤ ∑ q ∈ donePieces74 ctx L (L.count - r),
      (piece31Bound cgP ctx L raw u j q (D q) + rdGlue31 L j q) + 80 * (L.count - r)

variable {ctx : Section74Context n} {L : StaticData74 n}

public theorem rd_off_le31 {D : Fin L.count → Piece31Run ctx} {k : ℕ} {q : Fin L.count}
    (hq : q ∈ donePieces74 ctx L k) : rdOff31 D q + pieceCells31 L q (D q) ≤ rdOff31 D k := by
  unfold rdOff31
  have hsub : insert q (donePieces74 ctx L q) ⊆ donePieces74 ctx L k := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hq
    · obtain ⟨h1, h2⟩ := rd_mem_done.mp hx
      exact rd_mem_done.mpr ⟨h1, by have := (rd_mem_done.mp hq).2; omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun x ↦ pieceCells31 L x (D x)) hsub
  rw [Finset.sum_insert (rd_not_mem_done_self q)] at this
  omega

public theorem rd_off_congr31 {D D' : Fin L.count → Piece31Run ctx} {k : ℕ}
    (h : ∀ q ∈ donePieces74 ctx L k, D' q = D q) : rdOff31 D' k = rdOff31 D k := by
  unfold rdOff31
  rw [Finset.sum_congr rfl fun q hq ↦ by rw [h q hq]]

public theorem rd_done_frame31 {K : RoundConsts74}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece31Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone31 K ctx L raw u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hB : regionBase n (bank74 (j + 1)) + seg n ≤ 2 ^ wordWidth 96 n)
    (hoff : rdOff31 D k ≤ seg n)
    (hWp : ∀ q ∈ donePieces74 ctx L k, ¬ W (regionBase n (bank74 (j + 1)) + q))
    (hWl : ∀ a, regionBase n (bank74 (j + 1)) + bankTable74 n ≤ a →
      a < regionBase n (bank74 (j + 1)) + rdOff31 D k → ¬ W a) :
    RdDone31 K ctx L raw u j D k m' := by
  intro q hq
  obtain ⟨ok, hh, lst⟩ := h q hq
  have le := rd_off_le31 (D := D) hq
  have qlt := q.isLt
  have lo : bankTable74 n ≤ rdOff31 D q := Nat.le_add_right _ _
  unfold bankTable74 at lo hWl
  refine ⟨ok, rd_hold F hh (by omega) (hWp q hq), lst.of_same (F.same fun a l u ↦ hWl a
    (by omega) (by unfold pieceCells31 at le; omega))⟩

public theorem rd_done_low31 {K : RoundConsts74}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx} {j : Fin ctx.rounds}
    {D : Fin L.count → Piece31Run ctx} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone31 K ctx L raw u j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hoff : rdOff31 D k ≤ seg n) (hW : ∀ a, W a → a < 256) :
    RdDone31 K ctx L raw u j D k m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have banks := rd_banks n j
  refine rd_done_frame31 h F cN (by omega) hoff (fun q _ hw ↦ ?_) (fun a l _ hw ↦ ?_)
  · have := hW _ hw
    omega
  · have := hW _ hw
    omega

public theorem dr31LW_sub {j p c a : ℕ} (hp : p < seg n) (h : dr31LW n j p c a) : rdWL31 n j a := by
  have banks := rd_banks n j
  unfold dr31LW at h
  unfold rdWL31
  omega

public theorem dr31LW_ctl {j p c : ℕ} : ¬ dr31LW n j p c 178 ∧ ¬ dr31LW n j p c 179 := by
  have low := low_le_seg n
  have fit := segments_fit n
  have banks := rd_banks n j
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  unfold dr31LW
  omega

public theorem dr31LW_off_ptr {j p c q : ℕ} (hq : q < n) (hqp : q ≠ p) (hc : n + 1 ≤ c) :
    ¬ dr31LW n j p c (regionBase n (bank74 (j + 1)) + q) := by
  have low := low_le_seg n
  have banks := rd_banks n j
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  unfold dr31LW
  omega

public theorem dr31LW_off_list {j p c a : ℕ} (hp : p < n)
    (hc : c ≤ seg n) (lo : regionBase n (bank74 (j + 1)) + (n + 1) ≤ a)
    (hi : a < regionBase n (bank74 (j + 1)) + c) :
    ¬ dr31LW n j p c a := by
  have low := low_le_seg n
  have banks := rd_banks n j
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  unfold dr31LW
  omega

public theorem rdWL31_off {j a : ℕ} (h : rdWL31 n j a) :
    ¬ (211 ≤ a ∧ a < 221) ∧ ¬ (segBase n 27 ≤ a ∧ a < repIdBase31 n 73) := by
  have fit := segments_fit n
  have low := low_le_seg n
  have banks := rd_banks n j
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have top31 := repIdTop31 n
  have s37 : segBase n 37 = 37 * seg n := rfl
  unfold rdWL31 at h
  omega

public theorem dr31Body_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round31PieceSpec pieceProg Kof cgP)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j) (vext : Ext31 ctx raw u j mv)
    (vbank : 0 < (j : ℕ) → BankRows74 ctx L mv (bank74 j)
      (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv31 Kof cgP ctx L raw u j ans mv (r + 1) m a) :
    MemSpec (dr31Body pieceProg) m fun k m' ↦
      RdInv31 Kof cgP ctx L raw u j ans mv r m' (a + k + 4) := by
  obtain ⟨hr, h179, h178, st, clean, F, D, done, h180, h208, ha⟩ := inv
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
  have cN := st.valid.count_le
  have hσ := st.sigma_eq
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
  have h176 : Holds m 176 j := rd_hold F v176 (by omega) (by unfold rdWL31; omega)
  have hcells : ∀ q ∈ donePieces74 ctx L p0, pieceCells31 L q (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid ctx q _ fun v hv ↦
      ⟨((done q hq).1.2.2.2.2 v hv).1, ((done q hq).1.2.2.2.2 v hv).2.1⟩
  have notp : p ∉ donePieces74 ctx L p0 := pp ▸ rd_not_mem_done_self p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces74 ctx L p0) notp
    (fun q ↦ pieceCells31 L q (D q)) hcells (c := rdOff31 D p0) rfl
  unfold bankTable74 at cLo
  unfold dr31Body
  refine MemSpec.bind (rdFlag_spec (by omega) (by omega) (by omega) (by omega) d193 d227 h178
    flag) ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  have st₁ := pc_static st F₁ (fun a h ↦ by omega)
  have FW₁ : FrameOn (rdWL31 n j) mv m₁ := F.trans (F₁.mono fun a h ↦ by unfold rdWL31; omega)
  have clean₁ := dr_clean_frame clean F₁ (fun a l u h ↦ by omega)
  by_cases hl : p ∈ largePieces74 ctx L
  ·
    have h3 : 3 ≤ L.pieceFlags ctx p := fiff.mpr hl
    rw [ite_eq_left h3] at h150
    have ans' := rd_ans_lt st npos j hans (donePieces74 ctx L p0)
      (fun q hq ↦ (rd_mem_done.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows74 ctx L m₁ (bank74 j)
        (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
        (fun p v ↦ clipRow74 ctx L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame (vbank hj) FW₁ (fun a l u ↦ by unfold rdWL31; omega)
        (by omega) cN
    have ext₁ : Ext31 ctx raw u j m₁ := dr_ext_frame hσ.le vext FW₁
      (fun a l u h ↦ (rdWL31_off h).1 ⟨l, u⟩) (fun a l u h ↦ (rdWL31_off h).2 ⟨l, u⟩)
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine MemSpec.bind (rd_ite_nonzero h150 one_pos (by omega)
      (dr31Large_spec hP npos hl st₁ ext₁ clean₁ bank₁ (by unfold bankTable74; omega) cHi
        (rd_hold F₁ h176 (by omega) (by omega)) g178
        (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans')
      (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, X, ok, hptr, lst, h180₂, h208₂, st₂, clean₂, F₂, ck₂⟩
    have h178₂ : Holds m₂ 178 p0 :=
      rd_hold F₂ (rd_hold F₁ h178 (by omega) (by omega)) (by omega) dr31LW_ctl.1
    have h179₂ : Holds m₂ 179 (r + 1) :=
      rd_hold F₂ (rd_hold F₁ h179 (by omega) (by omega)) (by omega) dr31LW_ctl.2
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega) h178₂ h179₂) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have eqD : ∀ q ∈ donePieces74 ctx L p0, Function.update D p X q = D q := fun q hq ↦
      Function.update_of_ne (f := D) (v := X) (fun e : q = p ↦ notp (e ▸ hq))
    have eX : Function.update D p X p = X := Function.update_self (f := D) p X
    have doneEq : donePieces74 ctx L (L.count - r) = insert p (donePieces74 ctx L p0) := by
      rw [e1, ← pp]
      exact rd_done_succ_large hl
    have off1 : rdOff31 (Function.update D p X) (L.count - r) =
        rdOff31 D p0 + pieceCells31 L p X := by
      unfold rdOff31
      rw [doneEq, Finset.sum_insert notp, eX, Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq]]
      omega
    have pn : (p : ℕ) < seg n := by have := low_le_seg n; omega
    have FW₃ : FrameOn (rdWL31 n j) mv m₃ := (FW₁.trans (F₂.mono fun a h ↦
      dr31LW_sub pn h)).trans (F₃.mono fun a h ↦ by unfold rdWL31; omega)
    have st₃ := pc_static st₂ F₃ (fun a h ↦ by omega)
    have clean₃ := dr_clean_frame clean₂ F₃ (fun a l u h ↦ by omega)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, st₃, clean₃, FW₃, Function.update D p X,
      ?_, ?_, ?_, ?_⟩
    ·
      have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨
          dr31LW n j p (rdOff31 D p0) a ∨ a = 178 ∨ a = 179) m m₃ :=
        ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
          (F₃.mono fun a h ↦ Or.inr (Or.inr h))
      have bigB : 256 ≤ regionBase n (bank74 (j + 1)) := by
        have := low_le_seg n
        omega
      have old := rd_done_frame31 done W13 cN (by omega) (by omega)
        (fun q hq h ↦ by
          have hq1 := (rd_mem_done.mp hq).2
          have hq2 := q.isLt
          rcases h with h | h | h
          · omega
          · exact dr31LW_off_ptr (by omega) (fun e ↦ by rw [e] at hq1; omega) cLo h
          · omega)
        (fun a l u h ↦ by
          unfold bankTable74 at l
          rcases h with h | h | h
          · omega
          · exact dr31LW_off_list (by omega) (by omega) l u h
          · omega)
      intro q hq
      rw [doneEq, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have offEq : rdOff31 (Function.update D q X) q = rdOff31 D p0 := by
          rw [pp]
          exact rd_off_congr31 eqD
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
        rw [rd_off_congr31 sub, eqD q hq]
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
    have offEq : rdOff31 D (L.count - r) = rdOff31 D p0 := by
      unfold rdOff31
      rw [doneEq]
    have FW₃ : FrameOn (rdWL31 n j) mv m₃ :=
      FW₁.trans (F₃.mono fun a h ↦ by unfold rdWL31; omega)
    have st₃ := pc_static st₁ F₃ (fun a h ↦ by omega)
    have clean₃ := dr_clean_frame clean₁ F₃ (fun a l u h ↦ by omega)
    have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨ a = 178 ∨ a = 179)
        m m₃ := (F₁.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ Or.inr h)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, st₃, clean₃, FW₃, D, ?_, ?_, ?_, ?_⟩
    · have old := rd_done_low31 done W13 cN (le_trans (Nat.le_add_right _ _) cHi)
        (fun a h ↦ by rcases h with (h | h | h | h) | h | h <;> omega)
      unfold RdDone31 at old ⊢
      rw [doneEq]
      exact old
    · rw [offEq]
      exact rd_hold W13 h180 (by omega) (by omega)
    · rw [doneEq]
      exact rd_hold W13 h208 (by omega) (by omega)
    · rw [doneEq]
      omega

public theorem dr31Loop_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cgP : ℕ}
    (hP : Round31PieceSpec pieceProg Kof cgP)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j) (vext : Ext31 ctx raw u j mv)
    (vbank : 0 < (j : ℕ) → BankRows74 ctx L mv (bank74 j)
      (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {m : Mem (wordWidth 96 n)} (inv0 : RdInv31 Kof cgP ctx L raw u j ans mv L.count m 0) :
    MemSpec (whileCell 179 (dr31Body pieceProg)) m fun k m' ↦
      ∃ a', RdInv31 Kof cgP ctx L raw u j ans mv 0 m' a' ∧ a' + 3 = 0 + k := by
  have hbig := word_big n
  exact MemSpec.whileCell_acc (RdInv31 Kof cgP ctx L raw u j ans mv) (by omega)
    (fun i m' a h ↦ ⟨by have := h.2.2.2.1.valid.count_le; have := h.1; omega, h.2.1⟩)
    (fun i m' a h ↦ dr31Body_spec hP npos hans v176 vext vbank h) inv0

end loop

section main
variable {n : ℕ}

public theorem dr_roundSlot_next (ctx : Section74Context n) (j j' : Fin ctx.rounds)
    (hj' : (j' : ℕ) = j + 1) :
    roundSlot31 ctx j' .prev = roundSlot31 ctx j (.aux (lastType ctx)) := by
  have h0 : (j' : ℕ) ≠ 0 := by omega
  simp only [roundSlot31, h0, ↓reduceIte]
  congr 1
  exact Fin.ext (by simp only; omega)

public theorem dr_glue_sum_le (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) :
    ∑ q ∈ largePieces74 ctx L, rdGlue31 L j q ≤ (largePieces74 ctx L).card * (1000 * (n + 1)) := by
  calc ∑ q ∈ largePieces74 ctx L, rdGlue31 L j q
      ≤ ∑ q ∈ largePieces74 ctx L, 1000 * (n + 1) := Finset.sum_le_sum fun q _ ↦ by
          have : (L.piece q).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
          unfold rdGlue31
          split_ifs <;> omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

public theorem dr_cost_glue {kI kH G C N σ l large : ℕ} (hI : kI ≤ 13) (hH : kH ≤ 72 * N + 200)
    (hG : G ≤ large * (1000 * (N + 1))) (hC : C ≤ N) :
    kI + 3 + kH + G + 80 * C ≤ 1000 * ((l + 1) * ((σ + 1) * (N + 1) * (large + 1))) := by
  have e : (l + 1) * ((σ + 1) * (N + 1) * (large + 1)) =
      ((l + 1) * (σ + 1)) * ((N + 1) * (large + 1)) := by ring
  have h1 : 1 ≤ (l + 1) * (σ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : (N + 1) * (large + 1) ≤ ((l + 1) * (σ + 1)) * ((N + 1) * (large + 1)) :=
    Nat.le_mul_of_pos_left _ h1
  have h3 : (N + 1) * (large + 1) = large * (N + 1) + (N + 1) := by ring
  have h4 : large * (1000 * (N + 1)) = 1000 * (large * (N + 1)) := by ring
  rw [e]
  generalize ((l + 1) * (σ + 1)) * ((N + 1) * (large + 1)) = Y at h2 ⊢
  rw [h3] at h2
  rw [h4] at hG
  omega

public theorem round31DriverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hV : Round31ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round31PieceSpec pieceProg Kof cgP)
    (hcg : 4 * cgP + 1570 ≤ cg) (hcgV : cgV ≤ cg) :
    Round31DriverSpecAt Ready bfs T Kof (round31DriverOf viewsProg pieceProg) cg := by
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
  have top := dr_top n
  have banks := rd_banks n j
  unfold round31DriverOf
  refine MemSpec.bind (hV hbfs ctx L raw u j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, ordV, repV, FV, ckV⟩
  have st := rsV.static
  have hσ := st.sigma_eq
  have cN := st.valid.count_le
  have vext : Ext31 ctx raw u j mv := ⟨rsV.dir, rsV.draws, ordV, repV⟩
  obtain ⟨dN, -, -, -, -⟩ := st.dirs.dir
  have d204 : Holds mv 204 L.count := st.dirs.pieces
  have d193 : Holds mv 193 n := dN
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega)
  refine MemSpec.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (rdWL31 n j) mv mI := FI.mono fun a h ↦ by unfold rdWL31; omega
  have stI := pc_static st FI (fun a h ↦ by omega)
  have cleanI := dr_clean_frame rsV.posClean FI (fun a l u h ↦ by omega)
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI rsV.answer (by omega) (by omega)
  have inv0 : RdInv31 Kof cgP ctx L raw u j ans mv L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, stI, cleanI, FWI,
      fun _ ↦ Piece31Run.dummy ctx, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [Nat.sub_self, rd_done_zero] at hq
      simp at hq
    · rw [Nat.sub_self]
      unfold rdOff31
      rw [rd_done_zero, Finset.sum_empty, Nat.add_zero]
      exact i180
    · rw [Nat.sub_self, rd_done_zero, Finset.sup_empty]
      have e : max ans (⊥ : ℕ) = ans := by simp
      rw [e]
      exact a208
    · simp
  refine MemSpec.bind (dr31Loop_spec hP npos hans v176 vext (fun hjp ↦ rsV.persist hjp) inv0) ?_
  rintro kL mL ⟨a', ⟨-, -, -, stL, cleanL, FL, D, done, -, h208L, ha⟩, ha'⟩
  rw [Nat.sub_zero, rd_done_count] at h208L ha
  have done' : ∀ p ∈ largePieces74 ctx L, Piece31Ok (Kof n) ctx L raw u j p (D p) ∧
      Holds mL (regionBase n (bank74 (j + 1)) + p) (rdOff31 D p) ∧
      RowList74 mL (regionBase n (bank74 (j + 1)) + rdOff31 D p)
        (L.pieceRows74 p (D p).next) := fun p hp ↦
    done p (by rw [Nat.sub_zero, rd_done_count]; exact hp)
  have extL : Ext31 ctx raw u j mL := dr_ext_frame hσ.le vext FL
    (fun a l u h ↦ (rdWL31_off h).1 ⟨l, u⟩) (fun a l u h ↦ (rdWL31_off h).2 ⟨l, u⟩)
  have e72 : ordSlot31 ctx.σ (.aux (lastType ctx)) = 72 := by
    simp only [ordSlot31, lastType, hσ]
    norm_num
  have owL : OrderWords31 mL (lay31OrdSlot n 72)
      (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx)))) := by
    have := extL.2.2.1 (.aux (lastType ctx))
    rwa [e72] at this

  have bankL : BankRows74 ctx L mL (bank74 j') (gordOrder31 ctx raw u (roundSlot31 ctx j' .prev))
      (fun p v ↦ clipRow74 ctx L j' p .previousFull v) := by
    intro p hp
    obtain ⟨ok, hptr, lst⟩ := done' p hp
    have hcells : ∀ q ∈ donePieces74 ctx L p, pieceCells31 L q (D q) ≤
        (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
      round74Piece_out_cells_le stL.valid ctx q _ fun v hv ↦
        ⟨((done' q (rd_mem_done.mp hq).1).1.2.2.2.2 v hv).1,
          ((done' q (rd_mem_done.mp hq).1).1.2.2.2.2 v hv).2.1⟩
    obtain ⟨fit1, fit2⟩ := bankRows74_entry_fit stL.valid cN ctx (donePieces74 ctx L p)
      (rd_not_mem_done_self p) (fun q ↦ pieceCells31 L q (D q)) hcells (o := rdOff31 D p) rfl
      (D p).next fun v hv ↦ ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1⟩
    have bj' : bank74 (j' : ℕ) = bank74 ((j : ℕ) + 1) := by rw [hj']
    rw [bj']
    refine ⟨rdOff31 D p, (D p).next, hptr, fit1, fit2, lst, fun v hv ↦
      ⟨(ok.2.2.2.2 v hv).1, (ok.2.2.2.2 v hv).2.1, ?_⟩⟩
    rw [dr_roundSlot_next ctx j j' hj', hj']
    beta_reduce
    rw [rd_clip_handoff stL hp j hv]
    exact (ok.2.2.2.2 v hv).2.2
  refine MemSpec.mono (dr31Handoff_spec stL extL.1 owL) ?_
  rintro kH mF ⟨owF, FH, ckH⟩
  have offH : ∀ a, ¬ (128 ≤ a ∧ a < 132) → (a < lay31Ord n ∨ lay31Ord n + (n + n) ≤ a) →
      ¬ ((128 ≤ a ∧ a < 132) ∨ (lay31Ord n ≤ a ∧ a < lay31Ord n + (n + n))) :=
    fun a h1 h2 h ↦ by omega
  set WE : ℕ → Prop := fun a ↦ rdWL31 n j a ∨ (128 ≤ a ∧ a < 132) ∨
    (segBase n 29 ≤ a ∧ a < segBase n 30) with hWE
  have FE : FrameOn WE mv mF := (FL.mono fun a h ↦ Or.inl h).trans
    (FH.mono fun a h ↦ Or.inr (by omega))
  have offE : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) ∨
      (segBase n 27 ≤ a ∧ a < segBase n 29) ∨ (segBase n 30 ≤ a ∧ a < repIdBase31 n 73) →
      a ≠ 208 → ¬ WE a := fun a ha hne h ↦ by
    simp only [hWE] at h
    rcases h with h | h | h
    · have := rdWL31_off h
      unfold rdWL31 at h
      omega
    · omega
    · omega
  refine ⟨⟨pc_static stL FH (fun a h ↦ by omega), ?_, ⟨rsV.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same rsV.dir (FE.same fun a l u ↦ offE a (by omega) (by omega)) le_rfl le_rfl
      (by omega),
    dr_draws_frame rsV.draws FE (fun a l u ↦ offE a (by omega) (by omega)),
    dr_clean_frame cleanL FH (fun a l u ↦ by omega),
    rd_hold FH h208L (by omega) (by omega),
    fun _ ↦ by rw [dr_roundSlot_next ctx j j' hj']; exact owF,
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
    show Same 176 178 m mF
    refine ((FV.same fun a l u ↦ by
      unfold views31Writes ctl74Item ctl74ItemLeft cstackBase; omega).trans
      (FL.same fun a l u ↦ by unfold rdWL31; omega)).trans (FH.same fun a l u ↦ by omega)
  ·
    refine ((FV.mono fun a h ↦ ?_).trans (FL.mono fun a h ↦ ?_)).trans (FH.mono fun a h ↦ ?_)
    · unfold views31Writes ctl74Item ctl74ItemLeft cstackBase at h
      unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
      omega
    · unfold rdWL31 at h
      unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
      omega
    · unfold round31Writes ctl74Piece low74Dir dir74Ans cstackBase
      omega
  ·
    have hkV : kV ≤ views31Charge (Kof n).T cgV ctx raw j := by rw [hT n]; exact ckV
    have hG := dr_glue_sum_le ctx L (j : ℕ)
    have hkD := dr_cost_glue (l := lg31 n) (σ := ctx.σ) ckI ckH hG cN
    have adq := ch31_round31Charge_adequate (Kof n) (cg := cg) (cgP := cgP) (cgV := cgV)
      (cgD := 1000) (by omega) hcgV ctx L stL.valid raw u j (fun p ↦ (D p).tr)
      (fun p ↦ (D p).o13) (fun p ↦ (D p).next) (fun p ↦ (D p).bdCost)
      (fun p ↦ piece31Bound cgP ctx L raw u j p (D p)) kV
      (kI + 3 + kH + ∑ q ∈ largePieces74 ctx L, rdGlue31 L j q + 80 * L.count)
      (fun p hp ↦ (done' p hp).1.1) (fun p hp ↦ (done' p hp).1.2.2.1) (fun p hp ↦ le_rfl)
      hkV hkD (fun p hp ↦ (done' p hp).1.2.1) (fun p hp ↦ (done' p hp).1.2.2.2.2)
    rw [Finset.sum_add_distrib] at ha
    omega

end main

section rounds
variable {n : ℕ}

public theorem rl_state_frame31
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (hR : ReadyAnsFrame74 Ready) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : RoundState31 Ready ctx L raw u j ans m) (F : FrameOn (fun a ↦ a = 176 ∨ a = 177) m m') :
    RoundState31 Ready ctx L raw u j ans m' := by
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
    dr_draws_frame h.draws F (fun a l u ↦ nW a (by omega)),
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

public theorem rl_sub_drv31 (a : ℕ) (h : round31Writes n a) : loop31Writes n a := by
  have e : low74Dir = 192 := rfl
  have e' : ctl74Piece = 178 := rfl
  unfold round31Writes at h
  unfold loop31Writes
  omega

public theorem rl_sub_tail31 (a : ℕ) (h : a = 176 ∨ a = 177) : loop31Writes n a := by
  have e : low74Dir = 192 := rfl
  unfold loop31Writes
  omega

public theorem rl_sum_update31 {R : ℕ} (f : Fin R → ℕ) (jd : Fin R) :
    ∑ j : Fin R, (if (j : ℕ) < (jd : ℕ) + 1 then f j else 0) =
      ∑ j : Fin R, (if (j : ℕ) < (jd : ℕ) then f j else 0) + f jd := by
  have key : ∀ j : Fin R, (if (j : ℕ) < (jd : ℕ) + 1 then f j else 0) =
      (if (j : ℕ) < (jd : ℕ) then f j else 0) + (if j = jd then f jd else 0) := by
    intro j
    by_cases hj : j = jd
    · subst hj
      simp
    · have hne : (j : ℕ) ≠ jd := fun e ↦ hj (Fin.ext e)
      by_cases h : (j : ℕ) < jd
      · have h' : (j : ℕ) < jd + 1 := by omega
        simp [h, h', hj]
      · have h' : ¬ (j : ℕ) < jd + 1 := by omega
        simp [h, h', hj]
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_add_distrib]
  congr 1
  simp

@[expose] public def RlInv31 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) (ans0 : ℕ)
    (m0 : Mem (wordWidth 96 n)) (i : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ d, d + i = ctx.activeRounds ∧ Holds m 177 i ∧ Holds m 176 d ∧
    (∀ jj : Fin ctx.rounds, (jj : ℕ) = d →
      RoundState31 Ready ctx L raw u jj (answerAfter74 ctx L ans0 d) m) ∧
    answerAfter74 ctx L ans0 d < 2 ^ wordWidth 96 n ∧
    FrameOn (loop31Writes n) m0 m ∧
    a ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < d then
      round31Charge (Kof n) cg ctx L raw u j else 0) + 16 * d

public theorem rl_step31
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hD : Round31DriverSpecAt Ready bfs T Kof drv cg) (hbfs : BfsSeeds74 Ready bfs T)
    (hT : ∀ n, (Kof n).T = T) (hR : ReadyAnsFrame74 Ready)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx} {ans0 : ℕ}
    {m0 : Mem (wordWidth 96 n)} (npos : 0 < n) {i : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (h : RlInv31 Ready Kof cg ctx L raw u ans0 m0 (i + 1) m a) :
    MemSpec (rlBody drv) m fun k m' ↦ RlInv31 Ready Kof cg ctx L raw u ans0 m0 i m' (a + k + 4) := by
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
    exact rl_state_frame31 hR S' FT
  · rw [e2]
    exact rd_ans_lt S.static npos jd hlt (largePieces74 ctx L) (Finset.Subset.refl _)
  · exact F0.trans ((FD.mono rl_sub_drv31).trans (FT.mono rl_sub_tail31))
  · rw [rl_sum_update31 (fun j ↦ round31Charge (Kof n) cg ctx L raw u j) jd]
    omega

public theorem rounds31Of_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs drv : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hD : Round31DriverSpecAt Ready bfs T Kof drv cg) (hcg : 16 ≤ cg) :
    Rounds31LoopSpecAt Ready bfs T Kof (rounds31Of drv) cg := by
  intro hbfs hT hR n ctx L raw u j0 ans0 m npos hj0 hans hΔ2 rs
  have hΔ := delta_le_of_sq_le hΔ2
  have hbig := word_big n
  have hA := rl_active_lt ctx hΔ
  have hr := ctx.activeRounds_succ_le_rounds
  have d203 : Holds m 203 ctx.activeRounds := rs.static.dirs.rounds
  unfold rounds31Of rounds74Of
  refine MemSpec.bind (rlInit_spec (by omega) d203) ?_
  rintro kI mI ⟨i176, i177, FI, ckI⟩
  have inv0 : RlInv31 Ready Kof cg ctx L raw u ans0 m ctx.activeRounds mI 0 := by
    refine ⟨0, by omega, i177, i176, ?_, hans, FI.mono rl_sub_tail31, Nat.zero_le _⟩
    intro jj hjj
    have e : jj = j0 := Fin.ext (hjj.trans hj0.symm)
    subst e
    exact rl_state_frame31 hR rs FI
  refine MemSpec.mono (MemSpec.whileCell_acc (RlInv31 Ready Kof cg ctx L raw u ans0 m) (by omega)
    (fun i m' a h ↦ by
      obtain ⟨d, hd, h177, -⟩ := h
      exact ⟨by omega, h177⟩)
    (fun i m' a h ↦ rl_step31 hD hbfs hT hR npos h) inv0) ?_
  rintro kL mL ⟨a', ⟨d, hd, -, -, hst, -, FL, ha⟩, ha'⟩
  have hdA : d = ctx.activeRounds := by omega
  subst hdA
  have SA := hst ⟨ctx.activeRounds, by omega⟩ rfl
  have big16 : 16 * (ctx.activeRounds + 1) ≤ cg * (ctx.activeRounds + 1) :=
    Nat.mul_le_mul_right (ctx.activeRounds + 1) hcg
  exact ⟨SA.answer, SA.static, FL, by omega⟩

public theorem rounds31_driverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cgV cgP cg : ℕ}
    (hV : Round31ViewsSpec Ready bfs T viewsProg cgV)
    (hP : Round31PieceSpec pieceProg Kof cgP)
    (hcg : 4 * cgP + 1570 ≤ cg) (hcgV : cgV ≤ cg) :
    Rounds31LoopSpecAt Ready bfs T Kof (rounds31Of (round31DriverOf viewsProg pieceProg)) cg :=
  rounds31Of_spec (round31DriverOf_spec hV hP hcg hcgV) (by omega)

end rounds

end ImproveAudit

#print axioms ImproveAudit.dr_top
#print axioms ImproveAudit.dr_orderWords_frame
#print axioms ImproveAudit.dr_repReady_frame
#print axioms ImproveAudit.dr_draws_frame
#print axioms ImproveAudit.dr_clean_frame
#print axioms ImproveAudit.dr_ext_frame
#print axioms ImproveAudit.dr_orderWords_getD
#print axioms ImproveAudit.dr31PrevCopy_spec
#print axioms ImproveAudit.dr31Handoff_spec
#print axioms ImproveAudit.dr_rdStart_spec
#print axioms ImproveAudit.dr_piece_glue_ext
#print axioms ImproveAudit.dr31Large_spec
#print axioms ImproveAudit.rd_off_le31
#print axioms ImproveAudit.rd_off_congr31
#print axioms ImproveAudit.rd_done_frame31
#print axioms ImproveAudit.rd_done_low31
#print axioms ImproveAudit.dr31LW_sub
#print axioms ImproveAudit.dr31LW_ctl
#print axioms ImproveAudit.dr31LW_off_ptr
#print axioms ImproveAudit.dr31LW_off_list
#print axioms ImproveAudit.rdWL31_off
#print axioms ImproveAudit.dr31Body_spec
#print axioms ImproveAudit.dr31Loop_spec
#print axioms ImproveAudit.dr_roundSlot_next
#print axioms ImproveAudit.dr_glue_sum_le
#print axioms ImproveAudit.dr_cost_glue
#print axioms ImproveAudit.round31DriverOf_spec
#print axioms ImproveAudit.rl_state_frame31
#print axioms ImproveAudit.rl_sub_drv31
#print axioms ImproveAudit.rl_sub_tail31
#print axioms ImproveAudit.rl_sum_update31
#print axioms ImproveAudit.rl_step31
#print axioms ImproveAudit.rounds31Of_spec
#print axioms ImproveAudit.rounds31_driverOf_spec
