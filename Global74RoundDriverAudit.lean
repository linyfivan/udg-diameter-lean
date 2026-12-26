module

public import Round74PieceAudit
public import Round74ViewsAudit
public import Round74HandoffOrderAudit
public import Ecc74ReadoutAudit
public import Global74CapacityAudit
public import Round74ValidSlicesAudit
public import Bfs74SpecAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

section statement
variable {n : ℕ}

@[expose] public def ReadyAnsFrame74
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (m m' : Mem (wordWidth 96 n)),
    Ready n ctx m → Same low74Dir dir74Ans m m' → Same (dir74Ans + 1) cstackBase m m' →
    Same (regionBase n .input) (regionBase n .table) m m' →
    Same (regionBase n .staticData) (regionBase n .bfsWork) m m' →
    Same (bfsPrivate74 n) (regionBase n .bfsWork + seg n) m m' → Ready n ctx m'

public theorem bfsReady74_ansFrame : ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m) := by
  intro n ctx m m' h _ _ _ _ s
  refine BfsReady74.of_same h (s.mono le_rfl ?_)
  have e := bp74Static_eq n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold bfsPrivate74
  nlinarith

@[expose] public def global74RoundDriverPost
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j j' : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ r : RoundRun74 ctx L j (view74Draw ctx j raw),
      r.ValidSlices (Kof n) ∧
      RoundState74 Ready ctx L raw j' (max ans (roundReadout74 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧
      FrameOn (fun a ↦ a < 176 ∨ (ctl74Piece ≤ a ∧ a < low74Dir) ∨ a = dir74Ans ∨
        (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ roundWork74 r + roundGlue74 cg r

public theorem global74RoundDriverSpec_iff
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) :
    Global74RoundDriverSpec Ready bfs T Kof prog cg ↔
      (BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) →
        ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
          (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j j' : Fin ctx.rounds)
          (ans : ℕ) (m : Mem (wordWidth 96 n)),
          0 < n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
          RoundState74 Ready ctx L raw j ans m →
          MemSpec prog m (global74RoundDriverPost Ready Kof cg ctx L raw j j' ans m)) :=
  Iff.rfl

@[expose] public def Global74RoundDriverSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j j' : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    RoundState74 Ready ctx L raw j ans m →
    MemSpec prog m (global74RoundDriverPost Ready Kof cg ctx L raw j j' ans m)

public theorem Global74RoundDriverSpecAt.spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {prog : Stmt} {cg : ℕ}
    (h : Global74RoundDriverSpecAt Ready bfs T Kof prog cg) (hR : ReadyAnsFrame74 Ready)
    (pre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
      (m : Mem (wordWidth 96 n)), RoundState74 Ready ctx L raw j ans m →
      Holds m ctl74Round j ∧ ans < 2 ^ wordWidth 96 n) :
    Global74RoundDriverSpec Ready bfs T Kof prog cg := by
  rw [global74RoundDriverSpec_iff]
  intro hbfs hT n ctx L raw j j' ans m npos hj hj' rs
  obtain ⟨jc, ha⟩ := pre ctx L raw j ans m rs
  exact h hbfs hT hR ctx L raw j j' ans m npos hj hj' jc ha rs

end statement

@[expose] public def rdFlag : Stmt :=
  .seq (addConstCell 157 193 1) (.seq (bumpCell 158 227 157 12) (.seq (bumpCell 158 158 178 1)
  (.seq (derefWordCell 158 16 159) (.seq (storeConstCell 3 157)
    (order74OpCells .le 150 157 159)))))

@[expose] public def rdLoad : Stmt :=
  .seq (halveCell 154 176) (.seq (order74OpCells .add 155 154 154) (.seq (subCells 156 176 155)
  (.seq (iteCell 156 (copyWordCell 233 157) (copyWordCell 234 157))
  (.seq (order74OpCells .add 158 157 178) (.seq (derefWordCell 158 0 159)
    (order74OpCells .add 181 157 159))))))

@[expose] public def rdStart : Stmt :=
  .seq (copyWordCell 178 160) (.seq (copyWordCell 235 161) (.seq piece74RestrictGround
  (.seq (order74OpCells .add 162 232 193) (.seq (order74OpCells .add 164 235 193)
  (.seq (bumpCell 165 164 193 1) (.seq (addConstCell 165 165 1)
  (.seq (piece74RestrictRanks 162 164 165)
  (.seq (addConstCell 157 193 1) (.seq (order74OpCells .add 181 233 157)
  (.seq (copyWordCell 181 132) (.seq (copyWordCell 178 140) (.seq (copyWordCell 235 141)
  (.seq (copyWordCell 165 142) (start74Table 128))))))))))))))

@[expose] public def rdLarge (pieceProg : Stmt) : Stmt :=
  .seq (iteCell 176 rdStart rdLoad) pieceProg

@[expose] public def rdBody (pieceProg : Stmt) : Stmt :=
  .seq rdFlag (.seq (iteCell 150 skipStmt (rdLarge pieceProg))
    (.seq (addConstCell 178 178 1) (subConstCell 179 179 1)))

@[expose] public def rdInit : Stmt :=
  .seq (storeConstCell 0 178) (.seq (copyWordCell 204 179) (addConstCell 180 193 1))

@[expose] public def round74DriverOf (viewsProg pieceProg : Stmt) : Stmt :=
  .seq viewsProg (.seq rdInit (whileCell 179 (rdBody pieceProg)))

@[expose] public def round74Driver (bfs : Stmt) : Stmt := round74DriverOf (round74Views bfs) round74Piece

section glue
variable {w : ℕ}

public theorem rdFlag_spec {m : Mem w} {n S p f : ℕ} (big : 256 < 2 ^ w) (hS : 256 ≤ S)
    (fit : S + 12 * (n + 1) + p + 16 < 2 ^ w) (ff : f < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cp : Holds m 178 p)
    (cf : Holds m (S + 12 * (n + 1) + p + 16) f) :
    MemSpec rdFlag m fun k m' ↦ Holds m' 150 (if 3 ≤ f then 1 else 0) ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) m m' ∧ k ≤ 50 := by
  unfold rdFlag
  mstep addConstCell_spec (dst := 157) (k := 1) (a := n) cn
  mstep bumpCell_spec (dst := 158) (mult := 12) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 158) (mult := 1) (a := S + 12 * (n + 1)) (b := p) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (dst := 159) (off := 16) (p := S + 12 * (n + 1) + p) (by cell_read)
    (by cell_read)
  mstep storeConstCell_spec (k := 3) (dst := 157)
  mlast piece74LeCells_spec (dst := 150) (aSlot := 157) (bSlot := 159) (a := 3) (b := f)
    (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_frame, by omega⟩

public theorem rdLoad_spec {m : Mem w} {j p PB NB o : ℕ} (big : 256 < 2 ^ w)
    (hj : j < 2 ^ w) (lowP : 256 ≤ PB) (lowN : 256 ≤ NB) (fitP : PB + p < 2 ^ w)
    (fitN : NB + p < 2 ^ w)
    (c176 : Holds m 176 j) (c178 : Holds m 178 p) (c233 : Holds m 233 PB)
    (c234 : Holds m 234 NB) (co : Holds m ((if j % 2 = 0 then PB else NB) + p) o) :
    MemSpec rdLoad m fun k m' ↦ Holds m' 181 ((if j % 2 = 0 then PB else NB) + o) ∧
      FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 159) ∨ a = 181) m m' ∧ k ≤ 70 := by
  unfold rdLoad
  mstep halveCell_spec (dst := 154) (aSlot := 176) (a := j) c176
  mstep order74AddCells_spec (dst := 155) (aSlot := 154) (bSlot := 154) (a := j / 2) (b := j / 2)
    (by cell_read) (by cell_read)
  mstep subCells_spec (dst := 156) (aSlot := 176) (bSlot := 155) (a := j) (b := j / 2 + j / 2)
    (by cell_read) (by cell_read)
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hv : j - (j / 2 + j / 2) = 0 := by omega
    rw [ite_eq_left h] at co ⊢
    mstep iteZeroWrites (by rw [cellUpdate_same, hv]; rfl)
      (copyWordCell_spec (src := 233) (dst := 157) (by cell_read))
    mstep order74AddCells_spec (dst := 158) (aSlot := 157) (bSlot := 178) (a := PB) (b := p)
      (by cell_read) (by cell_read)
    mstep derefWordCell_spec (ptrSlot := 158) (off := 0) (dst := 159) (p := PB + p)
      (by cell_read) (by cell_read)
    mlast order74AddCells_spec (dst := 181) (aSlot := 157) (bSlot := 159) (a := PB) (b := o)
      (by cell_read) (by cell_read)
    exact ⟨by vr_read, by vr_frame, by omega⟩
  · have hv : j - (j / 2 + j / 2) = 1 := by omega
    rw [ite_eq_right (by omega)] at co ⊢
    mstep iteNonzeroWrites (v := BitVec.ofNat _ 1) (by rw [cellUpdate_same, hv])
      (ofNat_word_ne_zero (by norm_num) (by omega))
      (copyWordCell_spec (src := 234) (dst := 157) (by cell_read))
    mstep order74AddCells_spec (dst := 158) (aSlot := 157) (bSlot := 178) (a := NB) (b := p)
      (by cell_read) (by cell_read)
    mstep derefWordCell_spec (ptrSlot := 158) (off := 0) (dst := 159) (p := NB + p)
      (by cell_read) (by cell_read)
    mlast order74AddCells_spec (dst := 181) (aSlot := 157) (bSlot := 159) (a := NB) (b := o)
      (by cell_read) (by cell_read)
    exact ⟨by vr_read, by vr_frame, by omega⟩

public theorem rdInit_spec {m : Mem w} {n c : ℕ} (big : 256 < 2 ^ w)
    (cn : Holds m 193 n) (cc : Holds m 204 c) :
    MemSpec rdInit m fun k m' ↦ Holds m' 178 0 ∧ Holds m' 179 c ∧ Holds m' 180 (n + 1) ∧
      FrameOn (fun a ↦ 178 ≤ a ∧ a ≤ 180) m m' ∧ k ≤ 13 := by
  unfold rdInit
  mstep storeConstCell_spec (k := 0) (dst := 178)
  mstep copyWordCell_spec (src := 204) (dst := 179) (by cell_read)
  mlast addConstCell_spec (dst := 180) (aSlot := 193) (k := 1) (a := n) (by cell_read)
  exact ⟨by vr_read, by vr_read cc, by vr_read, by vr_frame, by omega⟩

public theorem rdTail_spec {m : Mem w} {p r : ℕ} (big : 256 < 2 ^ w)
    (c178 : Holds m 178 p) (c179 : Holds m 179 (r + 1)) :
    MemSpec (.seq (addConstCell 178 178 1) (subConstCell 179 179 1)) m fun k m' ↦
      Holds m' 178 (p + 1) ∧ Holds m' 179 r ∧ FrameOn (fun a ↦ a = 178 ∨ a = 179) m m' ∧
      k ≤ 12 := by
  mstep addConstCell_spec (dst := 178) (aSlot := 178) (k := 1) (a := p) c178
  mlast subConstCell_spec (dst := 179) (aSlot := 179) (k := 1) (a := r + 1) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_frame, by omega⟩

public theorem rd_named {st : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (h : ∀ m', m' = m → MemSpec st m' Q) : MemSpec st m Q :=
  h m rfl

public theorem rd_hold {a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

public theorem rd_frame_keeps {c lo hi : ℕ} {m m' : Mem w} (k : Keeps c lo hi m m') :
    FrameOn (fun a ↦ a < c ∨ (lo ≤ a ∧ a < hi)) m m' :=
  fun _ fi wi ↦ k.read fi (by omega) (by omega)

public theorem rd_frame_keeps_same {c lo hi d e : ℕ} {m m' : Mem w} (k : Keeps c lo hi m m')
    (s : Same d e m m') :
    FrameOn (fun a ↦ (a < d ∨ (e ≤ a ∧ a < c)) ∨ (lo ≤ a ∧ a < hi)) m m' := by
  intro i fi wi
  by_cases h : d ≤ i ∧ i < e
  · exact s.read fi h.1 h.2
  · exact k.read fi (by omega) (by omega)

end glue

section start
variable {n : ℕ}

public theorem rd_ordWords {ctx : Section74Context n} {j : Fin ctx.rounds}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (vr : ViewsReady74 ctx j raw m) (f : FrameOn W m m')
    (hW : ∀ a, regionBase n .views ≤ a → a < regionBase n .views + seg n → ¬ W a) :
    PositionWords (regionBase n .views + n) (orderWords (viewOrder74 ctx j raw .previousFull))
      m' := by
  have hbig := word_big n
  have fit := segments_fit n
  have q := quadratic_le_seg n
  have vv : regionBase n .views = 8 * seg n := rfl
  intro i hi
  have hi' : i < n := by simpa [orderWords] using hi
  have h := (vr.1 .previousFull (by simp [roundViewList])).2.1 ⟨i, hi'⟩
  simp only [viewBase74, viewIdx74, Nat.mul_zero, Nat.add_zero] at h
  simp only [orderWords, List.getElem_map, List.getElem_finRange]
  have h' := rd_hold f h (by nlinarith) (hW _ (by omega) (by nlinarith))
  exact h'

public theorem rdStart_spec {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m : Mem (wordWidth 96 n)} {p : Fin L.count}
    (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m) (hp : p ∈ largePieces74 ctx L)
    (c178 : Holds m 178 p) :
    MemSpec rdStart m fun k m' ↦
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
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
  have hσ := st.sigma_eq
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
    (order := viewOrder74 ctx j raw .previousFull) (ground := pieceGround74 ctx L p)
    (ordSlot := 162) (outSlot := 164) (rankSlot := 165) (ordBase := regionBase n .views + n)
    (outBase := regionBase n .piece + n) (memBase := regionBase n .piece)
    (rankBase := regionBase n .piece + n + 1 * n + 1) (m := m₃) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (rd_hold (a := 193) F₃' d193 (by omega) (by simp only [hW]; omega))
    (by rw [hm₃]; vr_read) (by rw [hm₃]; vr_read)
    (by rw [hm₃]; vr_read h161)
    (by rw [hm₃]; vr_read)
    (rd_ordWords vr F₃' fun a h1 h2 ↦ by simp only [hW]; omega)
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
  have cells := start74_cells_le L p (viewOrder74 ctx j raw .previousFull)
    (pieceGround74 ctx L p) ctx.E ctx.Δ
  refine MemSpec.mono (start74Table_persistRegion (a := n + 1)
    (memBase := regionBase n .piece) (rankBase := regionBase n .piece + n + 1 * n + 1) st₅ p
    (viewOrder74 ctx j raw .previousFull) hΔ (by omega) le_rfl (by omega) (by omega) (by omega)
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
  refine ⟨lst, holds_of_same74 s160₆ (by rw [hm₅]; vr_read) (by omega) (by norm_num)
    (by norm_num), st₆, type74_viewsReady hσ.le vr (F₆.same fun a l u ↦ by simp only [hW]; omega),
    F₆, by omega⟩

end start

section piece
variable {n : ℕ}

public structure PieceRun74 (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count) where
  conv : RoundConversion → ConvRun74 ctx L p
  q : ℕ → Q5Run74 n
  uc : ℕ → Fin n → ℕ
  bd : Fin n → ℕ

@[expose] public noncomputable def PieceRun74.dummy {ctx : Section74Context n}
    {L : StaticData74 n} (p : Fin L.count) : PieceRun74 ctx L p :=
  ⟨fun _ ↦ ConvRun74.empty, fun _ ↦ ⟨0, 0, fun _ ↦ []⟩, fun _ _ ↦ 0, fun _ ↦ 0⟩

@[expose] public def PieceOk74 (Kof : ℕ → RoundConsts74) (cU : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (p : Fin L.count) (X : PieceRun74 ctx L p) : Prop :=
  (∀ step ∈ roundConversionList ctx.σ, step ≠ .previousToAuxiliary 1 →
      (X.conv step).Ok j (view74Draw ctx j raw) step) ∧
  X.conv (.previousToAuxiliary 1) = ConvRun74.empty ∧
  (∀ i ∈ List.range ctx.σ, (X.q i).Ok (Kof n) ctx L
      (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
      (viewOrder74 ctx j raw (.search (i + 1))) (i + 1) p
      (∑ v ∈ L.piece p, (convOut74 (X.conv (.oldToSearch (i + 1))) (.oldToSearch (i + 1))
        true v).length)) ∧
  (∀ i ∈ List.range ctx.σ, ∀ v ∈ L.piece p \ L.bd, X.uc i v ≤ cU *
      ((convOut74 (X.conv (.previousToAuxiliary (i + 1))) (.previousToAuxiliary (i + 1))
        true v).length +
      (convOut74 (X.conv (.typedToAuxiliary (i + 1))) (.typedToAuxiliary (i + 1))
        true v).length + 1)) ∧
  (∀ s ∈ L.piece p ∩ L.bd, X.bd s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (convOut74 (X.conv (.oldToBoundary ctx.σ)) (.oldToBoundary ctx.σ) true s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510) ∧
  (∀ v ∈ L.piece p, LocalRuns (viewOrder74 ctx j raw (.cumulative ctx.σ)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ctx.σ) v) (pieceOutRow74 X.conv v)) ∧
  (∀ v ∈ L.piece p, CanonicalRuns (pieceOutRow74 X.conv v) ∧
      ∀ x ∈ pieceOutRow74 X.conv v, x.2 ≤ (pieceGround74 ctx L p).card)

@[expose] public noncomputable def pieceCost74 {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (cg : ℕ) (X : PieceRun74 ctx L p) : ℕ :=
  ((roundConversionList ctx.σ).map fun step ↦ (X.conv step).cost).sum +
  ((List.range ctx.σ).map fun i ↦ (X.q i).cost + ∑ v ∈ L.piece p \ L.bd, X.uc i v).sum +
  ∑ s ∈ L.piece p ∩ L.bd, X.bd s +
  cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
    ((convOut74 (X.conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
      true v).length +
    (convOut74 (X.conv (.boundaryToCumulative ctx.σ)) (.boundaryToCumulative ctx.σ)
      true v).length))

@[expose] public noncomputable def pieceCells74 {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (X : PieceRun74 ctx L p) : ℕ :=
  rowListCells (L.pieceRows74 p (pieceOutRow74 X.conv))

public theorem rd_bankBase (n j : ℕ) :
    regionBase n (bank74 j) = if j % 2 = 0 then regionBase n .persist else regionBase n .next := by
  unfold bank74
  split_ifs <;> rfl

public theorem rd_banks (n j : ℕ) :
    (regionBase n (bank74 j) = 9 * seg n ∧ regionBase n (bank74 (j + 1)) = 10 * seg n ∧
      j % 2 = 0) ∨
    (regionBase n (bank74 j) = 10 * seg n ∧ regionBase n (bank74 (j + 1)) = 9 * seg n ∧
      j % 2 = 1) := by
  rw [rd_bankBase, rd_bankBase]
  have ppv : regionBase n .persist = 9 * seg n := rfl
  have nv : regionBase n .next = 10 * seg n := rfl
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · left
    rw [ite_eq_left h, ite_eq_right (by omega)]
    exact ⟨ppv, nv, h⟩
  · right
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨nv, ppv, h⟩

public theorem rd_mem_large {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count} :
    p ∈ largePieces74 ctx L ↔ L.Large (ctx.Δ ^ 2) p ∧ L.Retained ctx.graph ctx.Δ p := by
  unfold largePieces74
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

public theorem rd_flag_iff {ctx : Section74Context n} {L : StaticData74 n}
    (p : Fin L.count) :
    L.pieceFlags ctx p ≤ 3 ∧ (3 ≤ L.pieceFlags ctx p ↔ p ∈ largePieces74 ctx L) := by
  rw [rd_mem_large, ← L.pieceFlags_large ctx p, ← L.pieceFlags_retained ctx p]
  have h : L.pieceFlags ctx p ≤ 3 := by unfold StaticData74.pieceFlags; split_ifs <;> omega
  refine ⟨h, ?_⟩
  omega

public theorem rd_piece_call {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgP : ℕ}
    (hP : Round74PieceSpecAt pieceProg Kof cU cgP) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (h176 : Holds m ctl74Round j) (hans : ans < 2 ^ wordWidth 96 n)
    (pre : Round74PiecePre ctx L raw j p Sb c ans prow m) :
    MemSpec pieceProg m fun k m' ↦ ∃ X : PieceRun74 ctx L p,
      PieceOk74 Kof cU ctx L raw j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p (pieceOutRow74 X.conv)) ∧
      Holds m' ctl74NextCur (c + pieceCells74 X) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
      FrameOn (fun a ↦ a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨ a = ctl74NextCur ∨
        (ctl74ConvStep ≤ a ∧ a ≤ ctl74ConvClass) ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
        a = regionBase n (bank74 (j + 1)) + (p : ℕ) ∨
        (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n)) m m' ∧
      k ≤ pieceCost74 cgP X :=
  MemSpec.mono (hP ctx L raw j p Sb c ans prow m h176 hans pre) fun _ _ ⟨conv, q, uc, bd, h1, h2,
    h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ ↦
    ⟨⟨conv, q, uc, bd⟩, ⟨h1, h2, h3, h4, h5, h8, h9⟩, h6, h7, h10, h11, h12, h13, h14, h15⟩

@[expose] public def rdLW (n j p c a : ℕ) : Prop :=
  a < 176 ∨ (180 ≤ a ∧ a ≤ 190) ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨
  (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
  (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
  a = regionBase n (bank74 (j + 1)) + p ∨
  (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
  (j = 0 ∧ regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n)

public theorem rd_start_facts {ctx : Section74Context n} {L : StaticData74 n} {w : ℕ}
    {m : Mem w} (st : Static74 m ctx L) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L)
    (j : ℕ) (hj : j = 0) (order : Fin n ≃ Fin n) :
    ∀ v ∈ L.piece p, CanonicalRuns (startRow74 order (pieceGround74 ctx L p) ctx.E ctx.Δ v) ∧
      (∀ x ∈ startRow74 order (pieceGround74 ctx L p) ctx.E ctx.Δ v,
        x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns order (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v)
        (startRow74 order (pieceGround74 ctx L p) ctx.E ctx.Δ v) := by
  intro v hv
  obtain ⟨c1, -, c3⟩ := startRow74_shape order (pieceGround74 ctx L p) ctx.E ctx.Δ v
  refine ⟨c1, c3, ?_⟩
  have h := startRow74_previousFull st p (rd_mem_large.mp hp).2 order hv
  subst hj
  unfold clipRow74
  rw [pieceGround74, relevantFinset_coe]
  exact h

public theorem rdLarge_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgP : ℕ}
    (hP : Round74PieceSpecAt pieceProg Kof cU cgP) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {p : Fin L.count} {c ans : ℕ}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L)
    (vr : ViewsReady74 ctx j raw m)
    (hbank : 0 < (j : ℕ) → BankRows74 ctx L m (bank74 j) (viewOrder74 ctx j raw .previousFull)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (h176 : Holds m 176 j) (h178 : Holds m 178 p) (h180 : Holds m 180 c)
    (h208 : Holds m 208 ans) (hans : ans < 2 ^ wordWidth 96 n) :
    MemSpec (rdLarge pieceProg) m fun k m' ↦ ∃ X : PieceRun74 ctx L p,
      PieceOk74 Kof cU ctx L raw j p X ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p (pieceOutRow74 X.conv)) ∧
      Holds m' 180 (c + pieceCells74 X) ∧
      Holds m' 208 (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
      FrameOn (rdLW n j p c) m m' ∧
      k ≤ pieceCost74 cgP X + ((if (j : ℕ) = 0 then 185 * (L.piece p).card + 148 else 0) +
        133 * n + 600) := by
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
  have pc := p.isLt
  have cN := st.valid.count_le
  have banks := rd_banks n j
  have vf := round74_viewFacts ctx j raw
  unfold rdLarge
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  ·
    have c0 : m (BitVec.ofNat (wordWidth 96 n) 176) = some (.word 0) := by
      have h := h176
      rw [hj0] at h
      exact h
    refine MemSpec.bind (MemSpec.iteCell_zero (Q := fun k m' ↦ ∃ k₀, k = k₀ + 4 ∧
      RowList74 m' (regionBase n .persist + (n + 1)) (L.pieceRows74 p
        (startRow74 (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p) ctx.E ctx.Δ)) ∧
      Holds m' 181 (regionBase n .persist + (n + 1)) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
      FrameOn (fun a ↦ a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) m m' ∧
      k₀ ≤ 133 * n + 185 * (L.piece p).card + 600) c0
      (MemSpec.mono (rdStart_spec st vr hp h178) fun k m' h ↦ ⟨k, rfl, h⟩)) ?_
    rintro k₁ m₁ ⟨k₀, rfl, lst, h181, st₁, vr₁, F₁, ck₁⟩
    have bj : regionBase n (bank74 j) = regionBase n .persist := by
      rw [rd_bankBase, hj0]
      rfl
    have cells := start74_cells_le L p (viewOrder74 ctx j raw .previousFull)
      (pieceGround74 ctx L p) ctx.E ctx.Δ
    have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have off : ∀ a, a = 176 ∨ (178 ≤ a ∧ a ≤ 180) ∨ a = 208 → ¬ (a < 176 ∨ a = 181 ∨
        (regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n) ∨
        (regionBase n .piece ≤ a ∧ a < regionBase n .piece + seg n)) := fun a ha ↦ by omega
    refine MemSpec.mono (rd_piece_call hP (Sb := regionBase n .persist + (n + 1)) (c := c)
      (ans := ans) (prow := startRow74 (viewOrder74 ctx j raw .previousFull)
        (pieceGround74 ctx L p) ctx.E ctx.Δ)
      (rd_hold (a := 176) F₁ h176 (by omega) (off _ (by omega))) hans
      ⟨npos, hp, st₁, vr₁, vf, by rw [bj]; unfold bankTable74; omega,
        by rw [bj]; unfold bankTable74 at *; omega, lst,
        rd_start_facts st hp j hj0 _, cLo, cHi, rd_hold (a := 178) F₁ h178 (by omega) (off _ (by omega)),
        h181, rd_hold (a := 180) F₁ h180 (by omega) (off _ (by omega)),
        rd_hold (a := 208) F₁ h208 (by omega) (off _ (by omega))⟩) ?_
    rintro k m' ⟨X, ok, hptr, lst', h180', h208', st', vr', F', ck⟩
    refine ⟨X, ok, hptr, lst', h180', h208', st', vr', ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (F'.mono fun a h ↦ ?_)
      · unfold rdLW; omega
      · unfold rdLW ctl74Item ctl74ItemLeft ctl74NextCur ctl74ConvStep ctl74ConvClass dir74Ans
          cstackBase at *
        omega
    · rw [ite_eq_left hj0]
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
    have cv : m (BitVec.ofNat (wordWidth 96 n) 176) =
        some (.word (BitVec.ofNat (wordWidth 96 n) (j : ℕ))) := h176
    unfold bankTable74 at oLo
    refine MemSpec.bind (MemSpec.iteCell_nonzero (Q := fun k m' ↦ ∃ k₀, k = k₀ + 3 ∧
      Holds m' 181 ((if (j : ℕ) % 2 = 0 then regionBase n .persist else regionBase n .next) + o) ∧
      FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 159) ∨ a = 181) m m' ∧ k₀ ≤ 70) cv
      (ofNat_word_ne_zero hjpos hjw)
      (MemSpec.mono (rdLoad_spec (o := o) (by omega) hjw (by omega) (by omega) (by omega)
        (by omega) h176 h178 d233 d234 (by rw [← bj]; exact hptr))
        fun k m' h ↦ ⟨k, rfl, h⟩)) ?_
    rintro k₁ m₁ ⟨k₀, rfl, h181, F₁, ck₁⟩
    rw [← bj] at h181
    have st₁ := pc_static st F₁ (fun a h ↦ by omega)
    have vr₁ := type74_viewsReady st.sigma_eq.le vr (F₁.same fun a l u ↦ by omega)
    have lst₁ := lst.of_same (F₁.same fun a l u ↦ by omega)
    refine MemSpec.mono (rd_piece_call hP (Sb := regionBase n (bank74 j) + o) (c := c)
      (ans := ans) (prow := row) (rd_hold (a := 176) F₁ h176 (by omega) (by omega)) hans
      ⟨npos, hp, st₁, vr₁, vf, by unfold bankTable74; omega, by omega, lst₁, facts, cLo, cHi,
        rd_hold (a := 178) F₁ h178 (by omega) (by omega), h181,
        rd_hold (a := 180) F₁ h180 (by omega) (by omega),
        rd_hold (a := 208) F₁ h208 (by omega) (by omega)⟩) ?_
    rintro k m' ⟨X, ok, hptr', lst', h180', h208', st', vr', F', ck⟩
    refine ⟨X, ok, hptr', lst', h180', h208', st', vr', ?_, ?_⟩
    · refine (F₁.mono fun a h ↦ ?_).trans (F'.mono fun a h ↦ ?_)
      · unfold rdLW; omega
      · unfold rdLW ctl74Item ctl74ItemLeft ctl74NextCur ctl74ConvStep ctl74ConvClass dir74Ans
          cstackBase at *
        omega
    · rw [ite_eq_right (by omega)]
      omega

end piece

section loop
variable {n : ℕ}

@[expose] public noncomputable def donePieces74 (ctx : Section74Context n) (L : StaticData74 n)
    (k : ℕ) : Finset (Fin L.count) :=
  (largePieces74 ctx L).filter fun q ↦ (q : ℕ) < k

@[expose] public noncomputable def rdOff74 {ctx : Section74Context n} {L : StaticData74 n}
    (D : (q : Fin L.count) → PieceRun74 ctx L q) (k : ℕ) : ℕ :=
  bankTable74 n + ∑ q ∈ donePieces74 ctx L k, pieceCells74 (D q)

@[expose] public def rdGlue74 (L : StaticData74 n) (j : ℕ) (q : Fin L.count) : ℕ :=
  (if j = 0 then 185 * (L.piece q).card + 148 else 0) + 133 * n + 700

@[expose] public def rdWL (n j a : ℕ) : Prop :=
  a < 176 ∨ (178 ≤ a ∧ a ≤ 190) ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨
  (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
  (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
  (regionBase n (bank74 (j + 1)) ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
  (j = 0 ∧ regionBase n .persist ≤ a ∧ a < regionBase n .persist + seg n)

@[expose] public def RdDone74 (Kof : ℕ → RoundConsts74) (cU : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (D : (q : Fin L.count) → PieceRun74 ctx L q) (k : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ q ∈ donePieces74 ctx L k, PieceOk74 Kof cU ctx L raw j q (D q) ∧
    Holds m (regionBase n (bank74 (j + 1)) + q) (rdOff74 D q) ∧
    RowList74 m (regionBase n (bank74 (j + 1)) + rdOff74 D q)
      (L.pieceRows74 q (pieceOutRow74 (D q).conv))

@[expose] public def RdInv (Kof : ℕ → RoundConsts74) (cU cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (ans : ℕ) (mv : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n))
    (a : ℕ) : Prop :=
  r ≤ L.count ∧ Holds m 179 r ∧ Holds m 178 (L.count - r) ∧
  Static74 m ctx L ∧ ViewsReady74 ctx j raw m ∧ FrameOn (rdWL n j) mv m ∧
  ∃ D : (q : Fin L.count) → PieceRun74 ctx L q,
    RdDone74 Kof cU ctx L raw j D (L.count - r) m ∧
    Holds m 180 (rdOff74 D (L.count - r)) ∧
    Holds m 208 (max ans ((donePieces74 ctx L (L.count - r)).sup (pieceReadout74 ctx L j))) ∧
    a ≤ ∑ q ∈ donePieces74 ctx L (L.count - r), (pieceCost74 cgP (D q) + rdGlue74 L j q) +
      80 * (L.count - r)

variable {ctx : Section74Context n} {L : StaticData74 n}

public theorem rd_mem_done {k : ℕ} {q : Fin L.count} :
    q ∈ donePieces74 ctx L k ↔ q ∈ largePieces74 ctx L ∧ (q : ℕ) < k := by
  unfold donePieces74
  simp only [Finset.mem_filter]

public theorem rd_done_succ_large {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) :
    donePieces74 ctx L (p + 1) = insert p (donePieces74 ctx L p) := by
  ext q
  simp only [rd_mem_done, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr ⟨hq, h⟩
    · exact Or.inl (Fin.ext h)
  · rintro (rfl | ⟨hq, h⟩)
    · exact ⟨hp, Nat.lt_succ_self _⟩
    · exact ⟨hq, by omega⟩

public theorem rd_done_succ_small {p : Fin L.count} (hp : p ∉ largePieces74 ctx L) :
    donePieces74 ctx L (p + 1) = donePieces74 ctx L p := by
  ext q
  simp only [rd_mem_done]
  constructor
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · exact absurd (Fin.ext h ▸ hq) hp
  · rintro ⟨hq, h⟩
    exact ⟨hq, by omega⟩

public theorem rd_not_mem_done_self (p : Fin L.count) : p ∉ donePieces74 ctx L p :=
  fun h ↦ lt_irrefl _ (rd_mem_done.mp h).2

public theorem rd_done_count : donePieces74 ctx L L.count = largePieces74 ctx L := by
  ext q
  simp only [rd_mem_done, and_iff_left_iff_imp]
  exact fun _ ↦ q.isLt

public theorem rd_done_zero : donePieces74 ctx L 0 = ∅ := by
  ext q
  simp [rd_mem_done]

public theorem rd_off_le {D : (q : Fin L.count) → PieceRun74 ctx L q} {k : ℕ} {q : Fin L.count}
    (hq : q ∈ donePieces74 ctx L k) : rdOff74 D q + pieceCells74 (D q) ≤ rdOff74 D k := by
  unfold rdOff74
  have hsub : insert q (donePieces74 ctx L q) ⊆ donePieces74 ctx L k := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hq
    · obtain ⟨h1, h2⟩ := rd_mem_done.mp hx
      exact rd_mem_done.mpr ⟨h1, by have := (rd_mem_done.mp hq).2; omega⟩
  have := Finset.sum_le_sum_of_subset (f := fun x ↦ pieceCells74 (D x)) hsub
  rw [Finset.sum_insert (rd_not_mem_done_self q)] at this
  omega

public theorem rd_off_congr {D D' : (q : Fin L.count) → PieceRun74 ctx L q} {k : ℕ}
    (h : ∀ q ∈ donePieces74 ctx L k, D' q = D q) : rdOff74 D' k = rdOff74 D k := by
  unfold rdOff74
  rw [Finset.sum_congr rfl fun q hq ↦ by rw [h q hq]]

public theorem rd_done_frame {Kof : ℕ → RoundConsts74} {cU : ℕ}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {D : (q : Fin L.count) → PieceRun74 ctx L q} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone74 Kof cU ctx L raw j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hB : regionBase n (bank74 (j + 1)) + seg n ≤ 2 ^ wordWidth 96 n)
    (hoff : rdOff74 D k ≤ seg n)
    (hWp : ∀ q ∈ donePieces74 ctx L k, ¬ W (regionBase n (bank74 (j + 1)) + q))
    (hWl : ∀ a, regionBase n (bank74 (j + 1)) + bankTable74 n ≤ a →
      a < regionBase n (bank74 (j + 1)) + rdOff74 D k → ¬ W a) :
    RdDone74 Kof cU ctx L raw j D k m' := by
  intro q hq
  obtain ⟨ok, hh, lst⟩ := h q hq
  have le := rd_off_le (D := D) hq
  have qlt := q.isLt
  have lo : bankTable74 n ≤ rdOff74 D q := Nat.le_add_right _ _
  unfold bankTable74 at lo hWl
  refine ⟨ok, rd_hold F hh (by omega) (hWp q hq), lst.of_same (F.same fun a l u ↦ hWl a
    (by omega) (by unfold pieceCells74 at le; omega))⟩

public theorem rd_done_low {Kof : ℕ → RoundConsts74} {cU : ℕ}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {D : (q : Fin L.count) → PieceRun74 ctx L q} {k : ℕ} {W : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} (h : RdDone74 Kof cU ctx L raw j D k m) (F : FrameOn W m m')
    (cN : L.count ≤ n) (hoff : rdOff74 D k ≤ seg n) (hW : ∀ a, W a → a < 256) :
    RdDone74 Kof cU ctx L raw j D k m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have banks := rd_banks n j
  refine rd_done_frame h F cN (by omega) hoff (fun q _ hw ↦ ?_) (fun a l _ hw ↦ ?_)
  · have := hW _ hw
    omega
  · have := hW _ hw
    omega

public theorem rd_bankRows_frame {m m' : Mem (wordWidth 96 n)} {bank : Region74}
    {ord : Fin n ≃ Fin n} {rows : Fin L.count → Fin n → Set (Fin n)} {W : ℕ → Prop}
    (h : BankRows74 ctx L m bank ord rows) (F : FrameOn W m m')
    (hW : ∀ a, regionBase n bank ≤ a → a < regionBase n bank + seg n → ¬ W a)
    (fits : regionBase n bank + seg n ≤ 2 ^ wordWidth 96 n) (cN : L.count ≤ n) :
    BankRows74 ctx L m' bank ord rows := by
  intro p hp
  obtain ⟨o, row, h1, h2, h3, h4, h5⟩ := h p hp
  have := p.isLt
  have q := low_le_seg n
  have h2' := h2
  unfold bankTable74 at h2'
  exact ⟨o, row, rd_hold F h1 (by omega) (hW _ (by omega) (by omega)), h2, h3,
    h4.of_same (F.same fun a l u ↦ hW a (by omega) (by omega)), h5⟩

public theorem rd_readout_lt {w : ℕ} {m : Mem w} (st : Static74 m ctx L) (npos : 0 < n)
    (j : Fin ctx.rounds) {q : Fin L.count} (hq : q ∈ largePieces74 ctx L) :
    pieceReadout74 ctx L j q < 2 ^ wordWidth 96 n := by
  have hr := (pc_rFits st npos hq j).1
  have rad : (ctx.radius j).toNat + 1 = ctx.E - 4 * ctx.Δ + j + 2 := by
    rw [← bdInsert_radius]
    simp only [Int.toNat_natCast]
  unfold pieceReadout74
  split_ifs <;> omega

public theorem rd_ans_lt {w : ℕ} {m : Mem w} (st : Static74 m ctx L) (npos : 0 < n)
    (j : Fin ctx.rounds) {ans : ℕ} (hans : ans < 2 ^ wordWidth 96 n) (S : Finset (Fin L.count))
    (hS : S ⊆ largePieces74 ctx L) :
    max ans (S.sup (pieceReadout74 ctx L j)) < 2 ^ wordWidth 96 n := by
  have : S.sup (pieceReadout74 ctx L j) < 2 ^ wordWidth 96 n :=
    (Finset.sup_lt_iff (by simp)).mpr fun q hq ↦ rd_readout_lt st npos j (hS hq)
  omega

end loop

section body
variable {n : ℕ}

public theorem rd_ite_zero {w slot : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (cell : Holds m slot 0) (hx : MemSpec x m Q) (fits : slot < 2 ^ w) :
    MemSpec (iteCell slot x y) m fun k m' ↦ ∃ k₀, k = k₀ + 4 ∧ Q k₀ m' :=
  MemSpec.iteCell_zero cell (MemSpec.mono hx fun k _ h ↦ ⟨k, rfl, h⟩) fits

public theorem rd_ite_nonzero {w slot a : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (cell : Holds m slot a) (pos : 0 < a) (fa : a < 2 ^ w) (hy : MemSpec y m Q)
    (fits : slot < 2 ^ w) :
    MemSpec (iteCell slot x y) m fun k m' ↦ ∃ k₀, k = k₀ + 3 ∧ Q k₀ m' :=
  MemSpec.iteCell_nonzero cell (ofNat_word_ne_zero pos fa)
    (MemSpec.mono hy fun k _ h ↦ ⟨k, rfl, h⟩) fits

public theorem rdBody_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgP : ℕ}
    (hP : Round74PieceSpecAt pieceProg Kof cU cgP) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows74 ctx L mv (bank74 j) (viewOrder74 ctx j raw .previousFull)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : RdInv Kof cU cgP ctx L raw j ans mv (r + 1) m a) :
    MemSpec (rdBody pieceProg) m fun k m' ↦
      RdInv Kof cU cgP ctx L raw j ans mv r m' (a + k + 4) := by
  obtain ⟨hr, h179, h178, st, vr, F, D, done, h180, h208, ha⟩ := inv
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
  have stv : regionBase n .staticData = 3 * seg n := rfl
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
  have h176 : Holds m 176 j := rd_hold F v176 (by omega) (by unfold rdWL; omega)
  have hcells : ∀ q ∈ donePieces74 ctx L p0, pieceCells74 (D q) ≤
      (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
    round74Piece_out_cells_le st.valid ctx q _ (done q hq).1.2.2.2.2.2.2
  have notp : p ∉ donePieces74 ctx L p0 := pp ▸ rd_not_mem_done_self p
  obtain ⟨cLo, cHi⟩ := round74Piece_cursor_room cN (donePieces74 ctx L p0) notp
    (fun q ↦ pieceCells74 (D q)) hcells (c := rdOff74 D p0) rfl
  unfold bankTable74 at cLo
  unfold rdBody
  refine MemSpec.bind (rdFlag_spec (by omega) (by omega) (by omega) (by omega) d193 d227 h178
    flag) ?_
  rintro k₁ m₁ ⟨h150, F₁, ck₁⟩
  have st₁ := pc_static st F₁ (fun a h ↦ by omega)
  have vr₁ := type74_viewsReady st.sigma_eq.le vr (F₁.same fun a l u ↦ by omega)
  have FW₁ : FrameOn (rdWL n j) mv m₁ := F.trans (F₁.mono fun a h ↦ by unfold rdWL; omega)
  by_cases hl : p ∈ largePieces74 ctx L
  ·
    have h3 : 3 ≤ L.pieceFlags ctx p := fiff.mpr hl
    rw [ite_eq_left h3] at h150
    have ans' := rd_ans_lt st npos j hans (donePieces74 ctx L p0)
      (fun q hq ↦ (rd_mem_done.mp hq).1)
    have bank₁ : 0 < (j : ℕ) → BankRows74 ctx L m₁ (bank74 j)
        (viewOrder74 ctx j raw .previousFull) (fun p v ↦ clipRow74 ctx L j p .previousFull v) :=
      fun hj ↦ rd_bankRows_frame (vbank hj) FW₁ (fun a l u ↦ by unfold rdWL; omega)
        (by omega) cN
    have g178 : Holds m₁ 178 p := pp ▸ rd_hold F₁ h178 (by omega) (by omega)
    refine MemSpec.bind (rd_ite_nonzero h150 one_pos (by omega)
      (rdLarge_spec hP npos hl st₁ vr₁ bank₁ (by unfold bankTable74; omega) cHi
        (rd_hold F₁ h176 (by omega) (by omega)) g178
        (rd_hold F₁ h180 (by omega) (by omega)) (rd_hold F₁ h208 (by omega) (by omega)) ans')
      (by omega)) ?_
    rintro k₂ m₂ ⟨k₀, rfl, X, ok, hptr, lst, h180₂, h208₂, st₂, vr₂, F₂, ck₂⟩
    have h178₂ : Holds m₂ 178 p0 :=
      rd_hold F₂ (rd_hold F₁ h178 (by omega) (by omega)) (by omega) (by unfold rdLW; omega)
    have h179₂ : Holds m₂ 179 (r + 1) :=
      rd_hold F₂ (rd_hold F₁ h179 (by omega) (by omega)) (by omega) (by unfold rdLW; omega)
    refine MemSpec.mono (rdTail_spec (p := p0) (r := r) (by omega) h178₂ h179₂) ?_
    rintro k₃ m₃ ⟨h178₃, h179₃, F₃, ck₃⟩
    have eqD : ∀ q ∈ donePieces74 ctx L p0, Function.update D p X q = D q := fun q hq ↦
      Function.update_of_ne (fun e ↦ notp (by rw [← e]; exact hq)) X D
    have eX : Function.update D p X p = X := Function.update_self p X D
    have doneEq : donePieces74 ctx L (L.count - r) = insert p (donePieces74 ctx L p0) := by
      rw [e1, ← pp]
      exact rd_done_succ_large hl
    have off1 : rdOff74 (Function.update D p X) (L.count - r) = rdOff74 D p0 + pieceCells74 X := by
      unfold rdOff74
      rw [doneEq, Finset.sum_insert notp, eX, Finset.sum_congr rfl fun q hq ↦ by rw [eqD q hq]]
      omega
    have FW₃ : FrameOn (rdWL n j) mv m₃ := (FW₁.trans (F₂.mono fun a h ↦ by
      unfold rdLW at h; unfold rdWL; omega)).trans (F₃.mono fun a h ↦ by unfold rdWL; omega)
    have st₃ := pc_static st₂ F₃ (fun a h ↦ by omega)
    have vr₃ := type74_viewsReady st.sigma_eq.le vr₂ (F₃.same fun a l u ↦ by omega)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, st₃, vr₃, FW₃, Function.update D p X,
      ?_, ?_, ?_, ?_⟩
    ·
      have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨
          rdLW n j p (rdOff74 D p0) a ∨ a = 178 ∨ a = 179) m m₃ :=
        ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
          (F₃.mono fun a h ↦ Or.inr (Or.inr h))
      have old := rd_done_frame done W13 cN (by omega) (by omega)
        (fun q hq ↦ by
          have := (rd_mem_done.mp hq).2
          have := q.isLt
          unfold rdLW
          omega)
        (fun a l u ↦ by unfold rdLW bankTable74 at *; omega)
      intro q hq
      rw [doneEq, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have offEq : rdOff74 (Function.update D q X) q = rdOff74 D p0 := by
          rw [pp]
          exact rd_off_congr eqD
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
        rw [rd_off_congr sub, eqD q hq]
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
      have gp : rdGlue74 L j p = (if (j : ℕ) = 0 then 185 * (L.piece p).card + 148 else 0) +
          133 * n + 700 := rfl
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
    have offEq : rdOff74 D (L.count - r) = rdOff74 D p0 := by
      unfold rdOff74
      rw [doneEq]
    have FW₃ : FrameOn (rdWL n j) mv m₃ :=
      FW₁.trans (F₃.mono fun a h ↦ by unfold rdWL; omega)
    have st₃ := pc_static st₁ F₃ (fun a h ↦ by omega)
    have vr₃ := type74_viewsReady st.sigma_eq.le vr₁ (F₃.same fun a l u ↦ by omega)
    have W13 : FrameOn (fun a ↦ (a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) ∨ a = 178 ∨ a = 179)
        m m₃ := (F₁.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ Or.inr h)
    refine ⟨by omega, h179₃, by rw [e1]; exact h178₃, st₃, vr₃, FW₃, D, ?_, ?_, ?_, ?_⟩
    · have old := rd_done_low done W13 cN (le_trans (Nat.le_add_right _ _) cHi)
        (fun a h ↦ by rcases h with (h | h | h | h) | h | h <;> omega)
      unfold RdDone74 at old ⊢
      rw [doneEq]
      exact old
    · rw [offEq]
      exact rd_hold W13 h180 (by omega) (by omega)
    · rw [doneEq]
      exact rd_hold W13 h208 (by omega) (by omega)
    · rw [doneEq]
      omega

public theorem rdLoop_spec {pieceProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgP : ℕ}
    (hP : Round74PieceSpecAt pieceProg Kof cU cgP) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {ans : ℕ} {mv : Mem (wordWidth 96 n)} (npos : 0 < n)
    (hans : ans < 2 ^ wordWidth 96 n) (v176 : Holds mv 176 j)
    (vbank : 0 < (j : ℕ) → BankRows74 ctx L mv (bank74 j) (viewOrder74 ctx j raw .previousFull)
      (fun p v ↦ clipRow74 ctx L j p .previousFull v))
    {m : Mem (wordWidth 96 n)} (inv0 : RdInv Kof cU cgP ctx L raw j ans mv L.count m 0) :
    MemSpec (whileCell 179 (rdBody pieceProg)) m fun k m' ↦
      ∃ a', RdInv Kof cU cgP ctx L raw j ans mv 0 m' a' ∧ a' + 3 = 0 + k := by
  have hbig := word_big n
  exact MemSpec.whileCell_acc (RdInv Kof cU cgP ctx L raw j ans mv) (by omega)
    (fun i m' a h ↦ ⟨by have := h.2.2.2.1.valid.count_le; have := h.1; omega, h.2.1⟩)
    (fun i m' a h ↦ rdBody_spec hP npos hans v176 vbank h) inv0

end body

section assemble
variable {n : ℕ}

@[expose] public noncomputable def rdRun74 (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (vc : RoundPathView → ℕ) (oc : RoundConversion → ℕ) (data : RoundConversion → ConversionLegData n)
    (D : (q : Fin L.count) → PieceRun74 ctx L q) : RoundRun74 ctx L j (view74Draw ctx j raw) where
  viewCost := vc
  viewSlots v := (viewSlots74 ctx.σ v).length
  orderCost := oc
  restrictCost step b p := ((D p).conv step).restrictCost b
  legCost step b p := ((D p).conv step).legCost b
  q5Cost i p := ((D p).q i).cost
  q5MergeCost _ _ := 0
  q5OutRuns i p := ∑ s ∈ L.piece p \ L.bd, (((D p).q i).out s).length
  q5Targets i p := ((D p).q i).targets
  unionCost i p v := (D p).uc i v
  boundaryCost p s := (D p).bd s
  startCost p := 185 * (L.piece p).card + 148
  data := data
  idx step b p := ((D p).conv step).idx b
  lblocks step b p := ((D p).conv step).lblocks b
  lmembers step b p := ((D p).conv step).lmembers b
  transfer step b p := ((D p).conv step).transfer b
  rowIn step b p := ((D p).conv step).rowIn b
  rowOf := rowOf74 ctx

public theorem rd_validSlices {Kof : ℕ → RoundConsts74} {cU : ℕ} {T : ℕ → ℕ}
    (hT : (Kof n).T = T) (hcU : (Kof n).cU = cU) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    {vc : RoundPathView → ℕ} {oc : RoundConversion → ℕ}
    {data : RoundConversion → ConversionLegData n} {D : (q : Fin L.count) → PieceRun74 ctx L q}
    (hvc : ∀ v ∈ roundViewList ctx.σ, vc v ≤ viewBound74 (tConsts74 T) n
      (sampledRows74 ctx (view74Draw ctx j raw) v) (viewSlots74 ctx.σ v).length)
    (hoc : ∀ step ∈ roundConversionList ctx.σ, oc step ≤ orderBound74 n ∧
      (data step).source = viewOrder74 ctx j raw step.views.1 ∧
      (data step).shared = sharedOrder74 ctx j raw step ∧
      (data step).target = viewOrder74 ctx j raw step.views.2 ∧
      (data step).Valid ctx.tag (view74Draw ctx j raw) (ctx.rowMatrix j) step)
    (hD : ∀ p ∈ largePieces74 ctx L, PieceOk74 Kof cU ctx L raw j p (D p)) :
    (rdRun74 ctx L j raw vc oc data D).ValidSlices (Kof n) where
  viewSlots_le v _ := viewSlots74_length_le ctx.σ v
  viewCost_le v hv := by
    rw [viewBound74_T, hT]
    exact hvc v hv
  orderCost_le s hs := (hoc s hs).1
  valid s hs := (hoc s hs).2.2.2.2
  rowOf _ := rfl
  conv step hs hne p hp := (hD p hp).1 step hs hne
  convEmpty p hp := (hD p hp).2.1
  q5Cost_le i hi p hp := (RoundRun74.q5_fields (Kof n) (rdRun74 ctx L j raw vc oc data D) i p _ _
    ((D p).q i) ((hD p hp).2.2.1 i hi) rfl rfl rfl rfl).1
  q5Targets_le i hi p hp := (RoundRun74.q5_fields (Kof n) (rdRun74 ctx L j raw vc oc data D) i p _
    _ ((D p).q i) ((hD p hp).2.2.1 i hi) rfl rfl rfl rfl).2.1
  q5MergeCost_le i hi p hp := (RoundRun74.q5_fields (Kof n) (rdRun74 ctx L j raw vc oc data D) i p
    _ _ ((D p).q i) ((hD p hp).2.2.1 i hi) rfl rfl rfl rfl).2.2
  q5OutRuns_le := RoundRun74.q5OutRuns_le_of_typed (rdRun74 ctx L j raw vc oc data D) st.valid
    (fun v ↦ (viewOrder74 ctx j raw v).symm)
    (fun v hv ↦ ((round74_viewFacts ctx j raw).1 v hv).1)
    (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (fun _ _ _ _ ↦ rfl)
    (fun i p s ↦ ((D p).q i).out s)
    (fun i hi p hp s hs ↦ ⟨(((hD p hp).2.2.1 i hi).rows s hs).1,
      (((hD p hp).2.2.1 i hi).rows s hs).2.1⟩)
    (fun i hi p hp s hs ↦ by
      rw [Equiv.symm_symm]
      exact (((hD p hp).2.2.1 i hi).rows s hs).2.2)
    (fun _ _ _ _ ↦ rfl)
  unionCost_le i hi p hp v hv := by
    unfold unionBound74
    rw [hcU]
    exact (hD p hp).2.2.2.1 i hi v hv
  boundaryCost_le p hp s hs := (hD p hp).2.2.2.2.1 s hs
  startCost_le _ _ _ := le_rfl

@[expose] public noncomputable def rdLens74 {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (X : PieceRun74 ctx L p) : ℕ :=
  ∑ v ∈ L.piece p,
    ((convOut74 (X.conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
      true v).length +
    (convOut74 (X.conv (.boundaryToCumulative ctx.σ)) (.boundaryToCumulative ctx.σ)
      true v).length)

public theorem rd_list_sum_finset {α β : Type*} (l : List α) (s : Finset β) (g : α → β → ℕ) :
    (l.map fun x ↦ ∑ p ∈ s, g x p).sum = ∑ p ∈ s, (l.map fun x ↦ g x p).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

public theorem rd_work {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    (vc : RoundPathView → ℕ) (oc : RoundConversion → ℕ)
    (data : RoundConversion → ConversionLegData n) (D : (q : Fin L.count) → PieceRun74 ctx L q)
    (cgP : ℕ) :
    roundWork74 (rdRun74 ctx L j raw vc oc data D) +
        ∑ p ∈ largePieces74 ctx L, cgP * ((ctx.σ + 1) * (n + 1) + rdLens74 (D p)) =
      ((roundViewList ctx.σ).map vc).sum + ((roundConversionList ctx.σ).map oc).sum +
        ∑ p ∈ largePieces74 ctx L, pieceCost74 cgP (D p) +
        (if (j : ℕ) = 0 then ∑ p ∈ largePieces74 ctx L, (185 * (L.piece p).card + 148) else 0) := by
  have e1 : ((roundConversionList ctx.σ).map fun step ↦ oc step +
      ∑ p ∈ largePieces74 ctx L, ((D p).conv step).cost).sum =
      ((roundConversionList ctx.σ).map oc).sum + ∑ p ∈ largePieces74 ctx L,
        ((roundConversionList ctx.σ).map fun step ↦ ((D p).conv step).cost).sum := by
    rw [List.sum_map_add, rd_list_sum_finset]
  have e2 : ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L,
      (((D p).q i).cost + 0 + ∑ v ∈ L.piece p \ L.bd, (D p).uc i v)).sum =
      ∑ p ∈ largePieces74 ctx L, ((List.range ctx.σ).map fun i ↦
        ((D p).q i).cost + ∑ v ∈ L.piece p \ L.bd, (D p).uc i v).sum := by
    rw [rd_list_sum_finset]
    simp only [Nat.add_zero]
  show ((roundViewList ctx.σ).map vc).sum +
      ((roundConversionList ctx.σ).map fun step ↦ oc step +
        ∑ p ∈ largePieces74 ctx L, ((D p).conv step).cost).sum +
      ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L,
        (((D p).q i).cost + 0 + ∑ v ∈ L.piece p \ L.bd, (D p).uc i v)).sum +
      ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd, (D p).bd s +
      (if (j : ℕ) = 0 then ∑ p ∈ largePieces74 ctx L, (185 * (L.piece p).card + 148) else 0) +
      ∑ p ∈ largePieces74 ctx L, cgP * ((ctx.σ + 1) * (n + 1) + rdLens74 (D p)) = _
  rw [e1, e2]
  unfold pieceCost74 rdLens74
  simp only [Finset.sum_add_distrib]
  omega

public theorem rd_glue {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    (vc : RoundPathView → ℕ) (oc : RoundConversion → ℕ)
    (data : RoundConversion → ConversionLegData n) (D : (q : Fin L.count) → PieceRun74 ctx L q)
    (cg : ℕ) :
    roundGlue74 cg (rdRun74 ctx L j raw vc oc data D) =
      cg * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
        ∑ p ∈ largePieces74 ctx L, rdLens74 (D p)) := by
  unfold roundGlue74 rdLens74 legOutSum74
  congr 2
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_add_distrib]
  rfl

public theorem rd_cost_arith {cg cgP cgV σ n large count lens : ℕ}
    (hcg : cgP + cgV + 1000 ≤ cg) (hc : count ≤ n) :
    cgP * ((σ + 1) * (n + 1)) * large + cgP * lens + cgV * (σ + 1) + 16 +
        large * (133 * n + 700) + 80 * count ≤
      cg * ((σ + 1) * (n + 1) * (large + 1) + lens) := by
  obtain ⟨X, hX⟩ : ∃ X, X = (σ + 1) * (n + 1) := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : n + 1 ≤ X := hX ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hX2 : σ + 1 ≤ X := hX ▸ Nat.le_mul_of_pos_right _ (by omega)
  have a1 : cgP * lens ≤ cg * lens := Nat.mul_le_mul_right _ (by omega)
  have a2 : (cgP + 1000) * X * large ≤ cg * X * large :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have a3 : (cgV + 1000) * X ≤ cg * X := Nat.mul_le_mul_right _ (by omega)
  have a4 : cgV * (σ + 1) ≤ cgV * X := Nat.mul_le_mul_left _ hX2
  have a5 : large * (133 * n + 700) ≤ large * (1000 * X) := Nat.mul_le_mul_left _ (by omega)
  have e1 : cg * (X * (large + 1) + lens) = cg * X * large + cg * X + cg * lens := by ring
  have e2 : (cgP + 1000) * X * large = cgP * X * large + large * (1000 * X) := by ring
  have e3 : (cgV + 1000) * X = cgV * X + 1000 * X := by ring
  rw [e1]
  omega

public theorem rd_clip_handoff {ctx : Section74Context n} {L : StaticData74 n} {w : ℕ}
    {m : Mem w} (st : Static74 m ctx L) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L)
    (j : ℕ) {v : Fin n} (hv : v ∈ L.piece p) :
    clipRow74 ctx L (j + 1) p .previousFull v = clipRow74 ctx L j p (.cumulative ctx.σ) v := by
  rw [st.clipRow74_cumulative_eq_pieceRows hp j hv,
    ((st.piece_rows p (rd_mem_large.mp hp).2 (j + 1)) v (Finset.mem_coe.mpr hv)).1]
  unfold clipRow74
  rw [pieceGround74, relevantFinset_coe]

end assemble

section main
variable {n : ℕ}

public theorem round74DriverOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs viewsProg pieceProg : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {cU cgV cgP cg : ℕ}
    (hV : Round74ViewsSpecAt Ready bfs T viewsProg cgV)
    (hP : Round74PieceSpecAt pieceProg Kof cU cgP)
    (hcU : ∀ n, (Kof n).cU = cU) (hcg : cgP + cgV + 1000 ≤ cg) :
    Global74RoundDriverSpecAt Ready bfs T Kof (round74DriverOf viewsProg pieceProg) cg := by
  intro hbfs hT hR n ctx L raw j j' ans m npos hj hj' h176 hans rs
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
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  have banks := rd_banks n j
  unfold round74DriverOf
  refine MemSpec.bind (hV hbfs ctx L raw j ans m npos h176 rs) ?_
  rintro kV mv ⟨rsV, vrV, -, FV, vc, oc, data, hvc, hoc, ckV⟩
  have st := rsV.static
  have cN := st.valid.count_le
  obtain ⟨dN, -, -, -, -⟩ := st.dirs.dir
  have d204 : Holds mv 204 L.count := st.dirs.pieces
  have d193 : Holds mv 193 n := dN
  have v176 : Holds mv 176 j := rd_hold (a := 176) FV h176 (by omega)
    (by unfold ctl74Item ctl74ItemLeft cstackBase; omega)
  refine MemSpec.bind (rdInit_spec (n := n) (c := L.count) (by omega) d193 d204) ?_
  rintro kI mI ⟨i178, i179, i180, FI, ckI⟩
  have FWI : FrameOn (rdWL n j) mv mI := FI.mono fun a h ↦ by unfold rdWL; omega
  have stI := pc_static st FI (fun a h ↦ by omega)
  have vrI := type74_viewsReady st.sigma_eq.le vrV (FI.same fun a l u ↦ by omega)
  have a208 : Holds mI 208 ans := rd_hold (a := 208) FI rsV.answer (by omega) (by omega)
  have inv0 : RdInv Kof cU cgP ctx L raw j ans mv L.count mI 0 := by
    refine ⟨le_rfl, i179, by rw [Nat.sub_self]; exact i178, stI, vrI, FWI,
      fun q ↦ PieceRun74.dummy q, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [Nat.sub_self, rd_done_zero] at hq
      simp at hq
    · rw [Nat.sub_self]
      unfold rdOff74
      rw [rd_done_zero, Finset.sum_empty, Nat.add_zero]
      exact i180
    · rw [Nat.sub_self, rd_done_zero, Finset.sup_empty]
      have e : max ans (⊥ : ℕ) = ans := by simp
      rw [e]
      exact a208
    · simp
  refine MemSpec.mono (rdLoop_spec hP npos hans v176 (fun hjp ↦ rsV.persist hjp) inv0) ?_
  rintro kL mL ⟨a', ⟨-, -, -, stL, -, FL, D, done, -, h208L, ha⟩, ha'⟩
  rw [Nat.sub_zero, rd_done_count] at h208L ha
  have done' : ∀ p ∈ largePieces74 ctx L, PieceOk74 Kof cU ctx L raw j p (D p) ∧
      Holds mL (regionBase n (bank74 (j + 1)) + p) (rdOff74 D p) ∧
      RowList74 mL (regionBase n (bank74 (j + 1)) + rdOff74 D p)
        (L.pieceRows74 p (pieceOutRow74 (D p).conv)) := fun p hp ↦
    done p (by rw [Nat.sub_zero, rd_done_count]; exact hp)
  refine ⟨rdRun74 ctx L j raw vc oc data D,
    rd_validSlices (hT n) (hcU n) stL hvc hoc (fun p hp ↦ (done' p hp).1), ?_, ?_, ?_, ?_⟩
  ·
    have off : ∀ a, (192 ≤ a ∧ a < 208) ∨ (209 ≤ a ∧ a < 256) ∨
        (seg n ≤ a ∧ a < 5 * seg n) → ¬ rdWL n j a := fun a ha h ↦ by
      unfold rdWL at h
      omega
    refine ⟨stL, ?_, ⟨rsV.bits.1, fun x ↦ ?_⟩, h208L, fun _ p hp ↦ ?_⟩
    · have e := bp74Static_eq n
      refine hR ctx mv mL rsV.ready (FL.same fun a l u ↦ off a ?_)
        (FL.same fun a l u ↦ off a ?_) (FL.same fun a l u ↦ off a ?_)
        (FL.same fun a l u ↦ off a ?_) (FL.same fun a l u ↦ off a ?_)
      all_goals (try simp only [low74Dir, dir74Ans, cstackBase, bfsPrivate74] at l u)
      all_goals omega
    · have hb := rsV.bits.1
      have := x.isLt
      rw [FL.read (by omega) (off _ (by omega))]
      exact rsV.bits.2 x
    · obtain ⟨ok, hptr, lst⟩ := done' p hp
      have hcells : ∀ q ∈ donePieces74 ctx L p, pieceCells74 (D q) ≤
          (L.piece q).card + 1 + 3 * ((L.piece q).card * ((n + 1) / 2)) := fun q hq ↦
        round74Piece_out_cells_le stL.valid ctx q _ (done' q (rd_mem_done.mp hq).1).1.2.2.2.2.2.2
      obtain ⟨fit1, fit2⟩ := bankRows74_entry_fit stL.valid cN ctx (donePieces74 ctx L p)
        (rd_not_mem_done_self p) (fun q ↦ pieceCells74 (D q)) hcells (o := rdOff74 D p) rfl
        (pieceOutRow74 (D p).conv) ok.2.2.2.2.2.2
      have bj' : bank74 (j' : ℕ) = bank74 ((j : ℕ) + 1) := by rw [hj']
      rw [bj']
      refine ⟨rdOff74 D p, pieceOutRow74 (D p).conv, hptr, fit1, fit2, lst, fun v hv ↦
        ⟨(ok.2.2.2.2.2.2 v hv).1, (ok.2.2.2.2.2.2 v hv).2, ?_⟩⟩
      rw [round74HandoffOrder ctx raw j j' hj', hj']
      beta_reduce
      rw [rd_clip_handoff stL hp j hv]
      exact ok.2.2.2.2.2.1 v hv
  ·
    show Same 176 178 m mL
    exact (FV.same fun a l u ↦ by unfold ctl74Item ctl74ItemLeft cstackBase; omega).trans
      (FL.same fun a l u ↦ by unfold rdWL; omega)
  ·
    refine (FV.mono fun a h ↦ ?_).trans (FL.mono fun a h ↦ ?_)
    · unfold ctl74Item ctl74ItemLeft ctl74Piece low74Dir dir74Ans cstackBase at *
      omega
    · unfold rdWL at h
      unfold ctl74Piece low74Dir dir74Ans cstackBase
      omega
  ·
    have w := rd_work (raw := raw) (j := j) vc oc data D cgP
    have g := rd_glue (raw := raw) (j := j) vc oc data D cg
    have sg : ∑ p ∈ largePieces74 ctx L, rdGlue74 L (j : ℕ) p =
        (if (j : ℕ) = 0 then ∑ p ∈ largePieces74 ctx L, (185 * (L.piece p).card + 148) else 0) +
          (largePieces74 ctx L).card * (133 * n + 700) := by
      unfold rdGlue74
      by_cases h0 : (j : ℕ) = 0
      · simp only [h0, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        ring
      · simp only [h0, ↓reduceIte, Nat.zero_add, Finset.sum_add_distrib, Finset.sum_const,
          smul_eq_mul]
        ring
    have sl : ∑ p ∈ largePieces74 ctx L, cgP * ((ctx.σ + 1) * (n + 1) + rdLens74 (D p)) =
        cgP * ((ctx.σ + 1) * (n + 1)) * (largePieces74 ctx L).card +
          cgP * ∑ p ∈ largePieces74 ctx L, rdLens74 (D p) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    have ar := rd_cost_arith (cg := cg) (cgP := cgP) (cgV := cgV) (σ := ctx.σ) (n := n)
      (large := (largePieces74 ctx L).card) (count := L.count)
      (lens := ∑ p ∈ largePieces74 ctx L, rdLens74 (D p)) hcg cN
    rw [Finset.sum_add_distrib, sg] at ha
    omega

public theorem round74Driver_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) (T : ℕ → ℕ) :
    Global74RoundDriverSpecAt Ready bfs T (fun n ↦ queryConsts74 T C C1 ε n 1000)
      (round74Driver bfs) 12100 :=
  round74DriverOf_spec round74Views_spec (round74Piece_spec rep Cpos C1pos lin T) (fun _ ↦ rfl)
    (by norm_num)

public theorem round74Driver_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧
      ∀ (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
        (T : ℕ → ℕ),
        Global74RoundDriverSpecAt Ready bfs T (fun n ↦ queryConsts74 T C C1 ε n 1000)
          (round74Driver bfs) 12100 := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun _ _ T ↦ round74Driver_spec rep Cpos.le C1pos lin T⟩

public theorem global74RoundDriverPost_factors
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {Kof : ℕ → RoundConsts74} {cg : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j j' : Fin ctx.rounds} {ans : ℕ}
    {m m' : Mem (wordWidth 96 n)} {k : ℕ}
    (h : global74RoundDriverPost Ready Kof cg ctx L raw j j' ans m k m') :
    ∃ r : RoundRun74 ctx L j (view74Draw ctx j raw), r.ValidSlices (Kof n) ∧
      k ≤ ((roundFactors74 (Kof n) ctx.σ n).conv + (roundFactors74 (Kof n) ctx.σ n).geom +
          cg * convLegFactor (wordWidth 96 n)) *
          (roundLegBudgetSum ctx.tag (view74Draw ctx j raw) (ctx.rowMatrix j) ctx.σ +
            (ctx.σ + 1) * (n + 1)) +
        ((roundFactors74 (Kof n) ctx.σ n).row + (roundFactors74 (Kof n) ctx.σ n).conv * (n + 1)) *
          (Finset.univ.filter fun i ↦ view74Draw ctx j raw i = true).card +
        ((roundFactors74 (Kof n) ctx.σ n).conv + cg * (ctx.σ + 1)) * (n + 1) *
          ((largePieces74 ctx L).card + 1) +
        (roundFactors74 (Kof n) ctx.σ n).conv * layerCountUniv ctx L j := by
  obtain ⟨r, hs, -, -, -, hk⟩ := h
  exact ⟨r, hs, hk.trans (roundTotal74_le_factors_slices hs cg)⟩

end main

#print axioms bfsReady74_ansFrame
#print axioms global74RoundDriverSpec_iff
#print axioms Global74RoundDriverSpecAt.spec
#print axioms rdFlag_spec
#print axioms rdLoad_spec
#print axioms rdInit_spec
#print axioms rdTail_spec
#print axioms rd_named
#print axioms rd_hold
#print axioms rd_frame_keeps
#print axioms rd_frame_keeps_same
#print axioms rd_ordWords
#print axioms rdStart_spec
#print axioms rd_bankBase
#print axioms rd_banks
#print axioms rd_mem_large
#print axioms rd_flag_iff
#print axioms rd_piece_call
#print axioms rd_start_facts
#print axioms rdLarge_spec
#print axioms rd_mem_done
#print axioms rd_done_succ_large
#print axioms rd_done_succ_small
#print axioms rd_not_mem_done_self
#print axioms rd_done_count
#print axioms rd_done_zero
#print axioms rd_off_le
#print axioms rd_off_congr
#print axioms rd_done_frame
#print axioms rd_done_low
#print axioms rd_bankRows_frame
#print axioms rd_readout_lt
#print axioms rd_ans_lt
#print axioms rd_ite_zero
#print axioms rd_ite_nonzero
#print axioms rdBody_spec
#print axioms rdLoop_spec
#print axioms rd_validSlices
#print axioms rd_list_sum_finset
#print axioms rd_work
#print axioms rd_glue
#print axioms rd_cost_arith
#print axioms rd_clip_handoff
#print axioms round74DriverOf_spec
#print axioms round74Driver_spec
#print axioms round74Driver_constants
#print axioms global74RoundDriverPost_factors

end BaselineAudit
