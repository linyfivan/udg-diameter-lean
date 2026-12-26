module

public import BeyondImp033BridgeAudit
public import BeyondImp033PrevAudit
public import BeyondImp033RepAudit
public import BeyondImp033OrdAudit
public import BeyondImp033Q5Audit

set_option linter.unusedSectionVars false

namespace BeyondImp033Spec

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge

section Orders

variable {n : ℕ}

@[expose] public noncomputable def ordS33 (ctx : Section74Context n) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) : Fin n ≃ Fin n :=
  order33 ctx j (.search t) u

@[expose] public noncomputable def ordC33 (ctx : Section74Context n) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) : Fin n ≃ Fin n :=
  order33 ctx j (.cumulative t) u

@[expose] public noncomputable def ordH33 (ctx : Section74Context n) (u : Draws33 ctx) (j : ℕ)
    (t : Fin ctx.σ) : Fin n ≃ Fin n :=
  order33 ctx j (.auxiliary t) u

@[expose] public def OrdersReady33 (ctx : Section74Context n) (u : Draws33 ctx) (j : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  OrderWords31 m (lay33Ord n .prev) (prevOrder33 ctx u j) ∧
    ∀ t : Fin ctx.σ,
      OrderWords31 m (lay33Ord n (.search ((t : ℕ) + 1))) (ordS33 ctx u j t) ∧
      OrderWords31 m (lay33Ord n (.cum ((t : ℕ) + 1))) (ordC33 ctx u j t) ∧
      (0 < (t : ℕ) → OrderWords31 m (lay33Ord n (.hub ((t : ℕ) + 1))) (ordH33 ctx u j t))

public theorem lay33Ord_prev (n : ℕ) : lay33Ord n .prev = lay31Prev n := rfl

public theorem ordC33_last (ctx : Section74Context n) (u : Draws33 ctx) (j : ℕ) :
    ordC33 ctx u j (lastType ctx) = order33 ctx j (lastView33 ctx) u := rfl

public theorem prevOrder33_succ_ordC33 (ctx : Section74Context n) (u : Draws33 ctx) (j : ℕ) :
    prevOrder33 ctx u (j + 1) = ordC33 ctx u j (lastType ctx) :=
  prevOrder33_succ ctx u j

end Orders

section Keep

variable {n : ℕ}

@[expose] public def lay33KW (n : ℕ) : ℕ := lay33Route n + n

@[expose] public def lay33BW (n : ℕ) : ℕ := lay33Route n + 2 * n

public theorem selW33_region (n : ℕ) :
    lay33Route n + n ≤ lay33KW n ∧ lay33KW n + n ≤ lay33BW n ∧ segBase n 28 ≤ lay33KW n ∧
      lay33BW n + n ≤ segBase n 29 := by
  have F := lay33_facts n
  unfold lay33KW lay33BW
  omega

@[expose] public def SelW33 (ctx : Section74Context n) (L : StaticData74 n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ i : Fin n, Holds m (lay33KW n + i) (ctx.kind (L.member i) + 1)) ∧
    ∀ i : Fin n, Holds m (lay33BW n + i) (if L.member i ∈ L.bd then 1 else 0)

public structure Keep33 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (m : Mem (wordWidth 96 n)) : Prop where
  static : Static74 m ctx L
  dir : Dir31Extra m n
  orders : OrdersReady33 ctx u j m
  reps : RepReady33 ctx raw j m
  posClean : CleanWords (lay31Pos n) n n m
  sel : SelW33 ctx L m

public theorem Keep33.keep31 {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (h : Keep33 ctx L raw u j m) :
    Static74 m ctx L ∧ Dir31Extra m n ∧ RepReady31 ctx raw j m ∧ CleanWords (lay31Pos n) n n m :=
  ⟨h.static, h.dir, h.reps.toRepReady31, h.posClean⟩

end Keep

section State

variable {n : ℕ}

public structure RoundState33 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  static : Static74 m ctx L
  ready : Ready n ctx m
  bits : View74TableBits ctx raw m
  dir : Dir31Extra m n
  draws : DrawsAt33 ctx u m
  posClean : CleanWords (lay31Pos n) n n m
  answer : Holds m dir74Ans ans
  prev : 0 < (j : ℕ) → OrderWords31 m (lay33Ord n .prev) (prevOrder33 ctx u j)
  persist : 0 < (j : ℕ) → BankRows74 ctx L m (bank74 j) (prevOrder33 ctx u j)
    (fun p v ↦ clipRow74 ctx L j p .previousFull v)

public theorem roundState33_iff_core
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)) :
    RoundState33 Ready ctx L raw u j ans m ↔
      RoundCore31 Ready ctx L raw (prevOrder33 ctx u j) j ans m ∧
        Dir31Extra m n ∧ DrawsAt33 ctx u m ∧ CleanWords (lay31Pos n) n n m ∧
        (0 < (j : ℕ) → OrderWords31 m (lay33Ord n .prev) (prevOrder33 ctx u j)) :=
  ⟨fun h ↦ ⟨⟨h.static, h.ready, h.bits, h.answer, h.persist⟩, h.dir, h.draws, h.posClean, h.prev⟩,
    fun h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2.1, h.2.2.1, h.2.2.2.1, h.1.2.2.2.1, h.2.2.2.2,
      h.1.2.2.2.2⟩⟩

public theorem keep33_of_views
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (h : RoundState33 Ready ctx L raw u j ans m) (ho : OrdersReady33 ctx u j m)
    (hr : RepReady33 ctx raw j m) (hs : SelW33 ctx L m) : Keep33 ctx L raw u j m :=
  ⟨h.static, h.dir, ho, hr, h.posClean, hs⟩

end State

section Costs

variable {n : ℕ}

public structure Type33Run (n : ℕ) where
  o3 : Fin n → List (ℕ × ℕ)
  q : Q5Run74 n
  oX : Fin n → List (ℕ × ℕ)
  oY : Fin n → List (ℕ × ℕ)
  oHA : Fin n → List (ℕ × ℕ)
  oHB : Fin n → List (ℕ × ℕ)
  unionCost : Fin n → ℕ
  oU : Fin n → List (ℕ × ℕ)
  oHU : Fin n → List (ℕ × ℕ)
  cum : Fin n → List (ℕ × ℕ)

public structure Type33Run.Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type33Run n) :
    Prop where
  o3 : ∀ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, RunsOk31 (ordS33 ctx u j t)
    (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (r.o3 v)
  o3_off : ∀ v ∈ L.piece p, v ∉ typedMembers33 ctx L ((t : ℕ) + 1) p → r.o3 v = []
  q5 : r.q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
    ((t : ℕ) + 1) p (∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length)
  oX : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (r.oX v)
  oY : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (r.oY v)
  oHA : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordH33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (r.oHA v)
  oHB : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordH33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (r.oHB v)
  route_off : 0 < (t : ℕ) → ∀ v ∈ L.piece p,
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .x → r.oX v = []) ∧
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .y → r.oY v = []) ∧
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → r.oHA v = [] ∧ r.oHB v = [] ∧ r.oHU v = [])
  union_le : 0 < (t : ℕ) → ∀ v ∈ L.piece p \ L.bd,
    r.unionCost v ≤ K.cU * ((r.oHA v).length + (r.oHB v).length + 1)
  oU : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordH33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.oU v)
  oHU : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.oHU v)
  cum : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.cum v)
  cum_bd : ∀ v ∈ L.piece p ∩ L.bd, r.cum v = []

@[expose] public noncomputable def type33Calls (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ)
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) : ℕ :=
  c .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j)
      (ordS33 ctx u j t) +
    if 0 < (t : ℕ) then
      c (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
          (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) +
        c (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y)
          (ordS33 ctx u j t) (ordC33 ctx u j t) +
        c (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
          (ordC33 ctx u j (prevType31 t)) (ordH33 ctx u j t) +
        c (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
          (ordS33 ctx u j t) (ordH33 ctx u j t) +
        c (.cumulative ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
          (ordH33 ctx u j t) (ordC33 ctx u j t)
    else
      c (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) (ordS33 ctx u j t) (ordC33 ctx u j t)

@[expose] public noncomputable def piece33Calls (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) : ℕ :=
  ∑ t : Fin ctx.σ, type33Calls ctx L u j p t c +
    c .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx))

@[expose] public def type33CallCount (t : ℕ) : ℕ := if 0 < t then 6 else 2

@[expose] public def piece33CallCount (σ : ℕ) : ℕ := ∑ t : Fin σ, type33CallCount t + 1

@[expose] public noncomputable def type33Cost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type33Run n) :
    ℕ :=
  type33Calls ctx L u j p t (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta) +
    r.q.cost + (if 0 < (t : ℕ) then ∑ v ∈ L.piece p \ L.bd, r.unionCost v else 0) +
    cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length

@[expose] public noncomputable def piece33LegCost (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) : ℕ :=
  piece33Calls ctx L u j p fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta

@[expose] public noncomputable def piece33Runs (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) : ℕ :=
  piece33Calls ctx L u j p fun f I so ta ↦
    ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v

@[expose] public def views33OrderCount (σ j : ℕ) : ℕ := 2 * σ + (σ - 1) + if j = 0 then 1 else 0

@[expose] public noncomputable def views33Charge (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) +
    ∑ f ∈ roundFams31 ctx, repCharge31 T cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f) +
    repCharge31 T cg n (famZ31 ctx raw j (.cumulative ctx.σ))
      (repQ31 ctx raw j (.cumulative ctx.σ)) +
    cg * (n + 1) + cg * (ctx.σ + 1)

@[expose] public noncomputable def round33Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) : ℕ :=
  ∑ P ∈ largePieces74 ctx L,
      piece33Calls ctx L u j P (fun f I so ta ↦ conv33Charge cg ctx L raw j P f I so ta) +
    cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
      bdUpdates31 ctx L j) +
    (K.Qg + K.Ag + K.cU) * ∑ P ∈ largePieces74 ctx L, piece33LegCost ctx L raw u j P +
    geoFix31 K ctx L + views33Charge K.T cg ctx raw j

@[expose] public noncomputable def round33Det (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
    bdUpdates31 ctx L j + (largePieces74 ctx L).card * (piece33CallCount ctx.σ * (n + 1))) +
    geoFix31 K ctx L

@[expose] public def round33Coef (K : RoundConsts74) (cg n : ℕ) : ℕ :=
  cg * (lg31 n + 1) + (K.Qg + K.Ag + K.cU)

public theorem type33Calls_conv33Charge (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) :
    type33Calls ctx L u j p t (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta) =
      cg * (lg31 n + 1) *
        (type33Calls ctx L u j p t (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) +
          type33CallCount t * (n + 1)) := by
  unfold type33Calls conv33Charge type33CallCount
  split_ifs <;> ring

public theorem piece33Calls_conv33Charge (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) :
    piece33Calls ctx L u j p (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta) =
      cg * (lg31 n + 1) * (piece33LegCost ctx L raw u j p + piece33CallCount ctx.σ * (n + 1)) := by
  unfold piece33Calls piece33LegCost piece33Calls piece33CallCount
  simp only [type33Calls_conv33Charge, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold conv33Charge
  ring

public theorem round33Charge_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round33Charge K cg ctx L raw u j =
      round33Det K cg ctx L j +
        round33Coef K cg n * ∑ P ∈ largePieces74 ctx L, piece33LegCost ctx L raw u j P +
        views33Charge K.T cg ctx raw j := by
  unfold round33Charge round33Det round33Coef
  simp only [piece33Calls_conv33Charge, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul]
  ring

end Costs

section Specs

@[expose] public def Round33ViewsSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j → RoundState33 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState33 Ready ctx L raw u j ans m' ∧ OrdersReady33 ctx u j m' ∧
      RepReady33 ctx raw j m' ∧ SelW33 ctx L m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ views33Charge T cg ctx raw j

@[expose] public def Round33TypeSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ largePieces74 ctx L → Keep33 ctx L raw u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 ctx u j (prevType31 t))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    MemSpec prog m fun k m' ↦ ∃ r : Type33Run n,
      r.Ok (Kof n) ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      RowList74 m' Sb (L.pieceRows74 p prow) ∧ Keep33 ctx L raw u j m' ∧
      FrameOn (type33Writes n) m m' ∧
      k ≤ type33Cost cg ctx L raw u j p t r + cg * (n + 1)

@[expose] public def Round33PieceSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ largePieces74 ctx L → Keep33 ctx L raw u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    MemSpec prog m fun k m' ↦ ∃ (tr : Fin ctx.σ → Type33Run n) (o13 : Fin n → List (ℕ × ℕ))
      (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)),
      (∀ t, (tr t).Ok (Kof n) ctx L u j p t) ∧
      (∀ s ∈ L.piece p ∩ L.bd,
        RunsOk31 (ordC33 ctx u j (lastType ctx))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) ∧
      (∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
        76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (o13 s).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 510) ∧
      (∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v) ∧
      (∀ v ∈ L.piece p,
        RunsOk31 (ordC33 ctx u j (lastType ctx))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + (p : ℕ)) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p next) ∧
      Holds m' ctl74NextCur (c + rowListCells (L.pieceRows74 p next)) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Keep33 ctx L raw u j m' ∧ FrameOn (piece33Writes n j p c) m m' ∧
      k ≤ ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (tr t) +
        conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)

@[expose] public def Round33DriverSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 → Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState33 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState33 Ready ctx L raw u j' (max ans (roundReadout74 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧ FrameOn (round31Writes n) m m' ∧
      k ≤ round33Charge (Kof n) cg ctx L raw u j

@[expose] public def Rounds33LoopSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState33 Ready ctx L raw u j0 ans0 m →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter74 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (loop31Writes n) m m' ∧
      k ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          round33Charge (Kof n) cg ctx L raw u j else 0) + cg * (ctx.activeRounds + 1)

end Specs

end BeyondImp033Spec

#print axioms BeyondImp033Spec.lay33Ord_prev
#print axioms BeyondImp033Spec.ordC33_last
#print axioms BeyondImp033Spec.prevOrder33_succ_ordC33
#print axioms BeyondImp033Spec.selW33_region
#print axioms BeyondImp033Spec.Keep33.keep31
#print axioms BeyondImp033Spec.roundState33_iff_core
#print axioms BeyondImp033Spec.keep33_of_views
#print axioms BeyondImp033Spec.type33Calls_conv33Charge
#print axioms BeyondImp033Spec.piece33Calls_conv33Charge
#print axioms BeyondImp033Spec.round33Charge_eq
