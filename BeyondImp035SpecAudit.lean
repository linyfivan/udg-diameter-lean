module

public import BeyondImp033SpecAudit
public import BeyondImp035RoundSpecAudit
public import BeyondImp035DriverRdAudit

set_option linter.unusedSectionVars false

namespace BeyondImp035Spec

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout
  BeyondImp033Route BeyondImp033Conv BeyondImp033Q5 BeyondImp033Rep BeyondImp033Ord
  BeyondImp033Prev BeyondImp033Bridge BeyondImp033Spec BeyondImp035Partition
  BeyondImp035RoundSpec BeyondImp035DriverRd

section Charge0

variable {n : ℕ}

@[expose] public noncomputable def bdUpdates35 (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) : ℕ :=
  ∑ P ∈ selected35 ctx L, ∑ s ∈ L.piece P ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s univ).card

@[expose] public noncomputable def geoFix35 (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) : ℕ :=
  ctx.σ * ∑ P ∈ selected35 ctx L, ((25 * K.Qg + 7000 + K.cU) * (L.piece P).card +
    L.pieceGrpCount P * K.Kg + K.c5)

end Charge0

section State

variable {n : ℕ}

public structure RoundState35 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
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
  persist : 0 < (j : ℕ) → BankRows35 ctx L m (bank74 j) (prevOrder33 ctx u j)
    (fun p v ↦ clipRow74 ctx L j p .previousFull v)

public theorem RoundState35.toOld
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (h : RoundState35 Ready ctx L raw u j ans m) : RoundState33 Ready ctx L raw u j ans m :=
  ⟨h.static, h.ready, h.bits, h.dir, h.draws, h.posClean, h.answer, h.prev,
    fun hj ↦ bankRows35_mono_old (h.persist hj)⟩

public theorem roundState35_iff_old
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)) :
    RoundState35 Ready ctx L raw u j ans m ↔
      RoundState33 Ready ctx L raw u j ans m ∧
        (0 < (j : ℕ) → BankRows35 ctx L m (bank74 j) (prevOrder33 ctx u j)
          (fun p v ↦ clipRow74 ctx L j p .previousFull v)) :=
  ⟨fun h ↦ ⟨h.toOld, h.persist⟩, fun ⟨h, hp⟩ ↦
    ⟨h.static, h.ready, h.bits, h.dir, h.draws, h.posClean, h.answer, h.prev, hp⟩⟩

public theorem keep35_of_views
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (h : RoundState35 Ready ctx L raw u j ans m) (ho : OrdersReady33 ctx u j m)
    (hr : RepReady33 ctx raw j m) (hs : SelW33 ctx L m) : Keep33 ctx L raw u j m :=
  ⟨h.static, h.dir, ho, hr, h.posClean, hs⟩

end State

section Costs

variable {n : ℕ}

@[expose] public noncomputable def round35Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) : ℕ :=
  ∑ P ∈ selected35 ctx L,
      piece33Calls ctx L u j P (fun f I so ta ↦ conv33Charge cg ctx L raw j P f I so ta) +
    cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      bdUpdates35 ctx L j) +
    (K.Qg + K.Ag + K.cU) * ∑ P ∈ selected35 ctx L, piece33LegCost ctx L raw u j P +
    geoFix35 K ctx L + views33Charge K.T cg ctx raw j

@[expose] public noncomputable def round35Det (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
    bdUpdates35 ctx L j + (selected35 ctx L).card * (piece33CallCount ctx.σ * (n + 1))) +
    geoFix35 K ctx L

public theorem round35Charge_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round35Charge K cg ctx L raw u j =
      round35Det K cg ctx L j +
        round33Coef K cg n * ∑ P ∈ selected35 ctx L, piece33LegCost ctx L raw u j P +
        views33Charge K.T cg ctx raw j := by
  unfold round35Charge round35Det round33Coef
  simp only [piece33Calls_conv33Charge, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul]
  ring

end Costs

section Specs

@[expose] public def Round35ViewsSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j → RoundState35 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState35 Ready ctx L raw u j ans m' ∧ OrdersReady33 ctx u j m' ∧
      RepReady33 ctx raw j m' ∧ SelW33 ctx L m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ views33Charge T cg ctx raw j

@[expose] public def Round35TypeSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 ctx L → Keep33 ctx L raw u j m →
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

@[expose] public def Round35PieceSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 ctx L → Keep33 ctx L raw u j m →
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

@[expose] public def Round35DriverSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j j' : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → ctx.Δ ≤ n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    Holds m ctl74Round j →
    ans < 2 ^ wordWidth 96 n → RoundState35 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState35 Ready ctx L raw u j' (max ans (roundReadout35 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧ FrameOn (round31Writes n) m m' ∧
      k ≤ round35Charge (Kof n) cg ctx L raw u j

@[expose] public def Rounds35LoopSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
    RoundState35 Ready ctx L raw u j0 ans0 m →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (loop31Writes n) m m' ∧
      k ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          round35Charge (Kof n) cg ctx L raw u j else 0) + cg * (ctx.activeRounds + 1)

end Specs

section Bridges

variable {n : ℕ}

public theorem views31Writes_off_bank (n j : ℕ) (a : ℕ)
    (h1 : regionBase n (bank74 j) ≤ a) (h2 : a < regionBase n (bank74 j) + seg n) :
    ¬ views31Writes n a := by
  have low := low_le_seg n
  have vv : regionBase n .views = 8 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have banks := rd_banks n j
  unfold views31Writes ctl74Item ctl74ItemLeft cstackBase
  omega

public theorem round35ViewsSpec_of_33
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} {prog : Stmt} {cg : ℕ} (h : Round33ViewsSpec Ready bfs T prog cg) :
    Round35ViewsSpec Ready bfs T prog cg := by
  intro hbfs n ctx L raw u j ans m npos h176 rs
  refine (h hbfs ctx L raw u j ans m npos h176 rs.toOld).mono ?_
  rintro k m' ⟨rs', ho, hr, hs, F, hk⟩
  refine ⟨(roundState35_iff_old ctx L raw u j ans m').mpr ⟨rs', fun hj ↦ ?_⟩, ho, hr, hs, F, hk⟩
  have fit := segments_fit n
  have banks := rd_banks n j
  exact rd_bankRows_frame35 (rs.persist hj) F (views31Writes_off_bank n j)
    (by omega) rs.static.valid.count_le

public theorem round35DriverSpecAt_delta {ctx : Section74Context n} (h : ctx.Δ ^ 2 ≤ n) :
    ctx.Δ ≤ n :=
  delta_le_of_sq_le h

end Bridges

end BeyondImp035Spec

#print axioms BeyondImp035Spec.RoundState35.toOld
#print axioms BeyondImp035Spec.roundState35_iff_old
#print axioms BeyondImp035Spec.keep35_of_views
#print axioms BeyondImp035Spec.round35Charge_eq
#print axioms BeyondImp035Spec.views31Writes_off_bank
#print axioms BeyondImp035Spec.round35ViewsSpec_of_33
#print axioms BeyondImp035Spec.round35DriverSpecAt_delta
