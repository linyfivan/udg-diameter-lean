module

public import BeyondImp033LayoutAudit

namespace BeyondImp033Prev

open BaselineAudit ImproveAudit UDG.Ram BeyondImp033Expect BeyondImp033Layout

variable {n : ℕ}

public theorem prev_row_succ_eq_cumulative_last (ctx : Section74Context n) (j : ℕ) (s : Fin n) :
    roundBallRow ctx.graph ctx.kind (ctx.radius (j + 1)) .previousFull s =
      roundBallRow ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.σ) s := by
  obtain ⟨pos, succ, -, -, -⟩ := ctx.radius_spec
  rw [roundBallRow_allTypes ctx.graph ctx.kind ctx.cover (pos j) s]
  change signedBall ctx.graph (ctx.radius (j + 1) - 1) s = _
  rw [succ j, add_sub_cancel_right]

public theorem prev_row_succ_eq_cumulative_ctxLast (ctx : Section74Context n) (j : ℕ)
    (s : Fin n) :
    roundBallRow ctx.graph ctx.kind (ctx.radius (j + 1)) .previousFull s =
      roundBallRow ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.last) s :=
  prev_row_succ_eq_cumulative_last ctx j s

public theorem prev_bit_succ_eq_cumulative_last (ctx : Section74Context n) (j : ℕ)
    (s x : Fin n) :
    roundBallBit ctx.graph ctx.kind (ctx.radius (j + 1)) .previousFull s x =
      roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.σ) s x := by
  unfold roundBallBit
  rw [prev_row_succ_eq_cumulative_last]

@[expose] public def lastView33 (ctx : Section74Context n) : View33 ctx.σ :=
  .cumulative ⟨ctx.σ - 1, Nat.sub_lt ctx.sigmaPos Nat.one_pos⟩

public theorem pair33_initial_succ_eq_last (ctx : Section74Context n) (j : ℕ) :
    pair33 ctx (j + 1) .initial = pair33 ctx j (lastView33 ctx) := by
  funext s x
  have e : ctx.σ - 1 + 1 = ctx.σ := Nat.sub_add_cancel ctx.sigmaPos
  simp only [pair33, lastView33, e, prev_bit_succ_eq_cumulative_last]

public theorem symbol33_initial_succ_eq_last (ctx : Section74Context n) (j : ℕ) :
    symbol33 ctx (j + 1) .initial = symbol33 ctx j (lastView33 ctx) := by
  funext s x
  simp only [symbol33, pair33_initial_succ_eq_last]

public theorem orderList33_initial_succ_eq_last (ctx : Section74Context n) (j : ℕ) {K : ℕ}
    (u : Fin K → Fin n) :
    orderList33 ctx (j + 1) .initial u = orderList33 ctx j (lastView33 ctx) u := by
  simp only [orderList33, symbol33_initial_succ_eq_last]

public theorem order33_initial_succ_eq_last (ctx : Section74Context n) (j : ℕ) {K : ℕ}
    (u : Fin K → Fin n) :
    order33 ctx (j + 1) .initial u = order33 ctx j (lastView33 ctx) u := by
  simp only [order33, symbol33_initial_succ_eq_last]

@[expose] public noncomputable def prevOrder33 (ctx : Section74Context n) {K : ℕ}
    (u : Fin K → Fin n) (j : ℕ) : Fin n ≃ Fin n :=
  order33 ctx j .initial u

public theorem prevOrder33_succ (ctx : Section74Context n) {K : ℕ} (u : Fin K → Fin n)
    (j : ℕ) : prevOrder33 ctx u (j + 1) = order33 ctx j (lastView33 ctx) u :=
  order33_initial_succ_eq_last ctx j u

public theorem prev33Handoff_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {K : ℕ} (u : Fin K → Fin n) (j : ℕ)
    (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ow : OrderWords31 m (lay31OrdSlot n 72) (order33 ctx j (lastView33 ctx) u)) :
    MemSpec dr31Handoff m fun k m' ↦
      OrderWords31 m' (lay31OrdSlot n 0) (prevOrder33 ctx u (j + 1)) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨ (lay31Ord n ≤ a ∧ a < lay31Ord n + (n + n))) m m' ∧
      k ≤ 72 * n + 200 := by
  rw [prevOrder33_succ]
  exact dr31Handoff_spec st dx ow

public theorem prev33Handoff_spec_layout {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {K : ℕ} (u : Fin K → Fin n) (j : ℕ)
    (hσ : ctx.σ = 36) (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ow : OrderWords31 m (lay33Ord n (.cum ctx.σ)) (order33 ctx j (lastView33 ctx) u)) :
    MemSpec dr31Handoff m fun k m' ↦
      OrderWords31 m' (lay33Ord n .prev) (prevOrder33 ctx u (j + 1)) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨ (lay31Ord n ≤ a ∧ a < lay31Ord n + (n + n))) m m' ∧
      k ≤ 72 * n + 200 := by
  rw [hσ] at ow
  exact prev33Handoff_spec u j st dx ow

end BeyondImp033Prev

#print axioms BeyondImp033Prev.prev_row_succ_eq_cumulative_last
#print axioms BeyondImp033Prev.prev_row_succ_eq_cumulative_ctxLast
#print axioms BeyondImp033Prev.prev_bit_succ_eq_cumulative_last
#print axioms BeyondImp033Prev.pair33_initial_succ_eq_last
#print axioms BeyondImp033Prev.symbol33_initial_succ_eq_last
#print axioms BeyondImp033Prev.orderList33_initial_succ_eq_last
#print axioms BeyondImp033Prev.order33_initial_succ_eq_last
#print axioms BeyondImp033Prev.prevOrder33_succ
#print axioms BeyondImp033Prev.prev33Handoff_spec
#print axioms BeyondImp033Prev.prev33Handoff_spec_layout
