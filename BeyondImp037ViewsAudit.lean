module

public import BeyondImp033ViewsAudit
public import BeyondImp036DriverAudit
public import BeyondImp037LedgerAudit

set_option linter.unusedSectionVars false

namespace BeyondImp037Views

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Expect
  BeyondImp033Ord BeyondImp033Rep BeyondImp033Spec BeyondImp033Selw BeyondImp033Prev
  BeyondImp033Views BeyondImp036Driver BeyondImp036Piece BeyondImp037Ledger BeyondImp035Spec
  BeyondImp035DriverRd

section Prog

variable {n : ℕ}

@[expose] public def round37Views (bfs : Stmt) : Stmt :=
  .seq (vw33Init bfs) (.seq (vw33Orders bfs 36) selw33Fill)

public theorem round33Views_eq_insert (bfs : Stmt) :
    round33Views bfs = .seq (vw33Init bfs) (.seq (vw33Orders bfs 36)
      (.seq (vw33RepPhase bfs) selw33Fill)) ∧
    round37Views bfs = .seq (vw33Init bfs) (.seq (vw33Orders bfs 36) selw33Fill) :=
  ⟨rfl, rfl⟩

public structure Keep37 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (m : Mem (wordWidth 96 n)) : Prop where
  static : Static74 m ctx L
  dir : Dir31Extra m n
  orders : OrdersReady33 ctx u j m
  posClean : CleanWords (lay31Pos n) n n m
  sel : SelW33 ctx L m

public theorem keep37_of_keep33 {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (h : Keep33 ctx L raw u j m) :
    Keep37 ctx L u j m :=
  ⟨h.static, h.dir, h.orders, h.posClean, h.sel⟩

public theorem keep37_of_views
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (h : RoundState33 Ready ctx L raw u j ans m) (ho : OrdersReady33 ctx u j m)
    (hs : SelW33 ctx L m) : Keep37 ctx L u j m :=
  ⟨h.static, h.dir, ho, h.posClean, hs⟩

end Prog

section Facts

variable {n : ℕ}

@[expose] public def views37Writes (n a : ℕ) : Prop :=
  build33Writes n 0 a ∨ vw33LoopW n a ∨ selw33Writes n a

public theorem views37Writes_facts {n a : ℕ} (h : views37Writes n a) :
    views31Writes n a ∧ ¬ (segBase n 27 ≤ a ∧ a < segBase n 28) ∧
      ¬ (segBase n 30 ≤ a ∧ a < segBase n 32) := by
  have F := lay33_facts n
  obtain ⟨eKW, eBW, tBW, hseg, -⟩ := selw33_addr n
  have o0 : lay31OrdSlot n 0 = 29 * seg n := by unfold lay31OrdSlot lay31Ord segBase; ring
  have o37 : lay31OrdSlot n 37 = 29 * seg n + 37 * (2 * n) := by
    unfold lay31OrdSlot lay31Ord segBase; ring
  have o181 : lay31OrdSlot n 181 = 29 * seg n + 362 * n := by
    unfold lay31OrdSlot lay31Ord segBase; ring
  refine ⟨?_, ?_, ?_⟩
  · rcases h with h | h | h
    · exact (vw33V12_facts n a).1 h
    · exact (vw33V12_facts n a).2.1 h
    · exact (selw33W_facts h).2.2.2.2
  all_goals
    rcases h with h | h | h
    · unfold build33Writes at h; omega
    · unfold vw33LoopW at h; omega
    · unfold selw33Writes at h; omega

public theorem ready37_sel {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {m m' : Mem (wordWidth 96 n)} (r : Ready n ctx m) (F : FrameOn (selw33Writes n) m m') :
    Ready n ctx m' := by
  obtain ⟨eKW, eBW, tBW, hseg, -⟩ := selw33_addr n
  exact ready36_low hbfs r F fun a h ↦ by unfold selw33Writes at h; omega

@[expose] public def views37Steps (T : ℕ → ℕ) (ctx : Section74Context n) (j : ℕ) : ℕ :=
  views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + 300) + 92 * (n + 1) + 5

public theorem views37Steps_le_det (T : ℕ → ℕ) {cg : ℕ} (hcg : 300 ≤ cg)
    (ctx : Section74Context n) (j : ℕ) : views37Steps T ctx j ≤ views37Det T cg ctx j := by
  unfold views37Steps views37Det
  have a1 : views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + 300) ≤
      views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) :=
    Nat.mul_le_mul_left _ (by omega)
  have a2 : 92 * (n + 1) ≤ cg * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have a3 : cg ≤ cg * (ctx.σ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.add_le_add (Nat.add_le_add a1 a2) (le_trans (by omega : 5 ≤ cg) a3)

public theorem views37Det_le_charge (T : ℕ → ℕ) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) : views37Det T cg ctx j ≤ views37Charge T cg ctx L j := by
  unfold views37Charge
  omega

public theorem sparseCache37_le_views (T : ℕ → ℕ) {cg : ℕ} (hcg : 175 ≤ cg)
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (j : ℕ) :
    sparseCache36Cost T ctx ≤ views37Det T cg ctx j := by
  have hc : 3 * ctx.σ - 1 ≤ views33OrderCount ctx.σ j := by
    unfold views33OrderCount; omega
  have ho : 4 * ctx.Δ ^ 2 ≤ ordCost33 T n (ctx.Δ ^ 2) := by
    unfold ordCost33
    nlinarith [Nat.zero_le (ordBodyCost33 T n)]
  have h1 : 65 * (ordCost33 T n (ctx.Δ ^ 2) + cg) ≤
      views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) ≤
      views37Det T cg ctx j := by
    unfold views37Det; omega
  unfold sparseCache36Cost
  omega

end Facts

section Main

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem round37Views_spec_steps
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jc : Holds m ctl74Round j) (rs : RoundState33 Ready ctx L raw u j ans m) :
    MemSpec (round37Views bfs) m fun k m' ↦
      RoundState33 Ready ctx L raw u j ans m' ∧ OrdersReady33 ctx u j m' ∧ SelW33 ctx L m' ∧
      FrameOn (views37Writes n) m m' ∧ k ≤ views37Steps T ctx j := by
  have hσ := rs.static.sigma_eq
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  unfold round37Views

  refine MemSpec.bind (vw33Init_spec hbfs hn rs jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, wI, f₁, cost₁⟩

  refine MemSpec.bind (vw33Orders_spec hbfs hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, -, ws, f₂, cost₂⟩

  refine MemSpec.mono (selw33Fill_spec rs₂.static rs₂.dir) ?_
  rintro k₄ m₄ ⟨sel, st₄, -, f₄, cost₄⟩
  have ready₄ := ready37_sel hbfs rs₂.ready f₄
  have rs₄ := vw33_state_frame rs₂ st₄ ready₄ f₄ fun a h ↦ by
    have := (selw33W_facts h).2.1; omega

  have keep : ∀ {s : ℕ} {ord : Fin n ≃ Fin n}, s ≤ 180 →
      OrderWords31 m₂ (lay31OrdSlot n s) ord → OrderWords31 m₄ (lay31OrdSlot n s) ord :=
    fun hs h ↦ ow33_keep_r29 hs h f₄ fun a h1 h2 h ↦ (selw33W_facts h).2.2.1 ⟨h1, h2⟩
  refine ⟨rs₄, ⟨?_, fun t ↦ ?_⟩, sel, ?_, ?_⟩
  · by_cases hj0 : (j : ℕ) = 0
    · have w₂ : OrderWords31 m₂ (lay31OrdSlot n 0) (prevOrder33 ctx u j) :=
        orderWords31_of_frame (by norm_num) (wI hj0) f₂ fun a h1 h2 h ↦
          (vw33V12_facts n a).2.2 h ⟨h1, h2⟩
      show OrderWords31 m₄ (lay31OrdSlot n 0) _
      exact keep (by norm_num) w₂
    · exact rs₄.prev (Nat.pos_of_ne_zero hj0)
  · obtain ⟨a1, a2, a3⟩ := ws t.val t.isLt (by omega)
    have ht := t.isLt
    exact ⟨keep (by simp only [ord33Slot]; omega) a1, keep (by simp only [ord33Slot]; omega) a2,
      fun h ↦ keep (by simp only [ord33Slot]; omega) (a3 h)⟩
  · exact ((f₁.mono fun a h ↦ Or.inl h).trans (f₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
      (f₄.mono fun a h ↦ Or.inr (Or.inr h))
  · have e1 : views33OrderCount ctx.σ j = (if (j : ℕ) = 0 then 1 else 0) + 107 := by
      rw [hσ]; unfold views33OrderCount; split_ifs <;> omega
    have e2 : vw33Count 36 = 107 := rfl
    rw [e2] at cost₂
    unfold views37Steps
    rw [e1]
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, ite_true] at cost₁ ⊢
      nlinarith
    · simp only [hj0, ite_false] at cost₁ ⊢
      nlinarith

public theorem round37Views_spec_of_le
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {cg : ℕ} (hcg : 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jc : Holds m ctl74Round j) (rs : RoundState33 Ready ctx L raw u j ans m) :
    MemSpec (round37Views bfs) m fun k m' ↦
      RoundState33 Ready ctx L raw u j ans m' ∧ Keep37 ctx L u j m' ∧
      FrameOn (views37Writes n) m m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ views37Det T cg ctx j := by
  refine MemSpec.mono (round37Views_spec_steps hbfs hn jc rs) ?_
  rintro k m' ⟨rs', ho, hs, f, cost⟩
  exact ⟨rs', keep37_of_views rs' ho hs, f,
    f.mono fun a h ↦ (views37Writes_facts h).1, cost.trans (views37Steps_le_det T hcg ctx j)⟩

public theorem round37Views_spec35
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {cg : ℕ} (hcg : 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jc : Holds m ctl74Round j) (rs : RoundState35 Ready ctx L raw u j ans m) :
    MemSpec (round37Views bfs) m fun k m' ↦
      RoundState35 Ready ctx L raw u j ans m' ∧ Keep37 ctx L u j m' ∧
      FrameOn (views37Writes n) m m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ views37Det T cg ctx j := by
  refine (round37Views_spec_of_le hbfs hcg hn jc rs.toOld).mono ?_
  rintro k m' ⟨rs', kp, F, F31, hk⟩
  refine ⟨(roundState35_iff_old ctx L raw u j ans m').mpr ⟨rs', fun hj ↦ ?_⟩, kp, F, F31, hk⟩
  have fit := segments_fit n
  have banks := rd_banks n j
  exact rd_bankRows_frame35 (rs.persist hj) F31 (views31Writes_off_bank n j)
    (by omega) rs.static.valid.count_le

public theorem round37Views_spec_charge
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {cg : ℕ} (hcg : 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jc : Holds m ctl74Round j) (rs : RoundState33 Ready ctx L raw u j ans m) :
    MemSpec (round37Views bfs) m fun k m' ↦
      RoundState33 Ready ctx L raw u j ans m' ∧ Keep37 ctx L u j m' ∧
      FrameOn (views37Writes n) m m' ∧ k ≤ views37Charge T cg ctx L j := by
  refine MemSpec.mono (round37Views_spec_of_le hbfs hcg hn jc rs) ?_
  rintro k m' ⟨rs', kp, f, -, cost⟩
  exact ⟨rs', kp, f, cost.trans (views37Det_le_charge T cg ctx L j)⟩

public theorem round37Views_spec_bfs74
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (jc : Holds m ctl74Round j)
    (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m) :
    MemSpec (round37Views bfs74) m fun k m' ↦
      RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m' ∧
      Keep37 ctx L u j m' ∧ FrameOn (views37Writes n) m m' ∧ FrameOn (views31Writes n) m m' ∧
      k ≤ views37Det (bfsSteps74 bs74CB) cgV33 ctx j :=
  round37Views_spec_of_le bfs74_core.toBfsSeeds74 (by unfold cgV33; omega) hn jc rs

end Main

end BeyondImp037Views

#print axioms BeyondImp037Views.round33Views_eq_insert
#print axioms BeyondImp037Views.keep37_of_keep33
#print axioms BeyondImp037Views.keep37_of_views
#print axioms BeyondImp037Views.views37Writes_facts
#print axioms BeyondImp037Views.ready37_sel
#print axioms BeyondImp037Views.views37Steps_le_det
#print axioms BeyondImp037Views.views37Det_le_charge
#print axioms BeyondImp037Views.sparseCache37_le_views
#print axioms BeyondImp037Views.round37Views_spec_steps
#print axioms BeyondImp037Views.round37Views_spec_of_le
#print axioms BeyondImp037Views.round37Views_spec35
#print axioms BeyondImp037Views.round37Views_spec_charge
#print axioms BeyondImp037Views.round37Views_spec_bfs74
