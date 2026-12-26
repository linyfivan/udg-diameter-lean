module

public import Main74PrefixAudit
public import Rounds74LoopAudit
public import Ecc74ReadoutAudit
public import Expect74TableAudit
import all RealRam

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal BigOperators

@[expose] public def main74Ret : Stmt := .seq (loadRankArcControl 1 7 dir74Ans) (.ret 1)

@[expose] public def main74Cont : Stmt := .seq rounds74 main74Ret

@[expose] public noncomputable def contCost74 (K : RoundConsts74) {n : ℕ}
    (ctx : Section74Context n) (L : StaticData74 n) (t : Fin (table74Len ctx) → Bool) : ℕ :=
  roundsCost74 K 12100 ctx L t + 12100 * (ctx.activeRounds + 1) + 3

public theorem main74Ret_exec {n : ℕ} {σ : Store (wordWidth 96 n)} {a : ℕ} (tape : BitTape)
    (c : ℕ) (cell : Holds σ.memory dir74Ans a) (ha : a < 2 ^ wordWidth 96 n) :
    Exec tape main74Ret σ c (2 + 1) (.returned (a : ℕ∞)) := by
  have hb := word_big n
  obtain ⟨s, e, r1, -, -⟩ := loadRankArcControl_exec (σ := σ) (slot := dir74Ans) (tape := tape)
    (cursor := c) 1 7 (by unfold dir74Ans; omega) cell
  have step : machineStep #[Instruction.returnFinite 1] (s.at 0) =
      .ret (((BitVec.ofNat (wordWidth 96 n) a).toNat : ℕ) : ℕ∞) := by
    simp [machineStep, Store.at, r1]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at step
  exact Exec.seqNormal e (Exec.ret step)

public theorem main74_ans_le {w n : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (h : Static74 m ctx L) :
    max ctx.E (L.smallEccMax ctx.graph ctx.Δ) ≤ n ∧
      answerAfter74 ctx L (max ctx.E (L.smallEccMax ctx.graph ctx.Δ)) ctx.activeRounds ≤ n := by
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have hE : ctx.E ≤ n := h.E_eq ▸ sm_E_le hc
  have hS : L.smallEccMax ctx.graph ctx.Δ ≤ n := by
    unfold StaticData74.smallEccMax
    exact Finset.sup_le fun p _ ↦ sm_pieceEccMax_le hc p
  have hL : L.largeEccMax ctx.graph ctx.Δ ≤ n := by
    unfold StaticData74.largeEccMax
    exact Finset.sup_le fun p _ ↦ sm_pieceEccMax_le hc p
  rw [h.answerAfter74_readout]
  exact ⟨max_le hE hS, max_le hE (max_le hS hL)⟩

public theorem main74Cont_free {C C1 ε : ℝ}
    (hspec : Rounds74LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds74 12100)
    {n : ℕ} (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (M : Main74At point σ0 L) (t : Fin (table74Len (main74Ctx point L)) → Bool)
    (tape : BitTape) (k : ℕ) (final : Store (wordWidth 96 n)) (cursor : ℕ)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    ∃ steps : ℕ,
      steps ≤ contCost74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (main74Ctx point L) L t ∧
      ∀ suffix : BitTape, Exec suffix main74Cont final 0 steps
        (.returned (UDG.Spec.exactDiameter point)) := by
  obtain ⟨pos, le⟩ := sampler74_mainPath_pos_le (ctx := main74Ctx point L) rfl M.main
  obtain ⟨st, rd, ans, bits⟩ :=
    sampler74_after pos le M.bern M.static M.ready M.answer run t table
  have hb := word_big n
  obtain ⟨h0, h1⟩ := main74_ans_le st
  have hΔ : (main74Ctx point L).Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans le
  have hr := (main74Ctx point L).activeRounds_succ_le_rounds
  have RS : RoundState74 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main74Ctx point L) L t
      ⟨0, by omega⟩
      (max (main74Ctx point L).E (L.smallEccMax (main74Ctx point L).graph (main74Ctx point L).Δ))
      final.memory :=
    ⟨st, rd, bits, ans, fun h ↦ absurd h (lt_irrefl 0)⟩
  have spec := hspec bfs74_seeds (fun _ ↦ rfl) bfsReady74_ansFrame (main74Ctx point L) L t
    ⟨0, by omega⟩ _ final.memory pos rfl (lt_of_le_of_lt h0 (by omega)) hΔ RS
  obtain ⟨kR, out, eR, post⟩ := spec (fun _ ↦ false) 0 final rfl
  have cost0 := rounds74LoopPost_cost post
  have cost : kR ≤ roundsCost74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) 12100
      (main74Ctx point L) L t + 12100 * ((main74Ctx point L).activeRounds + 1) := cost0
  obtain ⟨cell, -, -⟩ := post
  have val := exactDiameter_eq_answerAfter74 point (L.E (UDG.Spec.unitDiskGraph point))
    (delta74 n) st
  refine ⟨kR + (2 + 1), ?_, fun suffix ↦ ?_⟩
  · unfold contCost74
    omega
  · rw [val]
    exact Exec.seqNormal (eR.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
      (main74Ret_exec suffix 0 cell (lt_of_le_of_lt h1 (by omega)))

public theorem contCost74_exp_le {n : ℕ} {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (hΔ : 0 < ctx.Δ)
    (le : ctx.Δ ^ 2 ≤ n) (K : RoundConsts74) (L : StaticData74 n) :
    ∑ t : Fin (table74Len ctx) → Bool, (∏ j, bernProb n (ctx.Δ ^ 2) (t j)) *
        (contCost74 K ctx L t : ℝ≥0∞) ≤
      ENNReal.ofReal (roundsBound74 K 12100 ctx L) +
        ((12100 * (ctx.activeRounds + 1) + 3 : ℕ) : ℝ≥0∞) := by
  have e : ∀ t : Fin (table74Len ctx) → Bool, (contCost74 K ctx L t : ℝ≥0∞) =
      (roundsCost74 K 12100 ctx L t : ℝ≥0∞) +
        ((12100 * (ctx.activeRounds + 1) + 3 : ℕ) : ℝ≥0∞) := by
    intro t
    unfold contCost74
    rw [add_assoc, Nat.cast_add]
  simp_rw [e, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tableExp_mass, one_mul]
  exact add_le_add (expect74_table_le paper hΔ le K 12100 L) le_rfl

public theorem main74Cont_mainPath {C C1 ε : ℝ}
    (hspec : Rounds74LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) rounds74 12100)
    {n : ℕ} (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main74Prefix initial.store 0 k0 (.normal σ0 0))
    (M : Main74At point σ0 L) :
    (∀ tape steps, observe (main74 main74Cont).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main74 main74Cont).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main74 main74Cont).toProgram 96 point tape) ∧
      expectedSteps (main74 main74Cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main74Ctx point L) + 1) +
          ∑ t : Fin (table74Len (main74Ctx point L)) → Bool,
            (∏ j, bernProb n ((main74Ctx point L).Δ ^ 2) (t j)) *
              (contCost74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
                (main74Ctx point L) L t : ℝ≥0∞) ∧
      expectedSteps (main74 main74Cont).toProgram 96 n point ≤
        k0 + (33 * table74Len (main74Ctx point L) + 1) +
          (ENNReal.ofReal (roundsBound74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) 12100
              (main74Ctx point L) L) +
            ((12100 * ((main74Ctx point L).activeRounds + 1) + 3 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨pos, le⟩ := sampler74_mainPath_pos_le (ctx := main74Ctx point L) rfl M.main
  have hΔ : 0 < (main74Ctx point L).Δ := by
    have := MainPath74.delta_ge M.main
    show 0 < delta74 n
    omega
  obtain ⟨F1, F2, F5, ex⟩ := main74_mainPath main74Cont point init prefixRun M
    (fun t ↦ (contCost74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
      (main74Ctx point L) L t : ℝ≥0∞))
    (fun t tape k final cursor run table ↦ by
      obtain ⟨steps, hs, h⟩ := main74Cont_free hspec point M t tape k final cursor run table
      exact ⟨steps, by exact_mod_cast hs, h⟩)
  refine ⟨F1, F2, F5, ex, ex.trans (add_le_add le_rfl ?_)⟩
  exact contCost74_exp_le M.static.paper hΔ le _ L

public theorem main74Cont_mainPath_exists (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧
      ∀ {n : ℕ} (point : Input n) {initial : MachineState (wordWidth 96 n)},
        initialState (wordWidth 96 n) point = some initial →
        ∀ {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n},
        (∀ tape, Exec tape main74Prefix initial.store 0 k0 (.normal σ0 0)) →
        Main74At point σ0 L →
        (∀ tape steps, observe (main74 main74Cont).toProgram 96 point tape steps ≠ .faulted) ∧
          (∀ tape steps time result, observe (main74 main74Cont).toProgram 96 point tape steps =
            .returned result time → result = UDG.Spec.exactDiameter point) ∧
          (∀ᵐ tape ∂fairTape, Returns (main74 main74Cont).toProgram 96 point tape) ∧
          expectedSteps (main74 main74Cont).toProgram 96 n point ≤
            k0 + (33 * table74Len (main74Ctx point L) + 1) +
              (ENNReal.ofReal (roundsBound74 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
                  12100 (main74Ctx point L) L) +
                ((12100 * ((main74Ctx point L).activeRounds + 1) + 3 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨C, C1, Cpos, C1pos, hspec⟩ := rounds74_constants ε hε
  refine ⟨C, C1, Cpos, C1pos, ?_⟩
  intro n point initial init k0 σ0 L prefixRun M
  obtain ⟨F1, F2, F5, -, ex⟩ := main74Cont_mainPath hspec point init prefixRun M
  exact ⟨F1, F2, F5, ex⟩

#print axioms main74Ret_exec
#print axioms main74_ans_le
#print axioms main74Cont_free
#print axioms contCost74_exp_le
#print axioms main74Cont_mainPath
#print axioms main74Cont_mainPath_exists

end BaselineAudit
