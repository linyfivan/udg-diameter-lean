module

public import Imp13SetupAudit
public import Imp13DriverAudit
public import Imp13ProdAudit
public import Main74ContAudit
public import Thm74AsymptoticAudit
public import BaselineModelAudit
public import ImprovedTarget

namespace ImproveAudit

open Finset BaselineAudit UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def draws31Prologue : Stmt :=
  .seq (copyWordCell dir31SixN 128) (.seq (copyWordCell dir31Bits 129)
    (.seq (copyWordCell dir31Nu 131) (copyWordCell dir31Draws 132)))

@[expose] public def fillPos31 : Stmt :=
  .seq (copyWordCell dir74N 128) (.seq (storeConstCell 32 129)
    (.seq (mulCells 129 129 dir74Seg) (.seq (copyWordCell dir74N 130) (fillProgram 128))))

@[expose] public def cont31Rest (drv : Stmt) : Stmt :=
  .seq fillPos31 (.seq (rounds31Of drv) main74Ret)

@[expose] public def cont31 (drv : Stmt) : Stmt :=
  .seq draws31Prologue (.seq (smpPreDrawProgram 128) (cont31Rest drv))

@[expose] public def main31Full (drv : Stmt) : Stmt := main31X (cont31 drv)

section Costs
variable {n : ℕ}

@[expose] public noncomputable def loop31Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) : ℕ :=
  ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then round31Charge K cg ctx L t u j else 0)

@[expose] public noncomputable def cont31Cost (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx) : ℝ :=
  (loop31Charge K cg ctx L t u : ℝ) + ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ)

public theorem cont31Cost_nonneg (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) : 0 ≤ cont31Cost K cg ctx L t u := by
  unfold cont31Cost; positivity

@[expose] public def draw31Nat (n : ℕ) : ℕ := lay31Nu n * (28 * lay31Bits n + 28) + 3

end Costs

section Frames
variable {n : ℕ}

@[expose] public def Base31 (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (ans : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ BfsReady74 ctx.point m ∧ View74TableBits ctx t m ∧ Dir31Extra m n ∧
    Holds m dir74Ans ans

@[expose] public def mn31W (n a : ℕ) : Prop :=
  (128 ≤ a ∧ a < 176) ∨ (segBase n 27 ≤ a ∧ a < segBase n 37)

public theorem mn31_base_frame {ctx : Section74Context n} {L : StaticData74 n}
    {t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {ans : ℕ}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Base31 ctx L t ans m)
    (F : FrameOn W m m') (hW : ∀ a, W a → mn31W n a) : Base31 ctx L t ans m' := by
  obtain ⟨st, rd, bits, dir, ans'⟩ := h
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have t37 := dr_top n
  have nW : ∀ a, a < 128 ∨ (176 ≤ a ∧ a < segBase n 27) → ¬ W a := fun a ha hw ↦ by
    have := hW a hw; unfold mn31W at this; omega
  have e1 : low74Dir = 192 := rfl
  have e2 : dir74Ans = 208 := rfl
  have e3 : cstackBase = 256 := rfl
  have e4 : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have iv : regionBase n .input = 1 * seg n := rfl
  refine ⟨pc_static st F (fun a ha ↦ ?_), ?_, ⟨bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same dir (F.same fun a l u ↦ nW a (by omega)) le_rfl le_rfl (by omega),
    rd_hold F ans' (by omega) (nW _ (by omega))⟩
  · have := hW a ha; unfold mn31W at this; omega
  · exact bfsReady74_ansFrame ctx m m' rd (F.same fun a l u ↦ nW a (by omega))
      (F.same fun a l u ↦ nW a (by omega)) (F.same fun a l u ↦ nW a (by omega))
      (F.same fun a l u ↦ nW a (by omega)) (F.same fun a l u ↦ nW a (by omega))
  · have hb := bits.1
    have := x.isLt
    exact (F.read (i := regionBase n .table + (x : ℕ)) (by omega) (nW _ (by omega))).trans
      (bits.2 x)

@[expose] public def draws31Mem (m : Mem (wordWidth 96 n)) : Mem (wordWidth 96 n) :=
  cellUpdate (cellUpdate (cellUpdate (cellUpdate m 128
    (.word (BitVec.ofNat _ (6 * n)))) 129 (.word (BitVec.ofNat _ (lay31Bits n)))) 131
    (.word (BitVec.ofNat _ (lay31Nu n)))) 132 (.word (BitVec.ofNat _ (lay31Draws n)))

public theorem draws31Prologue_spec {m : Mem (wordWidth 96 n)} (d : Dir31Extra m n) :
    MemSpec draws31Prologue m (Writes 16 (draws31Mem m)) := by
  obtain ⟨-, -, d3, -, -, -, -, d8, d9, d10⟩ := d
  have hb := word_big n
  have e1 : dir31SixN = 218 := rfl
  have e2 : dir31Bits = 219 := rfl
  have e3 : dir31Nu = 220 := rfl
  have e4 : dir31Draws = 213 := rfl
  unfold draws31Prologue
  refine MemSpec.bind (copyWordCell_spec (dst := 128) d8 (by omega) (by omega)) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := dir31Bits) (dst := 129) (v := BitVec.ofNat _ (lay31Bits n)) ?_ (by omega)
    (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact d9
  rintro k2 m2 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := dir31Nu) (dst := 131) (v := BitVec.ofNat _ (lay31Nu n)) ?_ (by omega)
    (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact d10
  rintro k3 m3 ⟨rfl, rfl⟩
  refine MemSpec.mono (copyWordCell_spec (src := dir31Draws) (dst := 132) (v := BitVec.ofNat _ (lay31Draws n)) ?_ (by omega)
    (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact d3
  rintro k m' ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

public theorem draws31Mem_frame (m : Mem (wordWidth 96 n)) : FrameOn (mn31W n) m (draws31Mem m) := by
  have hb := word_big n
  unfold draws31Mem
  refine FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.refl _ m)
    (by omega) ?_) (by omega) ?_) (by omega) ?_) (by omega) ?_ <;> (unfold mn31W; omega)

public theorem fillPos31_spec {m : Mem (wordWidth 96 n)} (dn : Holds m dir74N n)
    (ds : Holds m dir74Seg (seg n)) :
    MemSpec fillPos31 m fun k m' ↦ CleanWords (lay31Pos n) n n m' ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 176) ∨ (segBase n 32 ≤ a ∧ a < segBase n 33)) m m' ∧
      k ≤ 23 * n + 21 := by
  have hb := word_big n
  have sl := seg_lt n
  obtain ⟨ctrl, fits⟩ := lay31_fill_hyps (n := n) (C := 128) (by unfold cstackBase; omega)
  have eP : lay31Pos n = 32 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  have low := low_le_seg n
  have eN : dir74N = 193 := rfl
  have eS : dir74Seg = 195 := rfl
  unfold fillPos31
  refine MemSpec.bind (copyWordCell_spec (dst := 128) dn (by omega) (by omega)) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.bind (storeConstCell_spec (k := 32) (dst := 129) (by omega) (by omega)) ?_
  rintro k2 m2 ⟨rfl, rfl⟩
  refine MemSpec.bind (mulCells_spec (dst := 129) (aSlot := 129) (bSlot := dir74Seg) (a := 32)
    (b := seg n) (cellUpdate_same _ _ _) ?_ (by omega) (by omega) (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact ds
  rintro k3 m3 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := dir74N) (dst := 130) (v := BitVec.ofNat _ n) ?_ (by omega)
    (by omega)) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact dn
  rintro k4 m4 ⟨rfl, rfl⟩
  have F4 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 176) ∨ (segBase n 32 ≤ a ∧ a < segBase n 33)) m
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate m 128 (.word (BitVec.ofNat _ n))) 129
        (.word (BitVec.ofNat _ 32))) 129 (.word (BitVec.ofNat _ (32 * seg n)))) 130
        (.word (BitVec.ofNat _ n))) :=
    FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.update (FrameOn.refl _ m)
      (by omega) (by omega)) (by omega) (by omega)) (by omega)
      (by omega)) (by omega) (by omega)
  refine MemSpec.mono (fillProgram_spec (C := 128) (P := lay31Pos n) (n := n) (z := n) ctrl fits
    ?_ ?_ ?_) ?_
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show _ = some (Value.word (BitVec.ofNat _ (32 * seg n)))
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · exact cellUpdate_same _ _ _
  · rintro k m' ⟨clean, keeps, same, hk⟩
    refine ⟨clean, F4.trans ((rd_frame_keeps_same keeps same).mono fun a ha ↦ ?_), by omega⟩
    omega

end Frames

section Cont
variable {n : ℕ}

public theorem mn31_RS (point : Input n) (L : StaticData74 n) :
    K31 (main31Ctx point L) * D31 n * S31 n = lay31Nu n := by
  show (2 * (main31Ctx point L).σ * (main31Ctx point L).rounds + 1) * lay31D n * lay31S n = _
  rw [lay31K_ctx _ rfl rfl]
  rfl

public theorem mn31_rest_free {drv : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds31LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof (rounds31Of drv) cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) (L : StaticData74 n) (hn : 0 < n) (hΔ : (main31Ctx point L).Δ ^ 2 ≤ n)
    (t : Fin ((main31Ctx point L).rounds * ((2 * (main31Ctx point L).σ + 1) * n)) → Bool)
    {σ1 : Store (wordWidth 96 n)}
    (base : Base31 (main31Ctx point L) L t
      (max (main31Ctx point L).E (L.smallEccMax (main31Ctx point L).graph (main31Ctx point L).Δ))
      σ1.memory) (z : Fin (6 * n)) :
    Stg31ContFree (cont31Rest drv) σ1 128 (lay31Draws n) (K31 (main31Ctx point L) * D31 n)
      (S31 n) (6 * n) z (UDG.Spec.exactDiameter point)
      (cont31Cost (Kof n) cg (main31Ctx point L) L t) := by
  intro l out hlen inv
  have hb := word_big n
  have t37 := dr_top n
  have low := low_le_seg n
  have cap := drawsAt31_cap (main31Ctx point L) rfl (delta_le_of_sq_le hΔ)
  have eq : lay31Draws n = segBase n 27 := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl

  have F1 : FrameOn (mn31W n) σ1.memory out.memory := by
    intro a fa wa
    unfold mn31W at wa
    exact inv.frame a fa (by omega) (by omega) (by omega) (by rw [hlen]; omega)
  have B1 := mn31_base_frame base F1 fun a h ↦ h
  have D1 := drawsAt31_of_smpArray (main31Ctx point L) cap inv.arr hlen z

  obtain ⟨k1, s1, e1, clean, F2, hk1⟩ :=
    fillPos31_spec B1.1.dirs.dir.1 B1.1.dirs.dir.2.2.1 (fun _ ↦ false) 0 out rfl
  have B2 := mn31_base_frame B1 F2 fun a h ↦ by unfold mn31W; omega
  have D2 := dr_draws_frame D1 F2 fun a l u h ↦ by omega
  obtain ⟨st, rd, bits, dir, ans⟩ := B2
  obtain ⟨h0, h1⟩ := main74_ans_le st
  have nl := lay31_n_lt n
  have RS : RoundState31 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main31Ctx point L) L t
      (smpReadTable out.memory (lay31Draws n) (K31 (main31Ctx point L) * D31 n) (S31 n) z)
      ⟨0, rounds31_pos _⟩
      (max (main31Ctx point L).E (L.smallEccMax (main31Ctx point L).graph (main31Ctx point L).Δ))
      s1.memory :=
    ⟨st, rd, bits, dir, D2, clean, ans, fun h ↦ absurd h (lt_irrefl 0),
      fun h ↦ absurd h (lt_irrefl 0)⟩
  obtain ⟨k2, s2, e2, cell, -, -, hk2⟩ := hspec bfs74_seeds hT bfsReady74_ansFrame
    (main31Ctx point L) L t _ ⟨0, rounds31_pos _⟩ _ s1.memory hn rfl (by omega) hΔ RS
    (fun _ ↦ false) 0 s1 rfl
  have val := exactDiameter_eq_answerAfter74 point (L.E (UDG.Spec.unitDiskGraph point))
    (p31Delta n) st
  refine ⟨k1 + (k2 + (2 + 1)), ?_, fun suffix ↦ ?_⟩
  · unfold cont31Cost loop31Charge
    have hk : k1 + (k2 + (2 + 1)) ≤ (∑ j : Fin (main31Ctx point L).rounds,
        (if (j : ℕ) < (main31Ctx point L).activeRounds then round31Charge (Kof n) cg
          (main31Ctx point L) L t (smpReadTable out.memory (lay31Draws n)
            (K31 (main31Ctx point L) * D31 n) (S31 n) z) j else 0)) +
        (cg * ((main31Ctx point L).activeRounds + 1) + (23 * n + 24)) := by omega
    have hk' := (Nat.cast_le (α := ℝ)).mpr hk
    push_cast at hk' ⊢
    linarith
  · rw [val]
    exact Exec.seqNormal (e1.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
      (Exec.seqNormal (e2.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega))
        (main74Ret_exec suffix 0 cell (lt_of_le_of_lt h1 nl)))

public theorem mn31_stage {drv : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds31LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof (rounds31Of drv) cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (M : Main31AtX point σ0 L) (z : Fin (6 * n))
    (t : Fin (table74Len (main31Ctx point L)) → Bool) (tape : BitTape) (k : ℕ)
    (final : Store (wordWidth 96 n)) (cursor : ℕ)
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    ∃ σ1 : Store (wordWidth 96 n),
      (∀ tape', Exec tape' draws31Prologue final 0 16 (.normal σ1 0)) ∧
      Stg31DrawReady σ1 128 (6 * n) (lay31Bits n) (lay31Draws n)
        (K31 (main31Ctx point L) * D31 n * S31 n) ∧
      Stg31ContFree (cont31Rest drv) σ1 128 (lay31Draws n) (K31 (main31Ctx point L) * D31 n)
        (S31 n) (6 * n) z (UDG.Spec.exactDiameter point)
        (cont31Cost (Kof n) cg (main31Ctx point L) L t) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨st, rd, ans, bits⟩ := sampler74_after pos le M.bern M.static M.ready M.answer run t table
  have hb := word_big n
  have frame := bernFamilyProgram_frame pos le fits apart room M.bern run
  have dirX : Dir31Extra final.memory n :=
    Dir31Extra.of_frameOn M.extra frame (fun i l u h ↦ by
      have tv : regionBase n .table = 2 * seg n := rfl
      have low := low_le_seg n
      have e : low74Sampler = 32 := rfl
      rcases h with h | ⟨h, -⟩ <;> omega) (by omega)
  have base : Base31 (main31Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨k', σ1, e, hk, hm⟩ := draws31Prologue_spec dirX tape 0 final rfl
  subst hk
  have F : FrameOn (mn31W n) final.memory σ1.memory := by
    rw [hm]; exact draws31Mem_frame _
  have base1 := mn31_base_frame base F fun a h ↦ h
  refine ⟨σ1, fun tape' ↦ e.normal_congr_read_prefix fun i h1 h2 ↦ absurd h2 (by omega), ?_,
    mn31_rest_free hspec hT point L pos le t base1 z⟩
  rw [mn31_RS]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hm]; unfold draws31Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show σ1.memory (BitVec.ofNat _ 129) = _
    rw [hm]; unfold draws31Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show σ1.memory (BitVec.ofNat _ 131) = _
    rw [hm]; unfold draws31Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  · show σ1.memory (BitVec.ofNat _ 132) = _
    rw [hm]; unfold draws31Mem
    exact cellUpdate_same _ _ _

public theorem mn31_mainPath {drv : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hspec : Rounds31LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74
      (bfsSteps74 bs74CB) Kof (rounds31Of drv) cg) (hT : ∀ n, (Kof n).T = bfsSteps74 bs74CB)
    (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial)
    {k0 : ℕ} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (prefixRun : ∀ tape, Exec tape main31PrefixX initial.store 0 k0 (.normal σ0 0))
    (M : Main31AtX point σ0 L) :
    (∀ tape steps, observe (main31Full drv).toProgram 96 point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe (main31Full drv).toProgram 96 point tape steps =
        .returned result time → result = UDG.Spec.exactDiameter point) ∧
      (∀ᵐ tape ∂fairTape, Returns (main31Full drv).toProgram 96 point tape) ∧
      expectedSteps (main31Full drv).toProgram 96 n point ≤
        (k0 : ℝ≥0∞) + (33 * (table74Len (main31Ctx point L) : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost (6 * n) (lay31Bits n) (lay31Nu n) +
            ∑ t : Fin (table74Len (main31Ctx point L)) → Bool,
              (∏ j, bernProb n ((main31Ctx point L).Δ ^ 2) (t j)) *
                ENNReal.ofReal (uavg (cont31Cost (Kof n) cg (main31Ctx point L) L t))) := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb, hM⟩ :=
    lay31_sampler_hyps (n := n) (C := 128) (by unfold cstackBase; omega) pos
  have hfit' : lay31Draws n + K31 (main31Ctx point L) * D31 n * S31 n < 2 ^ wordWidth 96 n := by
    rw [mn31_RS]; exact hfit
  obtain ⟨F1, F2, F5, -, ex⟩ := stg31_mainPath init σ0 main31PrefixX (main31Full drv)
    (cont31 drv) draws31Prologue (cont31Rest drv) k0 0 16 prefixRun pos le fits apart room M.bern
    (compose_seq_prefix_bernFamily prefixRun) (Cs := 128) (R := K31 (main31Ctx point L) * D31 n)
    (S := S31 n) hM hbw hMb hq hfit' (stg31_composeNext_seq _ _ _)
    (UDG.Spec.exactDiameter point) ⟨0, hM⟩ (cont31Cost (Kof n) cg (main31Ctx point L) L)
    (cont31Cost_nonneg _ _ _ _)
    (fun t tape k final cursor run table ↦
      mn31_stage hspec hT point M ⟨0, hM⟩ t tape k final cursor run table)
  refine ⟨F1, F2, F5, ?_⟩
  rw [mn31_RS, Nat.cast_zero, add_zero] at ex
  exact ex

end Cont

section Asymp

public theorem mn31_drawCost_le {n : ℕ} (hn : 0 < n) :
    stg31DrawCost (6 * n) (lay31Bits n) (lay31Nu n) ≤ (draw31Nat n : ℝ≥0∞) := by
  have h2 : 2 ^ lay31Bits n ≤ 2 * (6 * n) := by
    have h1 : 1 < 6 * n := by omega
    have hc : 0 < Nat.clog 2 (6 * n) := Nat.clog_pos (by norm_num) h1
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    obtain ⟨d, hd⟩ : ∃ d, Nat.clog 2 (6 * n) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    rw [hd] at hp
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at hp
    unfold lay31Bits
    rw [hd, pow_succ]
    omega
  have hX : (2 : ℝ≥0∞) ^ lay31Bits n / ((6 * n : ℕ) : ℝ≥0∞) ≤ 2 :=
    ENNReal.div_le_of_le_mul (by exact_mod_cast h2)
  unfold stg31DrawCost draw31Nat
  calc _ ≤ (lay31Nu n : ℝ≥0∞) * (14 * ((lay31Bits n : ℝ≥0∞) * 2)) +
        ((28 * lay31Nu n + 3 : ℕ) : ℝ≥0∞) := by gcongr
    _ = _ := by push_cast; ring

public theorem mn31_extra_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ Ke : ℝ, 0 ≤ Ke ∧ ∀ n : ℕ, 1 ≤ n →
      ((23 * n + 40 + draw31Nat n : ℕ) : ℝ) ≤ Ke * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := by
  obtain ⟨C0, hC0, hL⟩ := p31_log_pow_le (by positivity : 0 < ε / 2) 2
  refine ⟨999246 * C0, by positivity, fun n hn ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x0 : (0 : ℝ) < n := by linarith
  set Λ := Real.log n + 1 with hΛ
  have Λ1 : 1 ≤ Λ := by have := Real.log_nonneg x1; linarith
  set Y := (n : ℝ) ^ ((1 : ℝ) / 16) with hY
  have Y1 : 1 ≤ Y := p31_one_le_Y hn
  have hΔ := p31Delta_le_two_Y hn
  have hK : (lay31K n : ℝ) ≤ 793 * Y := by
    unfold lay31K; push_cast; linarith
  have hcl := p31_clog_le hn
  have hD : (lay31D n : ℝ) ≤ 5 * Λ := by
    have : lay31D n ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
    have : (lay31D n : ℝ) ≤ Nat.clog 2 (n + 2) := by exact_mod_cast this
    linarith
  have hS : (lay31S n : ℝ) ≤ n := by exact_mod_cast lay31_shrinkS_le n
  have hB : (lay31Bits n : ℝ) ≤ 5 * Λ + 3 := by
    have : (lay31Bits n : ℝ) ≤ Nat.clog 2 (n + 2) + 3 := by exact_mod_cast lay31Bits_le n
    linarith
  have hNu : (lay31Nu n : ℝ) ≤ 3965 * (Y * n) * Λ := by
    have e : (lay31Nu n : ℝ) = (lay31K n : ℝ) * lay31D n * lay31S n := by
      unfold lay31Nu; push_cast; ring
    rw [e]
    calc (lay31K n : ℝ) * lay31D n * lay31S n ≤ (793 * Y) * (5 * Λ) * n := by gcongr
      _ = 3965 * (Y * n) * Λ := by ring
  have hBt : 28 * (lay31Bits n : ℝ) + 28 ≤ 252 * Λ := by linarith
  have hYn0 : 0 ≤ Y * n := by positivity
  have hdraw : (draw31Nat n : ℝ) ≤ 999180 * (Y * n) * Λ ^ 2 + 3 := by
    unfold draw31Nat; push_cast
    have := mul_le_mul hNu hBt (by positivity) (by positivity)
    have e : 3965 * (Y * n) * Λ * (252 * Λ) = 999180 * (Y * n) * Λ ^ 2 := by ring
    linarith
  have hYn1 : (n : ℝ) ≤ Y * n := by nlinarith
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have hW1 : Y * n ≤ Y * n * Λ ^ 2 := by nlinarith
  have hW0 : 1 ≤ Y * n * Λ ^ 2 := by nlinarith
  have tot : ((23 * n + 40 + draw31Nat n : ℕ) : ℝ) ≤ 999246 * ((Y * n) * Λ ^ 2) := by
    push_cast
    nlinarith
  have hYn : Y * (n : ℝ) = (n : ℝ) ^ ((17 : ℝ) / 16) := by
    rw [hY, show ((17 : ℝ) / 16) = 1 / 16 + 1 by norm_num, Real.rpow_add x0, Real.rpow_one]
  have h31 : (n : ℝ) ^ ((17 : ℝ) / 16) ≤ (n : ℝ) ^ ((31 : ℝ) / 16) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by norm_num)
  have hLn := hL n hn
  have e2 : (n : ℝ) ^ ((31 : ℝ) / 16) * (n : ℝ) ^ (ε / 2) =
      (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) := (Real.rpow_add x0 _ _).symm
  calc ((23 * n + 40 + draw31Nat n : ℕ) : ℝ) ≤ 999246 * ((Y * n) * Λ ^ 2) := tot
    _ ≤ 999246 * ((n : ℝ) ^ ((31 : ℝ) / 16) * (C0 * (n : ℝ) ^ (ε / 2))) := by
        rw [hYn]; gcongr
    _ = 999246 * C0 * ((n : ℝ) ^ ((31 : ℝ) / 16) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = _ := by rw [e2]

public theorem mn31_sum_split {n : ℕ} (hn : 0 < n) (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℕ) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (cont31Cost K cg ctx L t)) =
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws31 ctx ↦ ((loop31Charge K cg ctx L t u : ℕ) : ℝ))) +
      ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := by
  have : Nonempty (Draws31 ctx) := ⟨fun _ _ ↦ ⟨0, by omega⟩⟩
  have e : ∀ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
      ENNReal.ofReal (uavg (cont31Cost K cg ctx L t)) =
        ENNReal.ofReal (uavg (fun u : Draws31 ctx ↦ ((loop31Charge K cg ctx L t u : ℕ) : ℝ))) +
          ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := by
    intro t
    have h0 : 0 ≤ uavg (fun u : Draws31 ctx ↦ ((loop31Charge K cg ctx L t u : ℕ) : ℝ)) := by
      have := uavg_mono (f := fun _ : Draws31 ctx ↦ (0 : ℝ))
        (g := fun u : Draws31 ctx ↦ ((loop31Charge K cg ctx L t u : ℕ) : ℝ))
        (fun _ ↦ Nat.cast_nonneg _)
      rwa [uavg_const] at this
    unfold cont31Cost
    rw [uavg_add, uavg_const, ENNReal.ofReal_add h0 (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [e, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, stg31_bernMass_eq_one, one_mul]

public theorem mn31_round31Charge_mono {n : ℕ} (K : RoundConsts74) {cg cg' : ℕ} (h : cg ≤ cg')
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) : round31Charge K cg ctx L raw u j ≤ round31Charge K cg' ctx L raw u j := by
  have hv := views31Charge_mono K.T h ctx raw j
  unfold round31Charge
  gcongr

public theorem mn31_round_mono {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {Kof : ℕ → RoundConsts74} {prog : Stmt} {cg cg' : ℕ}
    (hD : Round31DriverSpecAt Ready bfs T Kof prog cg) (h : cg ≤ cg') :
    Round31DriverSpecAt Ready bfs T Kof prog cg' := by
  intro hbfs hT hRA n ctx L raw u j j' ans m hn hj hj' hc ha rs
  exact MemSpec.mono (hD hbfs hT hRA ctx L raw u j j' ans m hn hj hj' hc ha rs)
    fun k m' ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d.trans (mn31_round31Charge_mono _ h ctx L raw u j)⟩

public theorem mn31_loopSpec {drv : Stmt} {cg : ℕ} {C C1 ε : ℝ}
    (hD : Round31DriverSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) drv cg) :
    Rounds31LoopSpecAt (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (fun n ↦ queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (rounds31Of drv) (max cg 16) :=
  rounds31Of_spec (mn31_round_mono hD (le_max_left _ _)) (le_max_right _ _)

end Asymp

section Final

public theorem main31Full_F125 {drv : Stmt} {cg : ℕ} (hR : ImprovedRoundTarget31 drv cg)
    {n : ℕ} (point : Input n) :
    (∀ tape steps, observe (main31Full drv).toProgram 96 point tape steps ≠ .faulted) ∧
    (∀ tape steps time result, observe (main31Full drv).toProgram 96 point tape steps =
      .returned result time → result = UDG.Spec.exactDiameter point) ∧
    (∀ᵐ tape ∂fairTape, Returns (main31Full drv).toProgram 96 point tape) := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main31X_cases (cont31 drv) point init with ⟨-, F1, F2, F5, -⟩ | ⟨-, k0, σ0, L, run, M, -⟩
  · exact ⟨F1, F2, F5⟩
  · obtain ⟨C, C1, -, -, hD⟩ := hR 1 one_pos
    obtain ⟨F1, F2, F5, -⟩ := mn31_mainPath (mn31_loopSpec hD) (fun _ ↦ rfl) point init run M
    exact ⟨F1, F2, F5⟩

public theorem main31Full_expected_finite {drv : Stmt} {cg : ℕ}
    (hR : ImprovedRoundTarget31 drv cg) (n : ℕ) (point : Input n) :
    expectedSteps (main31Full drv).toProgram 96 n point < ⊤ := by
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main31X_cases (cont31 drv) point init with ⟨-, -, -, -, h⟩ | ⟨-, k0, σ0, L, run, M, -⟩
  · exact lt_of_le_of_lt h (ENNReal.natCast_lt_top _)
  · obtain ⟨C, C1, -, -, hD⟩ := hR 1 one_pos
    obtain ⟨-, -, -, ex⟩ := mn31_mainPath (mn31_loopSpec hD) (fun _ ↦ rfl) point init run M
    obtain ⟨pos, -⟩ := M.sampler
    have fin := stg31_bound_lt_top (m := n) (r := (main31Ctx point L).Δ ^ 2)
      (N := table74Len (main31Ctx point L)) (M := 6 * n) (b := lay31Bits n) (R := 1)
      (S := lay31Nu n) (k0 := k0) (overhead := 0) (kmid := 16) (by omega)
      (fun t ↦ uavg (cont31Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 1 n 1000) (max cg 16)
        (main31Ctx point L) L t))
    rw [one_mul, Nat.cast_zero, add_zero] at fin
    exact lt_of_le_of_lt ex fin

public theorem main31Full_expected_uniform {drv : Stmt} {cg : ℕ}
    (hR : ImprovedRoundTarget31 drv cg) :
    UDG.Improvement.UniformExpectedBound31_16 (expectedSteps (main31Full drv).toProgram 96) := by
  intro ε hε
  obtain ⟨C, C1, hC, hC1, hD⟩ := hR (ε / 4) (by positivity)
  have hspec := mn31_loopSpec hD
  obtain ⟨Ke, hKe, hE⟩ := mn31_extra_asymptotic hε
  obtain ⟨Cst, hCst, hTot⟩ := pd31_total hε bs74CB 1000 (max cg 16) hC.le hC1.le hKe
  obtain ⟨Ce, hCe, hEarly⟩ := as31_lateEarly_le hε
  refine ⟨Cst + Ce, by linarith, p31tN0, fun n hn point ↦ ?_⟩
  have n1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have pos : 0 < n := n1
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have P0 : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by positivity
  have mono : ∀ a : ℝ, a ≤ Cst + Ce → ENNReal.ofReal (a * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) ≤
      ENNReal.ofReal ((Cst + Ce) * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) := fun a ha ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha P0)
  obtain ⟨initial, init⟩ := initialState_some74 point
  rcases main31X_cases (cont31 drv) point init with ⟨early, -⟩ | ⟨-, k0, σ0, L, run, M, hk0⟩
  · have flag := main31_flag_of_threshold hn
    refine (main31X_expected_early_main (cont31 drv) point flag early).trans ?_
    refine le_trans ?_ (mono Ce (by linarith))
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hEarly n n1)
  · obtain ⟨-, -, -, ex⟩ := mn31_mainPath hspec (fun _ ↦ rfl) point init run M
    refine ex.trans (le_trans ?_ (mono Cst (by linarith)))
    set ctx := main31Ctx point L with hctx
    set K := queryConsts74 (bfsSteps74 bs74CB) C C1 (ε / 4) n 1000 with hK
    have tot := hTot (ε / 4) (by positivity) le_rfl n hn ctx L rfl rfl M.boundary
      ((23 * n + 40 + draw31Nat n : ℕ) : ℝ) (Nat.cast_nonneg _) (hE n n1)
    have split := mn31_sum_split pos K (max cg 16) ctx L (p31Delta n ^ 2)
    have hdraw := mn31_drawCost_le pos
    set Sl := ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
      (∏ k, bernProb n (p31Delta n ^ 2) (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws31 ctx ↦ ((loop31Charge K (max cg 16) ctx L t u : ℕ) : ℝ)))
      with hSl
    have eP : ENNReal.ofReal ((prefixSteps31X n : ℝ) + ((33 * table74Len ctx + 1 : ℕ) : ℝ) +
        ((max cg 16 * (ctx.activeRounds + 1) : ℕ) : ℝ) + ((23 * n + 40 + draw31Nat n : ℕ) : ℝ)) =
        ((prefixSteps31X n + (33 * table74Len ctx + 1) + max cg 16 * (ctx.activeRounds + 1) +
          (23 * n + 40 + draw31Nat n) : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; ring_nf
    rw [eP] at tot
    have split' : ∑ t : Fin (table74Len ctx) → Bool, (∏ j, bernProb n (ctx.Δ ^ 2) (t j)) *
        ENNReal.ofReal (uavg (cont31Cost K (max cg 16) ctx L t)) =
        Sl + ((max cg 16 * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞) := split
    rw [split']
    refine le_trans ?_ tot
    calc (k0 : ℝ≥0∞) + (33 * (table74Len ctx : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + stg31DrawCost (6 * n) (lay31Bits n) (lay31Nu n) +
            (Sl + ((max cg 16 * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞)))
        ≤ (k0 : ℝ≥0∞) + (33 * (table74Len ctx : ℝ≥0∞) + 1) +
          (((16 : ℕ) : ℝ≥0∞) + (draw31Nat n : ℝ≥0∞) +
            (Sl + ((max cg 16 * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ≥0∞))) := by
          gcongr
      _ = ((k0 + (33 * table74Len ctx + 1) + 16 + draw31Nat n +
            (max cg 16 * (ctx.activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ≥0∞) + Sl := by
          push_cast; ring
      _ ≤ ((prefixSteps31X n + (33 * table74Len ctx + 1) + max cg 16 * (ctx.activeRounds + 1) +
            (23 * n + 40 + draw31Nat n) : ℕ) : ℝ≥0∞) + Sl := by
          have h : k0 + (33 * table74Len ctx + 1) + 16 + draw31Nat n +
              (max cg 16 * (ctx.activeRounds + 1) + (23 * n + 24)) ≤
              prefixSteps31X n + (33 * table74Len ctx + 1) + max cg 16 * (ctx.activeRounds + 1) +
                (23 * n + 40 + draw31Nat n) := by omega
          exact add_le_add_left (Nat.cast_le.mpr h) Sl

public theorem main31Full_target_fields {drv : Stmt} {cg : ℕ}
    (hR : ImprovedRoundTarget31 drv cg) :
    (∀ n (point : Input n) tape steps,
      observe (main31Full drv).toProgram 96 point tape steps ≠ .faulted) ∧
    (∀ n (point : Input n) tape steps time result,
      observe (main31Full drv).toProgram 96 point tape steps = .returned result time →
        result = UDG.Spec.exactDiameter point) ∧
    (∀ n (point : Input n), Measurable (machineRuntime (main31Full drv).toProgram 96 point)) ∧
    (∀ n (point : Input n), MeasurableSet {tape | Returns (main31Full drv).toProgram 96 point tape}) ∧
    (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns (main31Full drv).toProgram 96 point tape) ∧
    (∀ n (point : Input n), expectedSteps (main31Full drv).toProgram 96 n point < ⊤) ∧
    UDG.Improvement.UniformExpectedBound31_16 (expectedSteps (main31Full drv).toProgram 96) :=
  ⟨fun _ point ↦ (main31Full_F125 hR point).1, fun _ point ↦ (main31Full_F125 hR point).2.1,
    fun _ point ↦ machineRuntime_measurable _ _ point,
    fun _ point ↦ measurableSet_returns _ _ point,
    fun _ point ↦ (main31Full_F125 hR point).2.2, main31Full_expected_finite hR,
    main31Full_expected_uniform hR⟩

public theorem exactDiameterLasVegas31_16_of_round {drv : Stmt} {cg : ℕ}
    (hR : ImprovedRoundTarget31 drv cg) : UDG.Improvement.ExactDiameterLasVegas31_16 := by
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := main31Full_target_fields hR
  exact ⟨(main31Full drv).toProgram, 96, by norm_num, F1, F2, F3, F4, F5, F6, F7⟩

end Final

#print axioms mn31_base_frame
#print axioms draws31Prologue_spec
#print axioms draws31Mem_frame
#print axioms fillPos31_spec
#print axioms mn31_RS
#print axioms mn31_rest_free
#print axioms mn31_stage
#print axioms mn31_mainPath
#print axioms mn31_drawCost_le
#print axioms mn31_extra_asymptotic
#print axioms mn31_sum_split
#print axioms mn31_round31Charge_mono
#print axioms mn31_round_mono
#print axioms mn31_loopSpec
#print axioms main31Full_F125
#print axioms main31Full_expected_finite
#print axioms main31Full_expected_uniform
#print axioms main31Full_target_fields
#print axioms exactDiameterLasVegas31_16_of_round

end ImproveAudit
