import ImprovedTarget15
import BeyondImp037NPTopAudit
import BeyondImp037NPIsolationAudit
import BeyondImp037NPSmallSafeAudit
import BeyondImp038NPRowSafeAudit
import BeyondImp038LoopChargeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038NPPrefix

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp035Param BeyondImp035Prefix BeyondImp033Layout BeyondImp033Driver
  BeyondImp034Stage BeyondImp035Partition BeyondImp035Small BeyondImp035Flags
  BeyondImp035NPSmallSafe BeyondImp036Param
  BeyondImp037Param BeyondImp037Prefix BeyondImp037SmallTree BeyondImp037SmallDriver
  BeyondImp037SmallBridge BeyondImp037SmPiece BeyondImp037NPSmallSafe
  BeyondImp035NPTop BeyondImp038Param BeyondImp038Stage BeyondImp038NPCatalogue
open scoped ENNReal

section SmallC

variable {n : ℕ}

def InsideRuleL (Cat : Catalogue (wordWidth 96 n)) (ctx : Section74Context n)
    (L : StaticData74 n) : Prop :=
  ∀ (σ : Store (wordWidth 96 n)) (p : Fin L.count),
    InsideEntryAtC ctx σ.memory L p → Cat smallInside74 σ

theorem insideEntryC_adequate {ctx : Section74Context n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count}
    (h : InsideEntryAtC ctx m L p) :
    regionBase n .bfsWork ≤ segBase n 27 + 9 * (n + 1) ∧
    segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n ∧
    MemSpec smallInside74 m fun c m' ↦
      (∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
        Holds m' (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
          (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb))) ∧
      FrameOn (fun x ↦ (130 ≤ x ∧ x < 151) ∨
        (segBase n 27 + 9 * (n + 1) ≤ x ∧
          x < segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card)) m m' ∧
      c ≤ 129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 +
        68 * (L.piece p).card + 109 := by
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  obtain ⟨lo, hi, top⟩ := insideAddr37 (n := n) (L.piece p).card kn
  have xHi : segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card <
      2 ^ wordWidth 96 n := by omega
  exact ⟨lo, xHi, smallInside74_static h.st h.c128 h.c129 lo xHi⟩

theorem smPre37_insideEntryC {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count)
    (hs : Small35 L ctx.Δ p)
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))) :
    MemSpec smPre37 m fun _ m' ↦ InsideEntryAtC ctx m' L p := by
  have hlt := pieceBdStart_lt_of_static h p
  exact MemSpec.mono (smPre37_spec h p ⟨L.pieceBdStart p, hlt⟩ rfl c180 c177 c178)
    fun _ _ ⟨_, _, _, _, _, _, c128, c129, st, _⟩ ↦ ⟨st, hs, c128, c129⟩

set_option maxHeartbeats 400000 in

theorem smPiece37_safeC {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} (hCat : InsideRuleL Cat ctx L)
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count)
    (hs : Small35 L ctx.Δ p) (hsq : ctx.Δ ^ 2 ≤ n)
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9)) :
    SafeAtG Cat smPiece37 m := by
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have hlt := pieceBdStart_lt_of_static h p
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin L.B, (i0 : ℕ) = L.pieceBdStart p := ⟨⟨_, hlt⟩, rfl⟩
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have kk : (L.piece p).card * (L.piece p).card ≤ n * n := Nat.mul_le_mul kn kn
  have big : 9 * (n + 1) + n * n + 17 ≤ seg n := by nlinarith
  have hpre := smPre37_spec h p i0 hi0 c180 c177 c178
  unfold smPiece37 smPost37
  refine SafeAtG.seq (smPre37_safe hpre) (PostOn.and37 (PostOn.of_memSpec hpre)
    (PostOn.of_memSpec (smPre37_insideEntryC h p hs c180 c177 c178))) ?_
  rintro m1 ⟨⟨c1, top, rep, d181, repC, hcov, htop, d128, d129, h1, F1, cost1⟩, ⟨_, entry⟩⟩
  have topPos : 0 < top := top_pos37_of_eq L ctx.graph ctx.Δ ctx.Δ i0 hs hsq htop
  have topN : top ≤ n := htop ▸ canonical_le_n L _ _ _ p
  obtain ⟨-, -, hin⟩ := insideEntryC_adequate entry
  refine SafeAtG.bind hin (SafeAtG.unit fun σ hσ ↦ hCat σ p (hσ ▸ entry)) ?_
  rintro c2 m2 ⟨-, f2, -⟩
  have F2 : FrameOn (smWp37 n) m m2 :=
    (F1.mono fun x hx ↦ smWp_sub37 hx).trans (f2.mono fun x hx ↦ by unfold smWp37 smWp; omega)
  have h2 : Static74 m2 ctx L := sm37_static h F2 fun x hx ↦ smWp37_sub (Or.inl hx)
  have repC2 : ∀ c : Fin top, Holds m2 (segBase n 27 + 8 * n + 9 + c) (rep c) := fun c ↦ by
    have cl : (c : ℕ) < n := lt_of_lt_of_le c.isLt topN
    exact (repC c).frameOn f2 (by omega) (by omega)
  have hmid := smMid37_spec h2 p i0 hi0 hsq rep topPos repC2 hcov htop
    (c180.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (c178.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (c179.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (d181.frameOn f2 (by omega) (by omega))
  exact SafeAtG.bind hmid (smMid37_safe hmid) fun _ _ _ ↦ smTail37_safe

theorem smBranch37_safeC {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} (hCat : InsideRuleL Cat ctx L)
    {m1 : Mem (wordWidth 96 n)} {p : Fin L.count}
    (cell187 : Holds m1 187 (if Small35 L ctx.Δ p then 1 else 0))
    (h1 : Static74 m1 ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (c180 : Holds m1 180 p) (c177 : Holds m1 177 (segBase n 27))
    (c178 : Holds m1 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m1 179 (segBase n 27 + 8 * n + 9)) :
    SafeAtG Cat (iteCell 187 skipStmt smPiece37) m1 := by
  have fit := segments_fit n
  have low := low_le_seg n
  refine SafeAtG.iteCell (by omega) cell187 ?_ ?_
  · intro _
    exact SafeAtG.of_realFree_memSpec skipStmt_realFree (skipStmt_spec m1)
  · intro hnz
    have hs : Small35 L ctx.Δ p := by
      by_contra hs
      simp only [hs, ↓reduceIte] at hnz
      exact hnz rfl
    exact smPiece37_safeC hCat h1 p hs hsq c180 c177 c178 c179

theorem smTest37_postC {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (I : SmInv37 ctx L m0 e0 (i + 1) m)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (i + 1)) :
    MemSpec smTest35 m fun k m1 ↦
      Holds m1 187 (if Small35 L ctx.Δ p then 1 else 0) ∧
      Static74 m1 ctx L ∧
      Holds m1 180 p ∧ Holds m1 177 (segBase n 27) ∧
      Holds m1 178 (segBase n 27 + 9 * (n + 1)) ∧ Holds m1 179 (segBase n 27 + 8 * n + 9) ∧
      FrameOn (smW37 n) m0 m1 ∧ k = 80 := by
  have h : Static74 m ctx L := sm37_static h0 I.frame fun x hx ↦ hx
  have hΔ : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  have fit := segments_fit n
  have low := low_le_seg n
  have c180m : Holds m 180 p := by
    rw [hp]
    exact I.c180
  refine MemSpec.mono (smTest35_spec h hΔ p I.c183 c180m) ?_
  rintro k m1 ⟨cell187, f1, hk⟩
  have F1 : FrameOn (smW37 n) m0 m1 :=
    I.frame.trans (f1.mono fun x hx ↦ by unfold smW37 smW; omega)
  exact ⟨cell187, sm37_static h0 F1 fun x hx ↦ hx, c180m.frameOn f1 (by omega) (by omega),
    I.c177.frameOn f1 (by omega) (by omega), I.c178.frameOn f1 (by omega) (by omega),
    I.c179.frameOn f1 (by omega) (by omega), F1, hk⟩

theorem smBody37_safeC {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} (hCat : InsideRuleL Cat ctx L)
    {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (I : SmInv37 ctx L m0 e0 (i + 1) m) :
    SafeAtG Cat smBody37 m := by
  have cn := (sm37_static h0 I.frame fun x hx ↦ hx).valid.count_le
  have ile := I.le
  obtain ⟨p, hp⟩ : ∃ p : Fin L.count, (p : ℕ) = L.count - (i + 1) :=
    ⟨⟨L.count - (i + 1), by omega⟩, rfl⟩
  rw [smBody37_eq_counters]
  refine SafeAtG.bind (smTest37_postC h0 hsq I p hp) smTest35_safe ?_
  rintro k1 m1 ⟨cell187, h1, c180, c177, c178, c179, -, -⟩
  exact SafeAtG.seq (P := fun _ ↦ True)
    (smBranch37_safeC hCat cell187 h1 hsq c180 c177 c178 c179)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ smCounters35_safe

theorem smLoop37_safeC {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} (hCat : InsideRuleL Cat ctx L)
    {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv37 ctx L m0 e0 i m) :
    SafeAtG Cat (whileCell 176 smBody37) m := by
  have fit := segments_fit n
  have low := low_le_seg n
  have pred : ∀ (j : ℕ) (m' : Mem (wordWidth 96 n)) (v : BitVec (wordWidth 96 n)),
      SmInv37 ctx L m0 e0 j m' →
      m' (BitVec.ofNat (wordWidth 96 n) 176) = some (.word v) → v ≠ 0 →
      ∃ j', j = j' + 1 := by
    intro j m' v J cell nz
    rcases j with _ | j'
    · have e := cell.symm.trans J.c176
      simp only [Option.some.injEq, Value.word.injEq] at e
      exact absurd (e.trans (by simp)) nz
    · exact ⟨j', rfl⟩
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ j, SmInv37 ctx L m0 e0 j m')
    (by omega) (fun _ ⟨_, J⟩ ↦ ⟨_, J.c176⟩) ?_ ?_ ⟨i, I⟩
  · rintro m' v ⟨j, J⟩ cell nz
    obtain ⟨j', rfl⟩ := pred j m' v J cell nz
    exact (PostOn.of_memSpec (smStep37 h0 hsq he j' m' J)).mono
      fun _ ⟨_, J'⟩ ↦ ⟨j', J'⟩
  · rintro m' v ⟨j, J⟩ cell nz
    obtain ⟨j', rfl⟩ := pred j m' v J cell nz
    exact smBody37_safeC hCat h0 hsq J

theorem small37_safeC {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} (hCat : InsideRuleL Cat ctx L)
    {m : Mem (wordWidth 96 n)} {e0 : ℕ}
    (h : Static74 m ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (c208 : Holds m 208 e0) (he : e0 < 2 ^ wordWidth 96 n) :
    SafeAtG Cat BeyondImp037NPSmallSafe.small37 m := by
  unfold BeyondImp037NPSmallSafe.small37
  exact SafeAtG.bind (small74Setup_spec h c208)
    (SafeAtG.of_realFree_memSpec small74Setup_realFree (small74Setup_spec h c208))
    fun _ _ ⟨I1, _⟩ ↦ smLoop37_safeC hCat h hsq he (smInv37_of_smInv35 (smInv35_of_smInv I1))

theorem bodyTail_safeC {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} (hCat : InsideRuleL Cat ctx L) {m5 : Mem (wordWidth 96 n)}
    (static5 : Static74 m5 ctx L) (hsq : ctx.Δ ^ 2 ≤ n) :
    SafeAtG Cat (.seq (copyWordCell dir74E dir74Ans)
      (.seq BeyondImp037Small.small37 sampler74Prologue)) m5 := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have cs := BeyondImp035NPTop.copyWordCell_memSpec (src := dir74E) (dst := dir74Ans)
    (by unfold dir74E; omega) (by unfold dir74Ans; omega) static5.dirs.E
  refine SafeAtG.bind cs
    (SafeAtG.of_realFree_memSpec (BeyondImp035NPTop.copyWordCell_realFree _ _) cs) ?_
  rintro k6 m6 ⟨-, rfl⟩
  have static6 : Static74 (cellUpdate m5 dir74Ans (.word (BitVec.ofNat _ ctx.E))) ctx L :=
    static5.cellUpdate_ans (by omega) _
  have ans6 : Holds (cellUpdate m5 dir74Ans (.word (BitVec.ofNat _ ctx.E))) 208 ctx.E :=
    cellUpdate_same _ _ _
  obtain ⟨hc, -, -⟩ := static5.small_hyps
  have sfit := segments_fit n
  have hE : ctx.E ≤ n := static5.E_eq ▸ sm_E_le hc
  have sm := small37_safeC hCat static6 hsq ans6 (by omega)
  rw [small37_eq_npPilot] at sm
  exact SafeAtG.seq (P := fun _ ↦ True) sm
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ BeyondImp035NPTop.SafeAtG.sampler74Prologue

theorem insideRuleL37 (point : Input n) (L : StaticData74 n) :
    InsideRuleL (BaselineEntry37 point) (main37Ctx point L) L :=
  fun σ p h ↦ insideRule37_baselineEntry37 point σ L p (insideEntryAt37_iff.mp h)

theorem bodyTail_safe37_viaC {point : Input n} {L : StaticData74 n} {m5 : Mem (wordWidth 96 n)}
    (static5 : Static74 m5 (main37Ctx point L) L) (main : smallFlag74 n (p37Delta n) = 0) :
    SafeAtG (BaselineEntry37 point) (.seq (copyWordCell dir74E dir74Ans)
      (.seq BeyondImp037Small.small37 sampler74Prologue)) m5 :=
  bodyTail_safeC (insideRuleL37 point L) static5 (p37t_main_sq_le main)

end SmallC

section Adequacy

variable {n : ℕ} {point : Input n}

theorem keysEntry38_spec {m : Mem (wordWidth 96 n)} (h : KeysEntry38 point m) :
    MemSpec (geomKeys74 128) m fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 (fun i ↦ halfCoordinates (point i))) ∧
      (geomSpanOk74 (fun i ↦ halfCoordinates (point i)) →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v)
          (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) ∧
      GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m' ∧ k ≤ 145 * (n + 1) :=
  geomKeys74_spec_word (C := 128) (by norm_num) h.setup.dir h.input

theorem produceEntry38_connected_spec {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry38 point m) (conn : (UDG.Spec.unitDiskGraph point).Connected) :
    MemSpec produce74 m fun k m' ↦ ∃ L : StaticData74 n,
      Static74 m' (main38Ctx point L) L ∧
      BfsReady74 (main38Ctx point L).point m' ∧
      L.B * p38Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      FrameOn (Produce74Frame n) m m' ∧
      k ≤ produceSteps38 n :=
  produce74_spec38 point h.setup.toSetupDir38 h.input h.ready h.main conn

theorem produceEntry38_disconnected_returns {m : Mem (wordWidth 96 n)}
    (h : ProduceEntry38 point m) (disc : ¬ (UDG.Spec.unitDiskGraph point).Connected)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ bfsSteps74 bs74CB n + 87 * n + 74 := by
  obtain ⟨k, e, hk⟩ := total74_exactDiameter bfs74_seeds (p38t_main_pos h.main) point 0
    (p38Delta n) h.setup.dir h.input h.ready disc tape c σ hσ
  refine ⟨k, ?_, hk⟩
  unfold produce74 produce74Front
  exact Exec.seqReturned (Exec.seqReturned e)

theorem produceEntry38_run {σ : Store (wordWidth 96 n)}
    (h : ProduceEntry38 point σ.memory) (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
        k ≤ bfsSteps74 bs74CB n + 87 * n + 74) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ k σ' L, Exec tape produce74 σ c k (.normal σ' c) ∧
        Static74 σ'.memory (main38Ctx point L) L ∧
        BfsReady74 (main38Ctx point L).point σ'.memory ∧
        L.B * p38Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) σ.memory σ'.memory ∧
        k ≤ produceSteps38 n) := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · obtain ⟨k, σ', run, L, st, rd, hB, fr, hk⟩ :=
      produceEntry38_connected_spec h conn tape c σ rfl
    exact .inr ⟨conn, k, σ', L, run, st, rd, hB, fr, hk⟩
  · exact .inl ⟨conn, produceEntry38_disconnected_returns h conn tape c σ rfl⟩

theorem produceEntry38_postOn {m : Mem (wordWidth 96 n)} (h : ProduceEntry38 point m) :
    PostOn produce74 m fun m' ↦ (UDG.Spec.unitDiskGraph point).Connected ∧
      ∃ L : StaticData74 n, Static74 m' (main38Ctx point L) L ∧
        BfsReady74 (main38Ctx point L).point m' ∧
        L.B * p38Delta n ≤ 24 * n * Nat.clog 2 (n + 2) ∧
        FrameOn (Produce74Frame n) m m' := by
  by_cases conn : (UDG.Spec.unitDiskGraph point).Connected
  · exact (PostOn.of_memSpec (produceEntry38_connected_spec h conn)).mono
      fun m' ⟨_, L, st, rd, hB, fr, _⟩ ↦ ⟨conn, L, st, rd, hB, fr⟩
  · intro tape c σ k σ' c' hm run
    obtain ⟨k₀, e, -⟩ := produceEntry38_disconnected_returns h conn tape c σ hm
    obtain ⟨-, e'⟩ := e.deterministic run
    cases e'

theorem allPairsEntry38_returns {m : Mem (wordWidth 96 n)} (h : AllPairsEntry38 point m)
    (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (hσ : σ.memory = m) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) ∧
      k ≤ n * (bfsSteps74 bs74CB n + 87 * n + 64) + 34 :=
  allPairs74_exactDiameter bfs74_seeds point 0 (p38Delta n) h.setup.dir h.input h.ready tape c σ hσ

theorem bfsEntryAtD_spec {Δ : ℕ} {m : Mem (wordWidth 96 n)} {mask : Fin n → ℕ}
    {k : ℕ} (h : BfsEntryAtD Δ point m mask k) (ctx : Section74Context n)
    (hpt : ctx.point = fun i ↦ halfCoordinates (point i)) (hΔ : ctx.Δ = Δ) :
    MemSpec bfs74 m fun c m' ↦
      (∀ u : Fin n, Holds m' (bfsDist74 n + u)
        (seedDist (maskedGraph ctx.graph mask) (maskSeeds mask) k u)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ bfsSteps74 bs74CB n := by
  refine bfs74_core.spec ctx m mask k h.depthFits h.maskLe ?_ ?_ ?_ h.depth h.marks
  · rw [hΔ]; exact h.dir
  · rw [hpt]; exact h.input
  · rw [hpt]; exact h.ready

theorem q5EntryAtC_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) {ctx : Section74Context n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (h : Q5EntryAtC ctx m L i p ord prev rowS) :
    MemSpec q5TypedPiece74 m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (queryConsts74 T C C1 ε n cU) ctx L prev ord (i + 1) p
        (∑ u ∈ L.piece p, (rowS u).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun u ↦ if u ∈ L.bd then [] else q.out u) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + q5TypedGlue74 :=
  BeyondImp035Step5.grow74Step5TypedAny_spec rep Cpos C1pos lin T cU ctx L i p
    ord prev rowS m h.npos h.hi h.st h.src h.canon h.stored h.scratch h.c178 h.c182 h.c175

theorem dict38 {m : Mem (wordWidth 96 n)} (h : KeysEntry38 point m)
    (ok : geomSpanOk74 (fun i ↦ halfCoordinates (point i)))
    (keys : ∀ v : Fin n,
      Holds m (bfsPrivate74 n + bp74Spare n + v)
        (geomKey74 (fun i ↦ halfCoordinates (point i)) v)) :
    SafeAtG (BaselineEntry38 point) (geomDictProg74 128) m :=
  SafeAtG.of_realFree_memSpec (by decide +kernel)
    (geomDictProg74_spec (C := 128) h.pos (by norm_num) h.setup.dir ok keys)

theorem insideRuleL38 (point : Input n) (L : StaticData74 n) :
    InsideRuleL (BaselineEntry38 point) (main38Ctx point L) L :=
  fun _σ p h ↦ .inside ⟨L, p, h⟩

theorem bodyTail_safe38 {L : StaticData74 n} {m5 : Mem (wordWidth 96 n)}
    (static5 : Static74 m5 (main38Ctx point L) L) (main : smallFlag74 n (p38Delta n) = 0) :
    SafeAtG (BaselineEntry38 point) (.seq (copyWordCell dir74E dir74Ans)
      (.seq BeyondImp037Small.small37 sampler74Prologue)) m5 :=
  bodyTail_safeC (insideRuleL38 point L) static5 (p38t_main_sq_le main)

end Adequacy

section Helpers

theorem top38_inputAt_of_same {w n I lo hi : ℕ} {m m' : Mem w} {p : Fin n → ℝ × ℝ}
    (h : InputAt m I p) (s : Same lo hi m m') (fit : I + 2 * n < 2 ^ w) (l : lo ≤ I)
    (u : I + 2 * n < hi) : InputAt m' I p :=
  ⟨(s.read (by omega) l (by omega)).trans h.size,
    fun j hj ↦ (s.read (by omega) (by omega) (by omega)).trans (h.coords j hj)⟩

theorem top38_inputAt_of_patch {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : Pr31PatchFrame 128 m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine ⟨(f _ (by omega) (by omega) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega) (by unfold dir74Bits; omega) (by unfold dir74Small; omega)).trans
      h.size, fun j hj ↦ ?_⟩
  exact (f _ (by omega) (by omega) (by unfold dir74Delta; omega) (by unfold dir74Rho; omega)
    (by unfold dir74A; omega) (by unfold dir74Bits; omega) (by unfold dir74Small; omega)).trans
      (h.coords j hj)

theorem top38_inputAt_of_extra {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {p : Fin n → ℝ × ℝ} (h : InputAt m (regionBase n .input) p) (f : FrameOn W31Extra m m') :
    InputAt m' (regionBase n .input) p := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  refine top38_inputAt_of_same h (su31_same_of_frameOn (lo := regionBase n .input)
    (hi := regionBase n .input + 2 * n + 1) f fun i li _ ↦ ?_) (by omega) le_rfl (by omega)
  unfold W31Extra
  omega

theorem top38_setupDir38X_of_geomKeys {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : SetupDir38X m n) (f : GeomKeys74Frame 128 (bfsPrivate74 n + bp74Spare n) n m m') :
    SetupDir38X m' n := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have hKB : cstackBase ≤ bfsPrivate74 n + bp74Spare n := by
    unfold cstackBase bfsPrivate74; omega
  have cs : cstackBase ≤ 2 ^ wordWidth 96 n := by unfold cstackBase; omega
  obtain ⟨s1, s2⟩ := f.same_dir (by norm_num) hKB
  have rd : ∀ a v, 192 ≤ a → a < 210 → Holds m a v → Holds m' a v := fun a v la ua hv ↦
    hv.of_same s1 (by omega) (by unfold low74Dir; omega) (by unfold dir74Disc; omega)
  refine ⟨⟨f.dir74 (by norm_num) hKB cs h.dir, rd _ _ (by decide) (by decide) h.width,
    rd _ _ (by decide) (by decide) h.rho, rd _ _ (by decide) (by decide) h.A,
    rd _ _ (by decide) (by decide) h.bits, rd _ _ (by decide) (by decide) h.small⟩, ?_⟩
  exact h.extra.of_same s2 (by unfold dir74Disc; omega) (by unfold cstackBase; omega)
    (by unfold cstackBase at cs; omega)

theorem pr38Patch_realFree : (pr38Patch 128).RealFree = true := rfl

end Helpers

section Prefix

variable {n : ℕ} {point : Input n}

theorem main37Body_safe38 {m : Mem (wordWidth 96 n)} (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v)))
    (ready : BfsReady74 (fun v ↦ halfCoordinates (point v)) m)
    (main : smallFlag74 n (p38Delta n) = 0) :
    SafeAtG (BaselineEntry38 point) main37Body m := by
  have pE : ProduceEntry38 point m := ⟨setup, input, ready, main⟩
  unfold main37Body
  refine SafeAtG.seq (SafeAtG.unit fun σ hσ ↦ .produce (hσ ▸ pE)) (produceEntry38_postOn pE) ?_
  rintro m5 ⟨-, L, static5, -, -, -⟩
  exact bodyTail_safe38 static5 main

theorem pairs38_safe_exact {m : Mem (wordWidth 96 n)} (h : AllPairsEntry38 point m) :
    SafeAtG (BaselineEntry38 point) (allPairs74 bfs74) m ∧
      ∀ (tape : BitTape) (c : ℕ) (σ : Store (wordWidth 96 n)) (k : ℕ)
        (out : Outcome (wordWidth 96 n)), σ.memory = m →
        Exec tape (allPairs74 bfs74) σ c k out → out = .returned (exactDiameter point) := by
  refine ⟨SafeAtG.unit fun σ hσ ↦ .pairs (hσ ▸ h), fun tape c σ k out hm run ↦ ?_⟩
  obtain ⟨k₀, e, -⟩ := allPairsEntry38_returns h tape c σ hm
  exact ((e.deterministic run).2).symm

theorem main37Dict_safe38 {m : Mem (wordWidth 96 n)} (kE : KeysEntry38 point m)
    (ok : geomSpanOk74 (fun v ↦ halfCoordinates (point v)))
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v)
      (geomKey74 (fun v ↦ halfCoordinates (point v)) v)) :
    SafeAtG (BaselineEntry38 point) main37Dict m := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have hn := kE.pos
  have ds := geomDictProg74_spec (C := 128) hn (by norm_num) kE.setup.dir ok keys
  unfold main37Dict
  refine SafeAtG.bind ds (dict38 kE ok keys) ?_
  rintro k3 m3 ⟨ready3, frame3, -⟩
  obtain ⟨same3, sameI, -⟩ := geomDict74_frame_regions frame3 (by norm_num)
  have setup3 : SetupDir38X m3 n := kE.setup.of_same same3 (by unfold cstackBase; omega)
  have input3 : InputAt m3 (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top38_inputAt_of_same kE.input sameI (by omega) le_rfl (by unfold bfsPrivate74; omega)
  have sf : smallFlag74 n (p38Delta n) ≤ 1 := by unfold smallFlag74; split_ifs <;> omega
  exact SafeAtG.iteHolds (by unfold dir74Small; omega) (by omega) setup3.small
    (fun main ↦ main37Body_safe38 setup3 input3 ready3 main) fun early ↦
      (pairs38_safe_exact ⟨hn, setup3, input3, ready3, early⟩).1

theorem main37Geom_safe38 {m : Mem (wordWidth 96 n)} (hn : 0 < n) (setup : SetupDir38X m n)
    (input : InputAt m (regionBase n .input) (fun v ↦ halfCoordinates (point v))) :
    SafeAtG (BaselineEntry38 point) main37Geom m := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have kE : KeysEntry38 point m := ⟨hn, setup, input⟩
  have ks := keysEntry38_spec kE
  unfold main37Geom
  refine SafeAtG.bind ks (SafeAtG.unit fun σ hσ ↦ .keys (hσ ▸ kE)) ?_
  rintro k2 m2 ⟨flag2, keys2, frame2, -⟩
  have setup2 := top38_setupDir38X_of_geomKeys setup frame2
  have input2 : InputAt m2 (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top38_inputAt_of_same input (frame2.same_regions (by norm_num)).1 (by omega) le_rfl
      (by unfold bfsPrivate74; omega)
  have gf : geomDiscFlag74 (fun v ↦ halfCoordinates (point v)) ≤ 1 := by
    unfold geomDiscFlag74; split_ifs <;> omega
  refine SafeAtG.iteHolds (by unfold dir74Disc; omega) (by omega) flag2 (fun h0 ↦ ?_)
    fun _ ↦ SafeAtG.retInf
  have ok := (geomDiscFlag74_eq_zero_iff _).mp h0
  exact main37Dict_safe38 ⟨hn, setup2, input2⟩ ok (keys2 ok)

theorem main38Prefix_safe (point : Input n) {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    SafeAtG (BaselineEntry38 point) main38Prefix initial.store.memory := by
  have fit := static74_fits n
  have low := low_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s1 := setup74_spec_init (C := 128) (C' := 128) (by norm_num) (by norm_num) init
  unfold main38Prefix prefixWith
  refine SafeAtG.bind s1
    (SafeAtG.unit fun σ hσ ↦ .setup (by rw [hσ]; exact initialState_inputAt init)) ?_
  rintro k1 m1 ⟨setup1, input1, -⟩
  have sp := pr31Patch_spec (C := 128) (by norm_num) setup1
  refine SafeAtG.bind sp (SafeAtG.of_realFree_memSpec rfl sp) ?_
  rintro kp mp ⟨setupP, frameP, -⟩
  have sx := setup31Extra_stage n mp setupP
  refine SafeAtG.bind sx (SafeAtG.of_realFree_memSpec rfl sx) ?_
  rintro kx mx ⟨extraX, frameX, -⟩
  have setupX : SetupDir31X mx n :=
    ⟨setupP.of_extraFrame frameX (by unfold cstackBase; omega), extraX⟩
  have sq := pr38Patch_spec_X' (C := 128) (by norm_num) setupX
  refine SafeAtG.bind sq (SafeAtG.of_realFree_memSpec pr38Patch_realFree sq) ?_
  rintro kq mq ⟨setupQ, frameQ, -⟩
  have inputQ : InputAt mq (regionBase n .input) (fun v ↦ halfCoordinates (point v)) :=
    top38_inputAt_of_patch (top38_inputAt_of_extra (top38_inputAt_of_patch input1 frameP) frameX)
      frameQ
  have cellQ : Holds mq dir74N n := setupQ.dir.1
  refine SafeAtG.iteCell (by unfold dir74N; omega) cellQ (fun _ ↦ SafeAtG.main74Zero)
    fun hv ↦ ?_
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hv (by subst h; rfl)
  exact main37Geom_safe38 hn setupQ inputQ

end Prefix

end BeyondImp038NPPrefix

namespace UDG.Ram

open BaselineAudit BeyondImp035Param BeyondImp035Partition BeyondImp037Param BeyondImp038Param
  BeyondImp038Stage BeyondImp038NPCatalogue BeyondImp038NPPrefix

section entries38

variable {n : ℕ} {point : Spec.Input n} {m e : Mem (wordWidth 96 n)}

theorem SetupDir38X.kept {w n : ℕ} {m e : Mem w} (h : SetupDir38X m n)
    (hw : WordsKept m e) : SetupDir38X e n :=
  ⟨⟨Dir74.kept h.dir hw, hw _ _ h.width, hw _ _ h.rho, hw _ _ h.A, hw _ _ h.bits, hw _ _ h.small⟩,
    Dir31Extra.kept h.extra hw⟩

theorem KeysEntry38.kept (h : KeysEntry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : KeysEntry38 point e :=
  ⟨h.pos, SetupDir38X.kept h.setup hw, InputAt.kept h.input hw hi⟩

theorem ProduceEntry38.kept (h : ProduceEntry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : ProduceEntry38 point e :=
  ⟨SetupDir38X.kept h.setup hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw, h.main⟩

theorem InsideEntry38.kept (h : InsideEntry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : InsideEntry38 point e := by
  obtain ⟨L, p, h⟩ := h
  exact ⟨L, p, Static74.kept h.st hw hi, h.small, hw _ _ h.c128, hw _ _ h.c129⟩

theorem AllPairsEntry38.kept (h : AllPairsEntry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : AllPairsEntry38 point e :=
  ⟨h.pos, SetupDir38X.kept h.setup hw, InputAt.kept h.input hw hi, BfsReady74.kept h.ready hw,
    h.early⟩

theorem BfsEntry38.kept (h : BfsEntry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : BfsEntry38 point e := by
  obtain ⟨mask, k, h⟩ := h
  exact ⟨mask, k, h.depthFits, h.maskLe, Dir74.kept h.dir hw, InputAt.kept h.input hw hi,
    BfsReady74.kept h.ready hw, hw _ _ h.depth, fun u ↦ hw _ _ (h.marks u)⟩

theorem RowEntry38.kept (h : RowEntry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : RowEntry38 point e := by
  obtain ⟨L, c, P, r, k, lo, hi', nbr, h⟩ := h
  exact ⟨L, c, P, r, k, lo, hi', nbr, Static74.kept h.st hw hi, BfsReady74.kept h.ready hw,
    h.rowsLo, h.rowsFit, h.hk, h.loFit, h.hiFit, hw _ _ h.wpCell, hw _ _ h.kCell, hw _ _ h.nbrCell,
    hw _ _ h.loCell, hw _ _ h.hiCell, hw _ _ h.cxCell, hw _ _ h.rcCell⟩

theorem Q5Entry38.kept (h : Q5Entry38 point m) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : Q5Entry38 point e := by
  obtain ⟨L, i, p, ord, prev, rowS, h⟩ := h
  exact ⟨L, i, p, ord, prev, rowS, h.npos, h.hi, h.hp, Static74.kept h.st hw hi,
    RowList74.kept h.src hw, h.canon, h.stored, PieceScratch74.kept h.scratch hw, hw _ _ h.c178,
    hw _ _ h.c182, hw _ _ h.c175⟩

end entries38

section units38

variable {n : ℕ} {point : Spec.Input n} {σ : Store (wordWidth 96 n)}

theorem BaselineEntry38.exists_unit {st : Stmt} (h : BaselineEntry38 point st σ) :
    ∃ u : NPUnit37, st = u.stmt := by
  cases h
  exacts [⟨.setup, rfl⟩, ⟨.keys, rfl⟩, ⟨.produce, rfl⟩, ⟨.inside, rfl⟩, ⟨.pairs, rfl⟩,
    ⟨.bfs, rfl⟩, ⟨.row, rfl⟩, ⟨.q5, rfl⟩]

theorem BaselineEntry38.erase {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ) :
    BaselineEntry38 point u.stmt (eraseU37 u σ) := by
  have hw : WordsKept σ.memory (eraseU37 u σ).memory := Store.wordsKept_eraseTo _ σ
  have hi : InputKept (u.inputBase n) n σ.memory (eraseU37 u σ).memory :=
    inputKept_eraseTo _ n σ
  cases u with
  | setup => exact .setup (SetupEntry.kept (BaselineEntry38.setup_inv h) hw hi)
  | keys => exact .keys (KeysEntry38.kept (BaselineEntry38.keys_inv h) hw hi)
  | produce => exact .produce (ProduceEntry38.kept (BaselineEntry38.produce_inv h) hw hi)
  | inside => exact .inside (InsideEntry38.kept (BaselineEntry38.inside_inv h) hw hi)
  | pairs => exact .pairs (AllPairsEntry38.kept (BaselineEntry38.pairs_inv h) hw hi)
  | bfs => exact .bfs (BfsEntry38.kept (BaselineEntry38.bfs_inv h) hw hi)
  | row => exact .row (RowEntry38.kept (BaselineEntry38.row_inv h) hw hi)
  | q5 => exact .q5 (Q5Entry38.kept (BaselineEntry38.q5_inv h) hw hi)

theorem BaselineEntry38.inputAt {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ) :
    InputAt σ.memory (u.inputBase n) (u.inputPoint point) := by
  cases u with
  | setup => exact BaselineEntry38.setup_inv h
  | keys => exact (BaselineEntry38.keys_inv h).input
  | produce => exact (BaselineEntry38.produce_inv h).input
  | inside =>
    obtain ⟨_, _, e⟩ := BaselineEntry38.inside_inv h
    exact e.st.input
  | pairs => exact (BaselineEntry38.pairs_inv h).input
  | bfs =>
    obtain ⟨_, _, e⟩ := BaselineEntry38.bfs_inv h
    exact e.input
  | row =>
    obtain ⟨L, _, _, _, _, _, _, _, e⟩ := BaselineEntry38.row_inv h
    have := e.st.input
    rw [(main38Ctx_policy_check point L).2.1] at this
    exact this
  | q5 =>
    obtain ⟨L, _, _, _, _, _, e⟩ := BaselineEntry38.q5_inv h
    have := e.st.input
    rw [(main38Ctx_policy_check point L).2.1] at this
    exact this

theorem BaselineEntry38.erase_reals {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ) :
    (eraseU37 u σ).Reals ⊆ {x | ∃ j, j < 2 * n ∧ x = inputCoord (u.inputPoint point) j} := by
  intro x hx
  rw [eraseU37, Store.reals_eraseTo] at hx
  obtain ⟨a, ⟨j, hj, rfl⟩, ha⟩ := hx
  have := (h.inputAt).coords j hj
  rw [ha] at this
  exact ⟨j, hj, (Value.real.inj (Option.some.inj this))⟩

theorem BaselineEntry38.setup_terminates
    (h : BaselineEntry38 point (setup74Program 128 128) σ) (tape : BitTape) (c : ℕ) :
    ∃ k σ', Exec tape (setup74Program 128 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := setupEntry_spec h.setup_inv tape c σ rfl
  exact ⟨k, σ', run⟩

theorem BaselineEntry38.keys_terminates (h : BaselineEntry38 point (geomKeys74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (geomKeys74 128) σ c k (.normal σ' c) := by
  obtain ⟨k, σ', run, -⟩ := keysEntry38_spec h.keys_inv tape c σ rfl
  exact ⟨k, σ', run⟩

theorem BaselineEntry38.produce_terminates (h : BaselineEntry38 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (∃ k, Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
      ∃ k σ', Exec tape produce74 σ c k (.normal σ' c) := by
  rcases produceEntry38_run h.produce_inv tape c with ⟨-, k, run, -⟩ | ⟨-, k, σ', -, run, -⟩
  · exact .inl ⟨k, run⟩
  · exact .inr ⟨k, σ', run⟩

theorem BaselineEntry38.inside_terminates (h : BaselineEntry38 point smallInside74 σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape smallInside74 σ c k (.normal σ' c) := by
  obtain ⟨L, p, e⟩ := h.inside_inv
  obtain ⟨-, -, spec⟩ := insideEntryC_adequate e
  obtain ⟨k, σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k, σ', run⟩

theorem BaselineEntry38.pairs_terminates (h : BaselineEntry38 point (allPairs74 bfs74) σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k, Exec tape (allPairs74 bfs74) σ c k (.returned (UDG.Spec.exactDiameter point)) := by
  obtain ⟨k, run, -⟩ := allPairsEntry38_returns h.pairs_inv tape c σ rfl
  exact ⟨k, run⟩

theorem BaselineEntry38.bfs_terminates (h : BaselineEntry38 point bfs74 σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape bfs74 σ c k (.normal σ' c) := by
  obtain ⟨mask, k, e⟩ := h.bfs_inv
  obtain ⟨k', σ', run, -⟩ :=
    bfsEntryAtD_spec e (Section74Context.ofInput point 0 (p38Delta n)) rfl rfl tape c σ rfl
  exact ⟨k', σ', run⟩

theorem BaselineEntry38.row_terminates
    (h : BaselineEntry38 point (rowReport bfs74 128) σ)
    (tape : BitTape) (c : ℕ) : ∃ k σ', Exec tape (rowReport bfs74 128) σ c k (.normal σ' c) := by
  obtain ⟨L, c', P, r, k, lo, hi, nbr, e⟩ := h.row_inv
  obtain ⟨k', σ', run, -⟩ := BeyondImp038NPRowSafe.rowEntryAtC_spec e tape c σ rfl
  exact ⟨k', σ', run⟩

theorem BaselineEntry38.q5_terminates (h : BaselineEntry38 point q5TypedPiece74 σ) :
    ∀ tape c, ∃ k σ', Exec tape q5TypedPiece74 σ c k (.normal σ' c) := by
  intro tape c
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  obtain ⟨k, σ', run, -⟩ :=
    q5EntryAtC_spec rep Cpos.le C1pos lin (fun _ ↦ 0) 0 e tape c σ rfl
  exact ⟨k, σ', run⟩

theorem BaselineEntry38.total {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ)
    (tape : BitTape) (c : ℕ) : ∃ k out, Exec tape u.stmt σ c k out := by
  cases u with
  | setup =>
    obtain ⟨k, σ', run⟩ := BaselineEntry38.setup_terminates h tape c
    exact ⟨k, _, run⟩
  | keys =>
    obtain ⟨k, σ', run⟩ := BaselineEntry38.keys_terminates h tape c
    exact ⟨k, _, run⟩
  | produce =>
    rcases BaselineEntry38.produce_terminates h tape c with ⟨k, run⟩ | ⟨k, σ', run⟩
    · exact ⟨k, _, run⟩
    · exact ⟨k, _, run⟩
  | inside =>
    obtain ⟨k, σ', run⟩ := BaselineEntry38.inside_terminates h tape c
    exact ⟨k, _, run⟩
  | pairs =>
    obtain ⟨k, run⟩ := BaselineEntry38.pairs_terminates h tape c
    exact ⟨k, _, run⟩
  | bfs =>
    obtain ⟨k, σ', run⟩ := BaselineEntry38.bfs_terminates h tape c
    exact ⟨k, _, run⟩
  | row =>
    obtain ⟨k, σ', run⟩ := BaselineEntry38.row_terminates h tape c
    exact ⟨k, _, run⟩
  | q5 =>
    obtain ⟨k, σ', run⟩ := BaselineEntry38.q5_terminates h tape c
    exact ⟨k, _, run⟩

theorem BaselineEntry38.isolation_ext {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ)
    {σ' : Store (wordWidth 96 n)} (ext : (eraseU37 u σ).Sub σ') (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU37 u σ) c k out₀ ∧ Exec tape u.stmt σ' c k out ∧
      Outcome.Sim (eraseU37 u σ) σ' out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ' c k' out' → k' = k ∧ out' = out := by
  obtain ⟨k, out₀, run₀⟩ := h.erase.total tape c
  obtain ⟨out, run, sim⟩ := run₀.sim ext
  exact ⟨k, out₀, out, run₀, run, sim, fun k' out' run' ↦ by
    obtain ⟨e₁, e₂⟩ := run.deterministic run'
    exact ⟨e₁.symm, e₂.symm⟩⟩

theorem BaselineEntry38.isolation {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ)
    (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape u.stmt (eraseU37 u σ) c k out₀ ∧ Exec tape u.stmt σ c k out ∧
      Outcome.Sim (eraseU37 u σ) σ out₀ out ∧
      ∀ k' out', Exec tape u.stmt σ c k' out' → k' = k ∧ out' = out :=
  h.isolation_ext (eraseU37_sub u σ) tape c

theorem BaselineEntry38.isolation_agree {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ)
    {σ₂ : Store (wordWidth 96 n)} (same : eraseU37 u σ = eraseU37 u σ₂) {tape : BitTape}
    {c k₁ k₂ : ℕ} {out₁ out₂ : Outcome (wordWidth 96 n)} (run₁ : Exec tape u.stmt σ c k₁ out₁)
    (run₂ : Exec tape u.stmt σ₂ c k₂ out₂) :
    k₁ = k₂ ∧ ∃ out₀, Outcome.Sim (eraseU37 u σ) σ out₀ out₁ ∧
      Outcome.Sim (eraseU37 u σ) σ₂ out₀ out₂ := by
  obtain ⟨k, out₀, out, run₀, -, sim, uniq⟩ := h.isolation_ext (eraseU37_sub u σ) tape c
  obtain ⟨k', out₀', out', run₀', -, sim', uniq'⟩ :=
    h.isolation_ext (σ' := σ₂) (by rw [same]; exact eraseU37_sub u σ₂) tape c
  obtain ⟨rfl, rfl⟩ := run₀.deterministic run₀'
  obtain ⟨rfl, rfl⟩ := uniq k₁ out₁ run₁
  obtain ⟨rfl, rfl⟩ := uniq' k₂ out₂ run₂
  exact ⟨rfl, out₀, sim, sim'⟩

theorem BaselineEntry38.isolation_reals {u : NPUnit37} (h : BaselineEntry38 point u.stmt σ)
    {tape : BitTape} {c k c' : ℕ} {σ' : Store (wordWidth 96 n)}
    (run : Exec tape u.stmt σ c k (.normal σ' c')) :
    ∃ τ', Exec tape u.stmt (eraseU37 u σ) c k (.normal τ' c') ∧ τ'.Sub σ' ∧
      τ'.Reals ⊆ σ'.Reals ∧
      σ'.Reals ⊆ τ'.Reals ∪ {x | (∃ r, σ'.reg r = σ.reg r ∧ σ.reg r = some (.real x)) ∨
        ∃ a, a ∉ u.footprint n ∧ σ'.memory a = σ.memory a ∧ σ.memory a = some (.real x)} := by
  obtain ⟨k₀, out₀, out, run₀, -, sim, uniq⟩ := h.isolation tape c
  obtain ⟨rfl, rfl⟩ := uniq k _ run
  cases out₀ with
  | returned r => cases sim
  | normal τ' c₀ =>
    obtain ⟨σ'', e, sub, fr⟩ := sim
    obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
    have r := Outcome.Sim.reals (τ := eraseU37 u σ) (σ := σ) (c := c') (c' := c') ⟨_, rfl, sub, fr⟩
    refine ⟨τ', run₀, sub, r.1, r.2.trans ?_⟩
    rintro x (hx | (⟨r, -, -, hs, hx⟩ | ⟨a, -, ha, hs, hx⟩))
    · exact .inl hx
    · exact .inr (.inl ⟨r, hs, hx⟩)
    · refine .inr (.inr ⟨a, fun mem ↦ ?_, hs, hx⟩)
      have := Store.eraseTo_real_iff.mpr ⟨mem, hx⟩
      rw [eraseU37] at ha
      rw [ha] at this
      cases this

theorem BaselineEntry38.produce_isolation (h : BaselineEntry38 point produce74 σ)
    (tape : BitTape) (c : ℕ) :
    (¬ (UDG.Spec.unitDiskGraph point).Connected ∧ ∃ k,
      Exec tape produce74 (eraseU37 .produce σ) c k
        (.returned (UDG.Spec.exactDiameter point)) ∧
      Exec tape produce74 σ c k (.returned (UDG.Spec.exactDiameter point))) ∨
    ((UDG.Spec.unitDiskGraph point).Connected ∧ ∃ k τ' σ',
      Exec tape produce74 (eraseU37 .produce σ) c k (.normal τ' c) ∧
      Exec tape produce74 σ c k (.normal σ' c) ∧ τ'.Sub σ') := by
  have hu : BaselineEntry38 point (NPUnit37.produce).stmt σ := h
  obtain ⟨k, out₀, out, run₀, run, sim, -⟩ := hu.isolation tape c
  have he : BaselineEntry38 point produce74 (eraseU37 .produce σ) := hu.erase
  rcases produceEntry38_run he.produce_inv tape c with ⟨disc, k₁, e₁, -⟩ | ⟨conn, k₁, τ', L, e₁, -⟩
  · obtain ⟨rfl, rfl⟩ := e₁.deterministic run₀
    refine .inl ⟨disc, k₁, e₁, ?_⟩
    have : out = .returned (UDG.Spec.exactDiameter point) := sim
    rw [← this]
    exact run
  · obtain ⟨rfl, rfl⟩ := e₁.deterministic run₀
    obtain ⟨σ', e, sub, -⟩ := sim
    rw [e] at run
    exact .inr ⟨conn, k₁, τ', σ', e₁, run, sub⟩

end units38

end UDG.Ram

namespace BeyondImp038NPPrefix

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp033Layout BeyondImp034Stage BeyondImp035Partition BeyondImp037Prefix
  BeyondImp035NPTop BeyondImp038Param BeyondImp038Stage BeyondImp038NPCatalogue
  BeyondImp038LoopCharge
open scoped ENNReal

def Prefix38Cases : Prop :=
  ∀ {n : ℕ} (point : Input n) {initial : MachineState (wordWidth 96 n)},
    initialState (wordWidth 96 n) point = some initial →
    (∀ tape, ∃ k, Exec tape main38Prefix initial.store 0 k (.returned (exactDiameter point))) ∨
    (∃ (k0 : ℕ) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
      (∀ tape, Exec tape main38Prefix initial.store 0 k0 (.normal σ0 0)) ∧ Main38At point σ0 L)

section MainBranch

theorem main38_mainBranch {n : ℕ} {point : Input n} {σ0 : Store (wordWidth 96 n)}
    {L : StaticData74 n} (M : Main38At point σ0 L) :
    ∀ᵐ tape ∂fairTape, ∃ (k : ℕ) (final : Store (wordWidth 96 n)) (cursor : ℕ)
      (t : Fin (table74Len (main38Ctx point L)) → Bool),
      Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor) ∧
      StoresTable final (regionBase n .table) t ∧
      ∃ k', Exec tape cont38 final cursor k' (.returned (exactDiameter point)) := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  have hspec : Loop38ChargedOn good38 (loopCost38 C C1 1 2000 16) :=
    loop38ChargedOn_concrete (cgP := 2000) (cgL := 16) le_rfl le_rfl rep Cpos.le C1pos lin
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main38Ctx point L) pos le
  filter_upwards [bernFamilyProgram_ae_terminates σ0 pos le fits apart room M.bern,
    bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room M.bern,
    stg31_ae_allCursors pos hMb (1 * (main38Ctx point L).Δ ^ 2)] with tape hterm hout hall
  obtain ⟨k, final, cursor, run⟩ := hterm
  have table : StoresTable final (regionBase n .table)
      (bernOutcomeVec n ((main38Ctx point L).Δ ^ 2) (table74Len (main38Ctx point L)) tape) :=
    fun j ↦ hout k final cursor run j j.isLt
  obtain ⟨σ1, midRun, ready, free⟩ := mn38_stageOn hspec point (good38_main point L) M
    ⟨0, pos⟩ _ tape k final cursor run table
  obtain ⟨k', hk'⟩ := stg31_next_returns hbw hMb hq hfit midRun ready
    (stg31_composeNext_seq _ _ _) free (hall cursor)
  exact ⟨k, final, cursor, _, run, table, k', hk'⟩

theorem main38Full_ae_exec (hCases : Prefix38Cases) {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    ∀ᵐ tape ∂fairTape, ∃ k,
      Exec tape main38Full initial.store 0 k (.returned (exactDiameter point)) := by
  rcases hCases point init with runs | ⟨k0, σ0, L, prefixRun, M⟩
  · refine ae_of_all _ fun tape ↦ ?_
    obtain ⟨k, e⟩ := runs tape
    exact ⟨k, Exec.seqReturned e⟩
  · filter_upwards [main38_mainBranch M] with tape h
    obtain ⟨k, final, cursor, t, run, -, k', hk'⟩ := h
    exact ⟨_, compose_seq_prefix_bernFamily prefixRun run hk'⟩

end MainBranch

section Cont

theorem cont38_safe (hRest : Cont38RestSafe (fun point ↦ BaselineEntry38 point)) {n : ℕ}
    {point : Input n} {σ0 : Store (wordWidth 96 n)} {L : StaticData74 n}
    (M : Main38At point σ0 L)
    (t : Fin (table74Len (main38Ctx point L)) → Bool) {tape : BitTape} {k cursor : ℕ}
    {final : Store (wordWidth 96 n)}
    (run : Exec tape (bernFamilyProgram low74Sampler) σ0 0 k (.normal final cursor))
    (table : StoresTable final (regionBase n .table) t) :
    SafeAtG (BaselineEntry38 point) cont38 final.memory := by
  obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
  obtain ⟨st, rd, ans, bits⟩ :=
    sampler74_after pos le M.bern M.static M.ready M.answer run t table
  have hb := word_big n
  have frame := bernFamilyProgram_frame pos le fits apart room M.bern run
  have dirX : Dir31Extra final.memory n :=
    Dir31Extra.of_frameOn M.extra frame (fun i l u h ↦ by
      have tv : regionBase n .table = 2 * seg n := rfl
      have low := low_le_seg n
      have e : low74Sampler = 32 := rfl
      rcases h with h | ⟨h, -⟩ <;> omega) (by omega)
  have base : Base31 (main38Ctx point L) L t _ final.memory := ⟨st, rd, bits, dirX, ans⟩
  obtain ⟨-, -, d3, -, -, d6, -, -, -, -⟩ := dirX
  have spec := draws34Prologue_spec (K := (main38Ctx point L).Δ ^ 2)
    st.dirs.dir.1 d6 st.dirs.rho d3
  obtain ⟨hq, hfit, hbw, hMb⟩ := mn34_sampler_hyps (main38Ctx point L) pos le
  unfold cont38
  refine SafeAtG.bind spec (SafeAtG.of_realFree_memSpec rfl spec) ?_
  rintro k1 m1 ⟨-, rfl⟩
  have base1 := mn31_base_frame base
    (draws34Mem_frame ((main38Ctx point L).Δ ^ 2) final.memory) fun a h ↦ h
  have params : SmpParams (draws34Mem ((main38Ctx point L).Δ ^ 2) final.memory) 128 n
      (lay31D n) := by
    refine ⟨?_, ?_⟩
    · unfold draws34Mem
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact cellUpdate_same _ _ _
    · show draws34Mem _ final.memory (BitVec.ofNat _ 129) = _
      unfold draws34Mem
      rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact cellUpdate_same _ _ _
  have hcount : draws34Mem ((main38Ctx point L).Δ ^ 2) final.memory
      (BitVec.ofNat _ (128 + 3)) =
      some (.word (BitVec.ofNat _ (1 * (main38Ctx point L).Δ ^ 2))) := by
    rw [one_mul]
    show draws34Mem _ final.memory (BitVec.ofNat _ 131) = _
    unfold draws34Mem
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact cellUpdate_same _ _ _
  have hptr : draws34Mem ((main38Ctx point L).Δ ^ 2) final.memory
      (BitVec.ofNat _ (128 + 4)) = some (.word (BitVec.ofNat _ (lay31Draws n))) := by
    show draws34Mem _ final.memory (BitVec.ofNat _ 132) = _
    unfold draws34Mem
    exact cellUpdate_same _ _ _
  refine SafeAtG.seq (SafeAtG.smpPreDraw hbw hMb hq hfit params hcount hptr)
    (PostOn.smpPreDraw hbw hMb hq hfit params hcount hptr) ?_
  rintro out ⟨l, hlen, inv⟩
  exact hRest point σ0 L M t _ base1 l out hlen inv

end Cont

section Assembly

theorem main38Full_execUG_ae (hRest : Cont38RestSafe (fun point ↦ BaselineEntry38 point))
    (hCases : Prefix38Cases) {n : ℕ} (point : Input n)
    {initial : MachineState (wordWidth 96 n)}
    (init : initialState (wordWidth 96 n) point = some initial) :
    ∀ᵐ tape ∂fairTape, ∀ (k : ℕ) (out : Outcome (wordWidth 96 n)),
      Exec tape main38Full initial.store 0 k out →
      ExecUG (BaselineEntry38 point) tape main38Full initial.store 0 k out := by
  have pre := main38Prefix_safe point init
  rcases hCases point init with runs | ⟨k0, σ0, L, prefixRun, M⟩
  · refine ae_of_all _ fun tape k out run ↦ ?_
    unfold main38Full main38 at run ⊢
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨k', e⟩ := runs tape
      exact absurd (e.deterministic r1).2 (by simp)
    | seqReturned r1 => exact .seqReturned (pre _ _ _ _ _ rfl r1)
  · obtain ⟨pos, le, fits, apart, room, -⟩ := M.sampler
    filter_upwards [bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room M.bern]
      with tape hout
    intro k out run
    unfold main38Full main38 at run ⊢
    cases run with
    | seqNormal r1 r2 =>
      obtain ⟨-, e⟩ := (prefixRun tape).deterministic r1
      obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
      refine .seqNormal (pre _ _ _ _ _ rfl r1) ?_
      cases r2 with
      | seqNormal r3 r4 =>
        exact .seqNormal (SafeAtG.bernFamily _ _ _ _ _ rfl r3)
          (cont38_safe hRest M _ r3 (fun j ↦ hout _ _ _ r3 j j.isLt) _ _ _ _ _ rfl r4)
      | seqReturned r3 => exact .seqReturned (SafeAtG.bernFamily _ _ _ _ _ rfl r3)
    | seqReturned r1 => exact .seqReturned (pre _ _ _ _ _ rfl r1)

theorem npAEReturns_main38Full (hRest : Cont38RestSafe (fun point ↦ BaselineEntry38 point))
    (hCases : Prefix38Cases) :
    NPAEReturns 96 (fun _ point ↦ BaselineEntry38 point) main38Full := by
  intro n point initial init
  filter_upwards [main38Full_ae_exec hCases point init,
    main38Full_execUG_ae hRest hCases point init] with tape h hU
  obtain ⟨k, run⟩ := h
  exact ⟨k, _, hU k _ run⟩

theorem npPrefixCover_main38Full (hRest : Cont38RestSafe (fun point ↦ BaselineEntry38 point))
    (hCases : Prefix38Cases) :
    NPPrefixCover 96 (fun _ point ↦ BaselineEntry38 point) main38Full :=
  npPrefixCover_of_aeReturns (npAEReturns_main38Full hRest hCases)

theorem baselineRelativeNP_main38Full_of
    (hRest : Cont38RestSafe (fun point ↦ BaselineEntry38 point)) (hCases : Prefix38Cases)
    (wf : main38Full.wellFormedB = true) (overU : Stmt.Over (· ∈ baseUnits37) main38Full) :
    BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry38 point) main38Full :=
  BaselineRelativeNP.of_aeReturns wf overU (fun _ point ↦ baselineEntry38_closed point)
    (npAEReturns_main38Full hRest hCases)

end Assembly

set_option maxRecDepth 10000000 in

theorem main38Full_wellFormedB : main38Full.wellFormedB = true := by decide +kernel

set_option maxRecDepth 10000000 in

theorem main38Full_overB : main38Full.overB baseUnits37 = true := by decide +kernel

theorem main38Full_over : Stmt.Over (· ∈ baseUnits37) main38Full :=
  Stmt.overB_iff.mp main38Full_overB

def TargetFields15_8 (code : UDG.Ram.Program) (K : ℕ) : Prop :=
  0 < K ∧
    (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
    (∀ n (point : Input n) tape steps time result,
      observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
    (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
    (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
    (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
    (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
    UDG.Improvement.UniformExpectedBound15_8 (expectedSteps code K)

theorem exactDiameterLasVegas15_8_iff_exists_fields :
    UDG.Improvement.ExactDiameterLasVegas15_8 ↔
      ∃ (code : UDG.Ram.Program) (K : ℕ), TargetFields15_8 code K :=
  Iff.rfl

theorem cont38RestSafe_holds : Cont38RestSafe (fun point ↦ BaselineEntry38 point) := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  exact BeyondImp038NPRowSafe.cont38RestSafe_main38 rep Cpos.le C1pos lin

theorem final15_8_np_of_rest (hRest : Cont38RestSafe (fun point ↦ BaselineEntry38 point))
    (hCases : Prefix38Cases) (hT : TargetFields15_8 main38Full.toProgram 96) :
    TargetFields15_8 main38Full.toProgram 96 ∧
      BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry38 point) main38Full :=
  ⟨hT, baselineRelativeNP_main38Full_of hRest hCases main38Full_wellFormedB main38Full_over⟩

theorem final15_8_np (hCases : Prefix38Cases) (hT : TargetFields15_8 main38Full.toProgram 96) :
    TargetFields15_8 main38Full.toProgram 96 ∧
      BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry38 point) main38Full :=
  final15_8_np_of_rest cont38RestSafe_holds hCases hT

theorem baselineRelativeNP_main38Full (hCases : Prefix38Cases) :
    BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry38 point) main38Full :=
  baselineRelativeNP_main38Full_of cont38RestSafe_holds hCases main38Full_wellFormedB
    main38Full_over

end BeyondImp038NPPrefix

#print axioms BeyondImp038NPPrefix.insideEntryC_adequate
#print axioms BeyondImp038NPPrefix.smPre37_insideEntryC
#print axioms BeyondImp038NPPrefix.smPiece37_safeC
#print axioms BeyondImp038NPPrefix.smBranch37_safeC
#print axioms BeyondImp038NPPrefix.smTest37_postC
#print axioms BeyondImp038NPPrefix.smBody37_safeC
#print axioms BeyondImp038NPPrefix.smLoop37_safeC
#print axioms BeyondImp038NPPrefix.small37_safeC
#print axioms BeyondImp038NPPrefix.bodyTail_safeC
#print axioms BeyondImp038NPPrefix.insideRuleL37
#print axioms BeyondImp038NPPrefix.bodyTail_safe37_viaC
#print axioms BeyondImp038NPPrefix.keysEntry38_spec
#print axioms BeyondImp038NPPrefix.produceEntry38_connected_spec
#print axioms BeyondImp038NPPrefix.produceEntry38_disconnected_returns
#print axioms BeyondImp038NPPrefix.produceEntry38_run
#print axioms BeyondImp038NPPrefix.produceEntry38_postOn
#print axioms BeyondImp038NPPrefix.allPairsEntry38_returns
#print axioms BeyondImp038NPPrefix.bfsEntryAtD_spec
#print axioms BeyondImp038NPPrefix.q5EntryAtC_spec
#print axioms BeyondImp038NPPrefix.dict38
#print axioms BeyondImp038NPPrefix.insideRuleL38
#print axioms BeyondImp038NPPrefix.bodyTail_safe38
#print axioms BeyondImp038NPPrefix.top38_setupDir38X_of_geomKeys
#print axioms BeyondImp038NPPrefix.pr38Patch_realFree
#print axioms BeyondImp038NPPrefix.main37Body_safe38
#print axioms BeyondImp038NPPrefix.pairs38_safe_exact
#print axioms BeyondImp038NPPrefix.main37Dict_safe38
#print axioms BeyondImp038NPPrefix.main37Geom_safe38
#print axioms BeyondImp038NPPrefix.main38Prefix_safe
#print axioms UDG.Ram.SetupDir38X.kept
#print axioms UDG.Ram.KeysEntry38.kept
#print axioms UDG.Ram.ProduceEntry38.kept
#print axioms UDG.Ram.InsideEntry38.kept
#print axioms UDG.Ram.AllPairsEntry38.kept
#print axioms UDG.Ram.BfsEntry38.kept
#print axioms UDG.Ram.RowEntry38.kept
#print axioms UDG.Ram.Q5Entry38.kept
#print axioms UDG.Ram.BaselineEntry38.exists_unit
#print axioms UDG.Ram.BaselineEntry38.erase
#print axioms UDG.Ram.BaselineEntry38.inputAt
#print axioms UDG.Ram.BaselineEntry38.erase_reals
#print axioms UDG.Ram.BaselineEntry38.setup_terminates
#print axioms UDG.Ram.BaselineEntry38.keys_terminates
#print axioms UDG.Ram.BaselineEntry38.produce_terminates
#print axioms UDG.Ram.BaselineEntry38.inside_terminates
#print axioms UDG.Ram.BaselineEntry38.pairs_terminates
#print axioms UDG.Ram.BaselineEntry38.bfs_terminates
#print axioms UDG.Ram.BaselineEntry38.row_terminates
#print axioms UDG.Ram.BaselineEntry38.q5_terminates
#print axioms UDG.Ram.BaselineEntry38.total
#print axioms UDG.Ram.BaselineEntry38.isolation_ext
#print axioms UDG.Ram.BaselineEntry38.isolation
#print axioms UDG.Ram.BaselineEntry38.isolation_agree
#print axioms UDG.Ram.BaselineEntry38.isolation_reals
#print axioms UDG.Ram.BaselineEntry38.produce_isolation
#print axioms BeyondImp038NPPrefix.main38_mainBranch
#print axioms BeyondImp038NPPrefix.main38Full_ae_exec
#print axioms BeyondImp038NPPrefix.cont38_safe
#print axioms BeyondImp038NPPrefix.main38Full_execUG_ae
#print axioms BeyondImp038NPPrefix.npAEReturns_main38Full
#print axioms BeyondImp038NPPrefix.npPrefixCover_main38Full
#print axioms BeyondImp038NPPrefix.baselineRelativeNP_main38Full_of
#print axioms BeyondImp038NPPrefix.main38Full_wellFormedB
#print axioms BeyondImp038NPPrefix.main38Full_overB
#print axioms BeyondImp038NPPrefix.main38Full_over
#print axioms BeyondImp038NPPrefix.exactDiameterLasVegas15_8_iff_exists_fields
#print axioms BeyondImp038NPPrefix.cont38RestSafe_holds
#print axioms BeyondImp038NPPrefix.final15_8_np_of_rest
#print axioms BeyondImp038NPPrefix.final15_8_np
#print axioms BeyondImp038NPPrefix.baselineRelativeNP_main38Full
