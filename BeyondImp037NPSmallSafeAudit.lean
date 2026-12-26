module

public import BeyondImp037SmPieceAudit
public import BeyondImp035NPSmallSafeAudit
public import BeyondImp033NPIsolationAudit
public import BeyondImp035NPIsolationAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037NPSmallSafe

open Finset UDG UDG.Ram BaselineAudit BeyondImp035Partition BeyondImp035Small
  BeyondImp035Flags BeyondImp035NPSmallSafe BeyondImp037Param BeyondImp037SmallTree
  BeyondImp037SmallDriver BeyondImp037SmallBridge BeyondImp037SmPiece

section RealFree

public theorem scProgram_realFree : scProgram.RealFree = true := rfl
public theorem smallCross74_realFree : smallCross74.RealFree = true := rfl
public theorem smPre37_realFree : smPre37.RealFree = true := rfl
public theorem smSetup37_realFree : smSetup37.RealFree = true := rfl
public theorem dict37Driver_realFree (E : ℕ) : (dict37Driver E).RealFree = true := rfl
public theorem srcLoop37_realFree (E : ℕ) : (srcLoop37 E).RealFree = true := rfl
public theorem smOutEval37_realFree (E : ℕ) : (smOutEval37 E).RealFree = true := rfl
public theorem smMid37_realFree : smMid37.RealFree = true := rfl
public theorem smMax37_realFree : smMax37.RealFree = true := rfl
public theorem smAnsUpd37_realFree (e src : ℕ) : (smAnsUpd37 e src).RealFree = true := rfl
public theorem smTail37_realFree : smTail37.RealFree = true := rfl
public theorem smPost37_realFree : smPost37.RealFree = true := rfl

public theorem smallInside74_not_realFree : smallInside74.RealFree = false := rfl

public theorem smPiece37_not_realFree : smPiece37.RealFree = false := rfl

public theorem smPiece37_over_inside : Stmt.Over (· = smallInside74) smPiece37 :=
  .seq (Stmt.over_of_realFree smPre37_realFree)
    (.seq (.unit rfl) (Stmt.over_of_realFree smPost37_realFree))

public theorem smTail37_gCheck : smTail37.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by
  decide

public theorem smallCross74_gCheck :
    smallCross74.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by
  decide

public theorem smPre37_gCheck_false :
    smPre37.gCheck (fun _ ↦ false, fun _ ↦ false) = false := by
  decide

public theorem smMid37_gCheck_false :
    smMid37.gCheck (fun _ ↦ false, fun _ ↦ false) = false := by
  decide

end RealFree

section Glue

variable {w : ℕ} {Cat : Catalogue w} {m : Mem w} {Q : ℕ → Mem w → Prop}

public theorem scProgram_safe (hs : MemSpec scProgram m Q) : SafeAtG Cat scProgram m :=
  SafeAtG.of_realFree_memSpec scProgram_realFree hs

public theorem smallCross74_safe (hs : MemSpec smallCross74 m Q) : SafeAtG Cat smallCross74 m :=
  SafeAtG.of_realFree_memSpec smallCross74_realFree hs

public theorem smallCross74_safe_any : SafeAtG Cat smallCross74 m :=
  SafeAtG.of_realFree_check smallCross74_realFree smallCross74_gCheck

public theorem smPre37_safe (hs : MemSpec smPre37 m Q) : SafeAtG Cat smPre37 m :=
  SafeAtG.of_realFree_memSpec smPre37_realFree hs

public theorem dict37Driver_safe {E : ℕ} (hs : MemSpec (dict37Driver E) m Q) :
    SafeAtG Cat (dict37Driver E) m :=
  SafeAtG.of_realFree_memSpec (dict37Driver_realFree E) hs

public theorem srcLoop37_safe {E : ℕ} (hs : MemSpec (srcLoop37 E) m Q) :
    SafeAtG Cat (srcLoop37 E) m :=
  SafeAtG.of_realFree_memSpec (srcLoop37_realFree E) hs

public theorem smOutEval37_safe {E : ℕ} (hs : MemSpec (smOutEval37 E) m Q) :
    SafeAtG Cat (smOutEval37 E) m :=
  SafeAtG.of_realFree_memSpec (smOutEval37_realFree E) hs

public theorem smMid37_safe (hs : MemSpec smMid37 m Q) : SafeAtG Cat smMid37 m :=
  SafeAtG.of_realFree_memSpec smMid37_realFree hs

public theorem smTail37_safe : SafeAtG Cat smTail37 m :=
  SafeAtG.of_realFree_check smTail37_realFree smTail37_gCheck

end Glue

section GlueSpec

variable {n : ℕ} {Cat : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
  {L : StaticData74 n} {m : Mem (wordWidth 96 n)}

public theorem smPre37_safe_spec (h : Static74 m ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p)
    (c180 : Holds m 180 p) (c177 : Holds m 177 (segBase n 27))
    (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))) : SafeAtG Cat smPre37 m :=
  smPre37_safe (smPre37_spec h p i0 hi0 c180 c177 c178)

public theorem smMid37_safe_spec (h : Static74 m ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p) (hsq : ctx.Δ ^ 2 ≤ n) {top : ℕ} (rep : Fin top → Fin n)
    (topPos : 0 < top)
    (repC : ∀ c : Fin top, Holds m (segBase n 27 + 8 * n + 9 + c) (rep c))
    (hcov : L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep))
    (htop : top = ((smOutside37 L p).image
      (BeyondImp037SmallPattern.projKey L ctx.graph ctx.Δ i0 (L.pieceBd p))).card)
    (c180 : Holds m 180 p) (c178 : Holds m 178 (segBase n 27 + 9 * (n + 1)))
    (c179 : Holds m 179 (segBase n 27 + 8 * n + 9)) (c181 : Holds m 181 top) :
    SafeAtG Cat smMid37 m :=
  smMid37_safe (smMid37_spec h p i0 hi0 hsq rep topPos repC hcov htop c180 c178 c179 c181)

end GlueSpec

section Cat

variable {n : ℕ}

@[expose] public def InsideRule37 (point : UDG.Spec.Input n)
    (Cat : Catalogue (wordWidth 96 n)) : Prop :=
  ∀ (σ : Store (wordWidth 96 n)) (L : StaticData74 n) (p : Fin L.count),
    InsideEntryAt37 point σ.memory L p → Cat smallInside74 σ

public inductive InsideCat37 (point : UDG.Spec.Input n) :
    Stmt → Store (wordWidth 96 n) → Prop
  | inside {σ : Store (wordWidth 96 n)} (L : StaticData74 n) (p : Fin L.count) :
      InsideEntryAt37 point σ.memory L p → InsideCat37 point smallInside74 σ

public theorem insideCat37_rule (point : UDG.Spec.Input n) :
    InsideRule37 point (InsideCat37 point) :=
  fun _ L p h ↦ .inside L p h

public theorem InsideCat37.inv {point : UDG.Spec.Input n} {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : InsideCat37 point st σ) :
    st = smallInside74 ∧ ∃ (L : StaticData74 n) (p : Fin L.count),
      InsideEntryAt37 point σ.memory L p := by
  cases h with
  | inside L p e => exact ⟨rfl, L, p, e⟩

end Cat

section Piece

variable {w : ℕ}

public theorem PostOn.and37 {st : Stmt} {m : Mem w} {P P' : Mem w → Prop} (h : PostOn st m P)
    (h' : PostOn st m P') : PostOn st m fun m' ↦ P m' ∧ P' m' :=
  fun tape c σ k σ' c' hm run ↦ ⟨h tape c σ k σ' c' hm run, h' tape c σ k σ' c' hm run⟩

variable {n : ℕ} {point : UDG.Spec.Input n} {L : StaticData74 n}

set_option maxHeartbeats 400000 in

public theorem smPiece37_safe {Cat : Catalogue (wordWidth 96 n)} (hCat : InsideRule37 point Cat)
    {m : Mem (wordWidth 96 n)} (h : Static74 m (main37Ctx point L) L) (p : Fin L.count)
    (hs : Small35 L (p37Delta n) p) (hsq : p37Delta n ^ 2 ≤ n)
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
    (PostOn.of_memSpec (smPiece37_inside_entry h p hs c180 c177 c178))) ?_
  rintro m1 ⟨⟨c1, top, rep, d181, repC, hcov, htop, d128, d129, h1, F1, cost1⟩, ⟨_, entry⟩⟩
  have topPos : 0 < top :=
    top_pos37_of_eq L (main37Ctx point L).graph (main37Ctx point L).Δ (main37Ctx point L).Δ i0 hs
      hsq htop
  have topN : top ≤ n := htop ▸ canonical_le_n L _ _ _ p

  obtain ⟨-, -, hin⟩ := insideEntry37_adequate entry
  refine SafeAtG.bind hin (SafeAtG.unit fun σ hσ ↦ hCat σ L p (hσ ▸ entry)) ?_
  rintro c2 m2 ⟨-, f2, -⟩
  have F2 : FrameOn (smWp37 n) m m2 :=
    (F1.mono fun x hx ↦ smWp_sub37 hx).trans (f2.mono fun x hx ↦ by unfold smWp37 smWp; omega)
  have h2 : Static74 m2 (main37Ctx point L) L := sm37_static h F2 fun x hx ↦ smWp37_sub (Or.inl hx)
  have repC2 : ∀ c : Fin top, Holds m2 (segBase n 27 + 8 * n + 9 + c) (rep c) := fun c ↦ by
    have cl : (c : ℕ) < n := lt_of_lt_of_le c.isLt topN
    exact (repC c).frameOn f2 (by omega) (by omega)

  have hmid := smMid37_spec h2 p i0 hi0 hsq rep topPos repC2 hcov htop
    (c180.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (c178.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (c179.frameOn F2 (by omega) (by unfold smWp37 smWp; omega))
    (d181.frameOn f2 (by omega) (by omega))
  exact SafeAtG.bind hmid (smMid37_safe hmid) fun _ _ _ ↦ smTail37_safe

public theorem smBranch37_safe {Cat : Catalogue (wordWidth 96 n)} (hCat : InsideRule37 point Cat)
    {m1 : Mem (wordWidth 96 n)} {p : Fin L.count}
    (cell187 : Holds m1 187 (if Small35 L (main37Ctx point L).Δ p then 1 else 0))
    (h1 : Static74 m1 (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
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
    have hs : Small35 L (main37Ctx point L).Δ p := by
      by_contra hs
      simp only [hs, ↓reduceIte] at hnz
      exact hnz rfl
    exact smPiece37_safe hCat h1 p hs (p37t_main_sq_le hmain) c180 c177 c178 c179

public theorem smBranch37_skip_noUnit {m1 : Mem w} (fits : 187 < 2 ^ w) (cell187 : Holds m1 187 0) :
    SafeAtG (fun _ _ ↦ False) (iteCell 187 skipStmt smPiece37) m1 := by
  refine SafeAtG.iteCell fits cell187 ?_ ?_
  · intro _
    exact SafeAtG.of_realFree_memSpec skipStmt_realFree (skipStmt_spec m1)
  · intro hnz
    exact absurd (by simp) hnz

end Piece

section Loop

@[expose] public def smBody37 : Stmt :=
  .seq smTest35
  (.seq (iteCell 187 skipStmt smPiece37)
  (.seq (addConstCell 180 180 1) (subConstCell 176 176 1)))

@[expose] public def small37 : Stmt := .seq small74Setup (whileCell 176 smBody37)

public theorem smBody37_eq_counters :
    smBody37 = .seq smTest35 (.seq (iteCell 187 skipStmt smPiece37) smCounters35) := rfl

variable {n : ℕ}

public structure SmInv37 (ctx : Section74Context n) (L : StaticData74 n)
    (m0 : Mem (wordWidth 96 n)) (e0 i : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  le : i ≤ L.count
  c176 : Holds m 176 i
  c180 : Holds m 180 (L.count - i)
  c177 : Holds m 177 (segBase n 27)
  c178 : Holds m 178 (segBase n 27 + 9 * (n + 1))
  c179 : Holds m 179 (segBase n 27 + 8 * n + 9)
  c183 : Holds m 183 (regionBase n .staticData + 12 * (n + 1) + 16)
  c208 : Holds m 208 (smAcc35 ctx L e0 (L.count - i))
  frame : FrameOn (smW37 n) m0 m

public theorem smInv37_of_smInv35 {ctx : Section74Context n} {L : StaticData74 n}
    {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ} (I : SmInv35 ctx L m0 e0 i m) :
    SmInv37 ctx L m0 e0 i m :=
  ⟨I.le, I.c176, I.c180, I.c177, I.c178, I.c179, I.c183, I.c208,
    I.frame.mono fun _ hx ↦ Or.inr hx⟩

set_option maxHeartbeats 400000 in

public theorem smStep37 {ctx : Section74Context n} {L : StaticData74 n}
    {m0 : Mem (wordWidth 96 n)} {e0 : ℕ} (h0 : Static74 m0 ctx L) (hsq : ctx.Δ ^ 2 ≤ n)
    (he : e0 < 2 ^ wordWidth 96 n) (i : ℕ) (m : Mem (wordWidth 96 n))
    (I : SmInv37 ctx L m0 e0 (i + 1) m) :
    MemSpec smBody37 m fun _ m' ↦ SmInv37 ctx L m0 e0 i m' := by
  have h : Static74 m ctx L := sm37_static h0 I.frame fun x hx ↦ hx
  have hv := h.valid
  obtain ⟨hc, -, -⟩ := h.small_hyps
  have cn := hv.count_le
  have ile := I.le
  have hΔ : ctx.Δ ≤ n := (Nat.le_self_pow (by norm_num) _).trans hsq
  obtain ⟨p, hp⟩ : ∃ p : Fin L.count, (p : ℕ) = L.count - (i + 1) :=
    ⟨⟨L.count - (i + 1), by omega⟩, rfl⟩
  have fit := segments_fit n
  have low := low_le_seg n
  have q2 := quadratic_le_seg n
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have hacc := smAcc35_le (L := L) hc e0 (L.count - (i + 1))
  have hacc_lt : smAcc35 ctx L e0 (L.count - (i + 1)) < 2 ^ wordWidth 96 n := by
    have : max e0 n < 2 ^ wordWidth 96 n := max_lt he (by omega)
    omega
  have c180m : Holds m 180 p := by
    rw [hp]
    exact I.c180
  unfold smBody37
  refine MemSpec.bind (smTest35_spec h hΔ p I.c183 c180m) ?_
  rintro k1 m1 ⟨cell187, f1, rfl⟩
  have F1 : FrameOn (smW37 n) m0 m1 :=
    I.frame.trans (f1.mono fun x hx ↦ by unfold smW37 smW; omega)
  have h1 : Static74 m1 ctx L := sm37_static h0 F1 fun x hx ↦ hx
  have c180 : Holds m1 180 p := c180m.frameOn f1 (by omega) (by omega)
  have c177 := I.c177.frameOn f1 (by omega) (by omega)
  have c178 := I.c178.frameOn f1 (by omega) (by omega)
  have c179 := I.c179.frameOn f1 (by omega) (by omega)
  have c208 := I.c208.frameOn f1 (by omega) (by omega)
  refine MemSpec.bind (Q₁ := fun _ m' ↦ Holds m' 208 (smAcc35 ctx L e0 (L.count - i)) ∧
      FrameOn (fun x ↦ smWp37 n x ∨ x = 208) m1 m') ?_ ?_
  · by_cases hs : Small35 L ctx.Δ p
    · rw [ite_eq_left hs] at cell187
      refine MemSpec.iteCell_nonzero cell187 (ofNat_word_ne_zero (by norm_num) (by omega))
        (MemSpec.mono (smPiece37_spec h1 p hs hsq c180 c177 c178 c179 c208 hacc_lt) ?_)
      rintro k m' ⟨h208, f, -⟩
      refine ⟨?_, f⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc35_succ, ite_eq_left hs, hp]
      exact h208
    · rw [ite_eq_right hs] at cell187
      refine MemSpec.iteCell_zero (by rw [cell187]; rfl) (MemSpec.mono (skipStmt_spec m1) ?_)
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨?_, FrameOn.refl _ _⟩
      rw [show L.count - i = (p : ℕ) + 1 by omega, smAcc35_succ, ite_eq_right hs, hp]
      exact c208
  · rintro k2 m2 ⟨h208, f2⟩
    have F2 : FrameOn (fun x ↦ (184 ≤ x ∧ x < 188) ∨ smWp37 n x ∨ x = 208) m m2 :=
      (f1.mono fun x hx ↦ Or.inl hx).trans (f2.mono fun x hx ↦ Or.inr hx)
    have j180 : Holds m2 180 (L.count - (i + 1)) :=
      I.c180.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j176 : Holds m2 176 (i + 1) :=
      I.c176.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j177 := I.c177.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j178 := I.c178.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j179 := I.c179.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have j183 := I.c183.frameOn F2 (by omega) (by unfold smWp37 smWp; omega)
    have Fm : FrameOn (smW37 n) m0 m2 := I.frame.trans (F2.mono fun x hx ↦ by
      rcases hx with hx | hx
      · unfold smW37 smW; omega
      · exact smWp37_sub hx)
    mstep addConstCell_spec j180
    mlast subConstCell_spec (by vr_read j176)
    refine ⟨by omega, by vr_val, by vr_val, by vr_read j177, by vr_read j178, by vr_read j179,
      by vr_read j183, by vr_read h208, ?_⟩
    exact (Fm.update (by omega) (by unfold smW37 smW; omega)).update (by omega)
      (by unfold smW37 smW; omega)

variable {point : UDG.Spec.Input n} {L : StaticData74 n}

private theorem ofNat_inj_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

public theorem smTest37_post {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
    (I : SmInv37 (main37Ctx point L) L m0 e0 (i + 1) m)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (i + 1)) :
    MemSpec smTest35 m fun k m1 ↦
      Holds m1 187 (if Small35 L (main37Ctx point L).Δ p then 1 else 0) ∧
      Static74 m1 (main37Ctx point L) L ∧
      Holds m1 180 p ∧ Holds m1 177 (segBase n 27) ∧
      Holds m1 178 (segBase n 27 + 9 * (n + 1)) ∧ Holds m1 179 (segBase n 27 + 8 * n + 9) ∧
      FrameOn (smW37 n) m0 m1 ∧ k = 80 := by
  have h : Static74 m (main37Ctx point L) L := sm37_static h0 I.frame fun x hx ↦ hx
  have hΔ : (main37Ctx point L).Δ ≤ n :=
    (Nat.le_self_pow (by norm_num) _).trans (p37t_main_sq_le hmain)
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

public theorem smBody37_safe {Cat : Catalogue (wordWidth 96 n)} (hCat : InsideRule37 point Cat)
    {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
    (I : SmInv37 (main37Ctx point L) L m0 e0 (i + 1) m) :
    SafeAtG Cat smBody37 m := by
  have cn := (sm37_static h0 I.frame fun x hx ↦ hx).valid.count_le
  have ile := I.le
  obtain ⟨p, hp⟩ : ∃ p : Fin L.count, (p : ℕ) = L.count - (i + 1) :=
    ⟨⟨L.count - (i + 1), by omega⟩, rfl⟩
  rw [smBody37_eq_counters]
  refine SafeAtG.bind (smTest37_post h0 hmain I p hp) smTest35_safe ?_
  rintro k1 m1 ⟨cell187, h1, c180, c177, c178, c179, -, -⟩
  exact SafeAtG.seq (P := fun _ ↦ True)
    (smBranch37_safe hCat cell187 h1 hmain c180 c177 c178 c179)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ smCounters35_safe

public theorem smLoop37_safe {Cat : Catalogue (wordWidth 96 n)} (hCat : InsideRule37 point Cat)
    {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
    (he : e0 < 2 ^ wordWidth 96 n) (I : SmInv37 (main37Ctx point L) L m0 e0 i m) :
    SafeAtG Cat (whileCell 176 smBody37) m := by
  have fit := segments_fit n
  have low := low_le_seg n
  have pred : ∀ (j : ℕ) (m' : Mem (wordWidth 96 n)) (v : BitVec (wordWidth 96 n)),
      SmInv37 (main37Ctx point L) L m0 e0 j m' →
      m' (BitVec.ofNat (wordWidth 96 n) 176) = some (.word v) → v ≠ 0 →
      ∃ j', j = j' + 1 := by
    intro j m' v J cell nz
    rcases j with _ | j'
    · have e := cell.symm.trans J.c176
      simp only [Option.some.injEq, Value.word.injEq] at e
      exact absurd (e.trans (by simp)) nz
    · exact ⟨j', rfl⟩
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ j, SmInv37 (main37Ctx point L) L m0 e0 j m')
    (by omega) (fun _ ⟨_, J⟩ ↦ ⟨_, J.c176⟩) ?_ ?_ ⟨i, I⟩
  · rintro m' v ⟨j, J⟩ cell nz
    obtain ⟨j', rfl⟩ := pred j m' v J cell nz
    exact (PostOn.of_memSpec (smStep37 h0 (p37t_main_sq_le hmain) he j' m' J)).mono
      fun _ ⟨_, J'⟩ ↦ ⟨j', J'⟩
  · rintro m' v ⟨j, J⟩ cell nz
    obtain ⟨j', rfl⟩ := pred j m' v J cell nz
    exact smBody37_safe hCat h0 hmain J

public theorem small37_safe {Cat : Catalogue (wordWidth 96 n)} (hCat : InsideRule37 point Cat)
    {m : Mem (wordWidth 96 n)} {e0 : ℕ}
    (h : Static74 m (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
    (c208 : Holds m 208 e0) (he : e0 < 2 ^ wordWidth 96 n) :
    SafeAtG Cat small37 m := by
  unfold small37
  exact SafeAtG.bind (small74Setup_spec h c208)
    (SafeAtG.of_realFree_memSpec small74Setup_realFree (small74Setup_spec h c208))
    fun _ _ ⟨I1, _⟩ ↦ smLoop37_safe hCat h hmain he (smInv37_of_smInv35 (smInv35_of_smInv I1))

public theorem smTest37_excludes_inside {m0 m : Mem (wordWidth 96 n)} {e0 i : ℕ}
    (h0 : Static74 m0 (main37Ctx point L) L) (hmain : smallFlag74 n (p37Delta n) = 0)
    (I : SmInv37 (main37Ctx point L) L m0 e0 (i + 1) m)
    (p : Fin L.count) (hp : (p : ℕ) = L.count - (i + 1))
    (hs : ¬ Small35 L (p37Delta n) p) :
    PostOn smTest35 m fun m1 ↦ Holds m1 187 0 ∧
      SafeAtG (fun _ _ ↦ False) (iteCell 187 skipStmt smPiece37) m1 ∧
      ∀ m' : Mem (wordWidth 96 n), ¬ InsideEntryAt37 point m' L p := by
  have fit := segments_fit n
  have low := low_le_seg n
  refine (PostOn.of_memSpec (smTest37_post h0 hmain I p hp)).mono ?_
  rintro m1 ⟨_, cell187, -⟩
  have hs' : ¬ Small35 L (main37Ctx point L).Δ p := hs
  simp only [hs', ↓reduceIte] at cell187
  exact ⟨cell187, smBranch37_skip_noUnit (by omega) cell187, fun _ ↦ bn10_guard hs⟩

public theorem bn10_stale_skip {m1 : Mem (wordWidth 96 n)} {p p' : Fin L.count}
    (hs : ¬ Small35 L (p37Delta n) p) (cell187 : Holds m1 187 0)
    (stale : InsideEntryAt37 point m1 L p') :
    SafeAtG (fun _ _ ↦ False) (iteCell 187 skipStmt smPiece37) m1 ∧ p' ≠ p := by
  have fit := segments_fit n
  have low := low_le_seg n
  refine ⟨smBranch37_skip_noUnit (by omega) cell187, ?_⟩
  rintro rfl
  exact hs stale.small

public theorem insideEntry37_piece_eq {m1 : Mem (wordWidth 96 n)} {p p' : Fin L.count}
    (c128 : Holds m1 128 p) (e : InsideEntryAt37 point m1 L p') : p' = p := by
  have fit := segments_fit n
  have low := low_le_seg n
  have cn := e.st.valid.count_le
  have e128 := c128.symm.trans e.c128
  simp only [Option.some.injEq, Value.word.injEq] at e128
  exact Fin.ext (ofNat_inj_of_lt (by have := p'.isLt; omega) (by have := p.isLt; omega)
    e128.symm)

end Loop

section Isolation

variable {n : ℕ} {point : UDG.Spec.Input n}

@[expose] public def insideFootprint37 (n : ℕ) : Set (BitVec (wordWidth 96 n)) :=
  inputCells (wordWidth 96 n) (regionBase n .input) n

@[expose] public noncomputable def eraseIn37 (σ : Store (wordWidth 96 n)) :
    Store (wordWidth 96 n) :=
  σ.eraseTo (insideFootprint37 n)

public theorem eraseIn37_sub (σ : Store (wordWidth 96 n)) : (eraseIn37 σ).Sub σ :=
  Store.eraseTo_sub _ σ

public theorem eraseIn37_eq_eraseU35 (σ : Store (wordWidth 96 n)) :
    eraseIn37 σ = eraseU35 .sm σ := rfl

public theorem insideEntry37_kept {m e : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} (h : InsideEntryAt37 point m L p) (hw : WordsKept m e)
    (hi : InputKept (regionBase n .input) n m e) : InsideEntryAt37 point e L p :=
  ⟨Static74.kept h.st hw hi, h.small, hw _ _ h.c128, hw _ _ h.c129⟩

public theorem insideEntry37_erase {σ : Store (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} (h : InsideEntryAt37 point σ.memory L p) :
    InsideEntryAt37 point (eraseIn37 σ).memory L p :=
  insideEntry37_kept h (Store.wordsKept_eraseTo _ σ) (inputKept_eraseTo _ n σ)

public theorem InsideCat37.erase {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) : InsideCat37 point st (eraseIn37 σ) := by
  cases h with
  | inside L p e => exact .inside L p (insideEntry37_erase e)

public theorem insideEntry37_inputAt {m : Mem (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} (h : InsideEntryAt37 point m L p) :
    InputAt m (regionBase n .input) (fun i ↦ halfCoordinates (point i)) :=
  h.st.input

public theorem InsideCat37.erase_reals {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) :
    (eraseIn37 σ).Reals ⊆
      {x | ∃ j, j < 2 * n ∧ x = inputCoord (fun i ↦ halfCoordinates (point i)) j} := by
  obtain ⟨-, L, p, e⟩ := h.inv
  intro x hx
  rw [eraseIn37, Store.reals_eraseTo] at hx
  obtain ⟨a, ⟨j, hj, rfl⟩, ha⟩ := hx
  have := (insideEntry37_inputAt e).coords j hj
  rw [ha] at this
  exact ⟨j, hj, Value.real.inj (Option.some.inj this)⟩

public theorem insideEntry37_terminates {σ : Store (wordWidth 96 n)} {L : StaticData74 n}
    {p : Fin L.count} (h : InsideEntryAt37 point σ.memory L p) (tape : BitTape) (c : ℕ) :
    ∃ k σ', Exec tape smallInside74 σ c k (.normal σ' c) := by
  obtain ⟨-, -, spec⟩ := insideEntry37_adequate h
  obtain ⟨k, σ', run, -⟩ := spec tape c σ rfl
  exact ⟨k, σ', run⟩

public theorem InsideCat37.total {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) (tape : BitTape) (c : ℕ) : ∃ k out, Exec tape st σ c k out := by
  obtain ⟨rfl, L, p, e⟩ := h.inv
  obtain ⟨k, σ', run⟩ := insideEntry37_terminates e tape c
  exact ⟨k, _, run⟩

public theorem InsideCat37.isolation_ext {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) {σ' : Store (wordWidth 96 n)} (ext : (eraseIn37 σ).Sub σ')
    (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape st (eraseIn37 σ) c k out₀ ∧ Exec tape st σ' c k out ∧
      Outcome.Sim (eraseIn37 σ) σ' out₀ out ∧
      ∀ k' out', Exec tape st σ' c k' out' → k' = k ∧ out' = out := by
  obtain ⟨k, out₀, run₀⟩ := h.erase.total tape c
  obtain ⟨out, run, sim⟩ := run₀.sim ext
  exact ⟨k, out₀, out, run₀, run, sim, fun k' out' run' ↦ by
    obtain ⟨e₁, e₂⟩ := run.deterministic run'
    exact ⟨e₁.symm, e₂.symm⟩⟩

public theorem InsideCat37.isolation {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) (tape : BitTape) (c : ℕ) :
    ∃ k out₀ out, Exec tape st (eraseIn37 σ) c k out₀ ∧ Exec tape st σ c k out ∧
      Outcome.Sim (eraseIn37 σ) σ out₀ out ∧
      ∀ k' out', Exec tape st σ c k' out' → k' = k ∧ out' = out :=
  h.isolation_ext (eraseIn37_sub σ) tape c

public theorem InsideCat37.isolation_agree {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) {σ₂ : Store (wordWidth 96 n)}
    (same : eraseIn37 σ = eraseIn37 σ₂) {tape : BitTape}
    {c k₁ k₂ : ℕ} {out₁ out₂ : Outcome (wordWidth 96 n)} (run₁ : Exec tape st σ c k₁ out₁)
    (run₂ : Exec tape st σ₂ c k₂ out₂) :
    k₁ = k₂ ∧ ∃ out₀, Outcome.Sim (eraseIn37 σ) σ out₀ out₁ ∧
      Outcome.Sim (eraseIn37 σ) σ₂ out₀ out₂ := by
  obtain ⟨k, out₀, out, run₀, -, sim, uniq⟩ := h.isolation_ext (eraseIn37_sub σ) tape c
  obtain ⟨k', out₀', out', run₀', -, sim', uniq'⟩ :=
    h.isolation_ext (σ' := σ₂) (by rw [same]; exact eraseIn37_sub σ₂) tape c
  obtain ⟨rfl, rfl⟩ := run₀.deterministic run₀'
  obtain ⟨rfl, rfl⟩ := uniq k₁ out₁ run₁
  obtain ⟨rfl, rfl⟩ := uniq' k₂ out₂ run₂
  exact ⟨rfl, out₀, sim, sim'⟩

public theorem InsideCat37.isolation_reals {st : Stmt} {σ : Store (wordWidth 96 n)}
    (h : InsideCat37 point st σ) {tape : BitTape} {c k c' : ℕ} {σ' : Store (wordWidth 96 n)}
    (run : Exec tape st σ c k (.normal σ' c')) :
    ∃ τ', Exec tape st (eraseIn37 σ) c k (.normal τ' c') ∧ τ'.Sub σ' ∧
      τ'.Reals ⊆ σ'.Reals ∧
      σ'.Reals ⊆ τ'.Reals ∪ {x | (∃ r, σ'.reg r = σ.reg r ∧ σ.reg r = some (.real x)) ∨
        ∃ a, a ∉ insideFootprint37 n ∧ σ'.memory a = σ.memory a ∧
          σ.memory a = some (.real x)} := by
  obtain ⟨k₀, out₀, out, run₀, -, sim, uniq⟩ := h.isolation tape c
  obtain ⟨rfl, rfl⟩ := uniq k _ run
  cases out₀ with
  | returned r => cases sim
  | normal τ' c₀ =>
    obtain ⟨σ'', e, sub, fr⟩ := sim
    obtain ⟨rfl, rfl⟩ := Outcome.normal.inj e
    have r := Outcome.Sim.reals (τ := eraseIn37 σ) (σ := σ) (c := c') (c' := c')
      ⟨_, rfl, sub, fr⟩
    refine ⟨τ', run₀, sub, r.1, r.2.trans ?_⟩
    rintro x (hx | (⟨r, -, -, hs, hx⟩ | ⟨a, -, ha, hs, hx⟩))
    · exact .inl hx
    · exact .inr (.inl ⟨r, hs, hx⟩)
    · refine .inr (.inr ⟨a, fun mem ↦ ?_, hs, hx⟩)
      have := Store.eraseTo_real_iff.mpr ⟨mem, hx⟩
      rw [eraseIn37] at ha
      rw [ha] at this
      cases this

end Isolation

end BeyondImp037NPSmallSafe

#print axioms BeyondImp037NPSmallSafe.scProgram_realFree
#print axioms BeyondImp037NPSmallSafe.smallCross74_realFree
#print axioms BeyondImp037NPSmallSafe.smPre37_realFree
#print axioms BeyondImp037NPSmallSafe.smSetup37_realFree
#print axioms BeyondImp037NPSmallSafe.dict37Driver_realFree
#print axioms BeyondImp037NPSmallSafe.srcLoop37_realFree
#print axioms BeyondImp037NPSmallSafe.smOutEval37_realFree
#print axioms BeyondImp037NPSmallSafe.smMid37_realFree
#print axioms BeyondImp037NPSmallSafe.smMax37_realFree
#print axioms BeyondImp037NPSmallSafe.smAnsUpd37_realFree
#print axioms BeyondImp037NPSmallSafe.smTail37_realFree
#print axioms BeyondImp037NPSmallSafe.smPost37_realFree
#print axioms BeyondImp037NPSmallSafe.smallInside74_not_realFree
#print axioms BeyondImp037NPSmallSafe.smPiece37_not_realFree
#print axioms BeyondImp037NPSmallSafe.smPiece37_over_inside
#print axioms BeyondImp037NPSmallSafe.smTail37_gCheck
#print axioms BeyondImp037NPSmallSafe.smallCross74_gCheck
#print axioms BeyondImp037NPSmallSafe.smPre37_gCheck_false
#print axioms BeyondImp037NPSmallSafe.smMid37_gCheck_false
#print axioms BeyondImp037NPSmallSafe.scProgram_safe
#print axioms BeyondImp037NPSmallSafe.smallCross74_safe
#print axioms BeyondImp037NPSmallSafe.smallCross74_safe_any
#print axioms BeyondImp037NPSmallSafe.smPre37_safe
#print axioms BeyondImp037NPSmallSafe.dict37Driver_safe
#print axioms BeyondImp037NPSmallSafe.srcLoop37_safe
#print axioms BeyondImp037NPSmallSafe.smOutEval37_safe
#print axioms BeyondImp037NPSmallSafe.smMid37_safe
#print axioms BeyondImp037NPSmallSafe.smTail37_safe
#print axioms BeyondImp037NPSmallSafe.smPre37_safe_spec
#print axioms BeyondImp037NPSmallSafe.smMid37_safe_spec
#print axioms BeyondImp037NPSmallSafe.insideCat37_rule
#print axioms BeyondImp037NPSmallSafe.InsideCat37.inv
#print axioms BeyondImp037NPSmallSafe.PostOn.and37
#print axioms BeyondImp037NPSmallSafe.smPiece37_safe
#print axioms BeyondImp037NPSmallSafe.smBranch37_safe
#print axioms BeyondImp037NPSmallSafe.smBranch37_skip_noUnit
#print axioms BeyondImp037NPSmallSafe.smBody37_eq_counters
#print axioms BeyondImp037NPSmallSafe.smInv37_of_smInv35
#print axioms BeyondImp037NPSmallSafe.smStep37
#print axioms BeyondImp037NPSmallSafe.smTest37_post
#print axioms BeyondImp037NPSmallSafe.smBody37_safe
#print axioms BeyondImp037NPSmallSafe.smLoop37_safe
#print axioms BeyondImp037NPSmallSafe.small37_safe
#print axioms BeyondImp037NPSmallSafe.smTest37_excludes_inside
#print axioms BeyondImp037NPSmallSafe.bn10_stale_skip
#print axioms BeyondImp037NPSmallSafe.insideEntry37_piece_eq
#print axioms BeyondImp037NPSmallSafe.eraseIn37_sub
#print axioms BeyondImp037NPSmallSafe.eraseIn37_eq_eraseU35
#print axioms BeyondImp037NPSmallSafe.insideEntry37_kept
#print axioms BeyondImp037NPSmallSafe.insideEntry37_erase
#print axioms BeyondImp037NPSmallSafe.InsideCat37.erase
#print axioms BeyondImp037NPSmallSafe.insideEntry37_inputAt
#print axioms BeyondImp037NPSmallSafe.InsideCat37.erase_reals
#print axioms BeyondImp037NPSmallSafe.insideEntry37_terminates
#print axioms BeyondImp037NPSmallSafe.InsideCat37.total
#print axioms BeyondImp037NPSmallSafe.InsideCat37.isolation_ext
#print axioms BeyondImp037NPSmallSafe.InsideCat37.isolation
#print axioms BeyondImp037NPSmallSafe.InsideCat37.isolation_agree
#print axioms BeyondImp037NPSmallSafe.InsideCat37.isolation_reals
