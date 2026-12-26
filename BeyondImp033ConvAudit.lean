module

public import Imp13Conv31Audit

namespace BeyondImp033Conv

open BaselineAudit ImproveAudit UDG.Ram Finset

section Data

variable {n : ℕ}

@[expose] public def cs33 (L : StaticData74 n) (I : Finset (Fin n)) : List (Fin n) :=
  (List.ofFn fun i : Fin n ↦ L.member i).filter fun v ↦ decide (v ∈ I)

public theorem cs33_nodup (L : StaticData74 n) (I : Finset (Fin n)) : (cs33 L I).Nodup :=
  (List.nodup_ofFn.mpr L.member.injective).filter _

public theorem mem_cs33 (L : StaticData74 n) (I : Finset (Fin n)) (v : Fin n) :
    v ∈ cs33 L I ↔ v ∈ I := by
  unfold cs33
  rw [List.mem_filter, List.mem_ofFn]
  simp only [decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact ⟨L.member.symm v, by simp⟩

public theorem cs33_toFinset (L : StaticData74 n) (I : Finset (Fin n)) : (cs33 L I).toFinset = I := by
  ext v
  rw [List.mem_toFinset, mem_cs33]

public theorem cs33_length (L : StaticData74 n) (I : Finset (Fin n)) : (cs33 L I).length = I.card := by
  rw [← List.toFinset_card_of_nodup (cs33_nodup L I), cs33_toFinset]

public theorem c31Cs_eq_cs33 (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    c31Cs L leg p = cs33 L (legCenters31 L leg p) := rfl

@[expose] public noncomputable def c33Data (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) (cs : List (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ)) (ptr : ℕ → ℕ) : CvData :=
  c31Data so ta G (repId31 ctx raw j f) (repList31 ctx raw j f) (repList31_length ctx raw j f)
    (c31Bits ctx j f) cs rowIn ptr

public theorem c31CallData_eq_c33Data (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (s : RoundOrder ctx.σ) (p : Fin L.count)
    (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) (ptr : ℕ → ℕ) :
    c31CallData ctx L raw u j leg s p cs rowIn ptr =
      c33Data ctx raw j leg.family (c31So ctx raw u j s) (c31So ctx raw u j (leg.target ctx))
        (pieceGround74 ctx L p) cs rowIn ptr := rfl

end Data

section Cost

variable {n : ℕ}

@[expose] public noncomputable def excCount33 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (v : Fin n) : ℕ :=
  ((pieceGround74 ctx L p).filter fun x ↦
    c31Bits ctx j f v x ≠ c31Bits ctx j f v (rep31 ctx raw j f x)).card

@[expose] public noncomputable def legPieceCost33 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) : ℕ :=
  (pieceGround74 ctx L p).card + I.card * repQ31 ctx raw j f +
    ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v +
    ∑ v ∈ I, excCount33 ctx L raw j p f v

@[expose] public noncomputable def conv33Charge (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) : ℕ :=
  cg * (lg31 n + 1) * (legPieceCost33 ctx L raw j p f I so ta + n + 1)

public theorem c33_exc_card (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (ord : Fin n ≃ Fin n) (G : Finset (Fin n)) (v : Fin n) :
    (excPos (c31Pos ord G) G.card
        (fun x ↦ c31Rv (repList31 ctx raw j f) (c31Rid (repId31 ctx raw j f) x))
        (c31Row (c31Bits ctx j f) v)).card =
      (G.filter fun x ↦ c31Bits ctx j f v x ≠ c31Bits ctx j f v (rep31 ctx raw j f x)).card := by
  have hG : (restrictOrder ord G).toFinset = G := by
    ext x
    simp [mem_restrictOrder]
  unfold excPos posSet
  rw [← restrictOrder_length ord G]
  conv_rhs => rw [← hG]
  refine c31_card_pos _ (cg_restrictOrder_nodup ord G) _ _ fun i h ↦ ?_
  rw [c31Pos_eq ord G h]
  unfold IsExc
  beta_reduce
  simp only [c31_rv_rid, c31_mem_row]
  generalize c31Bits ctx j f v (restrictOrder ord G)[i] = a
  generalize c31Bits ctx j f v (rep31 ctx raw j f (restrictOrder ord G)[i]) = b
  cases a <;> cases b <;> simp

public theorem c33_size_eq (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) {I : Finset (Fin n)}
    {cs : List (Fin n)} (nd : cs.Nodup) (hcs : cs.toFinset = I)
    {rowIn : Fin n → List (ℕ × ℕ)} {ptr : ℕ → ℕ} (fi LA MA : ℕ)
    (hin : ∀ v ∈ cs, RunsOk31 so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (hout : ∀ t (ht : t < cs.length), RunsOk31 ta (pieceGround74 ctx L p)
      (clipRow74 ctx L j p f cs[t])
      (cwRow (c33Data ctx raw j f so ta (pieceGround74 ctx L p) cs rowIn ptr)
        (pieceGround74 ctx L p).card t)) :
    cvSize (cwLay n (seg n) (lg31 n) fi (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card
        cs.length (repQ31 ctx raw j f) LA MA)
      (c33Data ctx raw j f so ta (pieceGround74 ctx L p) cs rowIn ptr) =
      legPieceCost33 ctx L raw j p f I so ta + 1 + I.card := by
  set G := pieceGround74 ctx L p
  set D := c33Data ctx raw j f so ta G cs rowIn ptr
  have hM : cs.length = I.card := by rw [← hcs, List.toFinset_card_of_nodup nd]
  have hS : ∑ t ∈ range cs.length, (c31Runs cs rowIn t).length =
      ∑ v ∈ I, ch31Runs ctx L j p f so v := by
    rw [← hcs]
    refine c31_sum_range _ cs _ nd fun t ht ↦ ?_
    simp only [c31Runs, ht, ↓reduceDIte]
    exact ch31_length_eq ctx L j p f _ _ (hin _ (List.getElem_mem ht))
  have hT : ∑ t ∈ range cs.length,
      (starts (exactPos (c31Pos ta G) G.card (c31F (c31Bits ctx j f) cs t))).card =
      ∑ v ∈ I, ch31Runs ctx L j p f ta v := by
    rw [← hcs]
    refine c31_sum_range _ cs _ nd fun t ht ↦ ?_
    have := cwRow_length D G.card t
    exact this.symm.trans (ch31_length_eq ctx L j p f _ _ (hout t ht))
  have hE : ∑ t ∈ range cs.length,
      (excPos (c31Pos so G) G.card
        (fun x ↦ c31Rv (repList31 ctx raw j f) (c31Rid (repId31 ctx raw j f) x))
        (c31F (c31Bits ctx j f) cs t)).card =
      ∑ v ∈ I, excCount33 ctx L raw j p f v := by
    rw [← hcs]
    refine c31_sum_range _ cs _ nd fun t ht ↦ ?_
    rw [c31F_eq _ _ ht]
    exact c33_exc_card ctx raw j f so G _
  change 1 + G.card + cs.length + cs.length * repQ31 ctx raw j f +
      ∑ t ∈ range cs.length, (c31Runs cs rowIn t).length +
      ∑ t ∈ range cs.length,
        (starts (exactPos (c31Pos ta G) G.card (c31F (c31Bits ctx j f) cs t))).card +
      ∑ t ∈ range cs.length,
        (excPos (c31Pos so G) G.card
          (fun x ↦ c31Rv (repList31 ctx raw j f) (c31Rid (repId31 ctx raw j f) x))
          (c31F (c31Bits ctx j f) cs t)).card = _
  rw [hS, hT, hE, hM]
  unfold legPieceCost33
  ring

public theorem c33_size_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) {I : Finset (Fin n)}
    {cs : List (Fin n)} (nd : cs.Nodup) (hcs : cs.toFinset = I)
    {rowIn : Fin n → List (ℕ × ℕ)} {ptr : ℕ → ℕ} (fi LA MA : ℕ)
    (hin : ∀ v ∈ cs, RunsOk31 so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (hout : ∀ t (ht : t < cs.length), RunsOk31 ta (pieceGround74 ctx L p)
      (clipRow74 ctx L j p f cs[t])
      (cwRow (c33Data ctx raw j f so ta (pieceGround74 ctx L p) cs rowIn ptr)
        (pieceGround74 ctx L p).card t)) :
    cvSize (cwLay n (seg n) (lg31 n) fi (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card
        cs.length (repQ31 ctx raw j f) LA MA)
      (c33Data ctx raw j f so ta (pieceGround74 ctx L p) cs rowIn ptr) ≤
      legPieceCost33 ctx L raw j p f I so ta + n + 1 := by
  rw [c33_size_eq ctx L raw j p f so ta nd hcs fi LA MA hin hout]
  have : I.card ≤ n := by simpa using card_le_univ I
  omega

public theorem legPieceCost33_le_legPieceCost31 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) {s : RoundOrder ctx.σ}
    (hsrc : leg.source ctx = some s) (p : Fin L.count) :
    legPieceCost33 ctx L raw j p leg.family (legCenters31 L leg p) (c31So ctx raw u j s)
        (c31So ctx raw u j (leg.target ctx)) ≤ legPieceCost31 ctx L raw u j leg p := by
  obtain ⟨sl, hsl, hrows⟩ := c31_slot ctx L leg hsrc p
  set C := legCenters31 L leg p
  have hMr : C.card ≤ (leg.rows ctx L p).card := by
    refine card_le_card_of_injOn (fun v ↦ finProdFinEquiv (sl, v)) (fun v hv ↦ hrows v hv) ?_
    intro a _ b _ h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  have hMq : C.card * repQ31 ctx raw j leg.family ≤
      (leg.rows ctx L p).card * repQ31 ctx raw j leg.family := Nat.mul_le_mul_right _ hMr
  have hS' := ch31_sum_le_rows ctx L j p leg.family sl hsl (c31So ctx raw u j s) C
    (leg.rows ctx L p) hrows
  have hT' := ch31_sum_le_rows ctx L j p leg.family sl hsl (c31So ctx raw u j (leg.target ctx))
    C (leg.rows ctx L p) hrows
  have hE' : ∑ v ∈ C, excCount33 ctx L raw j p leg.family v ≤
      pieceExc (leg.rows ctx L p) (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
        (rep31 ctx raw j leg.family) (pieceGround74 ctx L p) := by
    have h := c31_sum_inj_le ctx sl (fun i ↦ ((pieceGround74 ctx L p).filter fun x ↦
        unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x ≠
          unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i (rep31 ctx raw j leg.family x)).card)
      C (leg.rows ctx L p) hrows
    refine le_trans (le_of_eq (sum_congr rfl fun v _ ↦ ?_)) h
    unfold excCount33
    simp only [c31_unitRow ctx j hsl]
  have eSrc : legSrc31 ctx raw u j leg =
      (List.finRange n).map (c31So ctx raw u j s).symm := by
    unfold legSrc31 c31So
    rw [hsrc, map_gordOrder31]
  have eTgt : legTgt31 ctx raw u j leg =
      (List.finRange n).map (c31So ctx raw u j (leg.target ctx)).symm := by
    unfold legTgt31 c31So
    rw [map_gordOrder31]
  have eCost := legPieceCost31_eq ctx L raw u j leg p
  rw [eSrc, eTgt] at eCost
  rw [eCost]
  unfold legPieceCost33
  omega

end Cost

section Frames

variable {n : ℕ}

public theorem repWords33_frame {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {fi : ℕ} (hfi : fi < 73) {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (h : RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m) (fr : FrameOn W m m')
    (hW : ∀ a, segBase n 30 ≤ a → a < repIdBase31 n 73 → ¬ W a) :
    RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have top := repIdTop31 n
  have qn := repQ31_le ctx raw j f
  have hw : segBase n 32 ≤ 2 ^ wordWidth 96 n := by
    have := segments_fit n; unfold segBase; omega
  have s30 : segBase n 30 + seg n = segBase n 31 := by unfold segBase; ring
  have Ifit : segBase n 31 ≤ repIdBase31 n fi ∧
      repIdBase31 n fi + (2 * n + 1) ≤ repIdBase31 n 73 := by
    refine ⟨by unfold repIdBase31 lay31RepIdArr lay31RepId; omega, ?_⟩
    have : (fi + 1) * (2 * n + 1) ≤ 73 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
    unfold repIdBase31
    nlinarith
  obtain ⟨Bfit1, Bfit2⟩ := repTabBase31_fits n hfi
  have B30 : segBase n 30 ≤ repTabBase31 n fi := by
    unfold repTabBase31 lay31RepTable lay31RepTab; omega
  have keep : ∀ a, segBase n 30 ≤ a → a < repIdBase31 n 73 → ∀ v, Holds m a v → Holds m' a v :=
    fun a l u v hv ↦ (fr.read (by omega) (hW a l u)).trans hv
  refine ⟨fun x ↦ keep _ (by omega) (by omega) _ (h1 x), fun a ↦ keep _ (by omega) ?_ _ (h2 a),
    keep _ (by omega) (by omega) _ h3, fun a s ↦ keep _ (by omega) ?_ _ (h4 a s)⟩
  · have := a.isLt; omega
  · have ha := a.isLt
    have hs := s.isLt
    have : ((a : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    nlinarith

end Frames

section Specs

public abbrev SelRep33 : Type :=
  ∀ n : ℕ, Section74Context n → (L : StaticData74 n) → Fin L.count → Finset (Fin n) →
    Mem (wordWidth 96 n) → Prop

@[expose] public def selClass33 : SelRep33 := fun _ _ L p I m ↦
  ∃ cls : CenterClass, I = cls.select (L.piece p) L.bd ∧ Holds m ctl31ConvCenter (classCode74 cls)

@[expose] public def Select33Spec (Sel : SelRep33) (sel : Stmt) (cS : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (fi : ℕ) (I : Finset (Fin n)) (p : Fin L.count) (src : Region74)
    (Ssrc : ℕ) (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → fi < 73 → I ⊆ L.piece p → p ∈ largePieces74 ctx L → Static74 m ctx L →
    Dir31Extra m n → RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m →
    regionBase n .views + seg n ≤ regionBase n src →
    regionBase n src + seg n ≤ segBase n 27 →
    (regionBase n src + seg n ≤ regionBase n .leg ∨ regionBase n .leg + seg n ≤ regionBase n src) →
    regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) → Sel n ctx L p I m →
    Holds m ctl74Piece p → Holds m ctl31ConvSrcRow Ssrc → Holds m ctl31ConvFamily fi →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec sel m fun k m' ↦ ∃ ptr : ℕ → ℕ,
      Holds m' 31 (regionBase n .leg) ∧
      (∀ t (ht : t < (cs33 L I).length),
        Holds m' (regionBase n .leg + t) ((cs33 L I)[t] : ℕ)) ∧
      (∀ t (ht : t < (cs33 L I).length),
        Holds m' (cwSD n (repQ31 ctx raw j f) (cs33 L I).length + 2 * t) (ptr t) ∧
        Holds m' (cwSD n (repQ31 ctx raw j f) (cs33 L I).length + 2 * t + 1)
          (rowIn (cs33 L I)[t]).length ∧
        RunPairWords m' (ptr t) (rowIn (cs33 L I)[t]) ∧ 256 + 213 ≤ ptr t ∧
        ptr t + 3 * (rowIn (cs33 L I)[t]).length ≤ cwTb n) ∧
      Holds m' 256 (cs33 L I).length ∧
      Holds m' (256 + 8) (pieceGround74 ctx L p).card ∧
      Holds m' (256 + 9) (regionBase n .piece + 3 * n + 1) ∧
      Holds m' (256 + 14) (pieceGround74 ctx L p).card ∧
      Holds m' (256 + 15) (regionBase n .piece + 2 * n) ∧
      Holds m' (256 + 20) (repQ31 ctx raw j f) ∧
      FrameOn (c31SelW n) m m' ∧ k ≤ cS * (n + 1)

@[expose] public def Scatter33Spec (Sel : SelRep33) (sc : Stmt) (cC : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (I : Finset (Fin n))
    (p : Fin L.count) (dst : Fin 10) (row : ℕ → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → 0 < dst.val → I ⊆ L.piece p →
    Sel n ctx L p I m → Holds m ctl74Piece p → Holds m ctl31ConvDstSlot (slotBase74 n dst) →
    RowList74 m (slotBase74 n dst) (glRows row (cs33 L I).length) →
    rowListCells (glRows row (cs33 L I).length) + n + 1 ≤ seg n →
    MemSpec sc m fun k m' ↦
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p (c31Out (cs33 L I) row)) ∧
      FrameOn (c31ScW n dst) m m' ∧
      k ≤ cC * (n + 1 + glTot row (cs33 L I).length)

@[expose] public def MaskedConvSpec (Sel : SelRep33) (prog : Stmt) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (fi : ℕ) (so ta : Fin n ≃ Fin n) (kSo kTa : ℕ) (I : Finset (Fin n))
    (p : Fin L.count) (src : Region74) (dst : Fin 10) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    fi < 73 → kSo ≤ 72 → kTa ≤ 72 → I ⊆ L.piece p →
    p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
    (∀ r : Fin n, Holds m (lay31OrdSlot n kSo + r) (so.symm r)) →
    (∀ r : Fin n, Holds m (lay31OrdSlot n kTa + r) (ta.symm r)) →
    RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m →
    CleanWords (lay31Pos n) n n m →
    ConvSource74 j src dst → regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) →
    (∀ m' : Mem (wordWidth 96 n), FrameOn (conv31Writes n dst) m m' → Sel n ctx L p I m') →
    Holds m ctl74Piece p → Holds m ctl31ConvSrcOrd kSo → Holds m ctl31ConvDstOrd kTa →
    Holds m ctl31ConvSrcRow Ssrc → Holds m ctl31ConvDstSlot (slotBase74 n dst) →
    Holds m ctl31ConvFamily fi →
    MemSpec prog m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p out) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (out v) ∧
        ∀ x ∈ out v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ I, LocalRuns ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (out v)) ∧
      (∀ v ∈ L.piece p, v ∉ I → out v = []) ∧
      PieceScratch74 ctx L p ta m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      CleanWords (lay31Pos n) n n m' ∧ FrameOn (conv31Writes n dst) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p f I so ta

end Specs

section Compose

variable {n : ℕ}

set_option maxHeartbeats 1600000 in

public theorem maskedConv33_spec_of {Sel : SelRep33} {sel sc : Stmt} {cS cC : ℕ}
    (hsel : Select33Spec Sel sel cS) (hsc : Scatter33Spec Sel sc cC) :
    MaskedConvSpec Sel (conv31Full sel sc) (c31Const cS cC) := by
  intro n ctx L raw j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi hkS hkT hIP hp st dir
    ordS ordT rep clean hcs srcLo srcHi list canon lr selOk c178 c185 c186 c187 c188 c189
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; exact (L.rep p).elim0
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, l27, lV, lB, lI, big, room⟩ :=
    c31_lay n dst
  have q512 := quadratic_le_seg n
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have hM : (cs33 L I).length ≤ n := by
    simpa using (cs33_nodup L I).length_le_card
  have hq : repQ31 ctx raw j f ≤ n := by
    unfold repQ31; simpa using Finset.card_le_univ (univ.image (rep31 ctx raw j f))
  obtain ⟨hd0, hsv, hplace⟩ := convSource_place n j hcs
  have s0 : slotBase74 n 0 = 13 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have srcTop : regionBase n src + seg n ≤ segBase n 27 := by
    have := src.index_lt
    unfold region74Count at this
    simp only [regionBase, segBase]
    nlinarith
  have bw : regionBase n .bfsWork ≤ regionBase n .piece := by omega
  have convW : ∀ i, conv31Writes n dst i → i < 176 ∨ (256 ≤ i ∧ i < regionBase n .input) ∨
      regionBase n .bfsWork ≤ i := by
    intro i h
    unfold conv31Writes at h
    rw [lR] at h
    unfold cstackBase segBase at h
    omega
  have selSub : ∀ i, c31SelW n i → conv31Writes n dst i := by
    intro i h
    unfold c31SelW at h
    unfold conv31Writes
    omega
  have prepSub : ∀ i, c31PrepW n i → conv31Writes n dst i := by
    intro i h
    unfold c31PrepW at h
    unfold conv31Writes
    omega
  have scSub : ∀ i, c31ScW n dst i → conv31Writes n dst i := by
    intro i h
    unfold c31ScW at h
    unfold conv31Writes
    omega
  obtain ⟨dN0, dC0, dS0, -, -⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dC : Holds m 194 (lg31 n) := dC0
  have dS : Holds m 195 (seg n) := dS0
  have fit : ∀ a, a < 256 → a < 2 ^ wordWidth 96 n := fun a h ↦ by omega
  have csub : ∀ v ∈ cs33 L I, v ∈ L.piece p := fun v hv ↦ hIP ((mem_cs33 L I v).mp hv)

  unfold conv31Full
  refine MemSpec.bind (c31Prep_spec (k₁ := kSo) (k₂ := kTa) (so := so) (ta := ta) st hp c178 dir
    hkS hkT c185 c186 ordS ordT) ?_
  rintro k₁ m₁ ⟨ps₁, lam₁, mu₁, c175₁, st₁, F₁, hk₁⟩
  have t1 : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a < 256 → Holds m₁ a v := fun h a1 a2 ↦
    holds_frame F₁ h (fit _ a2) (by unfold c31PrepW; omega)
  have dir₁ : Dir31Extra m₁ n :=
    dir.of_same (F₁.same fun i h1 h2 ↦ by unfold c31PrepW; omega) le_rfl le_rfl (by omega)
  have rep₁ : RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m₁ :=
    repWords33_frame hfi rep F₁ fun a h1 h2 ↦ by unfold c31PrepW segBase at *; omega
  have list₁ : RowList74 m₁ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₁ list fun i h1 h2 ↦ by
      unfold c31PrepW
      rcases hplace with h | ⟨h, -⟩ <;> omega
  have sel₁ : Sel n ctx L p I m₁ := selOk m₁ (F₁.mono prepSub)

  refine MemSpec.bind (hsel ctx L raw j f fi I p src Ssrc rowIn m₁ hn hfi hIP hp st₁ dir₁ rep₁
    hsv srcTop (c31_src_leg n j hcs) srcLo srcHi list₁ sel₁ (t1 c178 (by decide) (by decide))
    (t1 c187 (by decide) (by decide)) (t1 c189 (by decide) (by decide)) c175₁) ?_
  rintro k₂ m₂ ⟨ptr, c31₂, cen₂, dirs₂, p256, p264, p265, p270, p271, p276, F₂, hk₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → 128 ≤ a → a < 256 → Holds m₂ a v := fun h a1 a2 ↦
    holds_frame F₂ h (fit _ a2) (by unfold c31SelW cstackBase; omega)
  have dir₂ : Dir31Extra m₂ n :=
    dir₁.of_same (F₂.same fun i h1 h2 ↦ by unfold c31SelW cstackBase; omega) le_rfl le_rfl
      (by omega)
  have rw₂ : RepWords31 ctx raw j f (repIdBase31 n fi) (repTabBase31 n fi) m₂ :=
    repWords33_frame hfi rep₁ F₂ fun a h1 h2 ↦ by
      unfold c31SelW segBase cstackBase at *; omega
  have st₂ : Static74 m₂ ctx L := c31_static_frame st₁ F₂ fun i h ↦ convW i (selSub i h)
  have clean₂ : CleanWords (lay31Pos n) n n m₂ :=
    cw_clean_frame (cw_clean_frame clean F₁ (fun i h1 h2 ↦ by unfold c31PrepW; omega)
      (by omega)) F₂ (fun i h1 h2 ↦ by unfold c31SelW cstackBase; omega) (by omega)
  have S := c31_sem (so := so) (ta := ta) (G := pieceGround74 ctx L p)
    (rid := repId31 ctx raw j f) (repList31_length ctx raw j f) (bitRow := c31Bits ctx j f)
    (cs := cs33 L I) (rowIn := rowIn) (ptr := ptr)
    (X := fun v ↦ clipRow74 ctx L j p f v) fi
    (regionBase n .piece + 2 * n) (regionBase n .piece + 3 * n + 1)
    (fun x ↦ repId31_lt ctx raw j f x) (fun v ↦ c31_hX ctx L j p f v)
    (fun v hv ↦ (canon v (csub v hv)).1) (fun v hv ↦ (canon v (csub v hv)).2)
    (fun v hv ↦ lr v ((mem_cs33 L I v).mp hv))
  have bitE : ∀ b : Bool, b.toNat = if b then 1 else 0 := by intro b; cases b <;> rfl
  have ltgt : cvLtgt (cwLay n (seg n) (lg31 n) fi
      (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card (cs33 L I).length
      (repQ31 ctx raw j f) (regionBase n .piece + 2 * n) (regionBase n .piece + 3 * n + 1))
      (c33Data ctx raw j f so ta (pieceGround74 ctx L p) (cs33 L I) rowIn ptr) ≤
      (cs33 L I).length * n := c31_ltgt_le _ _ cardG
  have Mn : (cs33 L I).length * n ≤ n * n := Nat.mul_le_mul_right _ hM
  have nn : n * n ≤ n * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  have lamW : ∀ {B : ℕ} {o : Fin n ≃ Fin n},
      PositionWords B ((restrictOrder o (pieceGround74 ctx L p)).map Fin.val) m₁ →
      regionBase n .piece ≤ B → B + n ≤ regionBase n .piece + seg n →
      ∀ i, i < (pieceGround74 ctx L p).card →
        Holds m₂ (B + i) (c31Pos o (pieceGround74 ctx L p) i) := by
    intro B o h hB1 hB2 i hi
    have hi' : i < (restrictOrder o (pieceGround74 ctx L p)).length := by
      rw [restrictOrder_length]; exact hi
    rw [c31Pos_eq o _ hi']
    have := h i (by simpa using hi')
    simp only [List.getElem_map] at this
    exact holds_frame F₂ this (by omega)
      (by unfold c31SelW cstackBase segBase repIdBase31 lay31RepIdArr lay31RepId at *; omega)

  refine MemSpec.bind (conv31Program_lay31_spec (n := n) (f := fi)
    (N := (pieceGround74 ctx L p).card) (N' := (pieceGround74 ctx L p).card)
    (M := (cs33 L I).length) (q := repQ31 ctx raw j f)
    (LA := regionBase n .piece + 2 * n) (MA := regionBase n .piece + 3 * n + 1)
    (CA := regionBase n .leg) (Dst := slotBase74 n dst)
    (D := c33Data ctx raw j f so ta (pieceGround74 ctx L p) (cs33 L I) rowIn ptr)
    (bit := c31Bit (repList31 ctx raw j f) (repList31_length ctx raw j f) (c31Bits ctx j f))
    (cen := c31Cen (cs33 L I))
    hn cardG le_rfl hM hq hfi (by omega) (by omega) (by unfold segBase; omega) S rfl dir₂
    p256 p264 p265 p270 p271 p276 c31₂ (t2 (t1 c188 (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 c189 (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 dN (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 dC (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 dS (by decide) (by decide)) (by decide) (by decide))
    (lamW lam₁ (by omega) (by omega)) (lamW mu₁ (by omega) (by omega))
    (fun v hv ↦ by
      show Holds m₂ _ (c31Rid (repId31 ctx raw j f) v)
      simp only [c31Rid, hv, ↓reduceDIte]
      exact rw₂.1 ⟨v, hv⟩)
    (fun t ht ↦ by
      obtain ⟨h1, h2, -⟩ := dirs₂ t ht
      refine ⟨h1, ?_⟩
      show Holds m₂ _ (c31Runs (cs33 L I) rowIn t).length
      simp only [c31Runs, ht, ↓reduceDIte]
      exact h2)
    (fun t ht ↦ by
      obtain ⟨-, -, h3, -⟩ := dirs₂ t ht
      show RunPairWords m₂ (ptr t) (c31Runs (cs33 L I) rowIn t)
      simp only [c31Runs, ht, ↓reduceDIte]
      exact h3)
    (fun t ht ↦ by
      obtain ⟨-, -, -, h4, h5⟩ := dirs₂ t ht
      show 256 + 213 ≤ ptr t ∧ ptr t + 3 * (c31Runs (cs33 L I) rowIn t).length ≤ cwTb n
      simp only [c31Runs, ht, ↓reduceDIte]
      exact ⟨h4, h5⟩)
    clean₂
    (fun a c ↦ by
      have := rw₂.2.2.2 a c
      rw [← bitE] at this
      exact this)
    (fun t ht ↦ by rw [c31Cen_eq _ ht]; exact cen₂ t ht)
    (fun t ht ↦ by rw [c31Cen_eq _ ht]; exact Fin.isLt _)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) ?_
  rintro k₃ m₃ ⟨rl₃, rows₃, clean₃, F₃, hk₃⟩
  set D := c33Data ctx raw j f so ta (pieceGround74 ctx L p) (cs33 L I) rowIn ptr with hD
  set Lay := cwLay n (seg n) (lg31 n) fi (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card
    (cs33 L I).length (repQ31 ctx raw j f) (regionBase n .piece + 2 * n)
    (regionBase n .piece + 3 * n + 1) with hLay
  have hgl : glTot (cwRow D (pieceGround74 ctx L p).card) (cs33 L I).length = cvLtgt Lay D :=
    cw_glTot_eq Lay D
  have cellsD : rowListCells (glRows (cwRow D (pieceGround74 ctx L p).card) (cs33 L I).length) +
      n + 1 ≤ seg n := by
    rw [glRows_cells, hgl]
    omega
  have cwSub := c31_cw31W_sub (dst := dst) (f := fi)
    (LA := regionBase n .piece + 2 * n) (MA := regionBase n .piece + 3 * n + 1)
    (rows := glRows (cwRow D (pieceGround74 ctx L p).card) (cs33 L I).length) cardG hM hq
    (by omega)
  have st₃ : Static74 m₃ ctx L := c31_static_frame st₂ F₃ fun i h ↦ convW i (cwSub i h)
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → 30 ≤ a → a < 256 → Holds m₃ a v := fun h a1 a2 ↦
    holds_frame F₃ h (fit _ a2) (fun hw ↦ by
      rw [hLay] at hw
      unfold cw31W at hw
      dsimp only [cwLay] at hw
      omega)
  have tr : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a < 256 → Holds m₃ a v := fun h a1 a2 ↦
    t3 (t2 (t1 h a1 a2) (by omega) a2) (by omega) a2
  have F123 : FrameOn (conv31Writes n dst) m m₃ :=
    ((F₁.mono prepSub).trans (F₂.mono selSub)).trans (F₃.mono cwSub)
  have sel₃ : Sel n ctx L p I m₃ := selOk m₃ F123

  refine MemSpec.mono (hsc ctx L I p dst (cwRow D (pieceGround74 ctx L p).card) m₃ hn hp st₃ hd0
    hIP sel₃ (tr c178 (by decide) (by decide)) (tr c188 (by decide) (by decide)) rl₃ cellsD) ?_
  rintro k₄ m₄ ⟨rl₄, F₄, hk₄⟩
  have outOk : ∀ t (ht : t < (cs33 L I).length),
      RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f (cs33 L I)[t])
        (cwRow D (pieceGround74 ctx L p).card t) := fun t ht ↦
    c31_out (so := so) (ta := ta) (G := pieceGround74 ctx L p) (rid := repId31 ctx raw j f)
      (repList31_length ctx raw j f) (bitRow := c31Bits ctx j f)
      (cs := cs33 L I) (rowIn := rowIn) (ptr := ptr)
      (X := fun v ↦ clipRow74 ctx L j p f v) (fun v ↦ c31_hX ctx L j p f v) ht
      (rows₃ t ht).1 (rows₃ t ht).2
  have size := c33_size_le ctx L raw j p f so ta (cs33_nodup L I) (cs33_toFinset L I)
    (rowIn := rowIn) (ptr := ptr) fi (regionBase n .piece + 2 * n)
    (regionBase n .piece + 3 * n + 1)
    (fun v hv ↦ ⟨(canon v (csub v hv)).1, (canon v (csub v hv)).2,
      lr v ((mem_cs33 L I v).mp hv)⟩) outOk
  have Fall : FrameOn (conv31Writes n dst) m m₄ := F123.trans (F₄.mono scSub)
  have offPS : ∀ i, regionBase n .piece ≤ i → i < regionBase n .piece + 5 * n + 2 →
      ¬ c31SelW n i ∧ ¬ c31ScW n dst i := fun i h1 h2 ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · unfold c31SelW cstackBase at h
      rw [lR] at h
      unfold segBase at h
      omega
    · unfold c31ScW at h
      omega
  have offCw : ∀ i, regionBase n .piece ≤ i → i < regionBase n .piece + 5 * n + 2 →
      ¬ cw31W Lay (slotBase74 n dst)
        (glRows (cwRow D (pieceGround74 ctx L p).card) (cs33 L I).length) i := fun i h1 h2 hw ↦ by
    rw [hLay] at hw
    unfold cw31W at hw
    dsimp only [cwLay] at hw
    omega
  refine ⟨c31Out (cs33 L I) (cwRow D (pieceGround74 ctx L p).card), rl₄, ?_, ?_, ?_, ?_, ?_,
    c31_static_frame st₃ F₄ fun i h ↦ convW i (scSub i h),
    cw_clean_frame clean₃ F₄ (fun i h1 h2 ↦ by unfold c31ScW; omega) (by omega), Fall, ?_⟩
  · intro v hv
    unfold c31Out
    split_ifs with hc
    · have ok := outOk _ (List.idxOf_lt_length_of_mem hc)
      exact ⟨ok.1, ok.2.1⟩
    · simp [CanonicalRuns]
  · intro v hv
    have hc : v ∈ cs33 L I := (mem_cs33 L I v).mpr hv
    have ok := outOk _ (List.idxOf_lt_length_of_mem hc)
    rw [List.getElem_idxOf] at ok
    unfold c31Out
    simp only [hc, ↓reduceIte]
    exact ok.2.2
  · intro v hv hn'
    have hc : v ∉ cs33 L I := fun hc ↦ hn' ((mem_cs33 L I v).mp hc)
    unfold c31Out
    simp only [hc, ↓reduceIte]
  · obtain ⟨ps1, ps2⟩ := ps₁
    have pf : pieceMem74 n = regionBase n .piece := rfl
    have pr : pieceRankB74 n = regionBase n .piece + 4 * n + 2 := rfl
    refine ⟨holdsFin_frame F₄ (holdsFin_frame F₃ (holdsFin_frame F₂ ps1 (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).1) (by omega)
      fun i h1 h2 ↦ offCw i (by omega) (by omega)) (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).2,
      holdsFin_frame F₄ (holdsFin_frame F₃ (holdsFin_frame F₂ ps2 (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).1) (by omega)
      fun i h1 h2 ↦ offCw i (by omega) (by omega)) (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).2⟩
  · have h175 : Holds m₃ 175 (pieceGround74 ctx L p).card :=
      t3 (holds_frame F₂ c175₁ (by omega) (by unfold c31SelW cstackBase; omega)) (by omega)
        (by omega)
    exact (holds_frame F₄ h175 (by omega) (by unfold c31ScW; omega) : Holds m₄ 175 _)
  ·
    have hglle : glTot (cwRow D (pieceGround74 ctx L p).card) (cs33 L I).length ≤
        cvSize Lay D := by
      rw [hgl]; unfold cvSize; omega
    unfold conv33Charge c31Const
    generalize cvSize Lay D = S0 at size hk₃ hglle
    generalize glTot (cwRow D (pieceGround74 ctx L p).card) (cs33 L I).length = Lt at hk₄ hglle
    have hP0 : n + 1 ≤ legPieceCost33 ctx L raw j p f I so ta + n + 1 := by omega
    generalize legPieceCost33 ctx L raw j p f I so ta + n + 1 = P0 at size hP0 ⊢
    have hX : 1 ≤ lg31 n + 1 := by omega
    generalize lg31 n + 1 = X at hk₃ hX ⊢
    have e1 : 91000 * X * S0 ≤ 91000 * X * P0 := Nat.mul_le_mul_left _ size
    have e2 : P0 ≤ X * P0 := Nat.le_mul_of_pos_left _ hX
    have a2 : cS * (n + 1) ≤ cS * (X * P0) := Nat.mul_le_mul_left _ (by omega)
    have a3 : cC * (n + 1 + Lt) ≤ cC * (2 * (X * P0)) := Nat.mul_le_mul_left _ (by omega)
    have eq : (91450 + cS + 2 * cC) * X * P0 =
        91000 * X * P0 + 450 * (X * P0) + cS * (X * P0) + cC * (2 * (X * P0)) := by ring
    rw [eq]
    omega

end Compose

section Sanity

variable {n : ℕ}

public theorem conv31Spec_of_masked {prog : Stmt} {cg : ℕ}
    (h : MaskedConvSpec selClass33 prog cg) : Conv31Spec prog cg := by
  intro n ctx L raw u j leg s p src dst Ssrc rowIn m hsrc hp st dir ord rep clean hcs srcLo
    srcHi list canon lr c178 c185 c186 c187 c188 c189 c190 c191
  have σ36 := st.sigma_eq
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, l27, lV, lB, lI, big, room⟩ :=
    c31_lay n dst
  have hsrcSome : leg.source ctx ≠ none := by rw [hsrc]; simp
  have hf : famIdx31 ctx.σ leg.family < 73 := by have := famIdx31_lt leg; omega
  have Isub : legCenters31 L leg p ⊆ L.piece p := fun v hv' ↦ by
    unfold legCenters31 at hv'
    cases hc : legClass31 leg <;> rw [hc] at hv' <;>
      simp only [CenterClass.select, Finset.mem_sdiff, Finset.mem_inter] at hv' <;>
      first | exact hv' | exact hv'.1
  have selOk : ∀ m' : Mem (wordWidth 96 n), FrameOn (conv31Writes n dst) m m' →
      selClass33 n ctx L p (legCenters31 L leg p) m' := fun m' F ↦
    ⟨legClass31 leg, rfl, holds_frame F c190 (by unfold ctl31ConvCenter; omega) (by
      unfold conv31Writes ctl31ConvCenter cstackBase
      rw [lR]
      unfold segBase
      omega)⟩
  refine MemSpec.mono (h ctx L raw j leg.family (famIdx31 ctx.σ leg.family) (c31So ctx raw u j s)
    (c31So ctx raw u j (leg.target ctx)) (ordSlot31 ctx.σ s) (ordSlot31 ctx.σ (leg.target ctx))
    (legCenters31 L leg p) p src dst Ssrc rowIn m hf (ordSlot31_le (by omega) s)
    (ordSlot31_le (by omega) _) Isub hp st dir (ord s).1 (ord _).1 (rep leg hsrcSome) clean hcs
    srcLo srcHi list canon lr selOk c178 c185 c186 c187 c188 c189) ?_
  rintro k m' ⟨out, rl, can, loc, off, ps, c175, st', cl, F, hk⟩
  refine ⟨out, rl, can, loc, off, ps, c175, st', cl, F, hk.trans ?_⟩
  unfold conv33Charge conv31Charge
  exact Nat.mul_le_mul_left _ (by
    have := legPieceCost33_le_legPieceCost31 ctx L raw u j leg hsrc p
    omega)

end Sanity

#print axioms cs33_nodup
#print axioms mem_cs33
#print axioms cs33_toFinset
#print axioms cs33_length
#print axioms c31Cs_eq_cs33
#print axioms c31CallData_eq_c33Data
#print axioms c33_exc_card
#print axioms c33_size_eq
#print axioms c33_size_le
#print axioms legPieceCost33_le_legPieceCost31
#print axioms repWords33_frame
#print axioms maskedConv33_spec_of
#print axioms conv31Spec_of_masked

end BeyondImp033Conv
