module

public import BeyondImp033ConvAudit
public import BeyondImp035Conv31Audit

namespace BeyondImp035Conv

open BaselineAudit ImproveAudit UDG.Ram Finset BeyondImp033Conv BeyondImp035Partition
  BeyondImp035Conv31

section Specs

@[expose] public def Select35Spec (Sel : SelRep33) (sel : Stmt) (cS : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (fi : ℕ) (I : Finset (Fin n)) (p : Fin L.count) (src : Region74)
    (Ssrc : ℕ) (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → fi < 73 → I ⊆ L.piece p → p ∈ selected35 ctx L → Static74 m ctx L →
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

@[expose] public def Scatter35Spec (Sel : SelRep33) (sc : Stmt) (cC : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (I : Finset (Fin n))
    (p : Fin L.count) (dst : Fin 10) (row : ℕ → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 ctx L → Static74 m ctx L → 0 < dst.val → I ⊆ L.piece p →
    Sel n ctx L p I m → Holds m ctl74Piece p → Holds m ctl31ConvDstSlot (slotBase74 n dst) →
    RowList74 m (slotBase74 n dst) (glRows row (cs33 L I).length) →
    rowListCells (glRows row (cs33 L I).length) + n + 1 ≤ seg n →
    MemSpec sc m fun k m' ↦
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p (c31Out (cs33 L I) row)) ∧
      FrameOn (c31ScW n dst) m m' ∧
      k ≤ cC * (n + 1 + glTot row (cs33 L I).length)

@[expose] public def MaskedConvSpec35 (Sel : SelRep33) (prog : Stmt) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (fi : ℕ) (so ta : Fin n ≃ Fin n) (kSo kTa : ℕ) (I : Finset (Fin n))
    (p : Fin L.count) (src : Region74) (dst : Fin 10) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    fi < 73 → kSo ≤ 72 → kTa ≤ 72 → I ⊆ L.piece p →
    p ∈ selected35 ctx L → Static74 m ctx L → Dir31Extra m n →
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

public theorem maskedConv35_spec_of {Sel : SelRep33} {sel sc : Stmt} {cS cC : ℕ}
    (hsel : Select35Spec Sel sel cS) (hsc : Scatter35Spec Sel sc cC) :
    MaskedConvSpec35 Sel (conv31Full sel sc) (c31Const cS cC) := by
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
  refine MemSpec.bind (c31Prep_spec35 (k₁ := kSo) (k₂ := kTa) (so := so) (ta := ta) st hp c178 dir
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

section Old

public theorem select35Spec_old {Sel : SelRep33} {sel : Stmt} {cS : ℕ}
    (h : Select35Spec Sel sel cS) : Select33Spec Sel sel cS := by
  intro n ctx L raw j f fi I p src Ssrc rowIn m hn hfi hIP hp
  exact h ctx L raw j f fi I p src Ssrc rowIn m hn hfi hIP (largePieces74_subset_selected35 ctx L hp)

public theorem scatter35Spec_old {Sel : SelRep33} {sc : Stmt} {cC : ℕ}
    (h : Scatter35Spec Sel sc cC) : Scatter33Spec Sel sc cC := by
  intro n ctx L I p dst row m hn hp
  exact h ctx L I p dst row m hn (largePieces74_subset_selected35 ctx L hp)

public theorem maskedConvSpec35_old {Sel : SelRep33} {prog : Stmt} {cg : ℕ}
    (h : MaskedConvSpec35 Sel prog cg) : MaskedConvSpec Sel prog cg := by
  intro n ctx L raw j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi hkS hkT hIP hp
  exact h ctx L raw j f fi so ta kSo kTa I p src dst Ssrc rowIn m hfi hkS hkT hIP
    (largePieces74_subset_selected35 ctx L hp)

end Old

end BeyondImp035Conv

#print axioms BeyondImp035Conv.maskedConv35_spec_of
#print axioms BeyondImp035Conv.select35Spec_old
#print axioms BeyondImp035Conv.scatter35Spec_old
#print axioms BeyondImp035Conv.maskedConvSpec35_old
