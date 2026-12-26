module

public import BeyondImp037ViewsAudit
public import BeyondImp037MaskedConvAudit
public import BeyondImp033CallAudit
public import BeyondImp033TypeAudit
public import BeyondImp033PieceAudit
public import BeyondImp036OrdBuildAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Call

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp033Classify BeyondImp033Route BeyondImp033Q5
  BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev BeyondImp033Expect BeyondImp033Call
  BeyondImp033Type BeyondImp033Ord BeyondImp033Views BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Spec BeyondImp036Driver BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge

section Views

variable {n : ℕ}

@[expose] public def Round37ViewsSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (ans : ℕ) (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j → RoundState35 Ready ctx L raw u j ans m →
    MemSpec prog m fun k m' ↦
      RoundState35 Ready ctx L raw u j ans m' ∧ Keep37 ctx L u j m' ∧
      FrameOn (views31Writes n) m m' ∧ k ≤ views37Det T cg ctx j

public theorem round37Views_meets
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {cg : ℕ} (hcg : 300 ≤ cg) :
    Round37ViewsSpec Ready bfs T (round37Views bfs) cg := by
  intro hbfs n ctx L raw u j ans m hn jc rs
  refine (round37Views_spec35 hbfs hcg hn jc rs).mono ?_
  rintro k m' ⟨rs', kp, -, F31, hk⟩
  exact ⟨rs', kp, F31, hk⟩

public theorem Round37ViewsSpec.parts
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs prog : Stmt} {T : ℕ → ℕ} {cg : ℕ} (hV : Round37ViewsSpec Ready bfs T prog cg)
    (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jc : Holds m ctl74Round j) (rs : RoundState35 Ready ctx L raw u j ans m) :
    MemSpec prog m fun k m' ↦
      RoundState35 Ready ctx L raw u j ans m' ∧ OrdersReady33 ctx u j m' ∧ SelW33 ctx L m' ∧
      FrameOn (views31Writes n) m m' ∧ k ≤ views37Charge T cg ctx L j := by
  refine (hV hbfs ctx L raw u j ans m hn jc rs).mono ?_
  rintro k m' ⟨rs', kp, F, hk⟩
  exact ⟨rs', kp.orders, kp.sel, F, hk.trans (views37Det_le_charge T cg ctx L j)⟩

end Views

section Keep

variable {n : ℕ}

public theorem keep37_frame {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (K : Keep37 ctx L u j m)
    (F : FrameOn (type33Writes n) m m') (st' : Static74 m' ctx L)
    (cl' : CleanWords (lay31Pos n) n n m') : Keep37 ctx L u j m' := by
  have Fa := lay33_facts n
  have hbig := word_big n
  have σ36 := K.static.sigma_eq
  have top := repIdTop31 n
  have ow : ∀ {o : Ord33} {ord : Fin n ≃ Fin n}, o.Legal →
      OrderWords31 m (lay33Ord n o) ord → OrderWords31 m' (lay33Ord n o) ord := by
    intro o ord ho h
    have g := ord33Slot_global ho
    obtain ⟨h180, -⟩ := globalSlot33_facts g
    exact orderWords31_of_frame h180 h F fun a l u ↦ (orders33_keep n g l u).2.1
  obtain ⟨op, ot⟩ := K.orders
  refine ⟨st', K.dir.of_same (F.same fun i l u h ↦ ?_) le_rfl le_rfl (by omega),
    ⟨ow trivial op, fun t ↦ ?_⟩, cl', ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have := type33W_num n i h; omega
  · have ht := t.isLt
    obtain ⟨hS, hC, hH⟩ := ot t
    refine ⟨ow ⟨by omega, by omega⟩ hS, ow ⟨by omega, by omega⟩ hC,
      fun hp ↦ ow ⟨by omega, by omega⟩ (hH hp)⟩
  · have := i.isLt
    obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
    exact holds_frame F (K.sel.1 i) (by omega) fun h ↦ by have := type33W_num n _ h; omega
  · have := i.isLt
    obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
    exact holds_frame F (K.sel.2 i) (by omega) fun h ↦ by have := type33W_num n _ h; omega

public theorem keep37_low {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (K : Keep37 ctx L u j m) (F : FrameOn W m m') (hW : ∀ a, W a → type33Writes n a)
    (hC : ∀ a, W a → a < segBase n 32 ∨ segBase n 33 ≤ a) : Keep37 ctx L u j m' :=
  keep37_frame K (F.mono hW) (static33_frame K.static F hW)
    (ty31_clean K.posClean (F.same fun a l u w ↦ by have := hC a w; omega))

public theorem keep37_of_off {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (K : Keep37 ctx L u j m) (F : FrameOn W m m') (st' : Static74 m' ctx L)
    (hdir : ∀ a, 211 ≤ a → a < 221 → ¬ W a)
    (hord : ∀ s a, GlobalSlot33 s → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n → ¬ W a)
    (hpos : ∀ a, segBase n 32 ≤ a → a < segBase n 33 → ¬ W a)
    (hsel : ∀ a, lay33KW n ≤ a → a < lay33BW n + n → ¬ W a) : Keep37 ctx L u j m' := by
  have Fa := lay33_facts n
  have hbig := word_big n
  have σ36 := K.static.sigma_eq
  have ow : ∀ {o : Ord33} {ord : Fin n ≃ Fin n}, o.Legal →
      OrderWords31 m (lay33Ord n o) ord → OrderWords31 m' (lay33Ord n o) ord := by
    intro o ord ho h
    have g := ord33Slot_global ho
    obtain ⟨h180, -⟩ := globalSlot33_facts g
    exact orderWords31_of_frame h180 h F fun a l u ↦ hord _ a g l u
  obtain ⟨op, ot⟩ := K.orders
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  refine ⟨st', K.dir.of_same (F.same fun i l u ↦ hdir i l u) le_rfl le_rfl (by omega),
    ⟨ow trivial op, fun t ↦ ?_⟩, ty31_clean K.posClean (F.same hpos), ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have ht := t.isLt
    obtain ⟨hS, hC, hH⟩ := ot t
    exact ⟨ow ⟨by omega, by omega⟩ hS, ow ⟨by omega, by omega⟩ hC,
      fun hp ↦ ow ⟨by omega, by omega⟩ (hH hp)⟩
  · have := i.isLt
    exact holds_frame F (K.sel.1 i) (by omega) (hsel _ (by omega) (by omega))
  · have := i.isLt
    exact holds_frame F (K.sel.2 i) (by omega) (hsel _ (by omega) (by omega))

public theorem keep37_build {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {k : ℕ} (hk : k ≤ 180)
    (hg : ¬ GlobalSlot33 k) (K : Keep37 ctx L u j m) (F : FrameOn (build33Writes n k) m m')
    (st' : Static74 m' ctx L) : Keep37 ctx L u j m' := by
  have Fa := lay33_facts n
  have top := repIdTop31 n
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  refine keep37_of_off K F st' (fun a l u w ↦ (build33_off hk w).1 ⟨by omega, by omega⟩)
    (fun s a gs l u w ↦ ?_)
    (fun a l u w ↦ (build33_off hk w).2.2.2.2.2 ⟨by omega, by omega⟩)
    (fun a l u w ↦ (build33_off hk w).2.2.2.1 ⟨by unfold lay33KW at l; omega, by omega⟩)
  exact (build33_off hk w).2.2.2.2.1 s (globalSlot33_facts gs).1 (fun e ↦ hg (e ▸ gs)) ⟨l, u⟩

public theorem keep37_piece {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (K : Keep37 ctx L u j m) (f : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ a = 208 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n)) :
    Keep37 ctx L u j m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have σ36 := K.static.sigma_eq
  have ow : ∀ {o : Ord33} {ord : Fin n ≃ Fin n}, o.Legal →
      OrderWords31 m (lay33Ord n o) ord → OrderWords31 m' (lay33Ord n o) ord := by
    intro o ord ho h
    have g := ord33Slot_global ho
    obtain ⟨h180, -⟩ := globalSlot33_facts g
    obtain ⟨e, b⟩ := slot33_bounds n h180
    exact orderWords31_of_frame h180 h f fun a l u w ↦ by
      have := hW a w
      omega
  obtain ⟨op, ot⟩ := K.orders
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  refine ⟨pc_static K.static f fun a h ↦ ?_, K.dir.of_same (f.same fun i l u h ↦ ?_) le_rfl le_rfl
    (by omega), ⟨ow trivial op, fun t ↦ ?_⟩, pc31_clean K.posClean (f.same fun i l u h ↦ ?_),
    ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have := hW a h; omega
  · have := hW i h; omega
  · have ht := t.isLt
    obtain ⟨hS, hC, hH⟩ := ot t
    exact ⟨ow ⟨by omega, by omega⟩ hS, ow ⟨by omega, by omega⟩ hC,
      fun hp ↦ ow ⟨by omega, by omega⟩ (hH hp)⟩
  · have := hW i h; omega
  · have := i.isLt
    exact (f.read (by omega) fun h ↦ by have := hW _ h; omega).trans (K.sel.1 i)
  · have := i.isLt
    exact (f.read (by omega) fun h ↦ by have := hW _ h; omega).trans (K.sel.2 i)

public theorem keep37_slotC {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (K : Keep37 ctx L u j m)
    (t : Fin ctx.σ) : SlotWords33 m (36 + ((t : ℕ) + 1)) (ordC33 ctx u j t) :=
  (K.orders.2 t).2.1.1

public theorem keep37_slotPrev {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (K : Keep37 ctx L u j m) :
    SlotWords33 m 0 (prevOrder33 ctx u j) :=
  K.orders.1.1

public theorem stage37_keep37 {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec stage33 m fun k m' ↦
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      (0 < (t : ℕ) → SlotWords33 m' slot33StageSrc (ordH33 ctx u j t)) ∧
      Keep37 ctx L u j m' ∧ Holds m' ctl74Item ((t : ℕ) + 1) ∧
      FrameOn (stage33Writes n) m m' ∧ k ≤ stage33Cost n := by
  have σ36 := K.static.sigma_eq
  have ht := t.isLt
  obtain ⟨-, ot⟩ := K.orders
  obtain ⟨hS, -, hH⟩ := ot t
  have c193 : Holds m 193 n := K.static.dirs.dir.1
  have e1 : 108 + ((t : ℕ) + 1) = ord33Slot (.search ((t : ℕ) + 1)) := rfl
  have e2 : 144 + ((t : ℕ) + 1) = ord33Slot (.hub ((t : ℕ) + 1)) := rfl
  refine MemSpec.mono (stage33_spec (τ := (t : ℕ) + 1) (S := ordS33 ctx u j t)
    (H := ordH33 ctx u j t) (by omega) (by omega) K.dir c193 c182 (by rw [e1]; exact hS.1)
    (fun h2 ↦ by rw [e2]; exact (hH (by omega)).1)) ?_
  rintro k m' ⟨sS, sH, c182', F, hk⟩
  have st' := static_stage33 K.static F
  exact ⟨sS, fun h ↦ sH (by omega),
    keep37_frame K (F.mono fun a h ↦ Or.inr (Or.inr h)) st' (clean_stage33 K.posClean F),
    c182', F, hk⟩

end Keep

section Call

variable {n : ℕ}

@[expose] public def Cv37Out (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (I : Finset (Fin n)) (p : Fin L.count) (ta : Fin n ≃ Fin n)
    (dst : Fin 10) (out : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) : Prop :=
  Cv33Out ctx L j f I p ta dst out m

public theorem cv37Out_iff {ctx : Section74Context n} {L : StaticData74 n} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {I : Finset (Fin n)} {p : Fin L.count} {ta : Fin n ≃ Fin n}
    {dst : Fin 10} {out : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)} :
    Cv37Out ctx L j f I p ta dst out m ↔ Cv33Out ctx L j f I p ta dst out m := Iff.rfl

public theorem Cv37Out.runsOk {ctx : Section74Context n} {L : StaticData74 n}
    {j : Fin ctx.rounds} {f : RoundRowFamily} {I : Finset (Fin n)} {p : Fin L.count}
    {ta : Fin n ≃ Fin n} {dst : Fin 10} {out : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (h : Cv37Out ctx L j f I p ta dst out m) (hIP : I ⊆ L.piece p) :
    ∀ v ∈ I, RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (out v) :=
  Cv33Out.runsOk (cv37Out_iff.mp h) hIP

public theorem Cv37Out.keep {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {f : RoundRowFamily} {I : Finset (Fin n)} {p : Fin L.count}
    {ta : Fin n ≃ Fin n} {dst : Fin 10} {out : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} (K : Keep37 ctx L u j m)
    (o : Cv37Out ctx L j f I p ta dst out m') (F : FrameOn (ty31CW n dst) m m') :
    Keep37 ctx L u j m' :=
  keep37_frame K (F.mono fun a h ↦ Or.inl (ty31CW_type n dst a h)) o.2.2.2.2.2.2.1
    o.2.2.2.2.2.2.2

@[expose] public def cv37Call (sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell : ℕ) (wrap : Bool) :
    Stmt :=
  .seq (cv33Set sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell wrap) maskedConv37

public theorem cv37CallOf_spec {conv : Stmt} {cg c : ℕ}
    (hM : MaskedConvSpec37 selWords33 conv cg c)
    {ctx : Section74Context n} {L : StaticData74 n} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {so ta : Fin n ≃ Fin n} {kSo kTa : ℕ} {I : Finset (Fin n)}
    {p : Fin L.count} {src : Region74} {dst : Fin 10} {Ssrc : ℕ} {rowIn : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell τ : ℕ} {wrap : Bool}
    (hf : LegalFamily33 ctx.σ f) (hIP : I ⊆ L.piece p) (hp : p ∈ selected35 ctx L)
    (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ordS : SlotWords33 m kSo so) (ordT : SlotWords33 m kTa ta)
    (clean : CleanWords (lay31Pos n) n n m)
    (hsrc : ConvSource74 j src dst) (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (hsel : ∀ m' : Mem (wordWidth 96 n), FrameOn cv33SetW m m' →
      Holds m' ctl31ConvCenter (cM * τ + c0) → Holds m' ctl33SelBase (cv33BaseVal n bM) →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ) (hτ : wrap = true → τ ≤ 36)
    (cS : Holds m srcCell Ssrc) (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (eS : sM * τ + s0 = kSo) (eD : dM * τ + d0 = kTa) (hkS : kSo ≤ 72) (hkT : kTa ≤ 72)
    (eF : cv33FamVal fM f0 wrap τ = famIdx33 ctx.σ f)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ cM ≤ 1 ∧ bM ≤ 5 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      c0 < 256)
    (hwrap : wrap = true → τ = 36 → 36 ≤ fM * τ + f0) :
    MemSpec (.seq (cv33Set sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell wrap) conv) m
      fun k m' ↦
      ∃ out : Fin n → List (ℕ × ℕ), Cv37Out ctx L j f I p ta dst out m' ∧
        Holds m' ctl31ConvCenter (cM * τ + c0) ∧ Holds m' ctl33SelBase (cv33BaseVal n bM) ∧
        FrameOn (ty31CW n dst) m m' ∧
        k ≤ conv37Charge cg c ctx L j p f I so ta + cv33SetCost := by
  have hbig := word_big n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have top := repIdTop31 n
  have σ36 := st.sigma_eq
  obtain ⟨-, hsv, -⟩ := convSource_place n (j : ℕ) hsrc
  have c193 : Holds m 193 n := st.dirs.dir.1
  refine MemSpec.bind (cv33Set_spec (wrap := wrap) hsc hdc dx c193 c182 hτ cS cD small hwrap) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, h191, -, f₁, hk₁⟩
  have sub₁ : ∀ a, cv33SetW a → type31Writes n a := fun a h ↦ ty31_glueW n a h
  have st₁ := ty31_static st f₁ sub₁
  have dx₁ := ty31_dir dx f₁ sub₁
  have offW : ∀ a, 256 ≤ a → ¬ cv33SetW a := fun a h w ↦ by unfold cv33SetW at w; omega
  have ordS₁ := ordS.frame (by omega) f₁ fun a l u ↦ offW a (by
    obtain ⟨e, -⟩ := slot33_bounds n (show kSo ≤ 180 by omega); omega)
  have ordT₁ := ordT.frame (by omega) f₁ fun a l u ↦ offW a (by
    obtain ⟨e, -⟩ := slot33_bounds n (show kTa ≤ 180 by omega); omega)
  have hfi : famIdx33 ctx.σ f < 73 := by have := famIdx33_lt hf; omega
  have clean₁ := ty31_clean clean (f₁.same fun a l u ↦ offW a (by omega))
  have list₁ := rowList_frame f₁ list fun a l u ↦ offW a (by omega)
  have c178₁ : Holds m₁ ctl74Piece p :=
    holds_frame f₁ c178 (by unfold ctl74Piece; omega) (by unfold cv33SetW ctl74Piece; omega)
  have sel₁ := hsel m₁ f₁ h190 h191
  refine MemSpec.mono (hM ctx L j f (famIdx33 ctx.σ f) so ta kSo kTa I p src dst Ssrc rowIn m₁
    hfi hkS hkT hIP hp st₁ dx₁ ordS₁ ordT₁ clean₁ hsrc srcLo srcHi list₁ canon lr
    (fun m' F ↦ selWords33_frame sel₁ F) c178₁ (by rw [← eS]; exact h185)
    (by rw [← eD]; exact h186) h187 h188 (by rw [← eF]; exact h189)) ?_
  rintro k₂ m₂ ⟨out, o1, o2, o3, o4, o5, o6, o7, o8, f₂, hk₂⟩
  refine ⟨out, ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩,
    holds_frame f₂ h190 (by unfold ctl31ConvCenter; omega)
      (conv31Writes_dir dst (by unfold ctl31ConvCenter; omega) (by unfold ctl31ConvCenter; omega)),
    holds_frame f₂ h191 (by unfold ctl33SelBase; omega)
      (conv31Writes_dir dst (by unfold ctl33SelBase; omega) (by unfold ctl33SelBase; omega)),
    (f₁.mono fun a h ↦ cv33SetW_ty31CW n dst a h).trans (f₂.mono fun a h ↦ Or.inl h), ?_⟩
  omega

public theorem cv37Call_spec
    {ctx : Section74Context n} {L : StaticData74 n} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {so ta : Fin n ≃ Fin n} {kSo kTa : ℕ} {I : Finset (Fin n)}
    {p : Fin L.count} {src : Region74} {dst : Fin 10} {Ssrc : ℕ} {rowIn : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell τ : ℕ} {wrap : Bool}
    (hf : LegalFamily33 ctx.σ f) (hIP : I ⊆ L.piece p) (hp : p ∈ selected35 ctx L)
    (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ordS : SlotWords33 m kSo so) (ordT : SlotWords33 m kTa ta)
    (clean : CleanWords (lay31Pos n) n n m)
    (hsrc : ConvSource74 j src dst) (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (hsel : ∀ m' : Mem (wordWidth 96 n), FrameOn cv33SetW m m' →
      Holds m' ctl31ConvCenter (cM * τ + c0) → Holds m' ctl33SelBase (cv33BaseVal n bM) →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ) (hτ : wrap = true → τ ≤ 36)
    (cS : Holds m srcCell Ssrc) (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (eS : sM * τ + s0 = kSo) (eD : dM * τ + d0 = kTa) (hkS : kSo ≤ 72) (hkT : kTa ≤ 72)
    (eF : cv33FamVal fM f0 wrap τ = famIdx33 ctx.σ f)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ cM ≤ 1 ∧ bM ≤ 5 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      c0 < 256)
    (hwrap : wrap = true → τ = 36 → 36 ≤ fM * τ + f0) :
    MemSpec (cv37Call sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell wrap) m fun k m' ↦
      ∃ out : Fin n → List (ℕ × ℕ), Cv37Out ctx L j f I p ta dst out m' ∧
        Holds m' ctl31ConvCenter (cM * τ + c0) ∧ Holds m' ctl33SelBase (cv33BaseVal n bM) ∧
        FrameOn (ty31CW n dst) m m' ∧
        k ≤ conv37Charge convCoef37 2 ctx L j p f I so ta + cv33SetCost :=
  cv37CallOf_spec maskedConv37_meets hf hIP hp st dx ordS ordT clean hsrc srcLo srcHi list canon
    lr hsel c178 c182 hτ cS cD hsc hdc eS eD hkS hkT eF small hwrap

end Call

section Progs

@[expose] public def cv37T1 : Stmt := cv37Call 0 0 0 2 0 0 1 0 4 181 238 false

@[expose] public def cv37T3d : Stmt := cv37Call 0 2 0 37 0 1 0 0 5 239 244 false

@[expose] public def cv37T4 : Stmt := cv37Call 1 35 1 36 1 36 0 1 3 244 240 false

@[expose] public def cv37T5 : Stmt := cv37Call 0 2 1 36 1 0 0 2 3 239 241 false

@[expose] public def cv37P2 : Stmt := cv37Call 0 0 0 72 0 0 0 1 5 181 239 false

@[expose] public def bt37HA : Stmt := cv37Call 1 35 0 1 1 36 0 1 0 238 242 false

@[expose] public def bt37HB : Stmt := cv37Call 0 2 0 1 1 0 0 1 0 239 243 false

@[expose] public def bt37HU : Stmt := cv37Call 0 1 1 36 1 37 0 1 0 244 245 true

@[expose] public def save37 : Stmt := cv37Call 1 35 1 35 1 36 0 3 3 244 238 false

public theorem cv37Progs_eq :
    (cv33T1 = .seq (cv33Set 0 0 0 2 0 0 1 0 4 181 238 false) (conv31Full c33Sel c33Sc) ∧
      cv37T1 = .seq (cv33Set 0 0 0 2 0 0 1 0 4 181 238 false) maskedConv37) ∧
    (cv33T3d = .seq (cv33Set 0 2 0 37 0 1 0 0 5 239 244 false) (conv31Full c33Sel c33Sc) ∧
      cv37T3d = .seq (cv33Set 0 2 0 37 0 1 0 0 5 239 244 false) maskedConv37) ∧
    (cv33T4 = .seq (cv33Set 1 35 1 36 1 36 0 1 3 244 240 false) (conv31Full c33Sel c33Sc) ∧
      cv37T4 = .seq (cv33Set 1 35 1 36 1 36 0 1 3 244 240 false) maskedConv37) ∧
    (cv33T5 = .seq (cv33Set 0 2 1 36 1 0 0 2 3 239 241 false) (conv31Full c33Sel c33Sc) ∧
      cv37T5 = .seq (cv33Set 0 2 1 36 1 0 0 2 3 239 241 false) maskedConv37) ∧
    (cv33P2 = .seq (cv33Set 0 0 0 72 0 0 0 1 5 181 239 false) (conv31Full c33Sel c33Sc) ∧
      cv37P2 = .seq (cv33Set 0 0 0 72 0 0 0 1 5 181 239 false) maskedConv37) ∧
    (BeyondImp036Batch.bt36HA =
        .seq (cv33Set 1 35 0 1 1 36 0 1 0 238 242 false) (conv31Full c33Sel c33Sc) ∧
      bt37HA = .seq (cv33Set 1 35 0 1 1 36 0 1 0 238 242 false) maskedConv37) ∧
    (BeyondImp036Batch.bt36HB =
        .seq (cv33Set 0 2 0 1 1 0 0 1 0 239 243 false) (conv31Full c33Sel c33Sc) ∧
      bt37HB = .seq (cv33Set 0 2 0 1 1 0 0 1 0 239 243 false) maskedConv37) ∧
    (BeyondImp036Batch.bt36HU =
        .seq (cv33Set 0 1 1 36 1 37 0 1 0 244 245 true) (conv31Full c33Sel c33Sc) ∧
      bt37HU = .seq (cv33Set 0 1 1 36 1 37 0 1 0 244 245 true) maskedConv37) ∧
    (BeyondImp036TwoBatch.save36 =
        .seq (cv33Set 1 35 1 35 1 36 0 3 3 244 238 false) (conv31Full c33Sel c33Sc) ∧
      save37 = .seq (cv33Set 1 35 1 35 1 36 0 3 3 244 238 false) maskedConv37) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Progs

end BeyondImp037Call

#print axioms BeyondImp037Call.round37Views_meets
#print axioms BeyondImp037Call.Round37ViewsSpec.parts
#print axioms BeyondImp037Call.keep37_frame
#print axioms BeyondImp037Call.keep37_low
#print axioms BeyondImp037Call.keep37_of_off
#print axioms BeyondImp037Call.keep37_build
#print axioms BeyondImp037Call.keep37_piece
#print axioms BeyondImp037Call.keep37_slotC
#print axioms BeyondImp037Call.keep37_slotPrev
#print axioms BeyondImp037Call.stage37_keep37
#print axioms BeyondImp037Call.cv37Out_iff
#print axioms BeyondImp037Call.Cv37Out.runsOk
#print axioms BeyondImp037Call.Cv37Out.keep
#print axioms BeyondImp037Call.cv37CallOf_spec
#print axioms BeyondImp037Call.cv37Call_spec
#print axioms BeyondImp037Call.cv37Progs_eq
