module

public import BeyondImp033TypeAudit
public import Imp13PieceAudit

namespace BeyondImp033Piece

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sel BeyondImp033Q5 BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev
  BeyondImp033Expect BeyondImp033Call BeyondImp033Type

@[expose] public def pc33Conv13 : Stmt := cv33P2

@[expose] public def piece33Of (typeProg : Stmt) : Stmt :=
  .seq (pcTypes typeProg) (.seq pc33Conv13 (.seq pc31Step13 (.seq pc31Merge pcFinish)))

@[expose] public def piece33 : Stmt := piece33Of round33Type

public theorem piece33_eq : piece33 = .seq (pcTypes round33Type)
    (.seq pc33Conv13 (.seq pc31Step13 (.seq pc31Merge pcFinish))) := rfl

section Frames

variable {n : ℕ}

private theorem hold33 {w a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

public theorem keep33_piece {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (K : Keep33 ctx L raw u j m) (f : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ a = 208 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n)) :
    Keep33 ctx L raw u j m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have σ36 := K.static.sigma_eq
  have top := repIdTop31 n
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
    (by omega), ⟨ow trivial op, fun t ↦ ?_⟩, ⟨RepReady31.of_frame σ36.le K.reps.1 f
      fun a l u h ↦ ?_, repWords33_frame (by omega) K.reps.2 f fun a l u h ↦ ?_⟩,
    pc31_clean K.posClean (f.same fun i l u h ↦ ?_), ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have := hW a h; omega
  · have := hW i h; omega
  · have ht := t.isLt
    obtain ⟨hS, hC, hH⟩ := ot t
    exact ⟨ow ⟨by omega, by omega⟩ hS, ow ⟨by omega, by omega⟩ hC,
      fun hp ↦ ow ⟨by omega, by omega⟩ (hH hp)⟩
  · have := hW a h; omega
  · have := hW a h; omega
  · have := hW i h; omega
  · have := i.isLt
    exact hold33 f (K.sel.1 i) (by omega) fun h ↦ by have := hW _ h; omega
  · have := i.isLt
    exact hold33 f (K.sel.2 i) (by omega) fun h ↦ by have := hW _ h; omega

@[expose] public def PieceKeep33 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop :=
  Keep33 ctx L raw u j m ∧ RowList74 m Sb (L.pieceRows74 p prow) ∧ Holds m 176 j ∧
    Holds m 178 p ∧ Holds m 180 c ∧ Holds m 181 Sb ∧ Holds m 208 ans

public theorem PieceKeep33.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : PieceKeep33 ctx L raw u j p Sb c ans prow m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn W m m')
    (hW : ∀ a, W a → a < 176 ∨ (182 ≤ a ∧ a < 192) ∨
      (regionBase n .piece ≤ a ∧ a < segBase n 27)) :
    PieceKeep33 ctx L raw u j p Sb c ans prow m' := by
  obtain ⟨kp, pl, c176, c178, c180, c181, c208⟩ := h
  have hbig := word_big n
  have low := low_le_seg n
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  have off : ∀ a, (176 ≤ a ∧ a < 182) ∨ a = 208 ∨ (regionBase n .views ≤ a ∧
      a < regionBase n .piece) → ¬ W a := fun a ha hw ↦ by
    have := hW a hw
    omega
  refine ⟨keep33_piece kp f fun a hw ↦ ?_, pl.of_same (f.same fun a l u ↦ off a (by omega)),
    hold33 f c176 (by omega) (off _ (by omega)), hold33 f c178 (by omega) (off _ (by omega)),
    hold33 f c180 (by omega) (off _ (by omega)), hold33 f c181 (by omega) (off _ (by omega)),
    hold33 f c208 (by omega) (off _ (by omega))⟩
  have := hW a hw
  omega

public theorem pc33_typeKeep {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (f : FrameOn W m m')
    (hW : ∀ a, W a → type33Writes n a) {a v : ℕ} (h : Holds m a v)
    (ha : (176 ≤ a ∧ a < 185) ∨ a = 208 ∨ (regionBase n .views ≤ a ∧ a < regionBase n .piece)) :
    Holds m' a v := by
  have low := low_le_seg n
  have hbig := word_big n
  have Fa := lay33_facts n
  refine hold33 f h (by omega) fun hw ↦ ?_
  have := type33W_num n a (hW a hw)
  omega

@[expose] public def typesW33 (n a : ℕ) : Prop := type33Writes n a ∨ a = 182 ∨ a = 183

public theorem typesW33_piece (n j p c a : ℕ) (h : typesW33 n a) : piece33Writes n j p c a := by
  rcases h with (h | h | h) | h
  · exact Or.inl (type31Writes_sub_piece n j p c a h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · left
    unfold piece31Writes ctl74Item ctl74ItemLeft
    omega

public theorem cw2_piece (n j p c a : ℕ) (h : ty31CW n 2 a) : piece33Writes n j p c a :=
  Or.inl (type31Writes_sub_piece n j p c a (ty31CW_type n 2 a h))

public theorem cw2_num (n a : ℕ) (h : ty31CW n 2 a) :
    a < 176 ∨ (185 ≤ a ∧ a ≤ 191) ∨ (256 ≤ a ∧ a < seg n) ∨ (11 * seg n ≤ a ∧ a < 16 * seg n) ∨
      31 * seg n ≤ a :=
  pc31_conv13W n a h

public theorem s13W_piece33 (n j p c a : ℕ) (h : (128 ≤ a ∧ a < 175) ∨ s13W31 n a) :
    piece33Writes n j p c a :=
  Or.inl (pc31_s13W_piece n j p c a h)

end Frames

#print axioms keep33_piece
#print axioms PieceKeep33.frame
#print axioms pc33_typeKeep
#print axioms typesW33_piece
#print axioms cw2_piece
#print axioms cw2_num
#print axioms s13W_piece33

section Types

variable {n : ℕ}

@[expose] public noncomputable def pc33TCost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type33Run n)
    (i : ℕ) : ℕ :=
  if h : i < ctx.σ then type33Cost cg ctx L raw u j p ⟨i, h⟩ (tr ⟨i, h⟩) else 0

public theorem pc33TCost_sum (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type33Run n) :
    ∑ i ∈ range ctx.σ, pc33TCost cg ctx L raw u j p tr i =
      ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (tr t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [pc33TCost, t.isLt, ↓reduceDIte]

@[expose] public def pc33Empty : Type33Run n :=
  ⟨fun _ ↦ [], ⟨0, 0, fun _ ↦ []⟩, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ 0,
    fun _ ↦ [], fun _ ↦ [], fun _ ↦ []⟩

public theorem pc33TypesBody_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round33TypeSpec typeProg Kof cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) {r : ℕ} (npos : 0 < n)
    (hp : p ∈ largePieces74 ctx L)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep33 ctx L raw u j p Sb c ans prow m) {tr : Fin ctx.σ → Type33Run n}
    (okd : ∀ t' : Fin ctx.σ, (t' : ℕ) < t → (tr t').Ok (Kof n) ctx L u j p t')
    (slot7 : ∀ t' : Fin ctx.σ, (t' : ℕ) + 1 = t →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr t').cum))
    (c182 : Holds m 182 ((t : ℕ) + 1)) (c183 : Holds m 183 (r + 1)) :
    MemSpec (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1))) m
      fun k m' ↦ ∃ rn : Type33Run n, rn.Ok (Kof n) ctx L u j p t ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p rn.cum) ∧
        k ≤ type33Cost cg ctx L raw u j p t rn + cg * (n + 1) + 12 ∧
        PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Holds m' 182 ((t : ℕ) + 1 + 1) ∧
        Holds m' 183 r ∧ FrameOn (typesW33 n) m m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have hSb := pc31_hSb bLo bHi
  obtain ⟨K, plist, c176, c178, c180, c181, c208⟩ := keep
  have hlt : (t : ℕ) - 1 < ctx.σ := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
  have prem : 0 < (t : ℕ) →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr ⟨(t : ℕ) - 1, hlt⟩).cum) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 ctx u j (prevType31 t))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v)
          ((tr ⟨(t : ℕ) - 1, hlt⟩).cum v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, (tr ⟨(t : ℕ) - 1, hlt⟩).cum v = [] := by
    intro h0
    have e : ((⟨(t : ℕ) - 1, hlt⟩ : Fin ctx.σ) : ℕ) + 1 = t := by
      show (t : ℕ) - 1 + 1 = t
      omega
    have ok := okd ⟨(t : ℕ) - 1, hlt⟩ (by show (t : ℕ) - 1 < t; omega)
    have pe : prevType31 t = ⟨(t : ℕ) - 1, hlt⟩ := Fin.ext rfl
    refine ⟨slot7 _ e, fun v hv ↦ ?_, ok.cum_bd⟩
    have hc := ok.cum v hv
    rw [e] at hc
    rw [pe]
    exact hc
  refine MemSpec.bind (hT ctx L raw u j t p Sb prow (tr ⟨(t : ℕ) - 1, hlt⟩).cum m npos hp K
    bLo bHi plist pfacts prem c178 c182 c181) ?_
  rintro k₁ m₁ ⟨rn, ok, l7, lSb, K₁, f₁, hk₁⟩
  have g : ∀ a v, Holds m a v → ((176 ≤ a ∧ a < 185) ∨ a = 208) → Holds m₁ a v :=
    fun a v h ha ↦ pc33_typeKeep f₁ (fun _ h ↦ h) h (by omega)
  mstep addConstCell_spec (g _ _ c182 (by omega))
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read (g _ _ c183 (by omega)))
  have f₂ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m₁ (cellUpdate (cellUpdate m₁ 182
      (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  have keep₁ : PieceKeep33 ctx L raw u j p Sb c ans prow m₁ :=
    ⟨K₁, lSb, g _ _ c176 (by omega), g _ _ c178 (by omega),
      g _ _ c180 (by omega), g _ _ c181 (by omega), g _ _ c208 (by omega)⟩
  have keep₂ := keep₁.frame hSb f₂ fun a h ↦ by omega
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  refine ⟨rn, ok, l7.of_same (f₂.same fun a l u h ↦ by omega), by omega, keep₂, by vr_val,
    by vr_val, ?_⟩
  exact (f₁.mono fun a h ↦ Or.inl h).trans (f₂.mono fun a h ↦ Or.inr h)

public theorem pc33TypesLoop_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round33TypeSpec typeProg Kof cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep33 ctx L raw u j p Sb c ans prow m)
    (c182 : Holds m 182 1) (c183 : Holds m 183 ctx.σ) :
    MemSpec (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1)
      (subConstCell 183 183 1)))) m fun k m' ↦ ∃ tr : Fin ctx.σ → Type33Run n,
        (∀ t, (tr t).Ok (Kof n) ctx L u j p t) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k ≤ ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (tr t) +
          (cg * (n + 1) + 16) * ctx.σ + 3 ∧
        PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Holds m' 182 (ctx.σ + 1) ∧
        FrameOn (typesW33 n) m m' := by
  have hbig := word_big n
  set K := cg * (n + 1) + 16 with hK
  refine MemSpec.mono (MemSpec.whileCell_acc (N := ctx.σ) (a := 0)
    (fun r m' a ↦ r ≤ ctx.σ ∧ Holds m' 183 r ∧ Holds m' 182 (ctx.σ - r + 1) ∧
      PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ FrameOn (typesW33 n) m m' ∧
      ∃ tr : Fin ctx.σ → Type33Run n,
        (∀ t : Fin ctx.σ, (t : ℕ) < ctx.σ - r → (tr t).Ok (Kof n) ctx L u j p t) ∧
        (∀ t : Fin ctx.σ, (t : ℕ) + 1 = ctx.σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        a ≤ ∑ i ∈ range (ctx.σ - r), pc33TCost cg ctx L raw u j p tr i + K * (ctx.σ - r))
    (by omega) (fun r m' a h ↦ ⟨by have := h.1; have := keep.1.static.sigma_eq; omega, h.2.1⟩)
    ?_ ?_) ?_
  · rintro r m₁ a ⟨hr, h183, h182, keep₁, f₁, tr, okd, slots, ha⟩
    have hlt : ctx.σ - (r + 1) < ctx.σ := by omega
    refine MemSpec.mono (pc33TypesBody_spec hT ⟨ctx.σ - (r + 1), hlt⟩ (r := r) npos hp bLo bHi
      pfacts keep₁ (tr := tr) (fun t' h ↦ okd t' h) (fun t' h ↦ slots t' h) h182 h183) ?_
    rintro k m₂ ⟨rn, ok, l7, cost, keep₂, h182', h183', f₂⟩
    have e1 : ctx.σ - r = ctx.σ - (r + 1) + 1 := by omega
    refine ⟨by omega, h183', ?_, keep₂, f₁.trans f₂,
      Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn, ?_, ?_, ?_⟩
    · rw [e1]; exact h182'
    · intro t'' h''
      by_cases hq : t'' = ⟨ctx.σ - (r + 1), hlt⟩
      · subst hq; rw [Function.update_self]; exact ok
      · rw [Function.update_of_ne hq]
        refine okd t'' ?_
        have : (t'' : ℕ) ≠ ctx.σ - (r + 1) := fun e ↦ hq (Fin.ext e)
        omega
    · intro t'' h''
      have hq : t'' = ⟨ctx.σ - (r + 1), hlt⟩ :=
        Fin.ext (by show (t'' : ℕ) = ctx.σ - (r + 1); omega)
      subst hq
      rw [Function.update_self]
      exact l7
    · rw [e1, Finset.sum_range_succ]
      have same : ∑ i ∈ range (ctx.σ - (r + 1)),
          pc33TCost cg ctx L raw u j p (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) i =
          ∑ i ∈ range (ctx.σ - (r + 1)), pc33TCost cg ctx L raw u j p tr i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hiσ : i < ctx.σ := by omega
        unfold pc33TCost
        simp only [hiσ, ↓reduceDIte]
        rw [Function.update_of_ne (fun e ↦ by
          have := congrArg Fin.val e
          simp only at this
          omega)]
      have last : pc33TCost cg ctx L raw u j p (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn)
          (ctx.σ - (r + 1)) = type33Cost cg ctx L raw u j p ⟨ctx.σ - (r + 1), hlt⟩ rn := by
        unfold pc33TCost
        simp only [hlt, ↓reduceDIte, Function.update_self]
      rw [same, last]
      have : K * (ctx.σ - (r + 1) + 1) = K * (ctx.σ - (r + 1)) + K := by ring
      omega
  · refine ⟨le_rfl, c183, by rw [Nat.sub_self]; exact c182, keep, FrameOn.refl _ _,
      fun _ ↦ pc33Empty, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega), ?_⟩
    simp
  · rintro k m' ⟨a', ⟨-, -, h182, keep', f', tr, okd, slots, ha⟩, hk⟩
    rw [Nat.sub_zero] at okd slots ha h182
    rw [pc33TCost_sum] at ha
    exact ⟨tr, fun t ↦ okd t t.isLt, slots (lastType ctx) (lastType_succ ctx), by omega, keep',
      h182, f'⟩

public theorem pc33Types_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round33TypeSpec typeProg Kof cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep33 ctx L raw u j p Sb c ans prow m) :
    MemSpec (pcTypes typeProg) m fun k m' ↦ ∃ tr : Fin ctx.σ → Type33Run n,
        (∀ t, (tr t).Ok (Kof n) ctx L u j p t) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k ≤ ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (tr t) +
          (cg * (n + 1) + 16) * ctx.σ + 9 ∧
        PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Holds m' 182 (ctx.σ + 1) ∧
        FrameOn (typesW33 n) m m' := by
  have hbig := word_big n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  unfold pcTypes
  mstep storeConstCell_spec (k := 1) (dst := 182)
  mstep storeConstCell_spec (k := 36) (dst := 183)
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  refine MemSpec.mono (pc33TypesLoop_spec hT npos hp bLo bHi pfacts keep₁ (by vr_read)
    (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨tr, ok, l7, cost, keep', h182, f'⟩
  exact ⟨tr, ok, l7, by omega, keep', h182,
    (f₀.mono fun a h ↦ by unfold typesW33; omega).trans f'⟩

end Types

#print axioms pc33TCost_sum
#print axioms pc33TypesBody_spec
#print axioms pc33TypesLoop_spec
#print axioms pc33Types_spec

section Main

variable {n : ℕ}

public theorem pc33_cost_le {n P cg G A : ℕ} (hP : P ≤ n) (hcg : 2000 ≤ cg)
    (hG : G ≤ 100 * A) :
    (cg * (n + 1) + 16) * 36 + 9 + 200 + (704 * P + 221) + (G + 404 * P + 250) + 120 ≤
      cg * ((36 + 1) * (n + 1) + A) := by
  have h1 : cg * ((36 + 1) * (n + 1) + A) = 36 * (cg * (n + 1)) + cg * (n + 1) + cg * A := by
    ring
  have h2 : 2000 * (n + 1) ≤ cg * (n + 1) := Nat.mul_le_mul_right (n + 1) hcg
  have h4 : 100 * A ≤ cg * A := Nat.mul_le_mul_right A (by omega)
  have h5 : (cg * (n + 1) + 16) * 36 = 36 * (cg * (n + 1)) + 576 := by ring
  rw [h1, h5]
  nlinarith

@[expose] public def pc33Post (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (c ans : ℕ)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ (tr : Fin ctx.σ → Type33Run n) (o13 : Fin n → List (ℕ × ℕ))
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

public theorem pc33Back {Kof : ℕ → RoundConsts74} {cg : ℕ} (hcg : 2000 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {c ans K : ℕ} {m m₃ : Mem (wordWidth 96 n)}
    {tr : Fin ctx.σ → Type33Run n} {o13 : Fin n → List (ℕ × ℕ)}
    (st : Static74 m ctx L) (kp₃ : Keep33 ctx L raw u j m₃)
    (hans : ans < 2 ^ wordWidth 96 n) (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (rF : ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n) (hjw : (j : ℕ) < 2 ^ wordWidth 96 n)
    (h176 : Holds m₃ 176 j) (h178 : Holds m₃ 178 p) (h180 : Holds m₃ 180 c)
    (h208 : Holds m₃ 208 ans) (r175 : Holds m₃ 175 (pieceGround74 ctx L p).card)
    (okT : ∀ t, (tr t).Ok (Kof n) ctx L u j p t)
    (cn13 : ∀ v ∈ L.piece p, CanonicalRuns (o13 v) ∧
      ∀ x ∈ o13 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr13 : ∀ v ∈ L.piece p ∩ L.bd, LocalRuns (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o13 v))
    (l7 : RowList74 m₃ (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum))
    (l9 : RowList74 m₃ (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p
      (ordC33 ctx u j (lastType ctx)) o13)))
    (F3 : FrameOn (piece33Writes n j p c) m m₃)
    (hK : K ≤ ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (tr t) +
        (cg * (n + 1) + 16) * ctx.σ + 9 +
        (conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) + cv33SetCost) +
      (∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s + 704 * (L.piece p).card + 221)) :
    MemSpec (.seq pc31Merge pcFinish) m₃ fun k m' ↦
      pc33Post Kof cg ctx L raw u j p c ans m (K + k) m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  set ord := ordC33 ctx u j (lastType ctx) with hord
  set outA := (tr (lastType ctx)).cum with hA
  set outB := step13Row74 ctx L j p ord o13 with hB
  have cumOk := (okT (lastType ctx)).cum
  have cumBd := (okT (lastType ctx)).cum_bd
  have ls := lastType_succ ctx
  have shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb]; exact step13Row74_shape (cn13 v hv).1 (cn13 v hv).2
    · rw [ite_eq_right hb]
      obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have lrAll : ∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ctx.σ) v) (if v ∈ L.bd then outB v else outA v) := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb, hB]
      unfold step13Row74
      rw [ite_eq_left hb]
      exact (clipRow74_step13 ctx L j p v ord (cn13 v hv).1.1
        (canonicalRuns_sorted (cn13 v hv).1) (lr13 v (Finset.mem_inter.mpr ⟨hv, hb⟩))).1
    · rw [ite_eq_right hb]
      have h := (cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)).2.2
      rw [ls] at h
      exact h
  have st₃ := kp₃.static
  have r0₃ : Holds m₃ 202 (ctx.E - 4 * ctx.Δ) := st₃.dirs.r0

  refine MemSpec.bind (pc31Merge_spec st₃ j p outA outB shape l7 l9 cLo cHi hjw h176
    h178 h180 r175) ?_
  rintro k₆ m₆ ⟨bankList, ptr, h156, h153, h159, f₆, cost₆⟩
  set B := regionBase n (bank74 (j + 1)) with hBdef
  have b1 := bank74_window n (j + 1)
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  obtain ⟨cN, -, -⟩ := st.sizes
  have pL := p.isLt
  have off6 : ∀ a, a = 176 ∨ a = 180 ∨ a = 202 ∨ a = 208 →
      ¬ ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨ (B + c ≤ a ∧ a < B + seg n) ∨
        (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) := fun a h hw ↦ by
    unfold bankTable74 at cLo
    omega
  have lenG : (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v).length =
      (L.piece p).card := L.pieceRows74_length p _
  have hdr := bankList.header (i := (L.pieceRows74 p fun v ↦
    if v ∈ L.bd then outB v else outA v).length) le_rfl
  have bfit := bankList.2.1
  rw [lenG] at hdr bfit
  have flagLe : nfFlag74 (pieceGround74 ctx L p).card
      (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ≤ 1 := by
    unfold nfFlag74; split_ifs <;> omega

  refine MemSpec.mono (pcFinish_spec (by omega) (by omega) (by omega) (by omega) rF hans flagLe
    h156 h153 (hold33 f₆ h180 (by omega) (off6 _ (by omega))) hdr h159
    (hold33 f₆ r0₃ (by omega) (off6 _ (by omega)))
    (hold33 f₆ h176 (by omega) (off6 _ (by omega)))
    (hold33 f₆ h208 (by omega) (off6 _ (by omega)))) ?_
  rintro k₇ m₇ ⟨h180', h208', f₇, cost₇⟩
  have W67 : ∀ a, ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨ (B + c ≤ a ∧ a < B + seg n) ∨
      (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) →
      a < 192 ∨ a = 208 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n) := fun a h ↦ by
    unfold bankTable74 at cLo
    omega
  have kp₇ : Keep33 ctx L raw u j m₇ :=
    keep33_piece (keep33_piece kp₃ f₆ W67) f₇ fun a h ↦ by omega
  refine ⟨tr, o13, bdBound74 ctx L j p o13, fun v ↦ if v ∈ L.bd then outB v else outA v, okT,
    fun s hs ↦ ⟨(cn13 s (Finset.mem_inter.mp hs).1).1, (cn13 s (Finset.mem_inter.mp hs).1).2,
      lr13 s hs⟩, fun s _ ↦ le_rfl, fun v hv ↦ by
      beta_reduce; rw [ite_eq_right (Finset.mem_sdiff.mp hv).2],
    fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2, lrAll v hv⟩,
    (f₇.read (by omega) (by omega)).trans ptr,
    bankList.of_same (f₇.same fun a l u h ↦ by omega), ?_, ?_, kp₇, ?_, ?_⟩
  · show Holds m₇ 180 (c + rowListCells (L.pieceRows74 p fun v ↦
      if v ∈ L.bd then outB v else outA v))
    unfold rowListCells
    rw [lenG]
    simpa only [Nat.add_assoc] using h180'
  · show Holds m₇ 208 (max ans (pieceReadout74 ctx L j p))
    rw [← readout74_eq st j p _ _ lrAll shape ans]
    exact h208'
  · refine F3.trans ((f₆.mono fun a h ↦ Or.inl ?_).trans (f₇.mono fun a h ↦ Or.inl ?_))
    · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
        cstackBase
      have e27 : segBase n 27 = 27 * seg n := rfl
      omega
    · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
        cstackBase
      omega
  · have gLe : ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length ≤
        100 * ∑ v ∈ L.piece p, (if v ∈ L.bd then outB v else outA v).length := by
      rw [Finset.mul_sum]
    have hP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
    have arith := pc33_cost_le hP hcg gLe
    rw [← σ36] at arith
    have eS : cv33SetCost = 200 := rfl
    show K + (k₆ + k₇) ≤ ∑ t : Fin ctx.σ, type33Cost cg ctx L raw u j p t (tr t) +
        conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          ord +
        ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          (if v ∈ L.bd then outB v else outA v).length)
    omega

public theorem round33PieceOf_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round33TypeSpec typeProg Kof cg) (hcg : c31Const 450 300 ≤ cg) :
    Round33PieceSpec (piece33Of typeProg) Kof cg := by
  intro n ctx L raw u j p Sb c ans prow m c176 hans npos hp K bLo bHi plist pfacts cLo cHi c178
    c181 c180 c208
  show MemSpec _ m (pc33Post Kof cg ctx L raw u j p c ans m)
  have hbig := word_big n
  have hcg2 : 2000 ≤ cg := by unfold c31Const at hcg; omega
  have σ36 := K.static.sigma_eq
  have st := K.static
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨rF, hjw⟩ := pc_rFits st npos hp j
  have hSb := pc31_hSb bLo bHi
  have keep0 : PieceKeep33 ctx L raw u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece33Of pc33Conv13

  refine MemSpec.bind (pc33Types_spec hT npos hp bLo bHi pfacts keep0) ?_
  rintro k₁ m₁ ⟨tr, okT, l7, cost₁, keep₁, c182₁, f₁⟩
  obtain ⟨K₁, plist₁, h176₁, h178₁, h180₁, h181₁, h208₁⟩ := keep₁
  have cumOk := (okT (lastType ctx)).cum
  have cumBd := (okT (lastType ctx)).cum_bd
  have cumShape : ∀ v ∈ L.piece p, CanonicalRuns ((tr (lastType ctx)).cum v) ∧
      ∀ x ∈ (tr (lastType ctx)).cum v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cumBd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have cells7 := type74_cells st cumShape

  refine MemSpec.bind (cv33P2_spec (cg := cg) hcg K₁ hp (le_trans (Nat.le_add_right _ _) bLo)
    bHi plist₁ pfacts h178₁ c182₁ h181₁) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, lr13, -, scr13, r13, st₂, -⟩, K₂, f₂, cost₂⟩
  have g2 : ∀ a v, Holds m₁ a v → ((176 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₂ a v :=
    fun a v h ha ↦ hold33 f₂ h (by omega) (fun hw ↦ by have := cw2_num n a hw; omega)
  have l7₂ := l7.of_same (f₂.same fun a l u h ↦ by have := cw2_num n a h; omega)

  refine MemSpec.bind (pc31Step13_spec st₂ j p (ordC33 ctx u j (lastType ctx)) o13 cn13 l13
    (by omega) (g2 _ _ h176₁ (by omega)) (g2 _ _ h178₁ (by omega)) scr13) ?_
  rintro k₃ m₃ ⟨l9, st₃, f₃, cost₃⟩
  have W3 : ∀ a, ((128 ≤ a ∧ a < 175) ∨ s13W31 n a) →
      (128 ≤ a ∧ a < 175) ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
        (22 * seg n ≤ a ∧ a < 23 * seg n) := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl h
    · exact s13W31_num n a h
  have kp₃ : Keep33 ctx L raw u j m₃ := keep33_piece K₂ f₃ fun a h ↦ by have := W3 a h; omega
  have g3 : ∀ a v, Holds m₂ a v → ((175 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₃ a v :=
    fun a v h ha ↦ hold33 f₃ h (by omega) (fun hw ↦ by have := W3 a hw; omega)
  have l7₃ := l7₂.of_same (f₃.same fun a l u h ↦ by have := W3 a h; omega)
  have F3 : FrameOn (piece33Writes n j p c) m m₃ :=
    (f₁.mono fun a h ↦ typesW33_piece n j p c a h).trans
      ((f₂.mono fun a h ↦ cw2_piece n j p c a h).trans
        (f₃.mono fun a h ↦ s13W_piece33 n j p c a h))

  refine MemSpec.mono (pc33Back (K := k₁ + (k₂ + k₃)) hcg2 st kp₃ hans cLo cHi rF hjw
    (g3 _ _ (g2 _ _ h176₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h178₁ (by omega)) (by omega))
    (g3 _ _ (g2 _ _ h180₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h208₁ (by omega)) (by omega))
    (g3 _ _ r13 (by omega)) okT cn13 lr13 l7₃ l9 F3 (by omega)) ?_
  intro k m' h
  rwa [show k₁ + (k₂ + (k₃ + k)) = k₁ + (k₂ + k₃) + k by omega]

public theorem round33Piece_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) :
    Round33PieceSpec piece33 (fun n ↦ queryConsts74 T C C1 ε n 1000) cg :=
  round33PieceOf_spec (round33Type_spec hcg rep Cpos C1pos lin T) hcg

public theorem round33Piece_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ (T : ℕ → ℕ) (cg : ℕ), c31Const 450 300 ≤ cg →
      Round33PieceSpec piece33 (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  obtain ⟨C, C1, Cpos, C1pos, h⟩ := round33Type_constants ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T cg hcg ↦ round33PieceOf_spec (h T cg hcg) hcg⟩

public theorem round33PieceSpec_iff (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Round33PieceSpec prog Kof cg ↔
      ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
        (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
        (m : Mem (wordWidth 96 n)),
        Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
        0 < n → p ∈ largePieces74 ctx L → Keep33 ctx L raw u j m →
        regionBase n (bank74 j) + bankTable74 n ≤ Sb →
        Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
        RowList74 m Sb (L.pieceRows74 p prow) →
        (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
          (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
        bankTable74 n ≤ c →
        c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
        Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
        Holds m dir74Ans ans →
        MemSpec prog m (pc33Post Kof cg ctx L raw u j p c ans m) :=
  Iff.rfl

end Main

end BeyondImp033Piece

#print axioms BeyondImp033Piece.piece33_eq
#print axioms BeyondImp033Piece.pc33_cost_le
#print axioms BeyondImp033Piece.pc33Back
#print axioms BeyondImp033Piece.round33PieceOf_spec
#print axioms BeyondImp033Piece.round33Piece_spec
#print axioms BeyondImp033Piece.round33Piece_constants
#print axioms BeyondImp033Piece.round33PieceSpec_iff
