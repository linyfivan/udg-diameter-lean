module

public import Imp13RoundSpecAudit

namespace ImproveAudit

open scoped BigOperators
open Finset BaselineAudit UDG.Ram

@[expose] public def pc31Set13 : Stmt :=
  .seq (storeConstCell 36 185) (.seq (storeConstCell 72 186) (.seq (copyWordCell 238 187)
  (.seq (copyWordCell 239 188) (.seq (storeConstCell 0 189) (.seq (storeConstCell 2 190)
    (storeConstCell 108 191))))))

@[expose] public def pc31Conv13 (conv : Stmt) : Stmt := .seq pc31Set13 conv

@[expose] public def s13Setup31 : Stmt :=
  .seq (addConstCell 157 193 1) (.seq (bumpCell 158 227 157 7) (.seq (bumpCell 158 158 178 1)
  (.seq (derefWordCell 158 16 152) (.seq (copyWordCell 152 151) (.seq (bumpCell 158 158 157 1)
  (.seq (derefWordCell 158 16 150) (.seq (copyWordCell 150 166) (.seq (copyWordCell 150 169)
  (.seq (copyWordCell 176 161) (.seq (copyWordCell 235 162) (.seq (bumpCell 163 162 193 4)
  (.seq (addConstCell 163 163 2) (.seq (copyWordCell 236 164) (.seq (copyWordCell 239 165)
  (.seq (copyWordCell 246 168) (.seq (copyWordCell 168 132) (copyWordCell 150 133)))))))))))))))))

@[expose] public def pc31Step13 : Stmt :=
  .seq s13Setup31 (.seq (rowListInit 128) (whileCell 150 s13Body))

@[expose] public def mg31Body : Stmt :=
  .seq pcPrologue (.seq (iteCell 154 (copyWordCell 244 132) (copyWordCell 246 132)) mgTail)

@[expose] public def pc31Merge : Stmt :=
  .seq mgBank (.seq mgSetup (.seq (rowListInit 128) (whileCell 150 mg31Body)))

@[expose] public def round31Piece (typeProg conv : Stmt) : Stmt :=
  .seq (pcTypes typeProg) (.seq (pc31Conv13 conv) (.seq pc31Step13 (.seq pc31Merge pcFinish)))

section frames
variable {n : ℕ}

private theorem pc31_frame_of {w c C lo hi : ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (k : Keeps c lo hi m m') (s : Same 0 C m m')
    (hW : ∀ i, (C ≤ i ∧ i < c) ∨ (lo ≤ i ∧ i < hi) → W i) : FrameOn W m m' := by
  intro i fi wi
  by_cases h1 : i < C
  · exact s.read fi (Nat.zero_le _) h1
  · refine k.read fi ?_ ?_
    · by_contra h2
      exact wi (hW i (Or.inl ⟨by omega, by omega⟩))
    · by_contra h2
      exact wi (hW i (Or.inr ⟨by omega, by omega⟩))

private theorem pc31_hold {w a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

public theorem pc31_ordersReady {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (hσ : ctx.σ ≤ 36)
    (h : OrdersReady31 ctx raw u j m) (s : Same (segBase n 29) (segBase n 30) m m') :
    OrdersReady31 ctx raw u j m' := by
  have fit := segments_fit n
  have e30 : segBase n 30 = 30 * seg n := rfl
  intro o
  obtain ⟨h1, h2⟩ := h o
  have hk := ordSlot31_le hσ o
  obtain ⟨-, hr⟩ := lay31_ordSlot_range (n := n) (N := n) hk le_rfl
  have lo : segBase n 29 ≤ lay31OrdSlot n (ordSlot31 ctx.σ o) := by
    unfold lay31OrdSlot lay31Ord; omega
  refine ⟨fun r ↦ holds_of_same74 s (h1 r) ?_ ?_ ?_, fun x ↦ holds_of_same74 s (h2 x) ?_ ?_ ?_⟩
  all_goals first | (have := r.isLt; omega) | (have := x.isLt; omega)

public theorem pc31_clean {m m' : Mem (wordWidth 96 n)} (h : CleanWords (lay31Pos n) n n m)
    (s : Same (segBase n 32) (segBase n 33) m m') : CleanWords (lay31Pos n) n n m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  intro q hq
  rw [s.read (by unfold lay31Pos lay31ConvPos; omega) (by unfold lay31Pos lay31ConvPos; omega)
    (by unfold lay31Pos lay31ConvPos; omega)]
  exact h q hq

@[expose] public def Keep31 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ Dir31Extra m n ∧ OrdersReady31 ctx raw u j m ∧ RepReady31 ctx raw j m ∧
    CleanWords (lay31Pos n) n n m

public theorem Keep31.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : Keep31 ctx L raw u j m) (f : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ a = 208 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n)) :
    Keep31 ctx L raw u j m' := by
  obtain ⟨st, dx, orr, rr, cl⟩ := h
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  have top := repIdTop31 n
  refine ⟨pc_static st f fun a h ↦ ?_, dx.of_same (f.same fun i l u hw ↦ ?_) le_rfl le_rfl
    (by omega), pc31_ordersReady σ36.le orr (f.same fun i l u hw ↦ ?_),
    RepReady31.of_frame σ36.le rr f fun a l u hw ↦ ?_, pc31_clean cl (f.same fun i l u hw ↦ ?_)⟩
  · have := hW a h; omega
  · have := hW i hw; omega
  · have := hW i hw; omega
  · have := hW a hw; omega
  · have := hW i hw; omega

public theorem pc31W_num (n a : ℕ) (h : type31Writes n a) :
    a < 176 ∨ (185 ≤ a ∧ a ≤ 191) ∨ (256 ≤ a ∧ a < seg n) ∨ (7 * seg n ≤ a ∧ a < 8 * seg n) ∨
      (11 * seg n ≤ a ∧ a < 27 * seg n) ∨
      (31 * seg n ≤ a ∧ repIdBase31 n 73 ≤ a ∧ a < 37 * seg n) := by
  have top := repIdTop31 n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have so : regionBase n .sort = 7 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  unfold type31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at h
  omega

public theorem pc31_hSb {L : StaticData74 n} {j : ℕ}
    {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n) :
    regionBase n .views ≤ Sb ∧ Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece := by
  have bw := bank74_window n j
  unfold bankTable74 at bLo
  omega

@[expose] public def PieceKeep31 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop :=
  Keep31 ctx L raw u j m ∧ RowList74 m Sb (L.pieceRows74 p prow) ∧ Holds m 176 j ∧
    Holds m 178 p ∧ Holds m 180 c ∧ Holds m 181 Sb ∧ Holds m 208 ans

public theorem PieceKeep31.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : PieceKeep31 ctx L raw u j p Sb c ans prow m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn W m m')
    (hW : ∀ a, W a → a < 176 ∨ (182 ≤ a ∧ a < 192) ∨
      (regionBase n .piece ≤ a ∧ a < segBase n 27)) :
    PieceKeep31 ctx L raw u j p Sb c ans prow m' := by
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
  refine ⟨kp.frame f fun a hw ↦ ?_, pl.of_same (f.same fun a l u ↦ off a (by omega)),
    pc31_hold f c176 (by omega) (off _ (by omega)), pc31_hold f c178 (by omega) (off _ (by omega)),
    pc31_hold f c180 (by omega) (off _ (by omega)), pc31_hold f c181 (by omega) (off _ (by omega)),
    pc31_hold f c208 (by omega) (off _ (by omega))⟩
  have := hW a hw
  omega

public theorem pc31_typeKeep {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (f : FrameOn W m m')
    (hW : ∀ a, W a → type31Writes n a) {a v : ℕ} (h : Holds m a v)
    (ha : (176 ≤ a ∧ a < 185) ∨ a = 208 ∨ (regionBase n .views ≤ a ∧ a < regionBase n .piece)) :
    Holds m' a v := by
  have low := low_le_seg n
  have hbig := word_big n
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have fit := segments_fit n
  refine pc31_hold f h (by omega) fun hw ↦ ?_
  have := pc31W_num n a (hW a hw)
  omega

@[expose] public def typesW31 (n a : ℕ) : Prop := type31Writes n a ∨ a = 182 ∨ a = 183

end frames

#print axioms pc31_ordersReady
#print axioms pc31_clean
#print axioms Keep31.frame
#print axioms pc31W_num
#print axioms pc31_hSb
#print axioms PieceKeep31.frame
#print axioms pc31_typeKeep

section types
variable {n : ℕ}

@[expose] public noncomputable def pc31TCost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type31Run n)
    (i : ℕ) : ℕ :=
  if h : i < ctx.σ then type31Cost cg ctx L raw u j p ⟨i, h⟩ (tr ⟨i, h⟩) else 0

public theorem pc31TCost_sum (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type31Run n) :
    ∑ i ∈ range ctx.σ, pc31TCost cg ctx L raw u j p tr i =
      ∑ t : Fin ctx.σ, type31Cost cg ctx L raw u j p t (tr t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [pc31TCost, t.isLt, ↓reduceDIte]

@[expose] public def pc31Empty : Type31Run n :=
  ⟨fun _ ↦ [], ⟨0, 0, fun _ ↦ []⟩, fun _ ↦ [], fun _ ↦ [], fun _ ↦ 0, fun _ ↦ []⟩

public theorem lastType_succ (ctx : Section74Context n) : (lastType ctx : ℕ) + 1 = ctx.σ := by
  have := ctx.sigmaPos
  show ctx.σ - 1 + 1 = ctx.σ
  omega

public theorem pc31TypesBody_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cgT : ℕ}
    (hT : Round31TypeSpec typeProg Kof cgT) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) {r : ℕ} (npos : 0 < n)
    (hp : p ∈ largePieces74 ctx L)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep31 ctx L raw u j p Sb c ans prow m) {tr : Fin ctx.σ → Type31Run n}
    (okd : ∀ t' : Fin ctx.σ, (t' : ℕ) < t → (tr t').Ok (Kof n) ctx L raw u j p t')
    (slot7 : ∀ t' : Fin ctx.σ, (t' : ℕ) + 1 = t →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr t').cum))
    (c182 : Holds m 182 ((t : ℕ) + 1)) (c183 : Holds m 183 (r + 1)) :
    MemSpec (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1))) m
      fun k m' ↦ ∃ rn : Type31Run n, rn.Ok (Kof n) ctx L raw u j p t ∧
        RowList74 m' (slotBase74 n 1) (L.pieceRows74 p rn.o3) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p rn.cum) ∧
        k ≤ type31Cost cgT ctx L raw u j p t rn + cgT * (n + 1) + 12 ∧
        PieceKeep31 ctx L raw u j p Sb c ans prow m' ∧ Holds m' 182 ((t : ℕ) + 1 + 1) ∧
        Holds m' 183 r ∧ FrameOn (typesW31 n) m m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have hSb := pc31_hSb bLo bHi
  obtain ⟨⟨st, dx, orr, rr, cl⟩, plist, c176, c178, c180, c181, c208⟩ := keep
  have hlt : (t : ℕ) - 1 < ctx.σ := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
  have prem : 0 < (t : ℕ) →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr ⟨(t : ℕ) - 1, hlt⟩).cum) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (prevType31 t))))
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
  refine MemSpec.bind (hT ctx L raw u j t p Sb prow (tr ⟨(t : ℕ) - 1, hlt⟩).cum m npos hp st dx
    orr rr cl bLo bHi plist pfacts prem c178 c182 c181) ?_
  rintro k₁ m₁ ⟨rn, ok, l1, l7, lSb, st₁, dx₁, orr₁, rr₁, cl₁, f₁, hk₁⟩
  have g : ∀ a v, Holds m a v → ((176 ≤ a ∧ a < 185) ∨ a = 208) → Holds m₁ a v :=
    fun a v h ha ↦ pc31_typeKeep f₁ (fun _ h ↦ h) h (by omega)
  mstep addConstCell_spec (g _ _ c182 (by omega))
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read (g _ _ c183 (by omega)))
  have f₂ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m₁ (cellUpdate (cellUpdate m₁ 182
      (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  have keep₁ : PieceKeep31 ctx L raw u j p Sb c ans prow m₁ :=
    ⟨⟨st₁, dx₁, orr₁, rr₁, cl₁⟩, lSb, g _ _ c176 (by omega), g _ _ c178 (by omega),
      g _ _ c180 (by omega), g _ _ c181 (by omega), g _ _ c208 (by omega)⟩
  have keep₂ := keep₁.frame hSb f₂ fun a h ↦ by omega
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  have s1 : slotBase74 n 1 = 14 * seg n := rfl
  refine ⟨rn, ok, l1.of_same (f₂.same fun a l u h ↦ by omega),
    l7.of_same (f₂.same fun a l u h ↦ by omega), by omega, keep₂, by vr_val, by vr_val, ?_⟩
  exact (f₁.mono fun a h ↦ Or.inl h).trans (f₂.mono fun a h ↦ Or.inr h)

public theorem pc31TypesLoop_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cgT : ℕ}
    (hT : Round31TypeSpec typeProg Kof cgT) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep31 ctx L raw u j p Sb c ans prow m)
    (c182 : Holds m 182 1) (c183 : Holds m 183 ctx.σ) :
    MemSpec (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1)
      (subConstCell 183 183 1)))) m fun k m' ↦ ∃ tr : Fin ctx.σ → Type31Run n,
        (∀ t, (tr t).Ok (Kof n) ctx L raw u j p t) ∧
        RowList74 m' (slotBase74 n 1) (L.pieceRows74 p (tr (lastType ctx)).o3) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k ≤ ∑ t : Fin ctx.σ, type31Cost cgT ctx L raw u j p t (tr t) +
          (cgT * (n + 1) + 16) * ctx.σ + 3 ∧
        PieceKeep31 ctx L raw u j p Sb c ans prow m' ∧ FrameOn (typesW31 n) m m' := by
  have hbig := word_big n
  set K := cgT * (n + 1) + 16 with hK
  refine MemSpec.mono (MemSpec.whileCell_acc (N := ctx.σ) (a := 0)
    (fun r m' a ↦ r ≤ ctx.σ ∧ Holds m' 183 r ∧ Holds m' 182 (ctx.σ - r + 1) ∧
      PieceKeep31 ctx L raw u j p Sb c ans prow m' ∧ FrameOn (typesW31 n) m m' ∧
      ∃ tr : Fin ctx.σ → Type31Run n,
        (∀ t : Fin ctx.σ, (t : ℕ) < ctx.σ - r → (tr t).Ok (Kof n) ctx L raw u j p t) ∧
        (∀ t : Fin ctx.σ, (t : ℕ) + 1 = ctx.σ - r →
          RowList74 m' (slotBase74 n 1) (L.pieceRows74 p (tr t).o3) ∧
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        a ≤ ∑ i ∈ range (ctx.σ - r), pc31TCost cgT ctx L raw u j p tr i + K * (ctx.σ - r))
    (by omega) (fun r m' a h ↦ ⟨by have := h.1; have := keep.1.1.sigma_eq; omega, h.2.1⟩) ?_
    ?_) ?_
  · rintro r m₁ a ⟨hr, h183, h182, keep₁, f₁, tr, okd, slots, ha⟩
    have hlt : ctx.σ - (r + 1) < ctx.σ := by omega
    refine MemSpec.mono (pc31TypesBody_spec hT ⟨ctx.σ - (r + 1), hlt⟩ (r := r) npos hp bLo bHi
      pfacts keep₁ (tr := tr) (fun t' h ↦ okd t' h) (fun t' h ↦ (slots t' h).2) h182 h183) ?_
    rintro k m₂ ⟨rn, ok, l1, l7, cost, keep₂, h182', h183', f₂⟩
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
      have hq : t'' = ⟨ctx.σ - (r + 1), hlt⟩ := Fin.ext (by show (t'' : ℕ) = ctx.σ - (r + 1); omega)
      subst hq
      rw [Function.update_self]
      exact ⟨l1, l7⟩
    · rw [e1, Finset.sum_range_succ]
      have same : ∑ i ∈ range (ctx.σ - (r + 1)),
          pc31TCost cgT ctx L raw u j p (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) i =
          ∑ i ∈ range (ctx.σ - (r + 1)), pc31TCost cgT ctx L raw u j p tr i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hiσ : i < ctx.σ := by omega
        unfold pc31TCost
        simp only [hiσ, ↓reduceDIte]
        rw [Function.update_of_ne (fun e ↦ by
          have := congrArg Fin.val e
          simp only at this
          omega)]
      have last : pc31TCost cgT ctx L raw u j p (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn)
          (ctx.σ - (r + 1)) = type31Cost cgT ctx L raw u j p ⟨ctx.σ - (r + 1), hlt⟩ rn := by
        unfold pc31TCost
        simp only [hlt, ↓reduceDIte, Function.update_self]
      rw [same, last]
      have : K * (ctx.σ - (r + 1) + 1) = K * (ctx.σ - (r + 1)) + K := by ring
      omega
  · refine ⟨le_rfl, c183, by rw [Nat.sub_self]; exact c182, keep, FrameOn.refl _ _,
      fun _ ↦ pc31Empty, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega), ?_⟩
    simp
  · rintro k m' ⟨a', ⟨-, -, -, keep', f', tr, okd, slots, ha⟩, hk⟩
    rw [Nat.sub_zero] at okd slots ha
    rw [pc31TCost_sum] at ha
    obtain ⟨s1, s7⟩ := slots (lastType ctx) (lastType_succ ctx)
    exact ⟨tr, fun t ↦ okd t t.isLt, s1, s7, by omega, keep', f'⟩

public theorem pc31Types_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cgT : ℕ}
    (hT : Round31TypeSpec typeProg Kof cgT) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep31 ctx L raw u j p Sb c ans prow m) :
    MemSpec (pcTypes typeProg) m fun k m' ↦ ∃ tr : Fin ctx.σ → Type31Run n,
        (∀ t, (tr t).Ok (Kof n) ctx L raw u j p t) ∧
        RowList74 m' (slotBase74 n 1) (L.pieceRows74 p (tr (lastType ctx)).o3) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k ≤ ∑ t : Fin ctx.σ, type31Cost cgT ctx L raw u j p t (tr t) +
          (cgT * (n + 1) + 16) * ctx.σ + 9 ∧
        PieceKeep31 ctx L raw u j p Sb c ans prow m' ∧ FrameOn (typesW31 n) m m' := by
  have hbig := word_big n
  have σ36 := keep.1.1.sigma_eq
  have hSb := pc31_hSb bLo bHi
  unfold pcTypes
  mstep storeConstCell_spec (k := 1) (dst := 182)
  mstep storeConstCell_spec (k := 36) (dst := 183)
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  refine MemSpec.mono (pc31TypesLoop_spec hT npos hp bLo bHi pfacts keep₁ (by vr_read)
    (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨tr, ok, l1, l7, cost, keep', f'⟩
  exact ⟨tr, ok, l1, l7, by omega, keep', (f₀.mono fun a h ↦ by unfold typesW31; omega).trans f'⟩

end types

#print axioms pc31TCost_sum
#print axioms lastType_succ
#print axioms pc31TypesBody_spec
#print axioms pc31TypesLoop_spec
#print axioms pc31Types_spec

section conv13
variable {n : ℕ}

public theorem pc31Set13_spec {m : Mem (wordWidth 96 n)} {S D : ℕ}
    (c238 : Holds m 238 S) (c239 : Holds m 239 D) :
    MemSpec pc31Set13 m fun k m' ↦
      Holds m' 185 36 ∧ Holds m' 186 72 ∧ Holds m' 187 S ∧ Holds m' 188 D ∧ Holds m' 189 0 ∧
      Holds m' 190 2 ∧ Holds m' 191 108 ∧ FrameOn (fun a ↦ 185 ≤ a ∧ a ≤ 191) m m' ∧ k ≤ 40 := by
  have hbig := word_big n
  unfold pc31Set13
  mstep storeConstCell_spec (k := 36) (dst := 185)
  mstep storeConstCell_spec (k := 72) (dst := 186)
  mstep copyWordCell_spec (src := 238) (dst := 187) (by cell_read)
  mstep copyWordCell_spec (src := 239) (dst := 188) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 189)
  mstep storeConstCell_spec (k := 2) (dst := 190)
  mlast storeConstCell_spec (k := 108) (dst := 191)
  exact ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

public theorem pc31Conv13_spec {conv : Stmt} {cgC : ℕ} (hconv : Conv31Spec conv cgC)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {o3 : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (hp : p ∈ largePieces74 ctx L) (kp : Keep31 ctx L raw u j m)
    (l1 : RowList74 m (slotBase74 n 1) (L.pieceRows74 p o3))
    (o3ok : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u
      (roundSlot31 ctx j (.search (lastType ctx)))) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p .previousFull v) (o3 v))
    (c178 : Holds m 178 p) :
    MemSpec (pc31Conv13 conv) m fun k m' ↦ ∃ o13 : Fin n → List (ℕ × ℕ),
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p o13) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (o13 v) ∧
        ∀ x ∈ o13 v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ L.piece p ∩ L.bd, LocalRuns (gordOrder31 ctx raw u
        (roundSlot31 ctx j (.aux (lastType ctx)))) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (o13 v)) ∧
      PieceScratch74 ctx L p (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx)))) m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Keep31 ctx L raw u j m' ∧
      FrameOn (fun a ↦ conv31Writes n 2 a ∨ (185 ≤ a ∧ a ≤ 191)) m m' ∧
      k ≤ conv31Charge cgC ctx L raw u j .step13 p + 40 := by
  have hbig := word_big n
  have low := low_le_seg n
  obtain ⟨st, dx, orr, rr, cl⟩ := kp
  have σ36 := st.sigma_eq
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  unfold pc31Conv13
  refine MemSpec.bind (pc31Set13_spec d238 d239) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, h191, f₁, hk₁⟩
  have kp₁ : Keep31 ctx L raw u j m₁ := Keep31.frame ⟨st, dx, orr, rr, cl⟩ f₁ fun a h ↦ by omega
  obtain ⟨st₁, dx₁, orr₁, rr₁, cl₁⟩ := kp₁
  have s1 : slotBase74 n 1 = 14 * seg n := rfl
  have cells := type74_cells st (fun v hv ↦ ⟨(o3ok v hv).1, (o3ok v hv).2.1⟩)
  have l1₁ := rowList_frame f₁ l1 fun a l u h ↦ by omega
  have c178₁ : Holds m₁ 178 p := holds_frame f₁ c178 (by omega) (by omega)
  have eS : ordSlot31 ctx.σ (.search (lastType ctx)) = 36 := by
    simp only [ordSlot31, lastType]; omega
  have eD : ordSlot31 ctx.σ (RoundLeg.target ctx .step13) = 72 := by
    simp only [RoundLeg.target, ordSlot31, lastType]; omega
  have eL : legCode31 (RoundLeg.step13 : RoundLeg ctx.σ) = 108 := by
    simp only [legCode31]; omega
  refine MemSpec.mono (hconv ctx L raw u j .step13 (.search (lastType ctx)) p (.slot 1) 2
    (slotBase74 n 1) o3 m₁ rfl hp st₁ dx₁ orr₁ rr₁ cl₁
    (convSource_slot j (by decide) (by decide) (by decide)) le_rfl
    (Nat.add_le_add_left cells _) l1₁ (fun v hv ↦ ⟨(o3ok v hv).1, (o3ok v hv).2.1⟩)
    (fun v hv ↦ (o3ok v (Finset.mem_inter.mp (show v ∈ L.piece p ∩ L.bd from hv)).1).2.2)
    c178₁ (by rw [eS]; exact h185) (by rw [eD]; exact h186) h187 h188 h189 h190
    (by rw [eL]; exact h191)) ?_
  rintro k₂ m₂ ⟨out, o1, o2, o3', -, o5, o6, o7, o8, f₂, hk₂⟩
  have top := repIdTop31 n
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have hW2 : ∀ a, conv31Writes n 2 a → a < 176 ∨ (185 ≤ a ∧ a ≤ 191) ∨ (256 ≤ a ∧ a < seg n) ∨
      (7 * seg n ≤ a ∧ a < 8 * seg n) ∨ (11 * seg n ≤ a ∧ a < 27 * seg n) ∨
      repIdBase31 n 73 ≤ a := by
    intro a h
    have := pc31W_num n a (conv31Writes_sub_type n 2 a h)
    omega
  refine ⟨out, o1, o2, fun v hv ↦ o3' v hv, o5, o6, ⟨o7,
    dx₁.of_same (f₂.same fun i l u h ↦ by have := hW2 i h; omega) le_rfl le_rfl (by omega),
    pc31_ordersReady σ36.le orr₁ (f₂.same fun i l u h ↦ by have := hW2 i h; omega),
    RepReady31.of_frame σ36.le rr₁ f₂ fun a l u h ↦ by have := hW2 a h; omega, o8⟩, ?_,
    by omega⟩
  exact (f₁.mono fun a h ↦ Or.inr h).trans (f₂.mono fun a h ↦ Or.inl h)

end conv13

#print axioms pc31Set13_spec
#print axioms pc31Conv13_spec

section s13glue
variable {w : ℕ}

public theorem s13Setup31_spec {m : Mem w} {n S p ps P j PB LB S1 S2 : ℕ}
    (big : 256 ≤ S) (fitS : S + 8 * (n + 1) + p + 16 < 2 ^ w) (_fitB : PB + 4 * n + 2 < 2 ^ w)
    (vals : j < 2 ^ w ∧ LB < 2 ^ w ∧ S1 < 2 ^ w ∧ S2 < 2 ^ w ∧ ps < 2 ^ w ∧ P < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cp : Holds m 178 p) (cj : Holds m 176 j)
    (cPB : Holds m 235 PB) (cLB : Holds m 236 LB) (c1 : Holds m 239 S1) (c2 : Holds m 246 S2)
    (rps : Holds m (S + 7 * (n + 1) + p + 16) ps)
    (rpz : Holds m (S + 7 * (n + 1) + p + (n + 1) + 16) P) :
    MemSpec s13Setup31 m fun k m' ↦
      Holds m' 150 P ∧ Holds m' 151 ps ∧ Holds m' 152 ps ∧ Holds m' 166 P ∧ Holds m' 169 P ∧
      Holds m' 161 j ∧ Holds m' 162 PB ∧ Holds m' 163 (PB + 4 * n + 2) ∧ Holds m' 164 LB ∧
      Holds m' 165 S1 ∧ Holds m' 168 S2 ∧ Holds m' 132 S2 ∧ Holds m' 133 P ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 175) m m' ∧ k ≤ 200 := by
  obtain ⟨-, -, -, -, -, -⟩ := vals
  unfold s13Setup31
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 7) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 152) (dst := 151) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1) + p) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p + (n + 1)) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (src := 150) (dst := 166) (by cell_read)
  mstep copyWordCell_spec (src := 150) (dst := 169) (by cell_read)
  mstep copyWordCell_spec (src := 176) (dst := 161) (by cell_read)
  mstep copyWordCell_spec (src := 235) (dst := 162) (by cell_read)
  mstep bumpCell_spec (mult := 4) (a := PB) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (k := 2) (a := PB + 4 * n) (by cell_read)
  mstep copyWordCell_spec (src := 236) (dst := 164) (by cell_read)
  mstep copyWordCell_spec (src := 239) (dst := 165) (by cell_read)
  mstep copyWordCell_spec (src := 246) (dst := 168) (by cell_read)
  mstep copyWordCell_spec (src := 168) (dst := 132) (by cell_read)
  mlast copyWordCell_spec (src := 150) (dst := 133) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read,
    by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame,
    by omega⟩

end s13glue

section step13
variable {n : ℕ}

@[expose] public def s13W31 (n x : ℕ) : Prop :=
  (128 ≤ x ∧ x ≤ 151) ∨ x = 154 ∨ x = 155 ∨ x = 157 ∨ x = 158 ∨ x = 160 ∨ x = 167 ∨
    (170 ≤ x ∧ x ≤ 172) ∨ (regionBase n .leg ≤ x ∧ x < slotBase74 n 0) ∨
    (slotBase74 n 9 ≤ x ∧ x < slotBase74 n 9 + seg n)

public theorem s13W31_num (n x : ℕ) (h : s13W31 n x) :
    (128 ≤ x ∧ x < 175) ∨ (12 * seg n ≤ x ∧ x < 13 * seg n) ∨ (22 * seg n ≤ x ∧ x < 23 * seg n) := by
  have e1 : regionBase n .leg = 12 * seg n := rfl
  have e2 : slotBase74 n 0 = 13 * seg n := rfl
  have e3 : slotBase74 n 9 = 22 * seg n := rfl
  unfold s13W31 at h
  omega

public theorem s13Boundary31_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) {v : Fin n} (hv : v ∈ L.bd) {P t : ℕ}
    {rowsS pre : List (List (ℕ × ℕ))} {a : List (ℕ × ℕ)}
    (listS : RowListBuild74 m (slotBase74 n 2) P rowsS) (ht : t < rowsS.length)
    (hrow : rowsS[t] = a) (ca : CanonicalRuns a) (alen : a.length ≤ n + 1)
    (sfit : slotBase74 n 2 + P + 1 + 3 * runsBefore rowsS rowsS.length ≤ slotBase74 n 2 + seg n)
    (dest : RowListBuild74 m (slotBase74 n 9) P pre) (hpre : pre.length = t) (room : t < P)
    (dfit : slotBase74 n 9 + P + 1 + 3 * (runsBefore pre pre.length + (n + 1) + n) ≤
      slotBase74 n 9 + seg n)
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c160 : Holds m 160 v) (c161 : Holds m 161 j) (c162 : Holds m 162 (pieceMem74 n))
    (c163 : Holds m 163 (pieceRankB74 n)) (c164 : Holds m 164 (bdScratch74 n))
    (c165 : Holds m 165 (slotBase74 n 2)) (c166 : Holds m 166 P)
    (c168 : Holds m 168 (slotBase74 n 9)) (c169 : Holds m 169 P) (c155 : Holds m 155 t)
    (memWords : ∀ x : Fin n, Holds m (pieceMem74 n + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (pieceRankB74 n + x)
      (localRank ord (pieceGround74 ctx L p) x)) :
    MemSpec s13Boundary m fun k m' ↦
      RowListBuild74 m' (slotBase74 n 9) P
        (pre ++ [bdInsertRow a ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)]) ∧
      Static74 m' ctx L ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 150) ∨ x = 167 ∨ x = 170 ∨ x = 171 ∨ x = 172 ∨
        (bdScratch74 n ≤ x ∧ x < slotBase74 n 0) ∨
        (slotBase74 n 9 ≤ x ∧ x < slotBase74 n 9 + seg n)) m m' ∧
      k ≤ 76 * (boundaryInsertions ctx.graph (ctx.radius j) v Finset.univ).card +
        220 * a.length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) v (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 518 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have bfs : regionBase n .bfsWork = 4 * seg n := (static74_bases n).2.2.2.1
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have fitS := listS.2.1
  have fitD := dest.2.1
  obtain ⟨bw1, bw2⟩ := bdInsert_width n
  unfold s13Boundary
  mstep copyWordCell_spec (src := 155) (dst := 167) c155
  mstep copyWordCell_spec (src := 155) (dst := 170) (by cell_read)
  have f₁ : FrameOn (fun x ↦ x = 167 ∨ x = 170) m
      (cellUpdate (cellUpdate m 167 (.word (BitVec.ofNat (wordWidth 96 n) t))) 170
        (.word (BitVec.ofNat (wordWidth 96 n) t))) := by vr_frame
  have st₁ := type74_static st f₁ fun x h ↦ by unfold typeW74; omega
  have hld : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → a ≠ 167 → a ≠ 170 →
      Holds (cellUpdate (cellUpdate m 167 (.word (BitVec.ofNat (wordWidth 96 n) t))) 170
        (.word (BitVec.ofNat (wordWidth 96 n) t))) a x :=
    fun a x h fa n1 n2 ↦ pc31_hold f₁ h fa (by omega)
  have aS : (rowsS[t]'ht).length = a.length := by rw [hrow]
  refine MemSpec.mono (boundary74Insert_spec (j := j) (memBase := pieceMem74 n)
    (rankBase := pieceRankB74 n) (W := bdScratch74 n) (bS := slotBase74 n 2) (kS := P) (iS := t)
    (bC := slotBase74 n 9) (kC := P) st₁ ord (pieceGround74 ctx L p) hv (rowsS := rowsS)
    (rowsC := pre) ht (by rw [hrow]; exact ca.1) (by rw [hrow]; exact canonicalRuns_sorted ca)
    bw1 bw2 rFits (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by rw [aS]; omega)) (by omega) (by rw [aS]; omega) (by omega) (by rw [aS]; omega)
    (listS.of_same (f₁.same fun x l r ↦ by omega)) (dest.of_same (f₁.same fun x l r ↦ by omega))
    (hld _ _ c160 (by omega) (by omega) (by omega)) (hld _ _ c161 (by omega) (by omega) (by omega))
    (hld _ _ c162 (by omega) (by omega) (by omega)) (hld _ _ c163 (by omega) (by omega) (by omega))
    (hld _ _ c164 (by omega) (by omega) (by omega)) (hld _ _ c165 (by omega) (by omega) (by omega))
    (hld _ _ c166 (by omega) (by omega) (by omega)) (by vr_read)
    (hld _ _ c168 (by omega) (by omega) (by omega)) (hld _ _ c169 (by omega) (by omega) (by omega))
    (by rw [hpre]; vr_read)
    (fun x ↦ hld _ _ (memWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
      (by have := x.isLt; omega))
    (fun x ↦ hld _ _ (rankWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
      (by have := x.isLt; omega))) ?_
  rintro k m' ⟨listC, -, st', f', -, -, cost⟩
  rw [hrow] at listC
  refine ⟨listC, st', ?_, by rw [aS] at cost; omega⟩
  refine (f₁.mono fun x h ↦ by omega).trans (f'.mono fun x h ↦ ?_)
  rw [aS] at h
  omega

public theorem s13Body31_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) {v : Fin n} {pos ps t r P : ℕ}
    {rowsS pre : List (List (ℕ × ℕ))} {a : List (ℕ × ℕ)}
    (hpos : pos < n) (hps : ps ≤ pos) (hidx : pos - ps = t)
    (cv : Holds m (regionBase n .staticData + 3 * (n + 1) + pos + 16) v)
    (listS : RowListBuild74 m (slotBase74 n 2) P rowsS) (ht : t < rowsS.length)
    (hrow : rowsS[t] = a) (ca : CanonicalRuns a) (alen : a.length ≤ n + 1)
    (sfit : slotBase74 n 2 + P + 1 + 3 * runsBefore rowsS rowsS.length ≤ slotBase74 n 2 + seg n)
    (dest : RowListBuild74 m (slotBase74 n 9) P pre) (hpre : pre.length = t) (room : t < P)
    (dfit : slotBase74 n 9 + P + 1 + 3 * (runsBefore pre pre.length + (n + 1) + n) ≤
      slotBase74 n 9 + seg n)
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c150 : Holds m 150 (r + 1)) (c151 : Holds m 151 pos) (c152 : Holds m 152 ps)
    (c161 : Holds m 161 j) (c162 : Holds m 162 (pieceMem74 n))
    (c163 : Holds m 163 (pieceRankB74 n)) (c164 : Holds m 164 (bdScratch74 n))
    (c165 : Holds m 165 (slotBase74 n 2)) (c166 : Holds m 166 P)
    (c168 : Holds m 168 (slotBase74 n 9)) (c169 : Holds m 169 P)
    (memWords : ∀ x : Fin n, Holds m (pieceMem74 n + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (pieceRankB74 n + x)
      (localRank ord (pieceGround74 ctx L p) x)) :
    MemSpec s13Body m fun k m' ↦
      RowListBuild74 m' (slotBase74 n 9) P (pre ++
        [if v ∈ L.bd then bdInsertRow a ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)
          else []]) ∧
      Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧ Static74 m' ctx L ∧ FrameOn (s13W31 n) m m' ∧
      k ≤ (if v ∈ L.bd then bdCostRow74 ctx L j p a v + 700 else 300) := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have fitS := listS.2.1
  have fitD := dest.2.1
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have bdLe := bdIndexSucc_le74 L v
  obtain ⟨-, bN, -⟩ := st.sizes
  have vLt := v.isLt
  unfold s13Body
  refine MemSpec.bind (pcPrologue_spec (by omega) (by omega) hpos vLt hps cn cS c151 c152 cv
    (static74_bdIdx16 st v)) ?_
  rintro k₁ m₁ ⟨c160', c154, c155, f₁, rfl⟩
  rw [hidx] at c155
  have st₁ := type74_static st f₁ fun x h ↦ by unfold typeW74; omega
  have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → a ≠ 154 → a ≠ 155 → a ≠ 157 →
      a ≠ 158 → a ≠ 160 → Holds m₁ a x := fun a x h fa n1 n2 n3 n4 n5 ↦
    pc31_hold f₁ h fa (by omega)
  have listS₁ := listS.of_same (f₁.same fun x l r ↦ by omega)
  have dest₁ := dest.of_same (f₁.same fun x l r ↦ by omega)
  have branch : MemSpec (iteCell 154 s13Interior s13Boundary) m₁ fun k m₂ ↦
      RowListBuild74 m₂ (slotBase74 n 9) P (pre ++
        [if v ∈ L.bd then bdInsertRow a ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)
          else []]) ∧ Static74 m₂ ctx L ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 150) ∨ x = 167 ∨ (170 ≤ x ∧ x ≤ 172) ∨
        (bdScratch74 n ≤ x ∧ x < slotBase74 n 0) ∨
        (slotBase74 n 9 ≤ x ∧ x < slotBase74 n 9 + seg n)) m₁ m₂ ∧
      k ≤ (if v ∈ L.bd then bdCostRow74 ctx L j p a v + 530 else 110) := by
    by_cases hb : v ∈ L.bd
    · have pos := L.bdIndexSucc_pos_iff.mpr hb
      simp only [hb, ↓reduceIte]
      refine MemSpec.iteCell_nonzero c154 (ofNat_word_ne_zero pos (by omega)) ?_ (by omega)
      refine MemSpec.mono (s13Boundary31_spec st₁ j p ord hb listS₁ ht hrow ca alen sfit dest₁ hpre
        room dfit rFits c160' (up _ _ c161 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (up _ _ c162 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c163 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c164 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c165 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c166 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c168 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) c155
        (fun x ↦ up _ _ (memWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega))
        (fun x ↦ up _ _ (rankWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega))) ?_
      rintro k m₂ ⟨l, s, f, c⟩
      refine ⟨l, s, f.mono fun x h ↦ by omega, ?_⟩
      unfold bdCostRow74
      omega
    · have h0 : L.bdIndexSucc v = 0 := by
        by_contra h
        exact hb (L.bdIndexSucc_pos_iff.mp (Nat.pos_of_ne_zero h))
      simp only [hb, ↓reduceIte]
      rw [h0] at c154
      refine MemSpec.iteCell_zero c154 ?_ (by omega)
      refine MemSpec.mono (s13Interior_spec (by omega) (by omega) dest₁ hpre room
        (up _ _ c168 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) c155) ?_
      rintro k m₂ ⟨l, f, c⟩
      refine ⟨l, type74_static st₁ f fun x h ↦ ?_, f.mono fun x h ↦ ?_, by omega⟩
      · unfold typeW74
        have d2 := dfit
        rw [hpre] at d2
        rcases h with h | h
        · omega
        · have := dest₁.1
          rw [hpre] at this
          right; right; right; right
          omega
      · have d2 := dfit
        rw [hpre] at d2
        rcases h with h | h
        · omega
        · have := dest₁.1
          rw [hpre] at h
          right; right; right
          omega
  refine MemSpec.bind branch ?_
  rintro k₂ m₂ ⟨dest₂, st₂, f₂, cost₂⟩
  have g151 : Holds m₂ 151 pos := pc31_hold f₂ (up _ _ c151 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (by omega) (by omega)
  have g150 : Holds m₂ 150 (r + 1) := pc31_hold f₂ (up _ _ c150 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (by omega) (by omega)
  mstep addConstCell_spec g151
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read g150)
  have f₃ : FrameOn (fun x ↦ x = 150 ∨ x = 151) m₂ (cellUpdate (cellUpdate m₂ 151
      (.word (BitVec.ofNat (wordWidth 96 n) (pos + 1)))) 150
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  refine ⟨dest₂.of_same (f₃.same fun x l r ↦ by omega), by vr_val, by vr_val,
    type74_static st₂ f₃ fun x h ↦ by unfold typeW74; omega, ?_, ?_⟩
  · refine (f₁.mono fun x h ↦ ?_).trans ((f₂.mono fun x h ↦ ?_).trans (f₃.mono fun x h ↦ ?_))
    · unfold s13W31; omega
    · unfold s13W31; omega
    · unfold s13W31; omega
  · by_cases hb : v ∈ L.bd
    · simp only [hb, ↓reduceIte] at cost₂ ⊢
      omega
    · simp only [hb, ↓reduceIte] at cost₂ ⊢
      omega

public theorem s13Loop31_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (as0 : Fin n → List (ℕ × ℕ))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (as0 v) ∧
      ∀ x ∈ as0 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (listS : RowList74 m (slotBase74 n 2) (L.pieceRows74 p as0))
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c150 : Holds m 150 (L.piece p).card) (c151 : Holds m 151 (L.pieceStart p))
    (c152 : Holds m 152 (L.pieceStart p))
    (c161 : Holds m 161 j) (c162 : Holds m 162 (pieceMem74 n))
    (c163 : Holds m 163 (pieceRankB74 n)) (c164 : Holds m 164 (bdScratch74 n))
    (c165 : Holds m 165 (slotBase74 n 2)) (c166 : Holds m 166 (L.piece p).card)
    (c168 : Holds m 168 (slotBase74 n 9)) (c169 : Holds m 169 (L.piece p).card)
    (memWords : ∀ x : Fin n, Holds m (pieceMem74 n + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (pieceRankB74 n + x)
      (localRank ord (pieceGround74 ctx L p) x))
    (dest : RowListBuild74 m (slotBase74 n 9) (L.piece p).card []) :
    MemSpec (whileCell 150 s13Body) m fun k m' ↦
      RowList74 m' (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p ord as0)) ∧
      Static74 m' ctx L ∧ FrameOn (s13W31 n) m m' ∧
      k ≤ ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p as0 s + 704 * (L.piece p).card + 3 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have nn : n * (n + 1) = n * n + n := by ring
  have PS := L.pieceStart_add_card_le p
  have valid := st.valid
  set P := (L.piece p).card with hP
  have lenS : (L.pieceRows74 p as0).length = P := L.pieceRows74_length p as0
  have lenU : (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).length = P :=
    L.pieceRows74_length p _
  have lenS1 : ∀ r ∈ L.pieceRows74 p as0, r.length ≤ n + 1 := by
    intro r hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    split_ifs with hh
    · have hv := (L.mem_piece).mpr ((valid.member_pieceOf_eq_iff p ⟨L.pieceStart p + t, hh⟩).mpr
        ⟨by show L.pieceStart p ≤ L.pieceStart p + t; omega,
          by show L.pieceStart p + t < L.pieceStart p + P; omega⟩)
      have := row_len_le74 (canon _ hv).1 (canon _ hv).2
      omega
    · simp
  have lS : RowListBuild74 m (slotBase74 n 2) P (L.pieceRows74 p as0) := by
    have h : RowListBuild74 m (slotBase74 n 2) (L.pieceRows74 p as0).length
      (L.pieceRows74 p as0) := listS
    rwa [lenS] at h
  have rbS : runsBefore (L.pieceRows74 p as0) (L.pieceRows74 p as0).length ≤ n * (n + 1) := by
    rw [runsBefore_length]
    have := pc_sum_lengths_le (n + 1) _ lenS1
    rw [lenS] at this
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  refine MemSpec.mono (MemSpec.countdown (N := P)
    (cost := fun i ↦ step11Pc L p (fun v ↦ if v ∈ L.bd then
      bdCostRow74 ctx L j p (as0 v) v + 700 else 300) (P - (i + 1)))
    (fun r m' ↦ r ≤ P ∧ Holds m' 150 r ∧ Holds m' 151 (L.pieceStart p + (P - r)) ∧
      RowListBuild74 m' (slotBase74 n 9) P
        ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - r)) ∧
      (∀ x ∈ (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - r),
        x.length ≤ n + 1) ∧
      Static74 m' ctx L ∧ FrameOn (s13W31 n) m m')
    (by omega) (fun r m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c150, by simpa using c151, by simpa using dest, by simp, st, FrameOn.refl _ _⟩) ?_
  · rintro r m₁ ⟨hr, h150, h151, dest1, lens1, st₁, f1⟩
    have hpos : L.pieceStart p + (P - (r + 1)) < n := by omega
    have vPiece : L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (valid.member_pieceOf_eq_iff p _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hrowS : (L.pieceRows74 p as0)[P - (r + 1)]'(by omega) =
        as0 (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p as0]
    have hrowU : (L.pieceRows74 p (step13Row74 ctx L j p ord as0))[P - (r + 1)]'(by omega) =
        step13Row74 ctx L j p ord as0 (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p _]
    have cv : Holds m (regionBase n .staticData + 3 * (n + 1) + (L.pieceStart p + (P - (r + 1)))
        + 16) (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) :=
      static74_member16 st ⟨L.pieceStart p + (P - (r + 1)), hpos⟩
    obtain ⟨v, hvdef⟩ : ∃ v, L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ = v := ⟨_, rfl⟩
    rw [hvdef] at vPiece hrowS hrowU cv
    have preLen : ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1))).length =
        P - (r + 1) := by
      rw [List.length_take, lenU]
      omega
    have rbLe : runsBefore ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1)))
        ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1))).length ≤
        (P - (r + 1)) * (n + 1) := by
      rw [runsBefore_length]
      have := pc_sum_lengths_le (n + 1) _ lens1
      rw [preLen] at this
      exact this
    have mulLe : (P - (r + 1) + 1) * (n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    have aLen := row_len_le74 (canon v vPiece).1 (canon v vPiece).2
    have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → ¬ s13W31 n a → Holds m₁ a x :=
      fun a x h fa wa ↦ pc31_hold f1 h fa wa
    refine MemSpec.mono (s13Body31_spec (t := P - (r + 1)) (r := r) (P := P) st₁ j p ord
      (v := v) (a := as0 v) hpos (by omega) (by omega)
      (up _ _ cv (by omega) (by unfold s13W31; omega))
      (lS.of_same (f1.same fun x l r ↦ by unfold s13W31; omega)) (by omega) hrowS
      (canon v vPiece).1 (aLen.trans (Nat.div_le_self _ _)) (by omega) dest1 preLen (by omega) (by omega) rFits
      h150 h151 (up _ _ c152 (by omega) (by unfold s13W31; omega))
      (up _ _ c161 (by omega) (by unfold s13W31; omega))
      (up _ _ c162 (by omega) (by unfold s13W31; omega))
      (up _ _ c163 (by omega) (by unfold s13W31; omega))
      (up _ _ c164 (by omega) (by unfold s13W31; omega))
      (up _ _ c165 (by omega) (by unfold s13W31; omega))
      (up _ _ c166 (by omega) (by unfold s13W31; omega))
      (up _ _ c168 (by omega) (by unfold s13W31; omega))
      (up _ _ c169 (by omega) (by unfold s13W31; omega))
      (fun x ↦ up _ _ (memWords x) (by have := x.isLt; omega)
        (by have := x.isLt; unfold s13W31; omega))
      (fun x ↦ up _ _ (rankWords x) (by have := x.isLt; omega)
        (by have := x.isLt; unfold s13W31; omega))) ?_
    rintro k m₂ ⟨dest2, c150', c151', st₂, f2, cost2⟩
    have hout : (if v ∈ L.bd then bdInsertRow (as0 v) ctx.graph (ctx.radius j) v ord
        (pieceGround74 ctx L p) else []) = step13Row74 ctx L j p ord as0 v := rfl
    rw [hout] at dest2
    have takeEq : (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - r) =
        (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1)) ++
          [step13Row74 ctx L j p ord as0 v] := by
      rw [show P - r = P - (r + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
        hrowU]
    refine ⟨⟨by omega, c150', ?_, by rw [takeEq]; exact dest2, ?_, st₂, f1.trans f2⟩, ?_⟩
    · rw [show L.pieceStart p + (P - r) = L.pieceStart p + (P - (r + 1)) + 1 by omega]
      exact c151'
    · rw [takeEq]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact lens1 x hx
      · rw [List.mem_singleton.mp hx]
        have := step13Row74_shape (j := j) (ord := ord) (canon v vPiece).1 (canon v vPiece).2
        have := row_len_le74 this.1 this.2
        omega
    · show k ≤ step11Pc L p _ (P - (r + 1))
      simp only [step11Pc, hpos, ↓reduceDIte, hvdef]
      exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', -, st', f'⟩, hk⟩
    have e : (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - 0) =
        L.pieceRows74 p (step13Row74 ctx L j p ord as0) := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenU])
    rw [e] at dest'
    refine ⟨?_, st', f', ?_⟩
    · show RowListBuild74 m' (slotBase74 n 9)
        (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).length _
      rw [lenU]
      exact dest'
    · rw [pc_sum valid p] at hk
      have hsum : ∑ v ∈ L.piece p, (if v ∈ L.bd then
          bdCostRow74 ctx L j p (as0 v) v + 700 else 300) ≤
          ∑ v ∈ L.piece p, ((if v ∈ L.bd then bdBound74 ctx L j p as0 v else 0) + 700) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs
        · unfold bdCostRow74 bdBound74
          omega
        · omega
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul] at hsum
      omega

public theorem pc31Step13_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (as0 : Fin n → List (ℕ × ℕ))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (as0 v) ∧
      ∀ x ∈ as0 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (listS : RowList74 m (slotBase74 n 2) (L.pieceRows74 p as0))
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c176 : Holds m 176 j) (c178 : Holds m 178 p) (scr : PieceScratch74 ctx L p ord m) :
    MemSpec pc31Step13 m fun k m' ↦
      RowList74 m' (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p ord as0)) ∧
      Static74 m' ctx L ∧ FrameOn (fun x ↦ (128 ≤ x ∧ x < 175) ∨ s13W31 n x) m m' ∧
      k ≤ ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p as0 s + 704 * (L.piece p).card + 221 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c235 : Holds m 235 (regionBase n .piece) := db .piece
  have c236 : Holds m 236 (regionBase n .leg) := db .leg
  have c239 : Holds m 239 (slotBase74 n 2) := db (.slot 2)
  have c246 : Holds m 246 (slotBase74 n 9) := db (.slot 9)
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  obtain ⟨memW, rankW⟩ := scr
  unfold pc31Step13
  refine MemSpec.bind (s13Setup31_spec (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ cn cS c178 c176 c235 c236 c239
    c246 rps rpz) ?_
  rintro k₁ m₁ ⟨a150, a151, a152, a166, a169, a161, a162, a163, a164, a165, a168, a132, a133, f₁,
    cost₁⟩
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := slotBase74 n 9) (k := (L.piece p).card)
    (by omega) (by omega) a132 a133) ?_
  rintro k₂ m₂ ⟨init₂, -, -, -, keep₂, same₂, rfl⟩
  have f₂ := pc31_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (slotBase74 n 9 ≤ x ∧ x < slotBase74 n 9 + 1)) keep₂ same₂ fun x h ↦ by omega
  have up2 : ∀ a x, Holds m₁ a x → 140 ≤ a → a < slotBase74 n 9 → Holds m₂ a x :=
    fun a x h l r ↦ pc31_hold f₂ h (by omega) (by omega)
  have F₁₂ : FrameOn (fun x ↦ (128 ≤ x ∧ x < 175) ∨
      (slotBase74 n 9 ≤ x ∧ x < slotBase74 n 9 + 1)) m m₂ :=
    (f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega)
  have st₂ := pc_static st F₁₂ fun a h ↦ by omega
  have up12 : ∀ a x, Holds m a x → 176 ≤ a → a < slotBase74 n 9 → Holds m₂ a x :=
    fun a x h l r ↦ pc31_hold F₁₂ h (by omega) (by omega)
  refine MemSpec.mono (s13Loop31_spec st₂ j p ord as0 canon
    (listS.of_same (F₁₂.same fun x l r ↦ by
      have := type74_cells st canon
      omega)) rFits
    (up2 _ _ a150 (by omega) (by omega)) (up2 _ _ a151 (by omega) (by omega))
    (up2 _ _ a152 (by omega) (by omega)) (up2 _ _ a161 (by omega) (by omega))
    (by rw [eM]; exact up2 _ _ (by rw [← eP]; exact a162) (by omega) (by omega))
    (by rw [eR]; exact up2 _ _ (by rw [← eP]; exact a163) (by omega) (by omega))
    (by rw [eW]; exact up2 _ _ (by rw [← eL]; exact a164) (by omega) (by omega))
    (up2 _ _ a165 (by omega) (by omega)) (up2 _ _ a166 (by omega) (by omega))
    (up2 _ _ a168 (by omega) (by omega)) (up2 _ _ a169 (by omega) (by omega))
    (fun x ↦ pc31_hold F₁₂ (memW x) (by have := x.isLt; omega) (by have := x.isLt; omega))
    (fun x ↦ pc31_hold F₁₂ (rankW x) (by have := x.isLt; omega) (by have := x.isLt; omega))
    init₂) ?_
  rintro k m' ⟨rows, st', f', cost⟩
  refine ⟨rows, st', (F₁₂.mono fun x h ↦ ?_).trans (f'.mono fun x h ↦ Or.inr h), by omega⟩
  unfold s13W31
  omega

end step13

#print axioms s13Setup31_spec
#print axioms s13W31_num
#print axioms s13Boundary31_spec
#print axioms s13Body31_spec
#print axioms s13Loop31_spec
#print axioms pc31Step13_spec

section mgsel
variable {w : ℕ}

public theorem mg31Sel_spec {w bdv A B : ℕ} {m : Mem w} (big : 256 < 2 ^ w) (bdvFit : bdv < 2 ^ w)
    (c154 : Holds m 154 bdv) (h244 : Holds m 244 A) (h246 : Holds m 246 B) :
    MemSpec (iteCell 154 (copyWordCell 244 132) (copyWordCell 246 132)) m fun k m' ↦
      Holds m' 132 (if bdv = 0 then A else B) ∧ FrameOn (fun a ↦ a = 132) m m' ∧ k ≤ 8 := by
  by_cases hb : bdv = 0
  · subst hb
    refine MemSpec.iteCell_zero c154 ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec h244) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp only [↓reduceIte]; vr_read, by vr_frame, by omega⟩
  · refine MemSpec.iteCell_nonzero c154 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hb) bdvFit) ?_
      (by omega)
    refine MemSpec.mono (copyWordCell_spec h246) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp only [hb, ↓reduceIte]; vr_read, by vr_frame, by omega⟩

end mgsel

section merge
variable {n : ℕ}

public theorem mg31Body_spec {w n S pos ps t r P A B lb D Dhi R F bdv v : ℕ}
    {rowsA rowsB pre : List (List (ℕ × ℕ))} {ra rb out : List (ℕ × ℕ)} {m : Mem w}
    (big : 256 ≤ S) (Sfit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (hps : ps ≤ pos) (hidx : pos - ps = t) (bdvFit : bdv < 2 ^ w)
    (lbLow : 256 ≤ lb) (layA : lb + 3 * (n + 1) ≤ A) (layB : lb + 3 * (n + 1) ≤ B)
    (Dlo : 256 ≤ D) (DhiLe : Dhi ≤ lb) (hiFit : lb + 3 * (n + 1) < 2 ^ w)
    (srcA : RowListBuild74 m A P rowsA) (srcB : RowListBuild74 m B P rowsB)
    (hiA : t < rowsA.length) (hiB : t < rowsB.length) (hra : rowsA[t] = ra)
    (hrb : rowsB[t] = rb) (hout : out = if bdv = 0 then ra else rb)
    (olen : out.length ≤ n + 1) (oc : CanonicalRuns out) (os : ∀ x ∈ out, x.2 ≤ R)
    (Rfit : R < 2 ^ w)
    (dest : RowListBuild74 m D P pre) (hpre : pre.length = t) (room : t < P)
    (win : D + P + 1 + 3 * (runsBefore pre pre.length + out.length) ≤ Dhi)
    (h150 : Holds m 150 (r + 1)) (h151 : Holds m 151 pos) (h152 : Holds m 152 ps)
    (h153 : Holds m 153 P) (h156 : Holds m 156 D) (h159 : Holds m 159 F) (h175 : Holds m 175 R)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (h236 : Holds m 236 lb) (h244 : Holds m 244 A)
    (h246 : Holds m 246 B)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec mg31Body m fun k m' ↦
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (mgW74 n lb D Dhi) m m' ∧ k ≤ 100 * out.length + 400 := by
  have fitA := srcA.2.1
  have fitB := srcB.2.1
  unfold mg31Body
  refine MemSpec.bind (pcPrologue_spec big Sfit hpos hv hps cn cS h151 h152 cv cb) ?_
  rintro k₁ m₁ ⟨c160, c154, c155, f₁, rfl⟩
  rw [hidx] at c155
  have up : ∀ a x, Holds m a x → a < 2 ^ w → a ≠ 154 → a ≠ 155 → a ≠ 157 → a ≠ 158 → a ≠ 160 →
      Holds m₁ a x := fun a x h fa n1 n2 n3 n4 n5 ↦ pc31_hold f₁ h fa (by omega)
  refine MemSpec.bind (mg31Sel_spec (A := A) (B := B) (by omega) bdvFit c154
    (up _ _ h244 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ h246 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨c132, f₂, cost₂⟩
  have up2 : ∀ a x, Holds m a x → a < 2 ^ w → a ≠ 154 → a ≠ 155 → a ≠ 157 → a ≠ 158 → a ≠ 160 →
      a ≠ 132 → Holds m₂ a x := fun a x h fa n1 n2 n3 n4 n5 n6 ↦
    pc31_hold f₂ (up a x h fa n1 n2 n3 n4 n5) fa n6
  have sA : Same A (A + P + 1 + 3 * runsBefore rowsA rowsA.length) m m₂ :=
    (f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)
  have sB : Same B (B + P + 1 + 3 * runsBefore rowsB rowsB.length) m m₂ :=
    (f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)
  have dest₂ : RowListBuild74 m₂ D P pre := dest.of_same
    ((f₁.same fun x l r ↦ by have := dest.2.1; omega).trans
      (f₂.same fun x l r ↦ by have := dest.2.1; omega))
  have tail : ∀ (X : ℕ) (rows : List (List (ℕ × ℕ))), lb + 3 * (n + 1) ≤ X →
      RowListBuild74 m₂ X P rows → ∀ hi : t < rows.length, rows[t] = out →
      Holds m₂ 132 X →
      MemSpec mgTail m₂ fun k m' ↦
        RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
        Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
          (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m₂ m' ∧
        k ≤ 100 * out.length + 300 := fun X rows lay src hi hrow c ↦
    mgTail_spec lbLow lay Dlo DhiLe hiFit (by omega) src hi hrow olen oc os Rfit dest₂ hpre room
      win c (up2 _ _ h150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h151 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (pc31_hold f₂ c155 (by omega) (by omega))
      (up2 _ _ h156 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h159 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h175 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h236 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have post : ∀ k m', (RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧
      Holds m' 151 (pos + 1) ∧ Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
        (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m₂ m' ∧
      k ≤ 100 * out.length + 300) →
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (mgW74 n lb D Dhi) m m' ∧ 62 + (k₂ + k) ≤ 100 * out.length + 400 := by
    rintro k m' ⟨a1, a2, a3, a4, f, c⟩
    refine ⟨a1, a2, a3, a4, ?_, by omega⟩
    refine (f₁.mono fun x h ↦ ?_).trans ((f₂.mono fun x h ↦ ?_).trans (f.mono fun x h ↦ ?_))
    · unfold mgW74; omega
    · unfold mgW74; omega
    · unfold mgW74; omega
  by_cases hb : bdv = 0
  · simp only [hb, ↓reduceIte] at c132 hout
    subst hout
    exact MemSpec.mono (tail A rowsA layA (srcA.of_same sA) hiA hra c132) post
  · simp only [hb, ↓reduceIte] at c132 hout
    subst hout
    exact MemSpec.mono (tail B rowsB layB (srcB.of_same sB) hiB hrb c132) post

public theorem mg31Loop_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (outA outB : Fin n → List (ℕ × ℕ)) {R D Dhi : ℕ}
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ R) (hR : R ≤ n)
    (srcA : RowList74 m (slotBase74 n 7) (L.pieceRows74 p outA))
    (srcB : RowList74 m (slotBase74 n 9) (L.pieceRows74 p outB))
    (Dlo : 8 * seg n ≤ D)
    (win : D + (L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2)) ≤ Dhi)
    (DhiLe : Dhi ≤ regionBase n .leg)
    (c150 : Holds m 150 (L.piece p).card) (c151 : Holds m 151 (L.pieceStart p))
    (c152 : Holds m 152 (L.pieceStart p)) (c153 : Holds m 153 (L.piece p).card)
    (c156 : Holds m 156 D) (c159 : Holds m 159 0) (c175 : Holds m 175 R)
    (dest : RowListBuild74 m D (L.piece p).card []) :
    MemSpec (whileCell 150 mg31Body) m fun k m' ↦
      RowList74 m' D (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ∧
      Holds m' 159 (nfFlag74 R (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v)) ∧
      FrameOn (mgW74 n (regionBase n .leg) D Dhi) m m' ∧
      k ≤ ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length +
        404 * (L.piece p).card + 3 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have e4 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have PS := L.pieceStart_add_card_le p
  have valid := st.valid
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c236 : Holds m 236 (regionBase n .leg) := db .leg
  have c244 : Holds m 244 (slotBase74 n 7) := db (.slot 7)
  have c246 : Holds m 246 (slotBase74 n 9) := db (.slot 9)
  obtain ⟨-, bN, -⟩ := st.sizes
  set P := (L.piece p).card with hP
  set g : Fin n → List (ℕ × ℕ) := fun v ↦ if v ∈ L.bd then outB v else outA v with hg
  have lenA : (L.pieceRows74 p outA).length = P := L.pieceRows74_length p outA
  have lenB : (L.pieceRows74 p outB).length = P := L.pieceRows74_length p outB
  have lenG : (L.pieceRows74 p g).length = P := L.pieceRows74_length p g
  have lA : RowListBuild74 m (slotBase74 n 7) P (L.pieceRows74 p outA) := by
    have h : RowListBuild74 m (slotBase74 n 7) (L.pieceRows74 p outA).length
      (L.pieceRows74 p outA) := srcA
    rwa [lenA] at h
  have lB : RowListBuild74 m (slotBase74 n 9) P (L.pieceRows74 p outB) := by
    have h : RowListBuild74 m (slotBase74 n 9) (L.pieceRows74 p outB).length
      (L.pieceRows74 p outB) := srcB
    rwa [lenB] at h
  have fitA := lA.2.1
  have fitB := lB.2.1
  have glen : ∀ r ∈ L.pieceRows74 p g, r.length ≤ (n + 1) / 2 := by
    intro r hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    split_ifs with hh
    · have hv := (L.mem_piece).mpr ((valid.member_pieceOf_eq_iff p ⟨L.pieceStart p + t, hh⟩).mpr
        ⟨by show L.pieceStart p ≤ L.pieceStart p + t; omega,
          by show L.pieceStart p + t < L.pieceStart p + P; omega⟩)
      have h1 : (g (L.member ⟨L.pieceStart p + t, hh⟩)).length ≤ (R + 1) / 2 :=
        canonicalRuns_length_le (shape _ hv).1 (shape _ hv).2
      have h2 : (R + 1) / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right (by omega)
      omega
    · simp
  have nhalf : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self _ _
  refine MemSpec.mono (MemSpec.countdown (N := P)
    (cost := fun i ↦ step11Pc L p (fun v ↦ 100 * (g v).length + 400) (P - (i + 1)))
    (fun r m' ↦ r ≤ P ∧ Holds m' 150 r ∧ Holds m' 151 (L.pieceStart p + (P - r)) ∧
      RowListBuild74 m' D P ((L.pieceRows74 p g).take (P - r)) ∧
      Holds m' 159 (nfFlag74 R ((L.pieceRows74 p g).take (P - r))) ∧
      FrameOn (mgW74 n (regionBase n .leg) D Dhi) m m')
    (by omega) (fun r m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c150, by simpa using c151, by simpa using dest, by simpa [nfFlag74_nil] using c159,
      FrameOn.refl _ _⟩) ?_
  · rintro r m₁ ⟨hr, h150, h151, dest1, h159, f1⟩
    have hpos : L.pieceStart p + (P - (r + 1)) < n := by omega
    have vPiece : L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (valid.member_pieceOf_eq_iff p _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hrowA : (L.pieceRows74 p outA)[P - (r + 1)]'(by omega) =
        outA (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p outA]
    have hrowB : (L.pieceRows74 p outB)[P - (r + 1)]'(by omega) =
        outB (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p outB]
    have hrowG : (L.pieceRows74 p g)[P - (r + 1)]'(by omega) =
        g (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p g]
    have cv : Holds m (regionBase n .staticData + 3 * (n + 1) + (L.pieceStart p + (P - (r + 1)))
        + 16) (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) :=
      static74_member16 st ⟨L.pieceStart p + (P - (r + 1)), hpos⟩
    obtain ⟨v, hvdef⟩ : ∃ v, L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ = v := ⟨_, rfl⟩
    rw [hvdef] at vPiece hrowA hrowB hrowG cv
    have cb := static74_bdIdx16 st v
    have bdLe := bdIndexSucc_le74 L v
    have vLt := v.isLt
    have hout : g v = if L.bdIndexSucc v = 0 then outA v else outB v := by
      rw [hg]
      by_cases hm : v ∈ L.bd
      · have := L.bdIndexSucc_pos_iff.mpr hm
        have hne : L.bdIndexSucc v ≠ 0 := by omega
        simp only [hm, hne, ↓reduceIte]
      · have h0 : L.bdIndexSucc v = 0 := by
          by_contra h
          exact hm (L.bdIndexSucc_pos_iff.mp (Nat.pos_of_ne_zero h))
        simp only [hm, h0, ↓reduceIte]
    have preLen : ((L.pieceRows74 p g).take (P - (r + 1))).length = P - (r + 1) := by
      rw [List.length_take, lenG]
      omega
    have lens1 : ∀ x ∈ (L.pieceRows74 p g).take (P - (r + 1)), x.length ≤ (n + 1) / 2 :=
      fun x hx ↦ glen x (List.mem_of_mem_take hx)
    have rbLe : runsBefore ((L.pieceRows74 p g).take (P - (r + 1)))
        ((L.pieceRows74 p g).take (P - (r + 1))).length ≤ (P - (r + 1)) * ((n + 1) / 2) := by
      rw [runsBefore_length]
      have := pc_sum_lengths_le ((n + 1) / 2) _ lens1
      rw [preLen] at this
      exact this
    have gLen : (g v).length ≤ (n + 1) / 2 := by
      rw [← hrowG]; exact glen _ (List.getElem_mem _)
    have mulLe : (P - (r + 1) + 1) * ((n + 1) / 2) ≤ P * ((n + 1) / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n →
        ¬ mgW74 n (regionBase n .leg) D Dhi a → Holds m₁ a x :=
      fun a x h fa wa ↦ pc31_hold f1 h fa wa
    refine MemSpec.mono (mg31Body_spec (n := n) (t := P - (r + 1)) (r := r) (P := P)
      (A := slotBase74 n 7) (B := slotBase74 n 9) (lb := regionBase n .leg) (D := D) (Dhi := Dhi)
      (R := R) (F := nfFlag74 R ((L.pieceRows74 p g).take (P - (r + 1)))) (v := v)
      (rowsA := L.pieceRows74 p outA) (rowsB := L.pieceRows74 p outB)
      (pre := (L.pieceRows74 p g).take (P - (r + 1))) (out := g v)
      (by omega) (by omega) hpos vLt (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (lA.of_same (f1.same fun x l r ↦ by unfold mgW74; omega))
      (lB.of_same (f1.same fun x l r ↦ by unfold mgW74; omega))
      (by omega) (by omega) hrowA hrowB hout (by omega) (by rw [hg]; exact (shape v vPiece).1)
      (by rw [hg]; exact (shape v vPiece).2) (by omega) dest1 preLen (by omega) (by omega)
      h150 h151 (up _ _ c152 (by omega) (by unfold mgW74; omega))
      (up _ _ c153 (by omega) (by unfold mgW74; omega))
      (up _ _ c156 (by omega) (by unfold mgW74; omega)) h159
      (up _ _ c175 (by omega) (by unfold mgW74; omega))
      (up _ _ cn (by omega) (by unfold mgW74; omega))
      (up _ _ cS (by omega) (by unfold mgW74; omega))
      (up _ _ c236 (by omega) (by unfold mgW74; omega))
      (up _ _ c244 (by omega) (by unfold mgW74; omega))
      (up _ _ c246 (by omega) (by unfold mgW74; omega))
      (up _ _ cv (by omega) (by unfold mgW74; omega))
      (up _ _ cb (by omega) (by unfold mgW74; omega))) ?_
    rintro k m₂ ⟨dest2, c150', c151', c159', f2, cost2⟩
    have takeEq : (L.pieceRows74 p g).take (P - r) =
        (L.pieceRows74 p g).take (P - (r + 1)) ++ [g v] := by
      rw [show P - r = P - (r + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
        hrowG]
    refine ⟨⟨by omega, c150', ?_, by rw [takeEq]; exact dest2, ?_, f1.trans f2⟩, ?_⟩
    · rw [show L.pieceStart p + (P - r) = L.pieceStart p + (P - (r + 1)) + 1 by omega]
      exact c151'
    · rw [takeEq, nfFlag74_snoc]
      exact c159'
    · show k ≤ step11Pc L p _ (P - (r + 1))
      simp only [step11Pc, hpos, ↓reduceDIte, hvdef]
      exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', f159, f'⟩, hk⟩
    have e : (L.pieceRows74 p g).take (P - 0) = L.pieceRows74 p g := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenG])
    rw [e] at dest' f159
    refine ⟨?_, f159, f', ?_⟩
    · show RowListBuild74 m' D (L.pieceRows74 p g).length _
      rw [lenG]
      exact dest'
    · rw [pc_sum valid p, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hk
      show k ≤ ∑ v ∈ L.piece p, 100 * (g v).length + 404 * P + 3
      omega

public theorem pc31Merge_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (outA outB : Fin n → List (ℕ × ℕ)) {c : ℕ}
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ (pieceGround74 ctx L p).card)
    (srcA : RowList74 m (slotBase74 n 7) (L.pieceRows74 p outA))
    (srcB : RowList74 m (slotBase74 n 9) (L.pieceRows74 p outB))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (hj : j < 2 ^ wordWidth 96 n)
    (c176 : Holds m 176 j) (c178 : Holds m 178 p) (c180 : Holds m 180 c)
    (c175 : Holds m 175 (pieceGround74 ctx L p).card) :
    MemSpec pc31Merge m fun k m' ↦
      RowList74 m' (regionBase n (bank74 (j + 1)) + c)
        (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      Holds m' 156 (regionBase n (bank74 (j + 1)) + c) ∧ Holds m' 153 (L.piece p).card ∧
      Holds m' 159 (nfFlag74 (pieceGround74 ctx L p).card
        (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v)) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ x = regionBase n (bank74 (j + 1)) + p ∨
        (regionBase n (bank74 (j + 1)) + c ≤ x ∧ x < regionBase n (bank74 (j + 1)) + seg n) ∨
        (regionBase n .leg ≤ x ∧ x < regionBase n .leg + 3 * (n + 1))) m m' ∧
      k ≤ ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length +
        404 * (L.piece p).card + 250 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have bw := bank74_window n j
  have b1 := bank74_window n (j + 1)
  have vv : regionBase n .views = 8 * seg n := rfl
  have ePe : regionBase n .persist = 9 * seg n := rfl
  have eNe : regionBase n .next = 10 * seg n := rfl
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c233 : Holds m 233 (regionBase n .persist) := db .persist
  have c234 : Holds m 234 (regionBase n .next) := db .next
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have hR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  unfold bankTable74 at cLo
  set B := regionBase n (bank74 (j + 1)) with hB
  set P := (L.piece p).card with hP
  have hBv : B = 9 * seg n ∨ B = 10 * seg n := by
    rw [hB, ← bank74_succ_base]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold pc31Merge
  refine MemSpec.bind (mgBank_spec (PB := regionBase n .persist) (NB := regionBase n .next) hj
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c176 c178 c180 c233 c234) ?_
  rintro k₁ m₁ ⟨h156, hptr, f₁, cost₁⟩
  rw [bank74_succ_base] at h156 hptr f₁
  have up1 : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → (a < 154 ∨ 158 < a) → a ≠ B + p →
      Holds m₁ a x := fun a x h fa o ne ↦ pc31_hold f₁ h fa (by omega)
  refine MemSpec.bind (mgSetup_spec (D := B + c) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
    (up1 _ _ cn (by omega) (by omega) (by omega)) (up1 _ _ cS (by omega) (by omega) (by omega))
    (up1 _ _ c178 (by omega) (by omega) (by omega)) h156
    (up1 _ _ rps (by omega) (by omega) (by omega)) (up1 _ _ rpz (by omega) (by omega) (by omega)))
    ?_
  rintro k₂ m₂ ⟨a150, a151, a152, a153, a156, a159, a132, a133, f₂, cost₂⟩
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := B + c) (k := P) (by omega) (by omega)
    a132 a133) ?_
  rintro k₃ m₃ ⟨init₃, -, -, -, keep₃, same₃, rfl⟩
  have f₃ := pc31_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (B + c ≤ x ∧ x < B + c + 1)) keep₃
    same₃ fun x h ↦ by omega
  have F : FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ x = B + p ∨ (B + c ≤ x ∧ x < B + c + 1)) m m₃ :=
    ((f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega)).trans
      (f₃.mono fun x h ↦ by omega)
  have st₃ := pc_static st F fun a h ↦ by omega
  have up3 : ∀ a x, Holds m₂ a x → 140 ≤ a → a < 176 → Holds m₃ a x :=
    fun a x h l r ↦ pc31_hold f₃ h (by omega) (by omega)
  have g : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → ¬ ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨
      (B + c ≤ a ∧ a < B + c + 1)) → Holds m₃ a x := fun a x h fa wa ↦ pc31_hold F h fa wa
  have lenA := type74_cells st (fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2⟩) (p := p)
    (row := fun v ↦ if v ∈ L.bd then outB v else outA v)
  refine MemSpec.mono (mg31Loop_spec st₃ p outA outB (R := (pieceGround74 ctx L p).card)
    (D := B + c) (Dhi := B + c + P + 1 + 3 * (P * ((n + 1) / 2))) shape hR
    (srcA.of_same (F.same fun x l r ↦ by
      have := srcA.2.1
      have e4 : slotBase74 n 7 = 20 * seg n := rfl
      omega))
    (srcB.of_same (F.same fun x l r ↦ by
      have := srcB.2.1
      have e9 : slotBase74 n 9 = 22 * seg n := rfl
      omega))
    (by omega) le_rfl (by omega)
    (up3 _ _ a150 (by omega) (by omega)) (up3 _ _ a151 (by omega) (by omega))
    (up3 _ _ a152 (by omega) (by omega)) (up3 _ _ a153 (by omega) (by omega))
    (up3 _ _ a156 (by omega) (by omega)) (up3 _ _ a159 (by omega) (by omega))
    (pc31_hold f₃ (pc31_hold f₂ (pc31_hold f₁ c175 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)) init₃) ?_
  rintro k m' ⟨rows, flag, f', cost⟩
  have notW : ∀ a, (a = B + p ∨ a = 153 ∨ a = 156) → ¬ mgW74 n (regionBase n .leg) (B + c)
      (B + c + P + 1 + 3 * (P * ((n + 1) / 2))) a := fun a h hw ↦ by
    unfold mgW74 at hw
    omega
  have ptr₃ : Holds m₃ (B + p) c :=
    pc31_hold f₃ (pc31_hold f₂ hptr (by omega) (by omega)) (by omega) (by omega)
  refine ⟨rows, pc31_hold f' ptr₃ (by omega) (notW _ (Or.inl rfl)),
    pc31_hold f' (up3 _ _ a156 (by omega) (by omega)) (by omega) (notW _ (Or.inr (Or.inr rfl))),
    pc31_hold f' (up3 _ _ a153 (by omega) (by omega)) (by omega) (notW _ (Or.inr (Or.inl rfl))),
    flag, (F.mono fun x h ↦ by omega).trans (f'.mono fun x h ↦ ?_), by omega⟩
  unfold mgW74 at h
  omega

end merge

#print axioms mg31Sel_spec
#print axioms mg31Body_spec
#print axioms mg31Loop_spec
#print axioms pc31Merge_spec

section main
variable {n : ℕ}

public theorem pc31_charge_mono {cg cg' : ℕ} (h : cg ≤ cg') (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (P : Fin L.count) :
    conv31Charge cg ctx L raw u j leg P ≤ conv31Charge cg' ctx L raw u j leg P := by
  unfold conv31Charge
  gcongr

public theorem pc31_typeCost_mono {cg cg' : ℕ} (h : cg ≤ cg') (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type31Run n) :
    type31Cost cg ctx L raw u j p t r ≤ type31Cost cg' ctx L raw u j p t r := by
  have m3 := pc31_charge_mono h ctx L raw u j (.step3 t) p
  have m10 := pc31_charge_mono h ctx L raw u j (.step10 t) p
  have m9 := pc31_charge_mono h ctx L raw u j (.step9 t) p
  unfold type31Cost
  split_ifs <;> omega

public theorem pc31_cost_le {n P cgT cgC cg G A : ℕ} (hP : P ≤ n)
    (hcg : cgT + cgC + 2000 ≤ cg) (hG : G ≤ 100 * A) :
    (cgT * (n + 1) + 16) * 36 + 9 + 40 + (704 * P + 221) + (G + 404 * P + 250) + 120 ≤
      cg * ((36 + 1) * (n + 1) + A) := by
  have h1 : cg * ((36 + 1) * (n + 1) + A) = 36 * (cg * (n + 1)) + cg * (n + 1) + cg * A := by
    ring
  have h2 : cgT * (n + 1) + 2000 * (n + 1) ≤ cg * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hcg
    nlinarith
  have h4 : 100 * A ≤ cg * A := Nat.mul_le_mul_right A (by omega)
  have h5 : (cgT * (n + 1) + 16) * 36 = 36 * (cgT * (n + 1)) + 576 := by ring
  nlinarith

public theorem pc31_conv13W (n a : ℕ) (h : conv31Writes n 2 a ∨ (185 ≤ a ∧ a ≤ 191)) :
    a < 176 ∨ (185 ≤ a ∧ a ≤ 191) ∨ (256 ≤ a ∧ a < seg n) ∨ (11 * seg n ≤ a ∧ a < 16 * seg n) ∨
      31 * seg n ≤ a := by
  have le := legEnd74_le n
  have pv : regionBase n .piece = 11 * seg n := rfl
  have s2 : slotBase74 n 2 = 15 * seg n := rfl
  have top := repIdTop31 n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e37 : segBase n 37 = 37 * seg n := rfl
  have hq : 2048 ≤ seg n := by
    have := quadratic_le_seg n
    have : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  unfold conv31Writes cstackBase at h
  omega

public theorem pc31_typesW_piece (n j p c a : ℕ) (h : typesW31 n a) : piece31Writes n j p c a := by
  rcases h with h | h
  · exact type31Writes_sub_piece n j p c a h
  · unfold piece31Writes ctl74Item ctl74ItemLeft; omega

public theorem pc31_convW_piece (n j p c a : ℕ) (h : conv31Writes n 2 a ∨ (185 ≤ a ∧ a ≤ 191)) :
    piece31Writes n j p c a := by
  rcases h with h | h
  · exact type31Writes_sub_piece n j p c a (conv31Writes_sub_type n 2 a h)
  · unfold piece31Writes ctl31ConvSrcOrd ctl31Leg; omega

public theorem pc31_s13W_piece (n j p c a : ℕ) (h : (128 ≤ a ∧ a < 175) ∨ s13W31 n a) :
    piece31Writes n j p c a := by
  have h' : (128 ≤ a ∧ a < 175) ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
      (22 * seg n ≤ a ∧ a < 23 * seg n) := by
    rcases h with h | h
    · exact Or.inl h
    · exact s13W31_num n a h
  have pv : regionBase n .piece = 11 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  refine type31Writes_sub_piece n j p c a ?_
  unfold type31Writes
  omega

@[expose] public def pc31Post (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (c ans : ℕ)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ (tr : Fin ctx.σ → Type31Run n) (o13 : Fin n → List (ℕ × ℕ))
      (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)),
      (∀ t, (tr t).Ok (Kof n) ctx L raw u j p t) ∧
      (∀ s ∈ L.piece p ∩ L.bd,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) ∧
      (∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
        76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (o13 s).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 510) ∧
      (∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v) ∧
      (∀ v ∈ L.piece p,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + (p : ℕ)) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p next) ∧
      Holds m' ctl74NextCur (c + rowListCells (L.pieceRows74 p next)) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ Dir31Extra m' n ∧ OrdersReady31 ctx raw u j m' ∧
      RepReady31 ctx raw j m' ∧ CleanWords (lay31Pos n) n n m' ∧
      FrameOn (piece31Writes n j p c) m m' ∧
      k ≤ ∑ t : Fin ctx.σ, type31Cost cg ctx L raw u j p t (tr t) +
        conv31Charge cg ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)

public theorem pc31Back {Kof : ℕ → RoundConsts74} {cgT cgC cg : ℕ}
    (hcg : cgT + cgC + 2000 ≤ cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {c ans K : ℕ} {m m₃ : Mem (wordWidth 96 n)}
    {tr : Fin ctx.σ → Type31Run n} {o13 : Fin n → List (ℕ × ℕ)}
    (st : Static74 m ctx L) (kp₃ : Keep31 ctx L raw u j m₃)
    (hans : ans < 2 ^ wordWidth 96 n) (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (rF : ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n) (hjw : (j : ℕ) < 2 ^ wordWidth 96 n)
    (h176 : Holds m₃ 176 j) (h178 : Holds m₃ 178 p) (h180 : Holds m₃ 180 c)
    (h208 : Holds m₃ 208 ans) (r175 : Holds m₃ 175 (pieceGround74 ctx L p).card)
    (okT : ∀ t, (tr t).Ok (Kof n) ctx L raw u j p t)
    (cn13 : ∀ v ∈ L.piece p, CanonicalRuns (o13 v) ∧
      ∀ x ∈ o13 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr13 : ∀ v ∈ L.piece p ∩ L.bd, LocalRuns (gordOrder31 ctx raw u
      (roundSlot31 ctx j (.aux (lastType ctx)))) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p .previousFull v) (o13 v))
    (l7 : RowList74 m₃ (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum))
    (l9 : RowList74 m₃ (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p
      (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx)))) o13)))
    (F3 : FrameOn (piece31Writes n j p c) m m₃)
    (hK : K ≤ ∑ t : Fin ctx.σ, type31Cost cgT ctx L raw u j p t (tr t) +
        (cgT * (n + 1) + 16) * ctx.σ + 9 + (conv31Charge cgC ctx L raw u j .step13 p + 40) +
      (∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s + 704 * (L.piece p).card + 221)) :
    MemSpec (.seq pc31Merge pcFinish) m₃ fun k m' ↦
      pc31Post Kof cg ctx L raw u j p c ans m (K + k) m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  set ord := gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))) with hord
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
  obtain ⟨st₃, dx₃, orr₃, rr₃, cl₃⟩ := kp₃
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
    h156 h153 (pc31_hold f₆ h180 (by omega) (off6 _ (by omega))) hdr h159
    (pc31_hold f₆ r0₃ (by omega) (off6 _ (by omega)))
    (pc31_hold f₆ h176 (by omega) (off6 _ (by omega)))
    (pc31_hold f₆ h208 (by omega) (off6 _ (by omega)))) ?_
  rintro k₇ m₇ ⟨h180', h208', f₇, cost₇⟩
  have W67 : ∀ a, ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨ (B + c ≤ a ∧ a < B + seg n) ∨
      (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) →
      a < 192 ∨ a = 208 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n) := fun a h ↦ by
    unfold bankTable74 at cLo
    omega
  have kp₇ : Keep31 ctx L raw u j m₇ :=
    (Keep31.frame ⟨st₃, dx₃, orr₃, rr₃, cl₃⟩ f₆ W67).frame f₇ fun a h ↦ by omega
  obtain ⟨st₇, dx₇, orr₇, rr₇, cl₇⟩ := kp₇
  refine ⟨tr, o13, bdBound74 ctx L j p o13, fun v ↦ if v ∈ L.bd then outB v else outA v, okT,
    fun s hs ↦ ⟨(cn13 s (Finset.mem_inter.mp hs).1).1, (cn13 s (Finset.mem_inter.mp hs).1).2,
      lr13 s hs⟩, fun s _ ↦ le_rfl, fun v hv ↦ by
      beta_reduce; rw [ite_eq_right (Finset.mem_sdiff.mp hv).2], fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2,
      lrAll v hv⟩, (f₇.read (by omega) (by omega)).trans ptr,
    bankList.of_same (f₇.same fun a l u h ↦ by omega), ?_, ?_, st₇, dx₇, orr₇, rr₇, cl₇, ?_, ?_⟩
  · show Holds m₇ 180 (c + rowListCells (L.pieceRows74 p fun v ↦
      if v ∈ L.bd then outB v else outA v))
    unfold rowListCells
    rw [lenG]
    simpa only [Nat.add_assoc] using h180'
  · show Holds m₇ 208 (max ans (pieceReadout74 ctx L j p))
    rw [← readout74_eq st j p _ _ lrAll shape ans]
    exact h208'
  · refine F3.trans ((f₆.mono fun a h ↦ ?_).trans (f₇.mono fun a h ↦ ?_))
    · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
        cstackBase
      have e27 : segBase n 27 = 27 * seg n := rfl
      omega
    · unfold piece31Writes ctl74Item ctl74ItemLeft ctl74NextCur ctl31ConvSrcOrd ctl31Leg dir74Ans
        cstackBase
      omega
  · have tMono : ∑ t : Fin ctx.σ, type31Cost cgT ctx L raw u j p t (tr t) ≤
        ∑ t : Fin ctx.σ, type31Cost cg ctx L raw u j p t (tr t) :=
      Finset.sum_le_sum fun t _ ↦ pc31_typeCost_mono (by omega) ctx L raw u j p t (tr t)
    have cMono := pc31_charge_mono (show cgC ≤ cg by omega) ctx L raw u j .step13 p
    have gLe : ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length ≤
        100 * ∑ v ∈ L.piece p, (if v ∈ L.bd then outB v else outA v).length := by
      rw [Finset.mul_sum]
    have hP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
    have arith := pc31_cost_le (cgT := cgT) (cgC := cgC) hP hcg gLe
    rw [← σ36] at arith
    show K + (k₆ + k₇) ≤ ∑ t : Fin ctx.σ, type31Cost cg ctx L raw u j p t (tr t) +
        conv31Charge cg ctx L raw u j .step13 p +
        ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          (if v ∈ L.bd then outB v else outA v).length)
    omega

public theorem round31Piece_spec {typeProg conv : Stmt} {Kof : ℕ → RoundConsts74}
    {cgT cgC cg : ℕ} (hT : Round31TypeSpec typeProg Kof cgT) (hC : Conv31Spec conv cgC)
    (hcg : cgT + cgC + 2000 ≤ cg) :
    Round31PieceSpec (round31Piece typeProg conv) Kof cg := by
  intro n ctx L raw u j p Sb c ans prow m c176 hans npos hp st dx orr rr cl bLo bHi plist pfacts
    cLo cHi c178 c181 c180 c208
  show MemSpec _ m (pc31Post Kof cg ctx L raw u j p c ans m)
  have hbig := word_big n
  have σ36 := st.sigma_eq
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨rF, hjw⟩ := pc_rFits st npos hp j
  have hSb := pc31_hSb bLo bHi
  have keep0 : PieceKeep31 ctx L raw u j p Sb c ans prow m :=
    ⟨⟨st, dx, orr, rr, cl⟩, plist, c176, c178, c180, c181, c208⟩
  unfold round31Piece

  refine MemSpec.bind (pc31Types_spec hT npos hp bLo bHi pfacts keep0) ?_
  rintro k₁ m₁ ⟨tr, okT, l1, l7, cost₁, keep₁, f₁⟩
  obtain ⟨kp₁, -, h176₁, h178₁, h180₁, -, h208₁⟩ := keep₁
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

  refine MemSpec.bind (pc31Conv13_spec hC hp kp₁ l1 (okT (lastType ctx)).o3 h178₁) ?_
  rintro k₂ m₂ ⟨o13, l13, cn13, lr13, scr13, r13, kp₂, f₂, cost₂⟩
  have g2 : ∀ a v, Holds m₁ a v → ((176 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₂ a v :=
    fun a v h ha ↦ pc31_hold f₂ h (by omega) (fun hw ↦ by have := pc31_conv13W n a hw; omega)
  have l7₂ := l7.of_same (f₂.same fun a l u h ↦ by have := pc31_conv13W n a h; omega)

  refine MemSpec.bind (pc31Step13_spec kp₂.1 j p
    (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx)))) o13 cn13 l13 (by omega)
    (g2 _ _ h176₁ (by omega)) (g2 _ _ h178₁ (by omega)) scr13) ?_
  rintro k₃ m₃ ⟨l9, st₃, f₃, cost₃⟩
  have W3 : ∀ a, ((128 ≤ a ∧ a < 175) ∨ s13W31 n a) →
      (128 ≤ a ∧ a < 175) ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
        (22 * seg n ≤ a ∧ a < 23 * seg n) := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl h
    · exact s13W31_num n a h
  have kp₃ : Keep31 ctx L raw u j m₃ := kp₂.frame f₃ fun a h ↦ by have := W3 a h; omega
  have g3 : ∀ a v, Holds m₂ a v → ((175 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₃ a v :=
    fun a v h ha ↦ pc31_hold f₃ h (by omega) (fun hw ↦ by have := W3 a hw; omega)
  have l7₃ := l7₂.of_same (f₃.same fun a l u h ↦ by have := W3 a h; omega)
  have F3 : FrameOn (piece31Writes n j p c) m m₃ :=
    (f₁.mono fun a h ↦ pc31_typesW_piece n j p c a h).trans
      ((f₂.mono fun a h ↦ pc31_convW_piece n j p c a h).trans
        (f₃.mono fun a h ↦ pc31_s13W_piece n j p c a h))
  refine MemSpec.mono (pc31Back (K := k₁ + (k₂ + k₃)) hcg st kp₃ hans cLo cHi rF hjw
    (g3 _ _ (g2 _ _ h176₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h178₁ (by omega)) (by omega))
    (g3 _ _ (g2 _ _ h180₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h208₁ (by omega)) (by omega))
    (g3 _ _ r13 (by omega)) okT cn13 lr13 l7₃ l9 F3 (by omega)) ?_
  intro k m' h
  rwa [show k₁ + (k₂ + (k₃ + k)) = k₁ + (k₂ + k₃) + k by omega]

public theorem round31PieceSpec_iff (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Round31PieceSpec prog Kof cg ↔
      ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
        (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
        (m : Mem (wordWidth 96 n)),
        Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
        0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
        OrdersReady31 ctx raw u j m → RepReady31 ctx raw j m → CleanWords (lay31Pos n) n n m →
        regionBase n (bank74 j) + bankTable74 n ≤ Sb →
        Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
        RowList74 m Sb (L.pieceRows74 p prow) →
        (∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
        bankTable74 n ≤ c →
        c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
        Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
        Holds m dir74Ans ans →
        MemSpec prog m (pc31Post Kof cg ctx L raw u j p c ans m) :=
  Iff.rfl

end main

#print axioms pc31_charge_mono
#print axioms pc31_typeCost_mono
#print axioms pc31_cost_le
#print axioms pc31_conv13W
#print axioms pc31_typesW_piece
#print axioms pc31_convW_piece
#print axioms pc31_s13W_piece
#print axioms pc31Back
#print axioms round31Piece_spec
#print axioms round31PieceSpec_iff

end ImproveAudit
