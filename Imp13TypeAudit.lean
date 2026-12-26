module

public import Imp13RoundSpecAudit
public import Round74TypeAudit

namespace ImproveAudit

open scoped BigOperators
open Finset BaselineAudit UDG.Ram

@[expose] public def ty31Set (sM s0 dM d0 fM f0 code lM l0 srcCell dstCell : ℕ) : Stmt :=
  .seq (storeConstCell 0 150) (.seq (subConstCell 151 182 1)
  (.seq (bumpCell 185 150 151 sM) (.seq (addConstCell 185 185 s0)
  (.seq (bumpCell 186 150 151 dM) (.seq (addConstCell 186 186 d0)
  (.seq (copyWordCell srcCell 187) (.seq (copyWordCell dstCell 188)
  (.seq (bumpCell 189 150 151 fM) (.seq (addConstCell 189 189 f0)
  (.seq (storeConstCell code 190)
  (.seq (bumpCell 191 150 151 lM) (addConstCell 191 191 l0))))))))))))

@[expose] public def ty31Step3 (conv : Stmt) : Stmt :=
  .seq (ty31Set 0 0 1 1 0 0 0 1 0 181 238) conv

@[expose] public def ty31Step10 (dstCell : ℕ) (conv : Stmt) : Stmt :=
  .seq (ty31Set 1 1 1 37 1 1 1 1 72 239 dstCell) conv

@[expose] public def ty31Step9 (conv : Stmt) : Stmt :=
  .seq (ty31Set 1 36 1 37 1 37 1 1 36 244 242) conv

@[expose] public def ty31Front (conv : Stmt) : Stmt := .seq (ty31Step3 conv) q5TypedPiece74

@[expose] public def ty31Tail (conv : Stmt) : Stmt :=
  .seq (subConstCell 151 182 1)
    (iteCell 151 (ty31Step10 244 conv)
      (.seq (ty31Step10 243 conv) (.seq (ty31Step9 conv) step11Union74)))

@[expose] public def round31Type (conv : Stmt) : Stmt := .seq (ty31Front conv) (ty31Tail conv)

section frames
variable {n : ℕ}

@[expose] public def ty31CW (n : ℕ) (dst : Fin 10) (a : ℕ) : Prop :=
  conv31Writes n dst a ∨ (ctl31ConvSrcOrd ≤ a ∧ a ≤ ctl31Leg)

public theorem ty31CW_type (n : ℕ) (dst : Fin 10) (a : ℕ) (h : ty31CW n dst a) :
    type31Writes n a := by
  have q := slotBase74_query n dst
  have pk : regionBase n .piece + seg n ≤ slotBase74 n dst :=
    regionBase_le (by simp only [Region74.index]; omega)
  have le := legEnd74_le n
  have pv : regionBase n .piece = 11 * seg n := rfl
  have qv : regionBase n .query = 23 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  unfold ty31CW at h
  rcases h with h | h
  · exact conv31Writes_sub_type n dst a h
  · unfold type31Writes
    omega

public theorem ty31_step5W (n a : ℕ) (h : a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
    (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
    (regionBase n .query ≤ a ∧ a < segBase n 27)) : type31Writes n a := by
  have e3 : slotBase74 n 2 = 15 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have e4 : regionBase n .query = 23 * seg n := rfl
  have e5 : segBase n 27 = 27 * seg n := rfl
  unfold type31Writes
  omega

public theorem ty31_step11W (n a : ℕ) (h : a < 176 ∨
    (regionBase n .leg ≤ a ∧ a < regionBase n .leg + seg n) ∨
    (slotBase74 n 7 ≤ a ∧ a < slotBase74 n 7 + seg n)) : type31Writes n a := by
  have lg : regionBase n .leg = 12 * seg n := rfl
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have e5 : segBase n 27 = 27 * seg n := rfl
  unfold type31Writes
  omega

public theorem ty31_glueW (n a : ℕ) (h : a = 150 ∨ a = 151 ∨ (185 ≤ a ∧ a ≤ 191)) :
    type31Writes n a := by
  unfold type31Writes ctl31ConvSrcOrd ctl31Leg
  omega

public theorem ty31W_num (n a : ℕ) (h : type31Writes n a) :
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

public theorem ty31_static {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (f : FrameOn W m m')
    (hW : ∀ a, W a → type31Writes n a) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := segments_fit n
  have low := low_le_seg n
  have so : regionBase n .sort = 7 * seg n := rfl
  refine st.of_frameOn (by omega) f (fun i h1 h2 _ hw ↦ ?_) (fun i h1 h2 hw ↦ ?_)
    (fun i h1 h2 hw ↦ ?_)
  · have := hW i hw
    replace this := ty31W_num n _ this
    unfold low74Dir at h1
    unfold cstackBase at h2
    omega
  · have := hW i hw
    replace this := ty31W_num n _ this
    omega
  · have := hW i hw
    replace this := ty31W_num n _ this
    omega

public theorem ty31_dir {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (d : Dir31Extra m n)
    (f : FrameOn W m m') (hW : ∀ a, W a → type31Writes n a) : Dir31Extra m' n := by
  have low := low_le_seg n
  have hb := word_big n
  refine d.of_same (f.same (lo := 211) (hi := 221) fun i l u hw ↦ ?_) le_rfl le_rfl (by omega)
  have := hW i hw
  replace this := ty31W_num n _ this
  have so : regionBase n .sort = 7 * seg n := rfl
  omega

public theorem ty31_mid {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (f : FrameOn W m m')
    (hW : ∀ a, W a → type31Writes n a) : Same (segBase n 29) (repIdBase31 n 73) m m' := by
  refine f.same fun i l u hw ↦ ?_
  have := hW i hw
  have low := low_le_seg n
  have so : regionBase n .views = 8 * seg n := rfl
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  replace this := ty31W_num n _ this
  omega

public theorem ty31_keep {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (f : FrameOn W m m')
    (hW : ∀ a, W a → type31Writes n a) :
    Same 176 185 m m' ∧ Same (regionBase n .views) (regionBase n .piece) m m' := by
  have low := low_le_seg n
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have so : regionBase n .sort = 7 * seg n := rfl
  refine ⟨f.same fun i l u hw ↦ ?_, f.same fun i l u hw ↦ ?_⟩
  · have := hW i hw
    replace this := ty31W_num n _ this
    omega
  · have := hW i hw
    replace this := ty31W_num n _ this
    omega

public theorem ty31_ordersReady {ctx : Section74Context n}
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

public theorem ty31_repReady {ctx : Section74Context n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m m' : Mem (wordWidth 96 n)} (hσ : ctx.σ ≤ 36) (h : RepReady31 ctx raw j m)
    (s : Same (segBase n 30) (segBase n 32) m m') : RepReady31 ctx raw j m' := by
  have fit := segments_fit n
  have quad := quadratic_le_seg n
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e31 : segBase n 31 = 31 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  intro leg hleg
  obtain ⟨h1, h2, h3, h4⟩ := h leg hleg
  have hf : famIdx31 ctx.σ leg.family < 73 := by have := famIdx31_lt leg; omega
  have hq : repQ31 ctx raw j leg.family ≤ n := by
    unfold repQ31
    exact (card_le_univ _).trans (by simp)
  set f := famIdx31 ctx.σ leg.family with hfdef
  have hI : repIdBase31 n f + 2 * n < segBase n 32 := by
    have : f * (2 * n + 1) + 2 * n < 73 * (2 * n + 1) := by nlinarith
    unfold repIdBase31 lay31RepIdArr lay31RepId
    nlinarith
  have hI' : segBase n 30 ≤ repIdBase31 n f := by
    unfold repIdBase31 lay31RepIdArr lay31RepId; omega
  obtain ⟨-, hT⟩ := lay31_repTable_range (n := n) (q := n) (f := f) le_rfl hf
  have hT' : segBase n 30 ≤ repTabBase31 n f := by
    unfold repTabBase31 lay31RepTable lay31RepTab; omega
  have hTe : repTabBase31 n f = lay31RepTable n n f := rfl
  refine ⟨fun x ↦ holds_of_same74 s (h1 x) ?_ ?_ ?_,
    fun a ↦ holds_of_same74 s (h2 a) ?_ ?_ ?_, holds_of_same74 s h3 ?_ ?_ ?_,
    fun a t ↦ holds_of_same74 s (h4 a t) ?_ ?_ ?_⟩
  · have := x.isLt; omega
  · have := x.isLt; omega
  · have := x.isLt; omega
  · have := a.isLt; omega
  · have := a.isLt; omega
  · have := a.isLt; omega
  · omega
  · omega
  · omega
  all_goals
    have ha := a.isLt
    have ht := t.isLt
    have : (a : ℕ) * n + t < n * n := by
      have : ((a : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      nlinarith
  · omega
  · omega
  · omega

public theorem ty31_clean {m m' : Mem (wordWidth 96 n)} (h : CleanWords (lay31Pos n) n n m)
    (s : Same (segBase n 32) (segBase n 33) m m') : CleanWords (lay31Pos n) n n m' := by
  have fit := segments_fit n
  have low := low_le_seg n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  intro q hq
  rw [s.read (by unfold lay31Pos lay31ConvPos; omega) (by unfold lay31Pos lay31ConvPos; omega)
    (by unfold lay31Pos lay31ConvPos; omega)]
  exact h q hq

@[expose] public def Ty31Base (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (t : ℕ) (p : Fin L.count) (Sb : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ Dir31Extra m n ∧ OrdersReady31 ctx raw u j m ∧ RepReady31 ctx raw j m ∧
    RowList74 m Sb (L.pieceRows74 p prow) ∧ Holds m ctl74Piece p ∧
    Holds m ctl74Item (t + 1) ∧ Holds m ctl74PieceBase Sb

public theorem Ty31Base.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : ℕ} {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Ty31Base ctx L raw u j t p Sb prow m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn W m m') (hW : ∀ a, W a → type31Writes n a) :
    Ty31Base ctx L raw u j t p Sb prow m' := by
  obtain ⟨st, dx, orr, rr, pl, c178, c182, c181⟩ := h
  obtain ⟨s1, s2⟩ := ty31_keep f hW
  have mid := ty31_mid f hW
  have hbig := word_big n
  have top := repIdTop31 n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  exact ⟨ty31_static st f hW, ty31_dir dx f hW,
    ty31_ordersReady σ36.le orr (mid.mono le_rfl (by omega)),
    RepReady31.of_frame σ36.le rr f fun a l u hw ↦ by
      have := ty31W_num n _ (hW a hw)
      omega,
    pl.of_same (s2.mono hSb.1 hSb.2),
    holds_of_same74 s1 c178 (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
      (by unfold ctl74Piece; omega),
    holds_of_same74 s1 c182 (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
      (by unfold ctl74Item; omega),
    holds_of_same74 s1 c181 (by unfold ctl74PieceBase; omega) (by unfold ctl74PieceBase; omega)
      (by unfold ctl74PieceBase; omega)⟩

end frames

#print axioms ty31CW_type
#print axioms ty31_step5W
#print axioms ty31_step11W
#print axioms ty31_glueW
#print axioms ty31W_num
#print axioms ty31_static
#print axioms ty31_dir
#print axioms ty31_mid
#print axioms ty31_keep
#print axioms ty31_ordersReady
#print axioms ty31_repReady
#print axioms ty31_clean
#print axioms Ty31Base.frame

section conv
variable {n : ℕ}

public theorem ty31Set_spec {m : Mem (wordWidth 96 n)}
    {sM s0 dM d0 fM f0 code lM l0 srcCell dstCell t S D : ℕ}
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ srcCell ≠ 151 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ dstCell ≠ 151 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (c182 : Holds m 182 (t + 1)) (cS : Holds m srcCell S) (cD : Holds m dstCell D)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ lM ≤ 1 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      code < 256 ∧ l0 < 256) :
    MemSpec (ty31Set sM s0 dM d0 fM f0 code lM l0 srcCell dstCell) m fun k m' ↦
      Holds m' 185 (sM * t + s0) ∧ Holds m' 186 (dM * t + d0) ∧ Holds m' 187 S ∧
      Holds m' 188 D ∧ Holds m' 189 (fM * t + f0) ∧ Holds m' 190 code ∧
      Holds m' 191 (lM * t + l0) ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 151 ∨ (185 ≤ a ∧ a ≤ 191)) m m' ∧ k ≤ 100 := by
  have hbig := word_big n
  obtain ⟨sc1, sc2, sc3, sc4⟩ := hsc
  obtain ⟨dc1, dc2, dc3, dc4⟩ := hdc
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := small
  unfold ty31Set
  mstep storeConstCell_spec (k := 0) (dst := 150)
  mstep subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := t + 1) (by cell_read)
  mstep bumpCell_spec (dst := 185) (aSlot := 150) (bSlot := 151) (mult := sM) (a := 0)
    (b := t + 1 - 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 185) (aSlot := 185) (k := s0) (a := 0 + sM * (t + 1 - 1))
    (by cell_read)
  mstep bumpCell_spec (dst := 186) (aSlot := 150) (bSlot := 151) (mult := dM) (a := 0)
    (b := t + 1 - 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 186) (aSlot := 186) (k := d0) (a := 0 + dM * (t + 1 - 1))
    (by cell_read)
  mstep copyWordCell_spec (src := srcCell) (dst := 187) (by cell_read)
  mstep copyWordCell_spec (src := dstCell) (dst := 188) (by cell_read)
  mstep bumpCell_spec (dst := 189) (aSlot := 150) (bSlot := 151) (mult := fM) (a := 0)
    (b := t + 1 - 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 189) (aSlot := 189) (k := f0) (a := 0 + fM * (t + 1 - 1))
    (by cell_read)
  mstep storeConstCell_spec (k := code) (dst := 190)
  mstep bumpCell_spec (dst := 191) (aSlot := 150) (bSlot := 151) (mult := lM) (a := 0)
    (b := t + 1 - 1) (by cell_read) (by cell_read)
  mlast addConstCell_spec (dst := 191) (aSlot := 191) (k := l0) (a := 0 + lM * (t + 1 - 1))
    (by cell_read)
  have e : t + 1 - 1 = t := Nat.add_sub_cancel t 1
  simp only [e, Nat.zero_add]
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by ty_frame, by omega⟩

@[expose] public def Ty31ConvOut (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (p : Fin L.count) (dst : Fin 10)
    (out : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) : Prop :=
  RowList74 m (slotBase74 n dst) (L.pieceRows74 p out) ∧
  (∀ v ∈ L.piece p, CanonicalRuns (out v) ∧ ∀ x ∈ out v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
  (∀ v ∈ legCenters31 L leg p,
    LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx)))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p leg.family v) (out v)) ∧
  (∀ v ∈ L.piece p, v ∉ legCenters31 L leg p → out v = []) ∧
  PieceScratch74 ctx L p (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx))) m ∧
  Holds m convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m ctx L ∧
  CleanWords (lay31Pos n) n n m

public theorem ty31ConvCall {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {leg : RoundLeg ctx.σ} {s : RoundOrder ctx.σ} {p : Fin L.count}
    {src : Region74} {dst : Fin 10} {Ssrc t : ℕ} {rowIn : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {sM s0 dM d0 fM f0 code lM l0 srcCell dstCell : ℕ}
    (hs : leg.source ctx = some s) (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L)
    (dx : Dir31Extra m n) (orr : OrdersReady31 ctx raw u j m) (rr : RepReady31 ctx raw j m)
    (cl : CleanWords (lay31Pos n) n n m) (hsrc : ConvSource74 j src dst)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ legCenters31 L leg p, LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j s))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p leg.family v) (rowIn v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (t + 1))
    (cS : Holds m srcCell Ssrc) (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ srcCell ≠ 151 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ dstCell ≠ 151 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (eS : sM * t + s0 = ordSlot31 ctx.σ s) (eD : dM * t + d0 = ordSlot31 ctx.σ (leg.target ctx))
    (eF : fM * t + f0 = famIdx31 ctx.σ leg.family) (eC : code = classCode74 (legClass31 leg))
    (eL : lM * t + l0 = legCode31 leg)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ lM ≤ 1 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      code < 256 ∧ l0 < 256) :
    MemSpec (.seq (ty31Set sM s0 dM d0 fM f0 code lM l0 srcCell dstCell) conv) m fun k m' ↦
      ∃ out : Fin n → List (ℕ × ℕ), Ty31ConvOut ctx L raw u j leg p dst out m' ∧
        FrameOn (ty31CW n dst) m m' ∧ k ≤ conv31Charge cgc ctx L raw u j leg p + 100 := by
  have hbig := word_big n
  have low := low_le_seg n
  obtain ⟨-, hsv, -⟩ := convSource_place n (j : ℕ) hsrc
  have vv : regionBase n .views = 8 * seg n := rfl
  have σ36 := st.sigma_eq
  refine MemSpec.bind (ty31Set_spec (t := t) (sM := sM) (s0 := s0) (dM := dM) (d0 := d0)
    (fM := fM) (f0 := f0) (code := code) (lM := lM) (l0 := l0) hsc hdc c182 cS cD small) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, h191, f₁, hk₁⟩
  have sub₁ := ty31_glueW n
  have st₁ := ty31_static st f₁ sub₁
  have dx₁ := ty31_dir dx f₁ sub₁
  have mid₁ := ty31_mid f₁ sub₁
  have e29 : segBase n 29 = 29 * seg n := rfl
  have e30 : segBase n 30 = 30 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  have top := repIdTop31 n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have orr₁ := ty31_ordersReady σ36.le orr (mid₁.mono le_rfl (by omega))
  have rr₁ := RepReady31.of_frame σ36.le rr f₁ fun a l u h ↦ by omega
  have cl₁ := ty31_clean cl (f₁.same fun a l u h ↦ by omega)
  have list₁ := rowList_frame f₁ list fun a l u h ↦ by omega
  have c178₁ : Holds m₁ ctl74Piece p :=
    holds_frame f₁ c178 (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
  refine MemSpec.mono (hconv ctx L raw u j leg s p src dst Ssrc rowIn m₁ hs hp st₁ dx₁ orr₁ rr₁
    cl₁ hsrc srcLo srcHi list₁ canon lr c178₁ (by rw [← eS]; exact h185)
    (by rw [← eD]; exact h186) h187 h188 (by rw [← eF]; exact h189)
    (by rw [← eC]; exact h190) (by rw [← eL]; exact h191)) ?_
  rintro k₂ m₂ ⟨out, o1, o2, o3, o4, o5, o6, o7, o8, f₂, hk₂⟩
  refine ⟨out, ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩, ?_, by omega⟩
  refine (f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ Or.inl h)
  beta_reduce at h
  unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg
  omega

public theorem ty31_charge_mono {cg cg' : ℕ} (h : cg ≤ cg') (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (P : Fin L.count) :
    conv31Charge cg ctx L raw u j leg P ≤ conv31Charge cg' ctx L raw u j leg P := by
  unfold conv31Charge
  gcongr

public theorem ty31_charge_ge (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (P : Fin L.count) :
    cg * (n + 1) ≤ conv31Charge cg ctx L raw u j leg P := by
  unfold conv31Charge
  calc cg * (n + 1) ≤ cg * (lg31 n + 1) * (n + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

public theorem ty31CW_off {k k' : Fin 10} (hk : k'.val ≠ k.val) {c : ℕ}
    (hc : c ≤ seg n) : ∀ a, slotBase74 n k' ≤ a → a < slotBase74 n k' + c → ¬ ty31CW n k a := by
  intro a l u h
  have p0 : regionBase n .leg + seg n ≤ slotBase74 n k' :=
    regionBase_le (by simp only [Region74.index]; omega)
  have dk : slotBase74 n k' + seg n ≤ slotBase74 n k ∨ slotBase74 n k + seg n ≤ slotBase74 n k' := by
    rcases Nat.lt_or_gt_of_ne hk with h' | h'
    · exact Or.inl (slotBase74_lt n (show k' < k from h'))
    · exact Or.inr (slotBase74_lt n (show k < k' from h'))
  have q := slotBase74_query n k'
  have le := legEnd74_le n
  have lg : regionBase n .leg = 12 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have qv : regionBase n .query = 23 * seg n := rfl
  have top := repIdTop31 n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have hq : 2048 ≤ seg n := by
    have := quadratic_le_seg n
    have : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have e32 : segBase n 32 = 32 * seg n := rfl
  have low := low_le_seg n
  unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at h
  omega

end conv

#print axioms ty31Set_spec
#print axioms ty31ConvCall
#print axioms ty31_charge_mono
#print axioms ty31_charge_ge
#print axioms ty31CW_off

section stages
variable {n : ℕ}

public theorem ty31_hSb {L : StaticData74 n} {j : ℕ}
    {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n) :
    regionBase n .views ≤ Sb ∧ Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece := by
  have bw := bank74_window n j
  unfold bankTable74 at bLo
  omega

public theorem ty31Front_spec {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) (T : ℕ → ℕ) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (base : Ty31Base ctx L raw u j t p Sb prow m) (cl : CleanWords (lay31Pos n) n n m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j .prev))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) :
    MemSpec (ty31Front conv) m fun k m' ↦ ∃ (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n),
      (∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t)))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o3 v)) ∧
      q.Ok (queryConsts74 T C C1 ε n 1000) ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
        (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t))) ((t : ℕ) + 1) p
        (∑ v ∈ L.piece p, (o3 v).length) ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p o3) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Ty31Base ctx L raw u j t p Sb prow m' ∧ CleanWords (lay31Pos n) n n m' ∧
      FrameOn (type31Writes n) m m' ∧
      Same (slotBase74 n 3) (regionBase n .query) m m' ∧
      k ≤ conv31Charge cgc ctx L raw u j (.step3 t) p + q.cost + 300 := by
  have hbig := word_big n
  have low := low_le_seg n
  have hSb := ty31_hSb bLo bHi
  obtain ⟨st, dx, orr, rr, plist, c178, c182, c181⟩ := id base
  have σ36 := st.sigma_eq
  have bw := bank74_window n j
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  unfold ty31Front ty31Step3
  refine MemSpec.bind (ty31ConvCall (leg := .step3 t) (s := .prev) (src := bank74 j) (dst := 1)
    (Ssrc := Sb) (t := t) (rowIn := prow) hconv rfl hp st dx orr rr cl
    (convSource_bank j (by decide)) (by unfold bankTable74 at bLo; omega) bHi plist
    (fun v hv ↦ ⟨(pfacts v hv).1, (pfacts v hv).2.1⟩) (fun v hv ↦ (pfacts v hv).2.2)
    c178 c182 c181 d238 (by decide) (by decide) (by simp [ordSlot31])
    (by simp only [RoundLeg.target, ordSlot31]; omega) (by simp [RoundLeg.family, famIdx31])
    rfl (by simp [legCode31]) (by omega)) ?_
  rintro k₁ m₁ ⟨o3, ⟨l1, cn1, lr1, -, scr1, r1, st₁, cl₁⟩, f₁, hk₁⟩
  have base₁ := base.frame hSb f₁ (ty31CW_type n 1)
  obtain ⟨-, -, -, -, -, c178₁, c182₁, -⟩ := id base₁
  refine MemSpec.mono (grow74Step5Typed_spec rep Cpos C1pos lin T 1000 ctx L t p
    (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t)))
    (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) o3 m₁ npos t.isLt hp st₁ l1 cn1
    (fun v hv ↦ lr1 v hv) scr1 c178₁ c182₁ r1) ?_
  rintro k₂ m₂ ⟨q, qok, out2, st₂, f₂, hk₂⟩
  have sub₂ := ty31_step5W n
  have base₂ := base₁.frame hSb f₂ sub₂
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  have so : regionBase n .sort = 7 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have s1 : slotBase74 n 1 = 14 * seg n := rfl
  have s2 : slotBase74 n 2 = 15 * seg n := rfl
  have qv : regionBase n .query = 23 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  have cl₂ := ty31_clean cl₁ (f₂.same fun a l u h ↦ by unfold cstackBase at h; omega)
  have cells1 := type74_cells st₁ cn1
  have l1₂ := rowList_frame f₂ l1 fun a l u h ↦ by unfold cstackBase at h; omega
  have g : q5TypedGlue74 = 200 := rfl
  have s3 : slotBase74 n 3 = 16 * seg n := rfl
  have le := legEnd74_le n
  have top := repIdTop31 n
  have e31 : segBase n 31 = 31 * seg n := rfl
  have hq : 2048 ≤ seg n := by
    have := quadratic_le_seg n
    have : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have sm : Same (slotBase74 n 3) (regionBase n .query) m m₂ :=
    (f₁.same fun a l u h ↦ by unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at h; omega).trans
      (f₂.same fun a l u h ↦ by unfold cstackBase at h; omega)
  refine ⟨o3, q, fun v hv ↦ ⟨(cn1 v hv).1, (cn1 v hv).2, lr1 v hv⟩, qok, l1₂, out2, base₂, cl₂,
    (f₁.mono (ty31CW_type n 1)).trans (f₂.mono sub₂), sm, by omega⟩

end stages

#print axioms ty31_hSb
#print axioms ty31Front_spec

section tail
variable {n : ℕ}

public theorem ty31_step9_source {ctx : Section74Context n} (t : Fin ctx.σ) (ht : 0 < (t : ℕ)) :
    (RoundLeg.step9 t).source ctx = some (.aux (prevType31 t)) := by
  have h0 : (t : ℕ) ≠ 0 := by omega
  simp only [RoundLeg.source, prevType31, h0, ↓reduceIte]

public theorem ty31_canonS {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {q : Q5Run74 n} {K : RoundConsts74} {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {i : ℕ} {sr : ℕ} (qok : q.Ok K ctx L prev ord i p sr) :
    ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then [] else q.out v) ∧
      ∀ x ∈ (if v ∈ L.bd then [] else q.out v), x.2 ≤ (pieceGround74 ctx L p).card := by
  intro v hv
  by_cases hb : v ∈ L.bd
  · simp only [hb, ↓reduceIte]
    exact ⟨by simp [CanonicalRuns], by simp⟩
  · simp only [hb, ↓reduceIte]
    obtain ⟨a, b, -⟩ := qok.rows v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
    exact ⟨a, b⟩

@[expose] public def Ty31TailPost (cgc : ℕ) (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow : Fin n → List (ℕ × ℕ)) (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n)
    (m : Mem (wordWidth 96 n)) (c : ℕ) (k : ℕ) (m' : Mem (wordWidth 96 n)) : Prop :=
  ∃ r : Type31Run n, r.o3 = o3 ∧ r.q = q ∧ r.Ok K ctx L raw u j p t ∧
    RowList74 m' (slotBase74 n 1) (L.pieceRows74 p o3) ∧
    RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
    Ty31Base ctx L raw u j t p Sb prow m' ∧ CleanWords (lay31Pos n) n n m' ∧
    FrameOn (type31Writes n) m m' ∧
    k ≤ conv31Charge cgc ctx L raw u j (.step10 t) p +
      (if 0 < (t : ℕ) then conv31Charge cgc ctx L raw u j (.step9 t) p else 0) +
      ∑ v ∈ L.piece p \ L.bd, r.unionCost v + 1000 * ((L.piece p).card + 1) + c

@[expose] public def Ty31TailPre (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow : Fin n → List (ℕ × ℕ)) (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t)))
    (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o3 v)) ∧
  q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
    (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t))) ((t : ℕ) + 1) p
    (∑ v ∈ L.piece p, (o3 v).length) ∧
  RowList74 m (slotBase74 n 1) (L.pieceRows74 p o3) ∧
  RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
  Ty31Base ctx L raw u j t p Sb prow m ∧ CleanWords (lay31Pos n) n n m

public theorem ty31Step10_spec {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {K : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    {dst : Fin 10} {dstCell : ℕ} (hdst : dst.val = 6 ∨ dst.val = 7)
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ dstCell ≠ 151 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (cD : Holds m dstCell (slotBase74 n dst)) (hp : p ∈ largePieces74 ctx L)
    (pre : Ty31TailPre K ctx L raw u j t p Sb prow o3 q m) :
    MemSpec (ty31Step10 dstCell conv) m fun k m' ↦ ∃ o10 : Fin n → List (ℕ × ℕ),
      Ty31ConvOut ctx L raw u j (.step10 t) p dst o10 m' ∧ FrameOn (ty31CW n dst) m m' ∧
      k ≤ conv31Charge cgc ctx L raw u j (.step10 t) p + 100 := by
  obtain ⟨-, qok, -, l2, ⟨st, dx, orr, rr, -, c178, c182, -⟩, cl⟩ := pre
  have σ36 := st.sigma_eq
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have canonS := ty31_canonS qok
  unfold ty31Step10
  refine ty31ConvCall (leg := .step10 t) (s := .search t) (src := .slot 2) (dst := dst)
    (Ssrc := slotBase74 n 2) (t := t) hconv rfl hp st dx orr rr cl
    (convSource_slot _ (by omega) (by decide) (by omega)) le_rfl
    (Nat.add_le_add_left (type74_cells st canonS) _) l2 canonS ?_ c178 c182 d239 cD
    (by decide) hdc (by simp only [ordSlot31]; omega)
    (by simp only [RoundLeg.target, ordSlot31]; omega)
    (by simp only [RoundLeg.family, famIdx31]; omega) rfl
    (by simp only [legCode31]; omega) (by omega)
  intro v hv
  have hv' : v ∈ L.piece p \ L.bd := hv
  have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
  show LocalRuns _ _ (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v)
    (if v ∈ L.bd then [] else q.out v)
  simp only [hb, ↓reduceIte]
  rw [← q5TypedRow74_eq_clip]
  exact (qok.rows v hv').2.2

public theorem ty31Tail0_spec {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {T : ℕ → ℕ} {C C1 ε : ℝ} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : (t : ℕ) = 0) (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty31TailPre (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m) :
    MemSpec (ty31Step10 244 conv) m
      (Ty31TailPost cgc (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m 300) := by
  obtain ⟨ho3, qok, l1, -, base, -⟩ := id pre
  have st := base.1
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  refine MemSpec.mono (ty31Step10_spec (dst := 7) hconv (Or.inr rfl) (by decide) d244 hp pre) ?_
  rintro k m' ⟨o10, ⟨l10, cn10, lr10, off10, -, -, st', cl'⟩, f, hk⟩
  have cells1 := type74_cells st (fun v hv ↦ ⟨(ho3 v hv).1, (ho3 v hv).2.1⟩)
  refine ⟨⟨o3, q, o10, fun _ ↦ [], fun _ ↦ 0, o10⟩, rfl, rfl, ⟨ho3, qok, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rowList_frame f l1 (ty31CW_off (by decide) cells1), l10, base.frame hSb f (ty31CW_type n 7),
    cl', f.mono (ty31CW_type n 7), ?_⟩
  · intro v hv
    exact ⟨(cn10 v (Finset.mem_sdiff.mp hv).1).1, (cn10 v (Finset.mem_sdiff.mp hv).1).2, lr10 v hv⟩
  · intro h
    omega
  · intro _ _
    rfl
  · intro v _
    exact Nat.zero_le _
  · intro v hv
    refine ⟨(cn10 v (Finset.mem_sdiff.mp hv).1).1, (cn10 v (Finset.mem_sdiff.mp hv).1).2, ?_⟩
    have l : LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t))) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (o10 v) := lr10 v hv
    show LocalRuns _ _ (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (o10 v)
    rw [ht, clipRow74_cum_one]
    rw [ht] at l
    exact l
  · intro v hv
    obtain ⟨hvp, hvb⟩ := Finset.mem_inter.mp hv
    exact off10 v hvp fun h ↦ (Finset.mem_sdiff.mp h).2 hvb
  · simp only [ht, lt_irrefl, ↓reduceIte, Finset.sum_const_zero]
    omega

end tail

#print axioms ty31_step9_source
#print axioms ty31_canonS
#print axioms ty31Step10_spec
#print axioms ty31Tail0_spec

section tail1
variable {n : ℕ}

public theorem ty31Step9_spec {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ largePieces74 ctx L)
    (base : Ty31Base ctx L raw u j t p Sb prow m) (cl : CleanWords (lay31Pos n) n n m)
    (clist : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (prevType31 t))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec (ty31Step9 conv) m fun k m' ↦ ∃ o9 : Fin n → List (ℕ × ℕ),
      Ty31ConvOut ctx L raw u j (.step9 t) p 5 o9 m' ∧ FrameOn (ty31CW n 5) m m' ∧
      k ≤ conv31Charge cgc ctx L raw u j (.step9 t) p + 100 := by
  obtain ⟨st, dx, orr, rr, -, c178, c182, -⟩ := base
  have σ36 := st.sigma_eq
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d242 : Holds m 242 (slotBase74 n 5) := dB (.slot 5)
  have canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · obtain ⟨c1, c2, -⟩ := cfacts v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c1, c2⟩
  unfold ty31Step9
  exact ty31ConvCall (leg := .step9 t) (s := .aux (prevType31 t)) (src := .slot 7) (dst := 5)
    (Ssrc := slotBase74 n 7) (t := t) hconv (ty31_step9_source t ht) hp st dx orr rr cl
    (convSource_slot _ (by decide) (by decide) (by decide)) le_rfl
    (Nat.add_le_add_left (type74_cells st canon) _) clist canon (fun v hv ↦ (cfacts v hv).2.2)
    c178 c182 d244 d242 (by decide) (by decide)
    (by simp only [ordSlot31, prevType31]; omega)
    (by simp only [RoundLeg.target, ordSlot31]; omega)
    (by simp only [RoundLeg.family, famIdx31]; omega) rfl
    (by simp only [legCode31]; omega) (by omega)

public theorem ty31Tail1_spec {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {T : ℕ → ℕ} {C C1 ε : ℝ} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty31TailPre (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m)
    (clist : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (prevType31 t))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec (.seq (ty31Step10 243 conv) (.seq (ty31Step9 conv) step11Union74)) m
      (Ty31TailPost cgc (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m 300) := by
  obtain ⟨ho3, qok, l1, -, base, -⟩ := id pre
  have st := base.1
  have low := low_le_seg n
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d243 : Holds m 243 (slotBase74 n 6) := dB (.slot 6)
  have cells1 := type74_cells st (fun v hv ↦ ⟨(ho3 v hv).1, (ho3 v hv).2.1⟩)
  have canonC : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · obtain ⟨c1, c2, -⟩ := cfacts v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c1, c2⟩
  have cellsC := type74_cells st canonC

  refine MemSpec.bind (ty31Step10_spec (dst := 6) hconv (Or.inl rfl) (by decide) d243 hp pre) ?_
  rintro k₁ m₁ ⟨o10, ⟨l10, cn10, lr10, -, -, -, st₁, cl₁⟩, f₁, hk₁⟩
  have base₁ := base.frame hSb f₁ (ty31CW_type n 6)
  have l1₁ := rowList_frame f₁ l1 (ty31CW_off (by decide) cells1)
  have clist₁ := rowList_frame f₁ clist (ty31CW_off (by decide) cellsC)

  refine MemSpec.bind (ty31Step9_spec hconv ht hp base₁ cl₁ clist₁ cfacts cbd) ?_
  rintro k₂ m₂ ⟨o9, ⟨l9, cn9, lr9, -, -, r9, st₂, cl₂⟩, f₂, hk₂⟩
  have base₂ := base₁.frame hSb f₂ (ty31CW_type n 5)
  obtain ⟨-, -, -, -, -, c178₂, -, -⟩ := id base₂
  have l1₂ := rowList_frame f₂ l1₁ (ty31CW_off (by decide) cells1)
  have l10₂ := rowList_frame f₂ l10 (ty31CW_off (by decide) (type74_cells st₁ cn10))

  have hA : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (o9 v) ∧
      (∀ x ∈ o9 v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t))) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative t) v) (o9 v) := fun v hv ↦
    ⟨(cn9 v (Finset.mem_sdiff.mp hv).1).1, (cn9 v (Finset.mem_sdiff.mp hv).1).2, lr9 v hv⟩
  have hB : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (o10 v) ∧
      (∀ x ∈ o10 v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t))) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (o10 v) := fun v hv ↦
    ⟨(cn10 v (Finset.mem_sdiff.mp hv).1).1, (cn10 v (Finset.mem_sdiff.mp hv).1).2, lr10 v hv⟩
  refine MemSpec.mono (step11Union74_spec ctx L p
    (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t))) o9 o10
    (fun v ↦ clipRow74 ctx L j p (.cumulative t) v)
    (fun v ↦ clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) m₂ hp st₂ l9 l10₂ hA hB c178₂ r9) ?_
  rintro k₃ m₃ ⟨uc, uu, hu, hbd, ulist, st₃, f₃, hk₃⟩
  have sub₃ := ty31_step11W n
  have base₃ := base₂.frame hSb f₃ sub₃
  have lg : regionBase n .leg = 12 * seg n := rfl
  have s1 : slotBase74 n 1 = 14 * seg n := rfl
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  have l1₃ := rowList_frame f₃ l1₂ fun a l u h ↦ by omega
  have cl₃ := ty31_clean cl₂ (f₃.same fun a l u h ↦ by omega)
  refine ⟨⟨o3, q, o10, o9, uc, uu⟩, rfl, rfl, ⟨ho3, qok, ?_, ?_, ?_, ?_, ?_, ?_⟩, l1₃, ulist,
    base₃, cl₃, (((f₁.mono (ty31CW_type n 6)).trans (f₂.mono (ty31CW_type n 5))).trans
      (f₃.mono sub₃)), ?_⟩
  · intro v hv
    exact ⟨(hB v hv).1, (hB v hv).2.1, (hB v hv).2.2⟩
  · intro _ v hv
    exact ⟨(hA v hv).1, (hA v hv).2.1, (hA v hv).2.2⟩
  · intro h
    omega
  · intro v hv
    exact (hu v hv).1
  · intro v hv
    obtain ⟨-, c1, c2, c3⟩ := hu v hv
    refine ⟨c1, c2, ?_⟩
    show LocalRuns _ _ (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v)
    rw [clipRow74_cum_succ]
    exact c3
  · exact hbd
  · simp only [ht, ↓reduceIte]
    omega

end tail1

#print axioms ty31Step9_spec
#print axioms ty31Tail1_spec

section main
variable {n : ℕ}

public theorem ty31_pre_low {K : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (pre : Ty31TailPre K ctx L raw u j t p Sb prow o3 q m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn W m m') (hW : ∀ a, W a → a < 176) :
    Ty31TailPre K ctx L raw u j t p Sb prow o3 q m' := by
  obtain ⟨ho3, qok, l1, l2, base, cl⟩ := pre
  have low := low_le_seg n
  have s1 : slotBase74 n 1 = 14 * seg n := rfl
  have s2 : slotBase74 n 2 = 15 * seg n := rfl
  have e32 : segBase n 32 = 32 * seg n := rfl
  exact ⟨ho3, qok, rowList_frame f l1 fun a l u h ↦ by have := hW a h; omega,
    rowList_frame f l2 fun a l u h ↦ by have := hW a h; omega,
    base.frame hSb f fun a h ↦ by have := hW a h; unfold type31Writes; omega,
    ty31_clean cl (f.same fun a l u h ↦ by have := hW a h; omega)⟩

public theorem ty31_post_lift {cgc : ℕ} {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws31 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m m₀ m' : Mem (wordWidth 96 n)}
    {c d k : ℕ} (h : Ty31TailPost cgc K ctx L raw u j t p Sb prow o3 q m₀ c k m')
    (f : FrameOn (fun a ↦ a = 151) m m₀) :
    Ty31TailPost cgc K ctx L raw u j t p Sb prow o3 q m (c + d) (k + d) m' := by
  obtain ⟨r, e1, e2, ok, l1, l7, base, cl, fr, hk⟩ := h
  refine ⟨r, e1, e2, ok, l1, l7, base, cl,
    (f.mono fun a h ↦ by unfold type31Writes; omega).trans fr, by omega⟩

public theorem ty31Tail_spec {conv : Stmt} {cgc : ℕ} (hconv : Conv31Spec conv cgc)
    {T : ℕ → ℕ} {C C1 ε : ℝ} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty31TailPre (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m)
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (prevType31 t))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec (ty31Tail conv) m
      (Ty31TailPost cgc (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m 310) := by
  obtain ⟨-, -, -, -, ⟨st, -, -, -, -, -, c182, -⟩, -⟩ := id pre
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  have tlt := t.isLt
  unfold ty31Tail
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1)
    (a := (t : ℕ) + 1) c182) ?_
  rintro k₀ m₀ ⟨hk₀, hm₀⟩
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) =
      some (.word (BitVec.ofNat _ ((t : ℕ) + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  have pre₀ := ty31_pre_low pre hSb f₀ fun a h ↦ by omega
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
  · refine MemSpec.iteCell_zero (by rw [h151, h0]; rfl) ?_
    refine MemSpec.mono (ty31Tail0_spec hconv h0 hp hSb pre₀) ?_
    intro k m' h
    have := ty31_post_lift (d := 10) h f₀
    rw [show k₀ + (k + 4) = k + 10 by omega]
    exact this
  · refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have s7 : slotBase74 n 7 = 20 * seg n := rfl
    have clist₀ := rowList_frame f₀ clist fun a l u h ↦ by omega
    refine MemSpec.mono (ty31Tail1_spec hconv hpos hp hSb pre₀ clist₀ cfacts cbd) ?_
    intro k m' h
    have := ty31_post_lift (d := 10) h f₀
    rw [show k₀ + (k + 3) = k + 9 by omega]
    obtain ⟨r, e1, e2, ok, l1, l7, base, cl, fr, hk⟩ := this
    exact ⟨r, e1, e2, ok, l1, l7, base, cl, fr, by omega⟩

public theorem round31Type_spec {conv : Stmt} {cgc cg : ℕ} (hconv : Conv31Spec conv cgc)
    (hcg : cgc ≤ cg) (hcg2 : 2000 ≤ cg) {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) :
    Round31TypeSpec (round31Type conv) (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  unfold Round31TypeSpec
  intro n ctx L raw u j t p Sb prow crow m npos hp st dx orr rr cl bLo bHi plist pfacts hcrow
    c178 c182 c181
  have hSb := ty31_hSb bLo bHi
  have base : Ty31Base ctx L raw u j t p Sb prow m := ⟨st, dx, orr, rr, plist, c178, c182, c181⟩
  have low := low_le_seg n
  unfold round31Type
  refine MemSpec.bind (ty31Front_spec hconv rep Cpos C1pos lin T npos hp base cl bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, ho3, qok, l1, l2, base₁, cl₁, f₁, s₁, hk₁⟩
  have s3 : slotBase74 n 3 = 16 * seg n := rfl
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  have qv : regionBase n .query = 23 * seg n := rfl
  have hcrow₁ : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (prevType31 t))))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [] := by
    intro h
    obtain ⟨clist, cfacts, cbd⟩ := hcrow h
    have canonC : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
        ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card := by
      intro v hv
      by_cases hb : v ∈ L.bd
      · rw [cbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
        exact ⟨by simp [CanonicalRuns], by simp⟩
      · obtain ⟨c1, c2, -⟩ := cfacts v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
        exact ⟨c1, c2⟩
    have cells := type74_cells st canonC
    exact ⟨clist.of_same (s₁.mono (by omega) (by omega)), cfacts, cbd⟩
  refine MemSpec.mono (ty31Tail_spec (crow := crow) hconv hp hSb
    ⟨ho3, qok, l1, l2, base₁, cl₁⟩ hcrow₁) ?_
  rintro k₂ m₂ ⟨r, e3, eq, rok, l1', l7, ⟨st₂, dx₂, orr₂, rr₂, plist₂, -, -, -⟩, cl₂, f₂, hk₂⟩
  refine ⟨r, rok, by rw [e3]; exact l1', l7, plist₂, st₂, dx₂, orr₂, rr₂, cl₂, f₁.trans f₂, ?_⟩
  have m3 := ty31_charge_mono hcg ctx L raw u j (.step3 t) p
  have m10 := ty31_charge_mono hcg ctx L raw u j (.step10 t) p
  have m9 : (if 0 < (t : ℕ) then conv31Charge cgc ctx L raw u j (.step9 t) p else 0) ≤
      (if 0 < (t : ℕ) then conv31Charge cg ctx L raw u j (.step9 t) p else 0) := by
    split_ifs
    · exact ty31_charge_mono hcg ctx L raw u j (.step9 t) p
    · exact le_rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hc : 2000 * (n + 1) ≤ cg * (n + 1) := Nat.mul_le_mul_right _ hcg2
  unfold type31Cost
  rw [eq]
  omega

public theorem round31Type_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ (T : ℕ → ℕ) (conv : Stmt) (cgc cg : ℕ),
      Conv31Spec conv cgc → cgc ≤ cg → 2000 ≤ cg →
      Round31TypeSpec (round31Type conv) (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T conv cgc cg hconv hcg hcg2 ↦
    round31Type_spec hconv hcg hcg2 rep Cpos.le C1pos lin T⟩

end main

#print axioms ty31_pre_low
#print axioms ty31_post_lift
#print axioms ty31Tail_spec
#print axioms round31Type_spec
#print axioms round31Type_constants

end ImproveAudit
