module

public import BeyondImp033CallAudit
public import BeyondImp033StitchAudit

namespace BeyondImp033Type

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp033Classify BeyondImp033Route BeyondImp033Q5
  BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev BeyondImp033Expect BeyondImp033Call
  BeyondImp033Stitch

@[expose] public def ty33Cls : Stmt := .seq (cv33Base 3) classify33

@[expose] public def ty33Conv4 : Stmt := .seq cv33T4 (.seq cv33T5 (.seq cv33T6 cv33T7))

@[expose] public def ty33Fin : Stmt := .seq step11Union74 (.seq cv33T9 stitch33)

@[expose] public def ty33Rest : Stmt := .seq ty33Cls (.seq ty33Conv4 ty33Fin)

@[expose] public def ty33Front : Stmt := .seq stage33 (.seq cv33T1 q5TypedPiece74)

@[expose] public def ty33Tail : Stmt :=
  .seq (subConstCell 151 182 1) (iteCell 151 cv33T3d ty33Rest)

@[expose] public def round33Type : Stmt := .seq ty33Front ty33Tail

section Frames

variable {n : ℕ}

public theorem static33_frame {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Static74 m ctx L) (F : FrameOn W m m')
    (hW : ∀ a, W a → type33Writes n a) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have Fa := lay33_facts n
  have fit := static74_fits n
  refine h.of_frameOn (by omega) F (fun i l u _ w ↦ ?_) (fun i l u w ↦ ?_) (fun i l u w ↦ ?_)
  all_goals
    have := type33W_num n i (hW i w)
    unfold low74Dir cstackBase at *
    omega

public theorem keep33_low {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (K : Keep33 ctx L raw u j m) (F : FrameOn W m m') (hW : ∀ a, W a → type33Writes n a)
    (hC : ∀ a, W a → a < segBase n 32 ∨ segBase n 33 ≤ a) : Keep33 ctx L raw u j m' :=
  keep33_frame K (F.mono hW) (static33_frame K.static F hW)
    (ty31_clean K.posClean (F.same fun a l u w ↦ by have := hC a w; omega))

@[expose] public def Ty33Base (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : ℕ) (p : Fin L.count) (Sb : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop :=
  Keep33 ctx L raw u j m ∧ RowList74 m Sb (L.pieceRows74 p prow) ∧ Holds m ctl74Piece p ∧
    Holds m ctl74Item (t + 1) ∧ Holds m ctl74PieceBase Sb

public theorem Ty33Base.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : ℕ} {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Ty33Base ctx L raw u j t p Sb prow m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (F : FrameOn W m m') (hW : ∀ a, W a → type33Writes n a) (K' : Keep33 ctx L raw u j m') :
    Ty33Base ctx L raw u j t p Sb prow m' := by
  obtain ⟨-, pl, c178, c182, c181⟩ := h
  have Fa := lay33_facts n
  have hbig := word_big n
  refine ⟨K', rowList_frame F pl fun a l u w ↦ ?_, holds_frame F c178 (by omega) fun w ↦ ?_,
    holds_frame F c182 (by omega) fun w ↦ ?_, holds_frame F c181 (by unfold ctl74PieceBase; omega) fun w ↦ ?_⟩
  · have := type33W_num n a (hW a w); omega
  · have := type33W_num n _ (hW _ w); unfold ctl74Piece at this; omega
  · have := type33W_num n _ (hW _ w); unfold ctl74Item at this; omega
  · have := type33W_num n _ (hW _ w); unfold ctl74PieceBase at this; omega

public theorem ty33_hSb {L : StaticData74 n} {j : ℕ}
    {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n) :
    regionBase n .views ≤ Sb ∧ Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece :=
  ty31_hSb bLo bHi

public theorem ty33_canonQ {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {q : Q5Run74 n} {K : RoundConsts74} {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {i sr : ℕ} (qok : q.Ok K ctx L prev ord i p sr) :
    ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then [] else q.out v) ∧
      ∀ x ∈ (if v ∈ L.bd then [] else q.out v), x.2 ≤ (pieceGround74 ctx L p).card :=
  ty31_canonS qok

public theorem ty33_canonC {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {ord : Fin n ≃ Fin n} {f : Fin n → Set (Fin n)} {row : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord (pieceGround74 ctx L p) (f v) (row v))
    (hb : ∀ v ∈ L.piece p ∩ L.bd, row v = []) :
    ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧
      ∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card := by
  intro v hv
  by_cases hbd : v ∈ L.bd
  · rw [hb v (Finset.mem_inter.mpr ⟨hv, hbd⟩)]
    exact ⟨by simp [CanonicalRuns], by simp⟩
  · obtain ⟨c1, c2, -⟩ := h v (Finset.mem_sdiff.mpr ⟨hv, hbd⟩)
    exact ⟨c1, c2⟩

public theorem ty33_slots (n : ℕ) :
    slotBase74 n 1 = 14 * seg n ∧ slotBase74 n 2 = 15 * seg n ∧ slotBase74 n 3 = 16 * seg n ∧
    slotBase74 n 4 = 17 * seg n ∧ slotBase74 n 5 = 18 * seg n ∧ slotBase74 n 6 = 19 * seg n ∧
    slotBase74 n 7 = 20 * seg n ∧ slotBase74 n 8 = 21 * seg n ∧
    regionBase n .query = 23 * seg n ∧ regionBase n .leg = 12 * seg n ∧
    segBase n 33 = 33 * seg n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem ty33_slotKeep {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {k : Fin 10}
    {rows : List (List (ℕ × ℕ))} (F : FrameOn W m m') (h : RowList74 m (slotBase74 n k) rows)
    (c : rowListCells rows ≤ seg n)
    (off : ∀ a, W a → a < slotBase74 n k ∨ slotBase74 n k + seg n ≤ a) :
    RowList74 m' (slotBase74 n k) rows :=
  rowList_frame F h fun a l u w ↦ by have := off a w; omega

@[expose] public def ty33Q5W (n a : ℕ) : Prop :=
  a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
    (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
    (regionBase n .query ≤ a ∧ a < segBase n 27)

@[expose] public def ty33S11W (n x : ℕ) : Prop :=
  x < 176 ∨ (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
    (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)

public theorem ty33W_facts (n a : ℕ) :
    (ty33Q5W n a → type33Writes n a ∧ (a < seg n ∨ (7 * seg n ≤ a ∧ a < 8 * seg n) ∨
      (15 * seg n ≤ a ∧ a < 16 * seg n) ∨ (23 * seg n ≤ a ∧ a < 27 * seg n))) ∧
    (ty33S11W n a → type31Writes n a ∧ (a < 176 ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
      (20 * seg n ≤ a ∧ a < 21 * seg n))) ∧
    (stitch33Writes n a → type33Writes n a ∧ (a < 176 ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
      (20 * seg n ≤ a ∧ a < 21 * seg n))) ∧
    (classify33Writes n (lay33Route n) a → type33Writes n a ∧
      (a < 60 ∨ (28 * seg n ≤ a ∧ a < 29 * seg n))) ∧
    (stage33Writes n a → type33Writes n a ∧
      (a < 176 ∨ a = 185 ∨ a = 186 ∨ (29 * seg n ≤ a ∧ a < 30 * seg n))) := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have low := low_le_seg n
  obtain ⟨e1, b1⟩ := slot33_bounds n (show 1 ≤ 180 by omega)
  obtain ⟨e2, b2⟩ := slot33_bounds n (show 2 ≤ 180 by omega)
  refine ⟨fun h ↦ ⟨Or.inl (ty31_step5W n a h), ?_⟩, fun h ↦ ⟨ty31_step11W n a h, ?_⟩,
    fun h ↦ ⟨stitch33Writes_type33 h, ?_⟩, fun h ↦ ⟨Or.inr (Or.inl h), ?_⟩,
    fun h ↦ ⟨Or.inr (Or.inr h), ?_⟩⟩
  · unfold ty33Q5W cstackBase at h; omega
  · unfold ty33S11W at h; omega
  · unfold stitch33Writes at h; omega
  · unfold classify33Writes at h; omega
  · unfold stage33Writes slot33StageSrc slot33StageDst ctl31ConvSrcOrd ctl31ConvDstOrd at h
    omega

public theorem ty33CW_facts (n : ℕ) (dst : Fin 10) (a : ℕ) (h : ty31CW n dst a) :
    a < seg n ∨ (11 * seg n ≤ a ∧ a < 13 * seg n) ∨
      (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n) ∨ 31 * seg n ≤ a := by
  have Fa := lay33_facts n
  have le := legEnd74_le n
  have top := repIdTop31 n
  have low := low_le_seg n
  unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at h
  omega

end Frames

#print axioms static33_frame
#print axioms keep33_low
#print axioms Ty33Base.frame
#print axioms ty33_hSb
#print axioms ty33_canonQ
#print axioms ty33_canonC
#print axioms ty33_slots
#print axioms ty33_slotKeep
#print axioms ty33W_facts
#print axioms ty33CW_facts

section Front

variable {n : ℕ}

@[expose] public def Ty33Pre (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow : Fin n → List (ℕ × ℕ)) (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, RunsOk31 (ordS33 ctx u j t)
    (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o3 v)) ∧
  (∀ v ∈ L.piece p, v ∉ typedMembers33 ctx L ((t : ℕ) + 1) p → o3 v = []) ∧
  q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
    ((t : ℕ) + 1) p (∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (o3 v).length) ∧
  RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
  Ty33Base ctx L raw u j t p Sb prow m ∧
  SlotWords33 m slot33StageDst (ordS33 ctx u j t) ∧
  (0 < (t : ℕ) → SlotWords33 m slot33StageSrc (ordH33 ctx u j t))

public theorem ty33Front_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) :
    MemSpec ty33Front m fun k m' ↦ ∃ (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n),
      Ty33Pre (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m' ∧
      Same (slotBase74 n 3) (regionBase n .query) m m' ∧
      FrameOn (type33Writes n) m m' ∧
      k ≤ stage33Cost n + (conv33Charge cg ctx L raw j p .previousFull
        (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        cv33SetCost) + (q.cost + q5TypedGlue74) := by
  have hSb := ty33_hSb bLo bHi
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have bw := bank74_window n j
  obtain ⟨K, plist, c178, c182, c181⟩ := id base
  unfold ty33Front

  refine MemSpec.bind (stage33_keep33 K c182) ?_
  rintro k₁ m₁ ⟨sS₁, sH₁, K₁, -, F₁, hk₁⟩
  have W₁ : ∀ a, stage33Writes n a → type33Writes n a := fun a h ↦ (ty33W_facts n a).2.2.2.2 h |>.1
  have base₁ := base.frame hSb F₁ W₁ K₁
  obtain ⟨-, plist₁, c178₁, c182₁, c181₁⟩ := id base₁

  refine MemSpec.bind (cv33T1_spec hcg K₁ hp sS₁ (by unfold bankTable74 at bLo; omega) bHi plist₁
    pfacts c178₁ c182₁ c181₁) ?_
  rintro k₂ m₂ ⟨o3, ⟨l1, cn1, lr1, off1, scr1, r1, st1, cl1⟩, K₂, F₂, hk₂⟩
  have W₂ : ∀ a, ty31CW n 1 a → type33Writes n a := fun a h ↦ Or.inl (ty31CW_type n 1 a h)
  have base₂ := base₁.frame hSb F₂ W₂ K₂
  obtain ⟨-, -, c178₂, c182₂, -⟩ := id base₂
  have sS₂ := slotWords33_staged_keep sS₁ (Or.inr rfl) F₂ fun a h ↦ Or.inl (ty31CW_type n 1 a h)
  have sH₂ : 0 < (t : ℕ) → SlotWords33 m₂ slot33StageSrc (ordH33 ctx u j t) := fun h ↦
    slotWords33_staged_keep (sH₁ h) (Or.inl rfl) F₂ fun a h ↦ Or.inl (ty31CW_type n 1 a h)

  refine MemSpec.mono (restrictedQ5Spec33_q5TypedPiece74 rep Cpos C1pos lin T 1000 ctx L t p
    (ordS33 ctx u j t) (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) o3 m₂ npos t.isLt hp
    st1 l1 (fun v hv hk ↦ ?_) (fun v hv hk ↦ ?_) scr1 c178₂ c182₂ r1) ?_
  · have hm : v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p := by
      unfold typedMembers33; exact Finset.mem_filter.mpr ⟨hv, hk⟩
    exact ⟨(cn1 v hv).1, (cn1 v hv).2, lr1 v hm⟩
  · refine off1 v hv fun hm ↦ hk ?_
    unfold typedMembers33 at hm
    exact (Finset.mem_filter.mp hm).2
  rintro k₃ m₃ ⟨q, qok, l2, st₃, F₃, hk₃⟩
  have F₃' : FrameOn (ty33Q5W n) m₂ m₃ := F₃
  have W₃ : ∀ a, ty33Q5W n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).1 h).1
  have K₃ := keep33_low K₂ F₃' W₃ fun a h ↦ by have := ((ty33W_facts n a).1 h).2; omega
  have base₃ := base₂.frame hSb F₃' W₃ K₃
  have T₃ : ∀ a, ty33Q5W n a → type31Writes n a ∨ classify33Writes n (lay33Route n) a :=
    fun a h ↦ Or.inl (ty31_step5W n a h)
  refine ⟨o3, q, ⟨fun v hv ↦ ⟨(cn1 v (Finset.filter_subset _ _ hv)).1,
      (cn1 v (Finset.filter_subset _ _ hv)).2, lr1 v hv⟩, off1, qok, l2, base₃,
      slotWords33_staged_keep sS₂ (Or.inr rfl) F₃' T₃,
      fun h ↦ slotWords33_staged_keep (sH₂ h) (Or.inl rfl) F₃' T₃⟩, ?_,
    ((F₁.mono W₁).trans (F₂.mono W₂)).trans (F₃'.mono W₃), ?_⟩
  · refine ((F₁.same fun a l u w ↦ ?_).trans (F₂.same fun a l u w ↦ ?_)).trans
      (F₃'.same fun a l u w ↦ ?_)
    · have := ((ty33W_facts n a).2.2.2.2 w).2; omega
    · have := ty33CW_facts n 1 a w; omega
    · have := ((ty33W_facts n a).1 w).2; omega
  · omega

end Front

#print axioms ty33Front_spec

section Tail0

variable {n : ℕ}

@[expose] public def Ty33Post (cg : ℕ) (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow : Fin n → List (ℕ × ℕ)) (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n)
    (m : Mem (wordWidth 96 n)) (c : ℕ) (k : ℕ) (m' : Mem (wordWidth 96 n)) : Prop :=
  ∃ r : Type33Run n, r.o3 = o3 ∧ r.q = q ∧ r.Ok K ctx L u j p t ∧
    RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
    Ty33Base ctx L raw u j t p Sb prow m' ∧ FrameOn (type33Writes n) m m' ∧
    k + conv33Charge cg ctx L raw j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
      (prevOrder33 ctx u j) (ordS33 ctx u j t) + q.cost ≤ type33Cost cg ctx L raw u j p t r + c

public theorem ty33Tail0_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : (t : ℕ) = 0) (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m) :
    MemSpec cv33T3d m (Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m cv33SetCost) := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have canon := ty33_canonQ qok
  have cells := type74_cells K.static canon
  refine MemSpec.mono (cv33T3d_spec hcg K hp ht sS l2 cells canon (fun v hv ↦ ?_) c178 c182) ?_
  · have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv).2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv
  rintro k m' ⟨out, o, K', F, hk⟩
  have h0 : ¬ 0 < (t : ℕ) := by omega
  refine ⟨⟨o3, q, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ 0, fun _ ↦ [],
    fun _ ↦ [], out⟩, rfl, rfl, ⟨ho3, ho3off, qok, fun h ↦ absurd h h0, fun h ↦ absurd h h0,
    fun h ↦ absurd h h0, fun h ↦ absurd h h0, fun h ↦ absurd h h0, fun h ↦ absurd h h0,
    fun h ↦ absurd h h0, fun h ↦ absurd h h0, fun v hv ↦ ?_, fun v hv ↦ ?_⟩, o.1,
    base.frame hSb F (fun a h ↦ Or.inl (ty31CW_type n 7 a h)) K',
    F.mono fun a h ↦ Or.inl (ty31CW_type n 7 a h), ?_⟩
  · have := o.runsOk Finset.sdiff_subset v hv
    show RunsOk31 _ _ (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (out v)
    rw [ht, clipRow74_cum_one]
    rw [ht] at this
    exact this
  · obtain ⟨hvp, hvb⟩ := Finset.mem_inter.mp hv
    exact o.2.2.2.1 v hvp fun h ↦ (Finset.mem_sdiff.mp h).2 hvb
  · unfold type33Cost type33Calls
    simp only [h0, ↓reduceIte]
    omega

end Tail0

#print axioms ty33Tail0_spec

section Cls

variable {n : ℕ}

@[expose] public def ty33ClsW (n a : ℕ) : Prop := a = 191 ∨ classify33Writes n (lay33Route n) a

public theorem ty33ClsW_facts (n a : ℕ) (h : ty33ClsW n a) :
    (type31Writes n a ∨ classify33Writes n (lay33Route n) a) ∧ type33Writes n a ∧
      (a < 256 ∨ (28 * seg n ≤ a ∧ a < 29 * seg n)) := by
  rcases h with h | h
  · have := ty31_glueW n a (Or.inr (Or.inr ⟨by omega, by omega⟩))
    exact ⟨Or.inl this, Or.inl this, by omega⟩
  · have := (ty33W_facts n a).2.2.2.1 h
    exact ⟨Or.inr h, this.1, by omega⟩

public theorem ty33Cls_spec {K0 : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {sr : ℕ} {q : Q5Run74 n}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (c178 : Holds m ctl74Piece p)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Cls m fun k m' ↦
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Keep33 ctx L raw u j m' ∧ FrameOn (ty33ClsW n) m m' ∧ k ≤ 94 * (L.piece p).card + 200 := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have canon2 := ty33_canonQ qok
  have cells2 := type74_cells K.static canon2
  have canon7 := ty33_canonC cfacts cbd
  have cells7 := type74_cells K.static canon7
  unfold ty33Cls
  refine MemSpec.bind (cv33Base_spec (bM := 3) (by norm_num) K.dir K.static.dirs.dir.1) ?_
  rintro k₁ m₁ ⟨h191, F₁, hk₁⟩
  rw [cv33BaseVal_route] at h191
  have W₁ : ∀ a, a = 191 → ty33ClsW n a := fun a h ↦ Or.inl h
  have st₁ := static33_frame K.static F₁ fun a h ↦ (ty33ClsW_facts n a (W₁ a h)).2.1
  have l2₁ := ty33_slotKeep F₁ l2 cells2 fun a h ↦ by omega
  have l7₁ := ty33_slotKeep F₁ l7 cells7 fun a h ↦ by omega
  have c178₁ := holds_frame F₁ c178 (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
  have hq := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  refine MemSpec.mono (classify33_spec ctx L j ((t : ℕ) + 1) p (ordC33 ctx u j (prevType31 t))
    (ordS33 ctx u j t) crow (fun v ↦ if v ∈ L.bd then [] else q.out v) (lay33Route n) m₁ st₁
    l7₁ cells7 l2₁ cells2 (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_) c178₁ h191
    (by omega) (by omega)) ?_
  · rw [Nat.add_sub_cancel]
    exact cfacts v hv
  · have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv).2
    simp only [hb, ↓reduceIte]
    exact ⟨(qok.rows v hv).1, (qok.rows v hv).2.1, BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv⟩
  · exact ⟨cbd v hv, by simp [(Finset.mem_inter.mp hv).2]⟩
  rintro k₂ m₂ ⟨words, l7₂, l2₂, st₂, c191₂, F₂, hk₂⟩
  have F : FrameOn (ty33ClsW n) m m₂ := (F₁.mono W₁).trans (F₂.mono fun a h ↦ Or.inr h)
  refine ⟨words, c191₂, l7₂, l2₂, keep33_low K F (fun a h ↦ (ty33ClsW_facts n a h).2.1)
    (fun a h ↦ by have := (ty33ClsW_facts n a h).2.2; omega), F, by omega⟩

end Cls

#print axioms ty33ClsW_facts
#print axioms ty33Cls_spec

section Conv4

variable {n : ℕ}

public theorem routeSet33_sdiff {ctx : Section74Context n} {L : StaticData74 n} {j t : ℕ}
    {p : Fin L.count} {c : RouteClass33} {v : Fin n} (h : v ∈ routeSet33 ctx L j t p c) :
    v ∈ L.piece p \ L.bd := by
  obtain ⟨h1, h2, -⟩ := (mem_routeSet33 ctx L j t p).mp h
  exact Finset.mem_sdiff.mpr ⟨h1, h2⟩

@[expose] public def Ty33Routes (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count)
    (oX oY oHA oHB : Fin n → List (ℕ × ℕ)) : Prop :=
  (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (oX v)) ∧
  (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (oY v)) ∧
  (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordH33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (oHA v)) ∧
  (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordH33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (oHB v)) ∧
  (∀ v ∈ L.piece p,
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .x → oX v = []) ∧
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .y → oY v = []) ∧
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → oHA v = [] ∧ oHB v = []))

public theorem ty33Conv4_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb sr : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (sH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Conv4 m fun k m' ↦ ∃ oX oY oHA oHB : Fin n → List (ℕ × ℕ),
      Ty33Routes ctx L u j t p oX oY oHA oHB ∧
      RowList74 m' (slotBase74 n 3) (L.pieceRows74 p oX) ∧
      RowList74 m' (slotBase74 n 4) (L.pieceRows74 p oY) ∧
      RowList74 m' (slotBase74 n 5) (L.pieceRows74 p oHA) ∧
      RowList74 m' (slotBase74 n 6) (L.pieceRows74 p oHB) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧
      SlotWords33 m' slot33StageSrc (ordH33 ctx u j t) ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧
      FrameOn (type31Writes n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordH33 ctx u j t) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordS33 ctx u j t) (ordH33 ctx u j t) +
        4 * cv33SetCost := by
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have canon2 := ty33_canonQ qok
  have cells2 := type74_cells K.static canon2
  have canon7 := ty33_canonC cfacts cbd
  have cells7 := type74_cells K.static canon7
  have lrA : ∀ (c : RouteClass33) (ord : Fin n ≃ Fin n), ord = ordC33 ctx u j (prevType31 t) →
      ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p c, LocalRuns ord (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v) := by
    rintro c ord rfl v hv
    rw [Nat.add_sub_cancel]
    exact (cfacts v (routeSet33_sdiff hv)).2.2
  have lrB : ∀ (c : RouteClass33), ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p c,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v)
        (if v ∈ L.bd then [] else q.out v) := by
    intro c v hv
    have hv' := routeSet33_sdiff hv
    have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv'
  have WT : ∀ (d : Fin 10) a, ty31CW n d a → type33Writes n a :=
    fun d a h ↦ Or.inl (ty31CW_type n d a h)
  have WS : ∀ (d : Fin 10) a, ty31CW n d a → type31Writes n a ∨
      classify33Writes n (lay33Route n) a := fun d a h ↦ Or.inl (ty31CW_type n d a h)
  unfold ty33Conv4

  refine MemSpec.bind (cv33T4_spec hcg K hp ht words l7 cells7 canon7
    (lrA .x _ rfl) c178 c182) ?_
  rintro k₁ m₁ ⟨oX, oXo, K₁, words₁, -, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ (WT 3) K₁
  obtain ⟨-, -, c178₁, c182₁, -⟩ := id base₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ (WS 3)
  have sH₁ := slotWords33_staged_keep sH (Or.inl rfl) F₁ (WS 3)
  have l2₁ := rowList_frame F₁ l2 (ty31CW_off (by decide) cells2)
  have l7₁ := rowList_frame F₁ l7 (ty31CW_off (by decide) cells7)
  have cellsX := type74_cells K.static oXo.2.1

  refine MemSpec.bind (cv33T5_spec hcg K₁ hp sS₁ words₁ l2₁ cells2 canon2 (lrB .y) c178₁
    c182₁) ?_
  rintro k₂ m₂ ⟨oY, oYo, K₂, words₂, -, F₂, hk₂⟩
  have base₂ := base₁.frame hSb F₂ (WT 4) K₂
  obtain ⟨-, -, c178₂, c182₂, -⟩ := id base₂
  have sS₂ := slotWords33_staged_keep sS₁ (Or.inr rfl) F₂ (WS 4)
  have sH₂ := slotWords33_staged_keep sH₁ (Or.inl rfl) F₂ (WS 4)
  have l2₂ := rowList_frame F₂ l2₁ (ty31CW_off (by decide) cells2)
  have l7₂ := rowList_frame F₂ l7₁ (ty31CW_off (by decide) cells7)
  have lX₂ := rowList_frame F₂ oXo.1 (ty31CW_off (by decide) cellsX)
  have cellsY := type74_cells K.static oYo.2.1

  refine MemSpec.bind (cv33T6_spec hcg K₂ hp ht sH₂ words₂ l7₂ cells7 canon7
    (lrA .h _ rfl) c178₂ c182₂) ?_
  rintro k₃ m₃ ⟨oHA, oAo, K₃, words₃, -, F₃, hk₃⟩
  have base₃ := base₂.frame hSb F₃ (WT 5) K₃
  obtain ⟨-, -, c178₃, c182₃, -⟩ := id base₃
  have sS₃ := slotWords33_staged_keep sS₂ (Or.inr rfl) F₃ (WS 5)
  have sH₃ := slotWords33_staged_keep sH₂ (Or.inl rfl) F₃ (WS 5)
  have l2₃ := rowList_frame F₃ l2₂ (ty31CW_off (by decide) cells2)
  have lX₃ := rowList_frame F₃ lX₂ (ty31CW_off (by decide) cellsX)
  have lY₃ := rowList_frame F₃ oYo.1 (ty31CW_off (by decide) cellsY)
  have cellsA := type74_cells K.static oAo.2.1

  refine MemSpec.mono (cv33T7_spec hcg K₃ hp sS₃ sH₃ words₃ l2₃ cells2 canon2 (lrB .h)
    c178₃ c182₃) ?_
  rintro k₄ m₄ ⟨oHB, oBo, K₄, words₄, c191₄, F₄, hk₄⟩
  have base₄ := base₃.frame hSb F₄ (WT 6) K₄
  have sH₄ := slotWords33_staged_keep sH₃ (Or.inl rfl) F₄ (WS 6)
  have routes : Ty33Routes ctx L u j t p oX oY oHA oHB :=
    ⟨oXo.runsOk (routeSet33_sub ctx L j _ p _), oYo.runsOk (routeSet33_sub ctx L j _ p _),
      oAo.runsOk (routeSet33_sub ctx L j _ p _), oBo.runsOk (routeSet33_sub ctx L j _ p _),
      fun v hv ↦ ⟨oXo.2.2.2.1 v hv, oYo.2.2.2.1 v hv,
        fun h ↦ ⟨oAo.2.2.2.1 v hv h, oBo.2.2.2.1 v hv h⟩⟩⟩
  refine ⟨oX, oY, oHA, oHB, routes,
    rowList_frame F₄ lX₃ (ty31CW_off (by decide) cellsX),
    rowList_frame F₄ lY₃ (ty31CW_off (by decide) cellsY),
    rowList_frame F₄ oAo.1 (ty31CW_off (by decide) cellsA), oBo.1, base₄, sH₄, words₄, c191₄,
    oBo.2.2.2.2.2.1, (((F₁.mono fun a h ↦ ty31CW_type n 3 a h).trans
      (F₂.mono fun a h ↦ ty31CW_type n 4 a h)).trans
      (F₃.mono fun a h ↦ ty31CW_type n 5 a h)).trans (F₄.mono fun a h ↦ ty31CW_type n 6 a h),
    by omega⟩

end Conv4

#print axioms routeSet33_sdiff
#print axioms ty33Conv4_spec

section Fin

variable {n : ℕ}

public theorem ty33_canonSel {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {I : Finset (Fin n)} {ord : Fin n ≃ Fin n} {f : Fin n → Set (Fin n)}
    {row : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ I, RunsOk31 ord (pieceGround74 ctx L p) (f v) (row v))
    (off : ∀ v ∈ L.piece p, v ∉ I → row v = []) :
    ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧
      ∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card := by
  intro v hv
  by_cases hI : v ∈ I
  · exact ⟨(h v hI).1, (h v hI).2.1⟩
  · rw [off v hv hI]
    exact ⟨by simp [CanonicalRuns], by simp⟩

public theorem ty33Fin_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {oX oY oHA oHB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (sH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (c191 : Holds m ctl33SelBase (lay33Route n))
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (routes : Ty33Routes ctx L u j t p oX oY oHA oHB)
    (lX : RowList74 m (slotBase74 n 3) (L.pieceRows74 p oX))
    (lY : RowList74 m (slotBase74 n 4) (L.pieceRows74 p oY))
    (lA : RowList74 m (slotBase74 n 5) (L.pieceRows74 p oHA))
    (lB : RowList74 m (slotBase74 n 6) (L.pieceRows74 p oHB)) :
    MemSpec ty33Fin m fun k m' ↦ ∃ (uc : Fin n → ℕ) (uu oHU : Fin n → List (ℕ × ℕ)),
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oHA v).length + (oHB v).length + 1)) ∧
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordH33 ctx u j t)
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v)) ∧
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordC33 ctx u j t)
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (oHU v)) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → oHU v = []) ∧
      RowList74 m' (slotBase74 n 7)
        (L.pieceRows74 p (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU)) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)
        (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v = []) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧ FrameOn (type33Writes n) m m' ∧
      k ≤ ∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1) +
        (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordH33 ctx u j t) (ordC33 ctx u j t) +
          cv33SetCost) +
        (100 * ∑ v ∈ L.piece p \ L.bd, (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v).length +
          406 * (L.piece p).card + 150) := by
  obtain ⟨fX, fY, fA, fB, offs⟩ := routes
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have hq := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have b1 : segBase n 28 ≤ lay33Route n := by omega
  have b2 : lay33Route n + n ≤ segBase n 29 := by omega
  have cellsX := type74_cells K.static (ty33_canonSel fX fun v hv h ↦ (offs v hv).1 h)
  have cellsY := type74_cells K.static (ty33_canonSel fY fun v hv h ↦ (offs v hv).2.1 h)
  have hA : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oHA v) ∧
      (∀ x ∈ oHA v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (ordH33 ctx u j t) (pieceGround74 ctx L p)
        (if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
          clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅) (oHA v) := by
    intro v hv
    by_cases hh : v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h
    · simp only [hh, ↓reduceIte]
      exact fA v hh
    · simp only [hh, ↓reduceIte]
      rw [((offs v (Finset.mem_sdiff.mp hv).1).2.2 hh).1]
      exact runsOk33_empty _ _
  have hB : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oHB v) ∧
      (∀ x ∈ oHB v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (ordH33 ctx u j t) (pieceGround74 ctx L p)
        (if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
          clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) (oHB v) := by
    intro v hv
    by_cases hh : v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h
    · simp only [hh, ↓reduceIte]
      exact fB v hh
    · simp only [hh, ↓reduceIte]
      rw [((offs v (Finset.mem_sdiff.mp hv).1).2.2 hh).2]
      exact runsOk33_empty _ _
  unfold ty33Fin

  refine MemSpec.bind (step11Union74_spec ctx L p (ordH33 ctx u j t) oHA oHB
    (fun v ↦ if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
      clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅)
    (fun v ↦ if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
      clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) m hp K.static lA lB hA hB c178
    c175) ?_
  rintro k₁ m₁ ⟨uc, uu, hu, hbd, ulist, st₁, F₁, hk₁⟩
  have F₁' : FrameOn (ty33S11W n) m m₁ := F₁
  have W₁ : ∀ a, ty33S11W n a → type31Writes n a := fun a h ↦ ((ty33W_facts n a).2.1 h).1
  have K₁ := keep33_low K F₁' (fun a h ↦ Or.inl (W₁ a h))
    (fun a h ↦ by have := ((ty33W_facts n a).2.1 h).2; omega)
  have base₁ := base.frame hSb F₁' (fun a h ↦ Or.inl (W₁ a h)) K₁
  obtain ⟨-, -, c178₁, c182₁, -⟩ := id base₁
  have sH₁ := slotWords33_staged_keep sH (Or.inl rfl) F₁' fun a h ↦ Or.inl (W₁ a h)
  have words₁ := routeWords33_type31 words b1 b2 (F₁'.mono W₁)
  have c191₁ := holds_frame F₁' c191 (by unfold ctl33SelBase; omega)
    (by unfold ty33S11W ctl33SelBase; omega)
  have lX₁ := ty33_slotKeep F₁' lX cellsX fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have lY₁ := ty33_slotKeep F₁' lY cellsY fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have oU : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordH33 ctx u j t)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v) := by
    intro v hv
    obtain ⟨-, c1, c2, c3⟩ := hu v (routeSet33_sdiff hv)
    refine ⟨c1, c2, ?_⟩
    simp only [hv, ↓reduceIte] at c3
    rw [route33_union_clip_eq ctx L j ((t : ℕ) + 1) p v]
    exact c3
  have canonU : ∀ v ∈ L.piece p, CanonicalRuns (uu v) ∧
      ∀ x ∈ uu v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [hbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · obtain ⟨-, c1, c2, -⟩ := hu v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c1, c2⟩
  have cellsU := type74_cells st₁ canonU

  refine MemSpec.bind (cv33T9_spec hcg K₁ hp sH₁ words₁ ulist cellsU canonU
    (fun v hv ↦ (oU v hv).2.2) c178₁ c182₁) ?_
  rintro k₂ m₂ ⟨oHU, o9, K₂, words₂, c191₂, F₂, hk₂⟩
  have base₂ := base₁.frame hSb F₂ (fun a h ↦ Or.inl (ty31CW_type n 8 a h)) K₂
  obtain ⟨-, -, c178₂, -, -⟩ := id base₂
  have lX₂ := rowList_frame F₂ lX₁ (ty31CW_off (by decide) cellsX)
  have lY₂ := rowList_frame F₂ lY₁ (ty31CW_off (by decide) cellsY)

  refine MemSpec.mono (stitch33_spec ctx L j ((t : ℕ) + 1) p o9.2.2.2.2.2.2.1
    (ord := ordC33 ctx u j t) fX fY (o9.runsOk (routeSet33_sub ctx L j _ p _))
    (fun v hv h ↦ (offs v hv).1 h) (fun v hv h ↦ (offs v hv).2.1 h) lX₂ lY₂ o9.1 words₂
    o9.2.2.2.2.2.1 c178₂ c191₂ b1 b2) ?_
  rintro k₃ m₃ ⟨rows, okI, okB, st₃, F₃, hk₃⟩
  have W₃ : ∀ a, stitch33Writes n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).2.2.1 h).1
  have K₃ := keep33_low K₂ F₃ W₃ fun a h ↦ by have := ((ty33W_facts n a).2.2.1 h).2; omega
  refine ⟨uc, uu, oHU, fun v hv ↦ (hu v hv).1, oU, o9.runsOk (routeSet33_sub ctx L j _ p _),
    o9.2.2.2.1, rows, okI, okB, base₂.frame hSb F₃ W₃ K₃,
    (((F₁'.mono fun a h ↦ Or.inl (W₁ a h)).trans
      (F₂.mono fun a h ↦ Or.inl (ty31CW_type n 8 a h))).trans (F₃.mono W₃)), by omega⟩

end Fin

#print axioms ty33_canonSel
#print axioms ty33Fin_spec

section Rest

variable {n : ℕ}

public theorem ty33Rest_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    (hcU : K0.cU = 1000) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Rest m (Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m (1500 * n + 2350)) := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, sH⟩ := pre
  obtain ⟨K, -, c178, -, -⟩ := id base
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have h100 : 100 ≤ cg := by unfold c31Const at hcg; omega
  unfold ty33Rest

  refine MemSpec.bind (ty33Cls_spec K c178 qok l2 l7 cfacts cbd) ?_
  rintro k₁ m₁ ⟨words₁, c191₁, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ (fun a h ↦ (ty33ClsW_facts n a h).2.1) K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have sH₁ := slotWords33_staged_keep (sH ht) (Or.inl rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1

  refine MemSpec.bind (ty33Conv4_spec hcg ht hp hSb base₁ sS₁ sH₁ words₁ qok l2₁ l7₁ cfacts
    cbd) ?_
  rintro k₂ m₂ ⟨oX, oY, oHA, oHB, routes, lX, lY, lA, lB, base₂, sH₂, words₂, c191₂, c175₂, F₂,
    hk₂⟩

  refine MemSpec.mono (ty33Fin_spec hcg hp hSb base₂ sH₂ words₂ c191₂ c175₂ routes lX lY lA lB) ?_
  rintro k₃ m₃ ⟨uc, uu, oHU, hun, oU, fHU, offHU, rows, okI, okB, base₃, F₃, hk₃⟩
  obtain ⟨fX, fY, fA, fB, offs⟩ := routes
  refine ⟨⟨o3, q, oX, oY, oHA, oHB, uc, uu, oHU, stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU⟩,
    rfl, rfl, ⟨ho3, ho3off, qok, fun _ ↦ fX, fun _ ↦ fY, fun _ ↦ fA, fun _ ↦ fB,
      fun _ v hv ↦ ⟨(offs v hv).1, (offs v hv).2.1,
        fun h ↦ ⟨((offs v hv).2.2 h).1, ((offs v hv).2.2 h).2, offHU v hv h⟩⟩,
      fun _ v hv ↦ by rw [hcU]; exact hun v hv, fun _ ↦ oU, fun _ ↦ fHU, okI, okB⟩,
    rows, base₃, ((F₁.mono fun a h ↦ (ty33ClsW_facts n a h).2.1).trans
      (F₂.mono fun a h ↦ Or.inl h)).trans F₃, ?_⟩
  have hs := Nat.mul_le_mul_right
    (∑ v ∈ L.piece p \ L.bd, (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v).length) h100
  have e : cv33SetCost = 200 := rfl
  unfold type33Cost type33Calls
  simp only [ht, ↓reduceIte]
  omega

end Rest

#print axioms ty33Rest_spec

section Main

variable {n : ℕ}

public theorem ty33Pre_cell151 {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m m' : Mem (wordWidth 96 n)}
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn (fun a ↦ a = 151) m m') : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m' := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, sH⟩ := pre
  have S := ty33_slots n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have W : ∀ a, a = 151 → type33Writes n a := fun a h ↦ Or.inl (ty31_glueW n a (Or.inr (Or.inl h)))
  have WS : ∀ a, a = 151 → type31Writes n a ∨ classify33Writes n (lay33Route n) a :=
    fun a h ↦ Or.inl (ty31_glueW n a (Or.inr (Or.inl h)))
  have K' := keep33_low base.1 f W fun a h ↦ by omega
  exact ⟨ho3, ho3off, qok, ty33_slotKeep f l2 (type74_cells base.1.static (ty33_canonQ qok))
      fun a h ↦ by omega, base.frame hSb f W K',
    slotWords33_staged_keep sS (Or.inr rfl) f WS,
    fun h ↦ slotWords33_staged_keep (sH h) (Or.inl rfl) f WS⟩

public theorem ty33Post_lift {cg : ℕ} {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m m₀ m' : Mem (wordWidth 96 n)}
    {c c' d k : ℕ} (h : Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m₀ c k m')
    (f : FrameOn (fun a ↦ a = 151) m m₀) (hc : c + d ≤ c') :
    Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m c' (k + d) m' := by
  obtain ⟨r, e1, e2, ok, l7, base, fr, hk⟩ := h
  exact ⟨r, e1, e2, ok, l7, base,
    (f.mono fun a h ↦ Or.inl (ty31_glueW n a (Or.inr (Or.inl h)))).trans fr, by omega⟩

public theorem ty33Tail_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    (hcU : K0.cU = 1000) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Tail m (Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m (1500 * n + 2400)) := by
  obtain ⟨-, -, -, -, ⟨K, -, -, c182, -⟩, -, -⟩ := id pre
  have hbig := word_big n
  have low := low_le_seg n
  have S := ty33_slots n
  have σ36 := K.static.sigma_eq
  have tlt := t.isLt
  unfold ty33Tail
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1)
    (a := (t : ℕ) + 1) c182) ?_
  rintro k₀ m₀ ⟨hk₀, hm₀⟩
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) =
      some (.word (BitVec.ofNat _ ((t : ℕ) + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  have pre₀ := ty33Pre_cell151 pre hSb f₀
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
  · refine MemSpec.iteCell_zero (by rw [h151, h0]; rfl) ?_
    refine MemSpec.mono (ty33Tail0_spec hcg h0 hp hSb pre₀) ?_
    intro k m' h
    have := ty33Post_lift (d := 10) (c' := 1500 * n + 2400) h f₀ (by unfold cv33SetCost; omega)
    rw [show k₀ + (k + 4) = k + 10 by omega]
    exact this
  · refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have canonC := ty33_canonC cfacts cbd
    have clist₀ := ty33_slotKeep f₀ clist (type74_cells K.static canonC) fun a h ↦ by omega
    refine MemSpec.mono (ty33Rest_spec hcg hcU hpos hp hSb pre₀ clist₀ cfacts cbd) ?_
    intro k m' h
    have := ty33Post_lift (d := 9) (c' := 1500 * n + 2400) h f₀ (by omega)
    rw [show k₀ + (k + 3) = k + 9 by omega]
    exact this

public theorem round33Type_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) :
    Round33TypeSpec round33Type (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  unfold Round33TypeSpec
  intro n ctx L raw u j t p Sb prow crow m npos hp K bLo bHi plist pfacts hcrow c178 c182 c181
  have hSb := ty33_hSb bLo bHi
  have base : Ty33Base ctx L raw u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have S := ty33_slots n
  unfold round33Type
  refine MemSpec.bind (ty33Front_spec hcg rep Cpos C1pos lin T npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, hk₁⟩
  have hcrow₁ : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [] := by
    intro h
    obtain ⟨clist, cfacts, cbd⟩ := hcrow h
    have cells := type74_cells K.static (ty33_canonC cfacts cbd)
    exact ⟨clist.of_same (s₁.mono (by omega) (by omega)), cfacts, cbd⟩
  refine MemSpec.mono (ty33Tail_spec (crow := crow) hcg rfl hp hSb pre hcrow₁) ?_
  rintro k₂ m₂ ⟨r, -, -, rok, l7, ⟨K₂, plist₂, -, -, -⟩, F₂, hk₂⟩
  refine ⟨r, rok, l7, plist₂, K₂, F₁.trans F₂, ?_⟩
  have hc : 3000 * (n + 1) ≤ cg * (n + 1) :=
    Nat.mul_le_mul_right _ (by unfold c31Const at hcg; omega)
  have e1 : stage33Cost n = 72 * n + 200 := rfl
  have e2 : cv33SetCost = 200 := rfl
  have e3 : q5TypedGlue74 = 200 := rfl
  omega

public theorem round33Type_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ (T : ℕ → ℕ) (cg : ℕ), c31Const 450 300 ≤ cg →
      Round33TypeSpec round33Type (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T cg hcg ↦ round33Type_spec hcg rep Cpos.le C1pos lin T⟩

end Main

#print axioms ty33Pre_cell151
#print axioms ty33Post_lift
#print axioms ty33Tail_spec
#print axioms round33Type_spec
#print axioms round33Type_constants

end BeyondImp033Type
