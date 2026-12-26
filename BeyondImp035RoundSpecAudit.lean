module

public import Round74SpecAudit
public import BeyondImp035PartitionAudit
public import BeyondImp035Step5Audit

namespace BeyondImp035RoundSpec

open scoped BigOperators
open BaselineAudit UDG.Ram BeyondImp035Partition

section state
variable {n : ℕ}

@[expose] public def BankRows35 (ctx : Section74Context n) (L : StaticData74 n)
    (m : Mem (wordWidth 96 n)) (bank : Region74) (ord : Fin n ≃ Fin n)
    (rows : Fin L.count → Fin n → Set (Fin n)) : Prop :=
  ∀ p ∈ selected35 ctx L, ∃ (o : ℕ) (row : Fin n → List (ℕ × ℕ)),
    Holds m (regionBase n bank + (p : ℕ)) o ∧ bankTable74 n ≤ o ∧
    o + rowListCells (L.pieceRows74 p row) ≤ seg n ∧
    RowList74 m (regionBase n bank + o) (L.pieceRows74 p row) ∧
    ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧
      (∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (rows p v) (row v)

public theorem bankRows35_mono_old {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {bank : Region74} {ord : Fin n ≃ Fin n}
    {rows : Fin L.count → Fin n → Set (Fin n)} (h : BankRows35 ctx L m bank ord rows) :
    BankRows74 ctx L m bank ord rows :=
  fun p hp ↦ h p (largePieces74_subset_selected35 ctx L hp)

@[expose] public noncomputable def roundReadout35 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  (selected35 ctx L).sup (pieceReadout74 ctx L j)

@[expose] public noncomputable def answerAfter35 (ctx : Section74Context n) (L : StaticData74 n)
    (ans0 : ℕ) : ℕ → ℕ
  | 0 => ans0
  | J + 1 => max (answerAfter35 ctx L ans0 J) (roundReadout35 ctx L J)

end state

section sel
variable {n : ℕ}

public theorem selected35_eq (ctx : Section74Context n) (L : StaticData74 n) :
    BeyondImp035Step5.selected35 ctx L = selected35 ctx L := by
  ext p
  rw [BeyondImp035Step5.mem_selected35, mem_selected35_iff]
  rfl

end sel

@[expose] public def Grow74Step5TypedSel35PSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → i < ctx.σ → p ∈ selected35 ctx L → Static74 m ctx L →
    RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowS v) ∧
      ∀ x ∈ rowS v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p) (prev p v) (rowS v)) →
    PieceScratch74 ctx L p ord m →
    Holds m ctl74Piece p → Holds m ctl74Item (i + 1) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (Kof n) ctx L prev ord (i + 1) p (∑ v ∈ L.piece p, (rowS v).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + cg

public theorem grow74Step5TypedSel35PSpec_iff {prog : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ} :
    Grow74Step5TypedSel35PSpec prog Kof cg ↔
      BeyondImp035Step5.Grow74Step5TypedSel35Spec prog Kof cg := by
  unfold Grow74Step5TypedSel35PSpec BeyondImp035Step5.Grow74Step5TypedSel35Spec
  simp only [selected35_eq]

public theorem grow74Step5TypedSel35P_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) :
    Grow74Step5TypedSel35PSpec q5TypedPiece74 (fun n ↦ queryConsts74 T C C1 ε n cU)
      q5TypedGlue74 :=
  grow74Step5TypedSel35PSpec_iff.mpr
    (BeyondImp035Step5.grow74Step5TypedSel35_spec rep Cpos C1pos lin T cU)

@[expose] public def Grow74Step11UnionSel35Spec (prog : Stmt) (cU cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (a b : Fin n → List (ℕ × ℕ)) (X Y : Fin n → Set (Fin n))
    (m : Mem (wordWidth 96 n)),
    p ∈ selected35 ctx L → Static74 m ctx L →
    RowList74 m (slotBase74 n 5) (L.pieceRows74 p a) →
    RowList74 m (slotBase74 n 6) (L.pieceRows74 p b) →
    (∀ v ∈ L.piece p \ L.bd, CanonicalRuns (a v) ∧
      (∀ x ∈ a v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (X v) (a v)) →
    (∀ v ∈ L.piece p \ L.bd, CanonicalRuns (b v) ∧
      (∀ x ∈ b v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (Y v) (b v)) →
    Holds m ctl74Piece p → Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ (unionCost : Fin n → ℕ) (u : Fin n → List (ℕ × ℕ)),
      (∀ v ∈ L.piece p \ L.bd, unionCost v ≤ cU * ((a v).length + (b v).length + 1) ∧
        CanonicalRuns (u v) ∧ (∀ x ∈ u v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
        LocalRuns ord (pieceGround74 ctx L p) (X v ∪ Y v) (u v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, u v = []) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p u) ∧ Static74 m' ctx L ∧
      FrameOn (fun x ↦ x < 176 ∨ (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
        (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) m m' ∧
      k ≤ ∑ v ∈ L.piece p \ L.bd, unionCost v + cg * ((L.piece p).card + 1)

end BeyondImp035RoundSpec

#print axioms BeyondImp035RoundSpec.bankRows35_mono_old
#print axioms BeyondImp035RoundSpec.selected35_eq
#print axioms BeyondImp035RoundSpec.grow74Step5TypedSel35PSpec_iff
#print axioms BeyondImp035RoundSpec.grow74Step5TypedSel35P_spec
