module

public import BeyondImp033Q5Audit
public import BeyondImp035RoundSpecAudit

namespace BeyondImp035Q5

open scoped BigOperators
open BaselineAudit ImproveAudit UDG.Ram BeyondImp033Q5 BeyondImp035Partition
  BeyondImp035RoundSpec

section spec

@[expose] public def RestrictedQ5Spec35 (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → i < ctx.σ → p ∈ selected35 ctx L → Static74 m ctx L →
    RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS) →
    (∀ v ∈ L.piece p, ctx.kind v + 1 = i + 1 →
      RunsOk31 ord (pieceGround74 ctx L p) (prev p v) (rowS v)) →
    (∀ v ∈ L.piece p, ctx.kind v + 1 ≠ i + 1 → rowS v = []) →
    PieceScratch74 ctx L p ord m →
    Holds m ctl74Piece p → Holds m ctl74Item (i + 1) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (Kof n) ctx L prev ord (i + 1) p
        (∑ v ∈ typedMembers33 ctx L (i + 1) p, (rowS v).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + cg

public theorem restrictedQ5Spec35_of_grow74 {prog : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (h : Grow74Step5TypedSel35PSpec prog Kof cg) : RestrictedQ5Spec35 prog Kof cg := by
  intro n ctx L i p ord prev rowS m npos hi hp st src typed other scratch c178 c182 c175
  have canon : ∀ v ∈ L.piece p, CanonicalRuns (rowS v) ∧
      ∀ x ∈ rowS v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hk : ctx.kind v + 1 = i + 1
    · exact ⟨(typed v hv hk).1, (typed v hv hk).2.1⟩
    · rw [other v hv hk]
      exact ⟨(runsOk33_empty ord (pieceGround74 ctx L p)).1,
        (runsOk33_empty ord (pieceGround74 ctx L p)).2.1⟩
  have stored : ∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p)
      ((fun p' ↦ maskPrev33 ctx.kind (i + 1) (prev p')) p v) (rowS v) := by
    intro v hv
    by_cases hk : ctx.kind v + 1 = i + 1
    · simp only [maskPrev33, ite_eq_left hk]
      exact (typed v hv hk).2.2
    · simp only [maskPrev33, ite_eq_right hk]
      rw [other v hv hk]
      exact (runsOk33_empty ord (pieceGround74 ctx L p)).2.2
  have hsum : ∑ v ∈ L.piece p, (rowS v).length =
      ∑ v ∈ typedMembers33 ctx L (i + 1) p, (rowS v).length := by
    unfold typedMembers33
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    split_ifs with hk
    · rfl
    · rw [other v hv hk]
      rfl
  refine (h ctx L i p ord (fun p' ↦ maskPrev33 ctx.kind (i + 1) (prev p')) rowS m npos hi hp st
    src canon stored scratch c178 c182 c175).mono ?_
  rintro k m' ⟨q, hq, rows, st', frame, cost⟩
  refine ⟨q, ⟨?_, hq.targets_le, ?_⟩, rows, st', frame, cost⟩
  · rw [← hsum]
    exact hq.cost_le
  · intro s hs
    obtain ⟨c1, c2, c3⟩ := hq.rows s hs
    refine ⟨c1, c2, ?_⟩
    rw [← q5TypedRow74_maskPrev33 ctx L prev (i + 1) p s]
    exact c3

public theorem restrictedQ5Spec35_q5TypedPiece74 {C C1 ε : ℝ} (rep : Q3ContractC C ε)
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) :
    RestrictedQ5Spec35 q5TypedPiece74 (fun n ↦ queryConsts74 T C C1 ε n cU) q5TypedGlue74 :=
  restrictedQ5Spec35_of_grow74 (grow74Step5TypedSel35P_spec rep Cpos C1pos lin T cU)

public theorem restrictedQ5Spec35_old {prog : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (h : RestrictedQ5Spec35 prog Kof cg) : RestrictedQ5Spec33 prog Kof cg := by
  intro n ctx L i p ord prev rowS m npos hi hp
  exact h ctx L i p ord prev rowS m npos hi (largePieces74_subset_selected35 ctx L hp)

end spec

end BeyondImp035Q5

#print axioms BeyondImp035Q5.restrictedQ5Spec35_of_grow74
#print axioms BeyondImp035Q5.restrictedQ5Spec35_q5TypedPiece74
#print axioms BeyondImp035Q5.restrictedQ5Spec35_old
