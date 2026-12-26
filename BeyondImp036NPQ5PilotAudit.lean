module

public import BeyondImp033PieceAudit
public import BeyondImp036PieceAudit
public import BeyondImp033NPSafeAudit
public import BeyondImp036NPIsolationAudit

set_option autoImplicit false

namespace BeyondImp036NPQ5Pilot

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035Piece BeyondImp035DriverRd
  BeyondImp036Param BeyondImp036Piece

variable {n : ℕ}

public theorem q5Entry_of_restricted {point : UDG.Spec.Input n}
    {L : StaticData74 n} {i : ℕ} {p : Fin L.count} {ord : Fin n ≃ Fin n}
    {prev : Fin L.count → Fin n → Set (Fin n)} {rowS : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hi : i < (main36Ctx point L).σ)
    (hp : p ∈ selected35 (main36Ctx point L) L) (st : Static74 m (main36Ctx point L) L)
    (src : RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS))
    (typed : ∀ x ∈ L.piece p, (main36Ctx point L).kind x + 1 = i + 1 →
      RunsOk31 ord (pieceGround74 (main36Ctx point L) L p) (prev p x) (rowS x))
    (other : ∀ x ∈ L.piece p, (main36Ctx point L).kind x + 1 ≠ i + 1 → rowS x = [])
    (scratch : PieceScratch74 (main36Ctx point L) L p ord m)
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item (i + 1))
    (c175 : Holds m convRCell74 (pieceGround74 (main36Ctx point L) L p).card) :
    Q5Entry36 point m := by
  have e := runsOk33_empty ord (pieceGround74 (main36Ctx point L) L p)
  refine ⟨L, i, p, ord, fun p' ↦ maskPrev33 (main36Ctx point L).kind (i + 1) (prev p'), rowS,
    q5EntryAt36_of_hyps i p ord _ rowS npos hi hp st src (fun x hx ↦ ?_) (fun x hx ↦ ?_) scratch
    c178 c182 c175⟩
  · by_cases hk : (main36Ctx point L).kind x + 1 = i + 1
    · exact ⟨(typed x hx hk).1, (typed x hx hk).2.1⟩
    · rw [other x hx hk]
      exact ⟨e.1, e.2.1⟩
  · by_cases hk : (main36Ctx point L).kind x + 1 = i + 1
    · simp only [maskPrev33, ite_eq_left hk]
      exact (typed x hx hk).2.2
    · simp only [maskPrev33, ite_eq_right hk]
      rw [other x hx hk]
      exact e.2.2

public theorem ty33Front_safe {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (_rep : Q3ContractC C ε) (_Cpos : 0 ≤ C) (_C1pos : 0 < C1) (_lin : CacheLinear C1 ε)
    (_T : ℕ → ℕ) {point : UDG.Spec.Input n} {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {u : Draws33 (main36Ctx point L)} {j : Fin (main36Ctx point L).rounds}
    {t : Fin (main36Ctx point L).σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (main36Ctx point L) L)
    (base : Ty33Base (main36Ctx point L) L raw u j t p Sb prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main36Ctx point L) u j)
      (pieceGround74 (main36Ctx point L) L p)
      (clipRow74 (main36Ctx point L) L j p .previousFull v) (prow v)) :
    SafeAtG (BaselineEntry36 point) ty33Front m := by
  have hSb := ty33_hSb bLo bHi
  obtain ⟨K, -, -, c182, -⟩ := id base
  unfold ty33Front

  refine SafeAtG.bind (stage33_keep33 K c182) (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro k₁ m₁ ⟨sS₁, -, K₁, -, F₁, -⟩
  have W₁ : ∀ a, stage33Writes n a → type33Writes n a := fun a h ↦ (ty33W_facts n a).2.2.2.2 h |>.1
  have base₁ := base.frame hSb F₁ W₁ K₁
  obtain ⟨-, plist₁, c178₁, c182₁, c181₁⟩ := id base₁

  have h1 := cv35T1_spec hcg K₁ hp sS₁ (by unfold bankTable74 at bLo; omega) bHi plist₁ pfacts
    c178₁ c182₁ c181₁
  refine SafeAtG.bind h1 (SafeAtG.of_realFree_memSpec rfl h1) ?_
  rintro k₂ m₂ ⟨o3, ⟨l1, cn1, lr1, off1, scr1, r1, st1, -⟩, K₂, F₂, -⟩
  have W₂ : ∀ a, ty31CW n 1 a → type33Writes n a := fun a h ↦ Or.inl (ty31CW_type n 1 a h)
  obtain ⟨-, -, c178₂, c182₂, -⟩ := id (base₁.frame hSb F₂ W₂ K₂)

  refine SafeAtG.unit fun σ hσ ↦ .q5 ?_
  rw [hσ]
  refine q5Entry_of_restricted (prev := fun p' v ↦
      clipRow74 (main36Ctx point L) L j p' .previousFull v)
    npos t.isLt hp st1 l1 (fun v hv hk ↦ ?_) (fun v hv hk ↦ ?_) scr1 c178₂ c182₂ r1
  · have hm : v ∈ typedMembers33 (main36Ctx point L) L ((t : ℕ) + 1) p := by
      unfold typedMembers33; exact Finset.mem_filter.mpr ⟨hv, hk⟩
    exact ⟨(cn1 v hv).1, (cn1 v hv).2, lr1 v hm⟩
  · refine off1 v hv fun hm ↦ hk ?_
    unfold typedMembers33 at hm
    exact (Finset.mem_filter.mp hm).2

public theorem ty36Front_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (cur : Cur36 Ready ctx L raw padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃) :
    MemSpec ty33Front m fun _ m' ↦ ∃ (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n),
      Ty33Pre (queryConsts74 Tq C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m' ∧
      (0 < (t : ℕ) → RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crow) ∧
        (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
        ∀ v ∈ L.piece p ∩ L.bd, crow v = []) ∧
      Cur36 Ready ctx L raw padS u j m' ∧ Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      FrameOn (type33Writes n) m m' := by
  have K := cur.keep
  have base : Ty33Base ctx L raw u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  refine MemSpec.mono (ty35Front_spec hcg rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, -⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  refine ⟨o3, q, pre, fun h ↦ ?_, cur36_type33_frame hbfs cur F₁ K₁.static K₁.posClean,
    cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc,
    cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183, F₁⟩
  obtain ⟨clist, cfacts, cbd⟩ := hcrow h
  have cells := type74_cells K.static (ty33_canonC cfacts cbd)
  exact ⟨clist.of_same (s₁.mono (by omega) (by omega)), cfacts, cbd⟩

@[expose] public def Ty36TailSafe
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (tail : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : UDG.Spec.Input n) (L : StaticData74 n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (main36Ctx point L)) (j : Fin (main36Ctx point L).rounds)
    (t : Fin (main36Ctx point L).σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow o3 crow : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 (main36Ctx point L) L → p ∈ Ps j →
    (main36Ctx point L).Δ ^ 2 ≤ n → depth33 (main36Ctx point L) j < 2 ^ wordWidth 96 n →
    (∀ g, padD j g u = []) →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    Ty33Pre (Kof n) (main36Ctx point L) L raw u j t p Sb prow o3 q m →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (main36Ctx point L) u j (prevType31 t))
          (pieceGround74 (main36Ctx point L) L p)
          (clipRow74 (main36Ctx point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Cur36 Ready (main36Ctx point L) L raw padS u j m →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    SafeAtG (BaselineEntry36 point) tail m

@[expose] public def Round36TypeSafe
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : UDG.Spec.Input n) (L : StaticData74 n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (main36Ctx point L)) (j : Fin (main36Ctx point L).rounds)
    (t : Fin (main36Ctx point L).σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 (main36Ctx point L) L → p ∈ Ps j →
    (main36Ctx point L).Δ ^ 2 ≤ n → depth33 (main36Ctx point L) j < 2 ^ wordWidth 96 n →
    (∀ g, padD j g u = []) →
    Cur36 Ready (main36Ctx point L) L raw padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main36Ctx point L) u j)
      (pieceGround74 (main36Ctx point L) L p)
      (clipRow74 (main36Ctx point L) L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (main36Ctx point L) u j (prevType31 t))
          (pieceGround74 (main36Ctx point L) L p)
          (clipRow74 (main36Ctx point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    SafeAtG (BaselineEntry36 point) prog m

public theorem round36Type_safe_of_tail {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ}
    (hTail : Ty36TailSafe Ready bfs T (fun n ↦ queryConsts74 Tq C C1 ε n 1000) (ty36Tail bfs)) :
    Round36TypeSafe Ready bfs T (round36Type bfs) := by
  intro hbfs n point L raw Ps padS padD u j t p Sb x₃ prow crow m npos hp hpP hΔ hdep hpad cur
    bLo bHi plist pfacts hcrow c178 c182 c181 jc c183
  have base : Ty33Base (main36Ctx point L) L raw u j t p Sb prow m :=
    ⟨cur.keep, plist, c178, c182, c181⟩
  unfold round36Type
  refine SafeAtG.bind (ty36Front_spec hcg rep Cpos C1pos lin Tq hbfs npos hp cur bLo bHi plist
      pfacts hcrow c178 c182 c181 jc c183)
    (ty33Front_safe hcg rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, hcrow₁, cur₁, jc₁, c183₁, -⟩
  exact hTail hbfs point L raw Ps padS padD u j t p Sb x₃ prow o3 crow q m₁ npos hp hpP hΔ hdep
    hpad bLo bHi pre hcrow₁ cur₁ jc₁ c183₁

public theorem pc36Types_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round36TypeSpec Ready bfs T typeProg Kof cg) (hS : Round36TypeSafe Ready bfs T typeProg)
    (hbfs : BfsSeeds74 Ready bfs T) {point : UDG.Spec.Input n} {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main36Ctx point L)} {j : Fin (main36Ctx point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (main36Ctx point L) L) (hpP : p ∈ Ps j)
    (hΔ : (main36Ctx point L).Δ ^ 2 ≤ n)
    (hdep : depth33 (main36Ctx point L) j < 2 ^ wordWidth 96 n)
    (hpad : ∀ g, padD j g u = [])
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main36Ctx point L) u j)
      (pieceGround74 (main36Ctx point L) L p)
      (clipRow74 (main36Ctx point L) L j p .previousFull v) (prow v))
    (keep : PieceKeep33 (main36Ctx point L) L raw u j p Sb c ans prow m)
    (cur : Cur36 Ready (main36Ctx point L) L raw padS u j m) :
    SafeAtG (BaselineEntry36 point) (pcTypes typeProg) m := by
  have hbig := word_big n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  unfold pcTypes
  refine SafeAtG.bind (storeConstCell_spec (k := 1) (dst := 182))
    (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro k₁ m₁ ⟨-, rfl⟩
  refine SafeAtG.bind (storeConstCell_spec (k := 36) (dst := 183))
    (SafeAtG.of_realFree_check rfl (by decide)) ?_
  rintro k₂ m₂ ⟨-, rfl⟩
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  have cur₁ := cur36_of_parts cur f₀ (ready36_low hbfs cur.ready f₀ fun a h ↦ by omega)
    keep₁.1 fun a h ↦ by omega
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ r, r ≤ (main36Ctx point L).σ ∧ Holds m' 183 r ∧
      Holds m' 182 ((main36Ctx point L).σ - r + 1) ∧
      PieceKeep33 (main36Ctx point L) L raw u j p Sb c ans prow m' ∧
      Cur36 Ready (main36Ctx point L) L raw padS u j m' ∧
      ∃ tr : Fin (main36Ctx point L).σ → Type36Run n,
        (∀ t : Fin (main36Ctx point L).σ, (t : ℕ) < (main36Ctx point L).σ - r →
          Type36Rec (Kof n) (main36Ctx point L) L Ps padS padD u j p t (tr t)) ∧
        (∀ t : Fin (main36Ctx point L).σ, (t : ℕ) + 1 = (main36Ctx point L).σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)))
    (by omega) (fun m' ⟨r, _, h183, _⟩ ↦ ⟨_, h183⟩) ?_ ?_
    ⟨(main36Ctx point L).σ, le_rfl, by rw [σ36]; vr_read, by rw [Nat.sub_self]; vr_read, keep₁,
      cur₁, fun _ ↦ pc36Empty, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega)⟩
  ·
    rintro m' v ⟨r, hr, h183, h182, keep', cur', tr, okd, slots⟩ cell nz
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [h183] at cell
        exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
      · omega⟩
    have hlt : (main36Ctx point L).σ - (r + 1) < (main36Ctx point L).σ := by omega
    refine (PostOn.of_memSpec (pc36TypesBody_spec hT hbfs
      ⟨(main36Ctx point L).σ - (r + 1), hlt⟩ (r := r) npos hp hpP hΔ hdep hpad bLo bHi pfacts
      keep' cur' (tr := tr) (fun t' h ↦ okd t' h) (fun t' h ↦ slots t' h) h182 h183)).mono ?_
    rintro m₂ ⟨-, rn, ok, l7, -, keep₂, cur₂, h182', h183', -⟩
    have e1 : (main36Ctx point L).σ - r = (main36Ctx point L).σ - (r + 1) + 1 := by omega
    refine ⟨r, by omega, h183', by rw [e1]; exact h182', keep₂, cur₂,
      Function.update tr ⟨(main36Ctx point L).σ - (r + 1), hlt⟩ rn, fun t'' h'' ↦ ?_,
      fun t'' h'' ↦ ?_⟩
    · by_cases hq : t'' = ⟨(main36Ctx point L).σ - (r + 1), hlt⟩
      · subst hq; rw [Function.update_self]; exact ok
      · rw [Function.update_of_ne hq]
        refine okd t'' ?_
        have : (t'' : ℕ) ≠ (main36Ctx point L).σ - (r + 1) := fun e ↦ hq (Fin.ext e)
        omega
    · have hq : t'' = ⟨(main36Ctx point L).σ - (r + 1), hlt⟩ :=
        Fin.ext (by show (t'' : ℕ) = (main36Ctx point L).σ - (r + 1); omega)
      subst hq
      rw [Function.update_self]
      exact l7
  ·
    rintro m' v ⟨r, hr, h183, h182, keep', cur', tr, okd, slots⟩ cell nz
    obtain ⟨-, plist', c176', c178', -, c181', -⟩ := keep'
    have tlt : (main36Ctx point L).σ - r < (main36Ctx point L).σ := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [h183] at cell
        exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
      · omega
    obtain ⟨t, ht⟩ : ∃ t : Fin (main36Ctx point L).σ, (t : ℕ) = (main36Ctx point L).σ - r :=
      ⟨⟨_, tlt⟩, rfl⟩
    have hlt : (t : ℕ) - 1 < (main36Ctx point L).σ := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
    have prem : 0 < (t : ℕ) →
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr ⟨(t : ℕ) - 1, hlt⟩).cum) ∧
        (∀ v ∈ L.piece p \ L.bd,
          RunsOk31 (ordC33 (main36Ctx point L) u j (prevType31 t))
            (pieceGround74 (main36Ctx point L) L p)
            (clipRow74 (main36Ctx point L) L j p (.cumulative t) v)
            ((tr ⟨(t : ℕ) - 1, hlt⟩).cum v)) ∧
        ∀ v ∈ L.piece p ∩ L.bd, (tr ⟨(t : ℕ) - 1, hlt⟩).cum v = [] := by
      intro h0
      have e : ((⟨(t : ℕ) - 1, hlt⟩ : Fin (main36Ctx point L).σ) : ℕ) + 1 =
          (main36Ctx point L).σ - r := by
        show (t : ℕ) - 1 + 1 = (main36Ctx point L).σ - r
        omega
      have ok := (okd ⟨(t : ℕ) - 1, hlt⟩
        (by show (t : ℕ) - 1 < (main36Ctx point L).σ - r; omega)).1
      have pe : prevType31 t = ⟨(t : ℕ) - 1, hlt⟩ := Fin.ext rfl
      refine ⟨slots _ e, fun v hv ↦ ?_, ok.cum_bd⟩
      have hc := ok.cum v hv
      rw [show ((⟨(t : ℕ) - 1, hlt⟩ : Fin (main36Ctx point L).σ) : ℕ) + 1 = t by
        show (t : ℕ) - 1 + 1 = t; omega] at hc
      rw [pe]
      exact hc
    exact SafeAtG.seq (hS hbfs point L raw Ps padS padD u j t p Sb r prow
      (tr ⟨(t : ℕ) - 1, hlt⟩).cum m' npos hp hpP hΔ hdep hpad cur' bLo bHi plist' pfacts prem
      c178' (by rw [ht]; exact h182) c181' c176' h183) (P := fun _ ↦ True)
      (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem piece36Of_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round36TypeSpec Ready bfs T typeProg Kof cg) (hS : Round36TypeSafe Ready bfs T typeProg)
    (hbfs : BfsSeeds74 Ready bfs T) (hcg : c31Const 450 300 ≤ cg)
    {point : UDG.Spec.Input n} {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main36Ctx point L)} {j : Fin (main36Ctx point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (c176 : Holds m ctl74Round j) (_hans : ans < 2 ^ wordWidth 96 n) (npos : 0 < n)
    (hp : p ∈ selected35 (main36Ctx point L) L) (hpP : p ∈ Ps j)
    (hΔ : (main36Ctx point L).Δ ^ 2 ≤ n)
    (hdep : depth33 (main36Ctx point L) j < 2 ^ wordWidth 96 n)
    (hpad : ∀ g, padD j g u = [])
    (cur : Cur36 Ready (main36Ctx point L) L raw padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main36Ctx point L) u j)
      (pieceGround74 (main36Ctx point L) L p)
      (clipRow74 (main36Ctx point L) L j p .previousFull v) (prow v))
    (_cLo : bankTable74 n ≤ c)
    (_cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (c178 : Holds m ctl74Piece p) (c181 : Holds m ctl74PieceBase Sb)
    (c180 : Holds m ctl74NextCur c) (c208 : Holds m dir74Ans ans) :
    SafeAtG (BaselineEntry36 point) (piece33Of typeProg) m := by
  have hbig := word_big n
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have K := cur.keep
  obtain ⟨rF, hjw⟩ := pc_rFits35 K.static npos hp j
  have keep0 : PieceKeep33 (main36Ctx point L) L raw u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece33Of pc33Conv13

  refine SafeAtG.bind (pc36Types_spec hT hbfs npos hp hpP hΔ hdep hpad bLo bHi pfacts keep0 cur)
    (pc36Types_safe hT hS hbfs npos hp hpP hΔ hdep hpad bLo bHi pfacts keep0 cur) ?_
  rintro k₁ m₁ ⟨-, -, -, -, ⟨K₁, plist₁, h176₁, h178₁, -, h181₁, -⟩, -, c182₁, -⟩

  have h2 := cv35P2_spec (cg := cg) hcg K₁ hp (le_trans (Nat.le_add_right _ _) bLo) bHi plist₁
    pfacts h178₁ c182₁ h181₁
  refine SafeAtG.bind h2 (SafeAtG.of_realFree_memSpec rfl h2) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, -, -, scr13, -, st₂, -⟩, -, f₂, -⟩
  have g2 : ∀ a x, Holds m₁ a x → 176 ≤ a ∧ a < 182 → Holds m₂ a x := fun a x h ha ↦
    (f₂.read (by omega) fun hw ↦ by have := cw2_num n a hw; omega).trans h

  have h3 := pc31Step13_spec st₂ j p (ordC33 (main36Ctx point L) u j
    (lastType (main36Ctx point L))) o13 cn13 l13 (by omega) (g2 _ _ h176₁ (by omega))
    (g2 _ _ h178₁ (by omega)) scr13
  exact SafeAtG.seq (SafeAtG.of_realFree_memSpec rfl h3) (P := fun _ ↦ True)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem piece36_safe_of_tail {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ}
    (hTail : Ty36TailSafe Ready bfs T (fun n ↦ queryConsts74 Tq C C1 ε n 1000) (ty36Tail bfs))
    (hbfs : BfsSeeds74 Ready bfs T) {point : UDG.Spec.Input n} {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main36Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main36Ctx point L)} {j : Fin (main36Ctx point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (c176 : Holds m ctl74Round j) (hans : ans < 2 ^ wordWidth 96 n) (npos : 0 < n)
    (hp : p ∈ selected35 (main36Ctx point L) L) (hpP : p ∈ Ps j)
    (hΔ : (main36Ctx point L).Δ ^ 2 ≤ n)
    (hdep : depth33 (main36Ctx point L) j < 2 ^ wordWidth 96 n)
    (hpad : ∀ g, padD j g u = [])
    (cur : Cur36 Ready (main36Ctx point L) L raw padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main36Ctx point L) u j)
      (pieceGround74 (main36Ctx point L) L p)
      (clipRow74 (main36Ctx point L) L j p .previousFull v) (prow v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (c178 : Holds m ctl74Piece p) (c181 : Holds m ctl74PieceBase Sb)
    (c180 : Holds m ctl74NextCur c) (c208 : Holds m dir74Ans ans) :
    SafeAtG (BaselineEntry36 point) (piece36 bfs) m :=
  piece36Of_safe (round36Type_meets hcg rep Cpos C1pos lin Tq Ready bfs T)
    (round36Type_safe_of_tail hcg rep Cpos C1pos lin Tq hTail) hbfs hcg c176 hans npos hp hpP hΔ
    hdep hpad cur bLo bHi plist pfacts cLo cHi c178 c181 c180 c208

end BeyondImp036NPQ5Pilot

#print axioms BeyondImp036NPQ5Pilot.q5Entry_of_restricted
#print axioms BeyondImp036NPQ5Pilot.ty33Front_safe
#print axioms BeyondImp036NPQ5Pilot.ty36Front_spec
#print axioms BeyondImp036NPQ5Pilot.round36Type_safe_of_tail
#print axioms BeyondImp036NPQ5Pilot.pc36Types_safe
#print axioms BeyondImp036NPQ5Pilot.piece36Of_safe
#print axioms BeyondImp036NPQ5Pilot.piece36_safe_of_tail
