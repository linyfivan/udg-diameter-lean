module

public import BeyondImp038TypeAudit
public import BeyondImp037NPQ5SafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038Piece

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035Piece BeyondImp035DriverRd BeyondImp036Piece
  BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch
  BeyondImp037Loop BeyondImp037CallFam BeyondImp037TypeRest BeyondImp037RoundType
  BeyondImp037Piece BeyondImp037Param BeyondImp037NPQ5Safe
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep BeyondImp038DenseCand
  BeyondImp038Type

section Progs

@[expose] public def piece38Of (typeProg : Stmt) : Stmt := piece37Of typeProg

@[expose] public def piece38 : Stmt := piece38Of round38Type

public theorem piece38_eq :
    piece38 = pieceWith cv37P2 round38Type ∧ (∀ bfs, piece37 bfs = piece38Of (round37Type bfs)) :=
  ⟨rfl, fun _ ↦ rfl⟩

end Progs

section Family

variable {n : ℕ}

@[expose] public def PieceTouch38 (L : StaticData74 n) (F₀ F : CacheFamily38) (p : Fin L.count)
    (tDone : ℕ) : Prop :=
  ∀ t' g', F t' g' = F₀ t' g' ∨ (t' < tDone ∧ L.pieceGrpStart p ≤ g' ∧
    g' < L.pieceGrpStart p + L.pieceGrpCount p ∧ (F t' g').a = (F₀ t' g').a + 1)

public theorem PieceTouch38.refl (L : StaticData74 n) (F : CacheFamily38) (p : Fin L.count)
    (tDone : ℕ) : PieceTouch38 L F F p tDone :=
  fun _ _ ↦ Or.inl rfl

public theorem PieceTouch38.cur {L : StaticData74 n} {F₀ F : CacheFamily38} {p : Fin L.count}
    {t : ℕ} (h : PieceTouch38 L F₀ F p t) (g : ℕ) : F t g = F₀ t g := by
  rcases h t g with e | ⟨h', -⟩
  · exact e
  · omega

public theorem PieceTouch38.step {L : StaticData74 n} {F₀ F F' : CacheFamily38} {p : Fin L.count}
    {t : ℕ} (h : PieceTouch38 L F₀ F p t)
    (h' : Touch38 F F' t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p)) :
    PieceTouch38 L F₀ F' p (t + 1) := by
  intro t' g'
  rcases h' t' g' with e | ⟨et, l, u, a⟩
  · rw [e]
    rcases h t' g' with e1 | ⟨lt, l1, u1, a1⟩
    · exact Or.inl e1
    · exact Or.inr ⟨by omega, l1, u1, a1⟩
  · have e0 : F t' g' = F₀ t' g' := by rw [et]; exact h.cur g'
    exact Or.inr ⟨by omega, l, u, by rw [a, e0]⟩

public theorem PieceTouch38.mono {L : StaticData74 n} {F₀ F : CacheFamily38} {p : Fin L.count}
    {t t' : ℕ} (h : PieceTouch38 L F₀ F p t) (le : t ≤ t') : PieceTouch38 L F₀ F p t' := by
  intro a b
  rcases h a b with e | ⟨lt, l, u, x⟩
  · exact Or.inl e
  · exact Or.inr ⟨by omega, l, u, x⟩

public theorem PieceTouch38.calls_le {L : StaticData74 n} {F₀ F : CacheFamily38}
    {p : Fin L.count} {t c : ℕ} (h : PieceTouch38 L F₀ F p t)
    (h₀ : ∀ t' g', (F₀ t' g').a ≤ c) : ∀ t' g', (F t' g').a ≤ c + 1 := by
  intro t' g'
  rcases h t' g' with e | ⟨-, -, -, e⟩
  · rw [e]; exact (h₀ t' g').trans (Nat.le_succ c)
  · rw [e]; exact Nat.succ_le_succ (h₀ t' g')

@[expose] public def potP38 (L : StaticData74 n) (p : Fin L.count) (σ : ℕ) (F : CacheFamily38) :
    ℕ :=
  ∑ t ∈ range σ, pot38 L p t F

public theorem potP38_step {L : StaticData74 n} {p : Fin L.count} {σ t : ℕ}
    {F F' : CacheFamily38} {lo hi k c : ℕ} (ht : t < σ) (h : Touch38 F F' t lo hi)
    (hk : k + pot38 L p t F ≤ c + pot38 L p t F') :
    k + potP38 L p σ F ≤ c + potP38 L p σ F' := by
  unfold potP38
  have hm : t ∈ range σ := Finset.mem_range.2 ht
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have e : ∑ x ∈ (range σ).erase t, pot38 L p x F' = ∑ x ∈ (range σ).erase t, pot38 L p x F :=
    Finset.sum_congr rfl fun x hx ↦ pot38_touch_other h (Finset.ne_of_mem_erase hx)
  rw [e]
  omega

public theorem potP38_other_piece {L : StaticData74 n} {F₀ F : CacheFamily38} {p p' : Fin L.count}
    {tDone σ : ℕ} (h : PieceTouch38 L F₀ F p tDone)
    (disj : ∀ g ∈ q5PieceGroups L p', ¬ (L.pieceGrpStart p ≤ (g : ℕ) ∧
      (g : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p)) :
    potP38 L p' σ F = potP38 L p' σ F₀ := by
  unfold potP38 pot38
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
  rcases h t g with e | ⟨-, l, u, -⟩
  · rw [e]
  · exact absurd ⟨l, u⟩ (disj g hg)

end Family

section TypeSpec

variable {n : ℕ}

@[expose] public def Round38TypeSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 ctx L → ctx.Δ ^ 2 ≤ n →
    Cur37 Ready ctx L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 ctx u j (prevType31 t))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    CacheFamilyOK38 ctx L F₀ m → (∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    MemSpec prog m fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      Type38Rec (Kof n) ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ round38TypeCost cg ctx L Ps padS padD u j t p crow r + pot38 L p t F

public theorem round38Type_meets {cg : ℕ} {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round38TypeSpec Ready bfs T round38Type (fun n ↦ queryConsts74 Tq C C1 ε n 1000) cg := by
  intro hbfs n ctx L Ps padS padD u j t p Sb x₃ prow crow F₀ m npos hp hΔ cur bLo bHi plist pfacts
    hcrow c178 c182 c181 jc c183 cache calls
  exact round38Type_spec (cg := cg) (Ps := Ps) (padD := padD) rep Cpos C1pos lin Tq hbfs npos hp
    hΔ cur bLo bHi plist pfacts hcrow c178 c182 c181 jc c183 cache calls

end TypeSpec

section Types

variable {n : ℕ}

private theorem hold38 {w a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

@[expose] public def prevCum38 {σ : ℕ} (tr : Fin σ → Type36Run n) (t : Fin σ) :
    Fin n → List (ℕ × ℕ) :=
  (tr ⟨(t : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩).cum

public theorem prevCum38_update {σ : ℕ} (tr : Fin σ → Type36Run n) (t s : Fin σ)
    (rn : Type36Run n) (h : (t : ℕ) < s) :
    prevCum38 (Function.update tr s rn) t = prevCum38 tr t := by
  unfold prevCum38
  rw [Function.update_of_ne]
  intro e
  exact absurd (congrArg Fin.val e) (by show ¬ ((t : ℕ) - 1 = (s : ℕ)); omega)

public theorem round38TypeCost_crow (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) {t : Fin ctx.σ} (p : Fin L.count) (crow crow' : Fin n → List (ℕ × ℕ))
    (r : Type36Run n) (h0 : (t : ℕ) = 0) :
    round38TypeCost cg ctx L Ps padS padD u j t p crow r =
      round38TypeCost cg ctx L Ps padS padD u j t p crow' r := by
  have hn : ¬ 0 < (t : ℕ) := by omega
  unfold round38TypeCost ty38TailCost
  simp only [hn, ↓reduceIte]

public theorem round38TypeCost_update_self (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n) (t : Fin ctx.σ)
    (rn : Type36Run n) :
    round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 (Function.update tr t rn) t) rn =
      round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) rn := by
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
  · exact round38TypeCost_crow cg ctx L Ps padS padD u j p _ _ rn h0
  · unfold prevCum38
    rw [Function.update_of_ne]
    intro e
    exact absurd (congrArg Fin.val e) (by show ¬ ((t : ℕ) - 1 = (t : ℕ)); omega)

@[expose] public noncomputable def pc38TCost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n) (i : ℕ) : ℕ :=
  if h : i < ctx.σ then
    round38TypeCost cg ctx L Ps padS padD u j ⟨i, h⟩ p (prevCum38 tr ⟨i, h⟩) (tr ⟨i, h⟩)
  else 0

public theorem pc38TCost_sum (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n) :
    ∑ i ∈ range ctx.σ, pc38TCost cg ctx L Ps padS padD u j p tr i =
      ∑ t : Fin ctx.σ, round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [pc38TCost, t.isLt, ↓reduceDIte]

public theorem pc38_prem {Kof : ℕ → RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {tr : Fin ctx.σ → Type36Run n}
    {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ)
    (okd : ∀ t' : Fin ctx.σ, (t' : ℕ) < t → Type38Rec (Kof n) ctx L Ps padS padD u j p t' (tr t'))
    (slot7 : ∀ t' : Fin ctx.σ, (t' : ℕ) + 1 = t →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr t').cum)) :
    0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p (prevCum38 tr t)) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 ctx u j (prevType31 t))
          (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (prevCum38 tr t v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, prevCum38 tr t v = [] := by
  intro h0
  have hlt : (t : ℕ) - 1 < ctx.σ := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
  have e : ((⟨(t : ℕ) - 1, hlt⟩ : Fin ctx.σ) : ℕ) + 1 = t := by
    show (t : ℕ) - 1 + 1 = t
    omega
  have ok := (okd ⟨(t : ℕ) - 1, hlt⟩ (by show (t : ℕ) - 1 < t; omega)).ok
  have pe : prevType31 t = ⟨(t : ℕ) - 1, hlt⟩ := Fin.ext rfl
  unfold prevCum38
  refine ⟨slot7 _ e, fun v hv ↦ ?_, ok.cum_bd⟩
  have hc := ok.cum v hv
  rw [e] at hc
  rw [pe]
  exact hc

set_option maxHeartbeats 400000 in

public theorem pc38TypesBody_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {F₀ F : CacheFamily38} {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) {r : ℕ} (npos : 0 < n)
    (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep37 ctx L u j p Sb c ans prow m) (cur : Cur37 Ready ctx L padS u j m)
    {tr : Fin ctx.σ → Type36Run n}
    (okd : ∀ t' : Fin ctx.σ, (t' : ℕ) < t → Type38Rec (Kof n) ctx L Ps padS padD u j p t' (tr t'))
    (slot7 : ∀ t' : Fin ctx.σ, (t' : ℕ) + 1 = t →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr t').cum))
    (cache : CacheFamilyOK38 ctx L F m) (touch : PieceTouch38 L F₀ F p t)
    (calls : ∀ t' g : ℕ, (F₀ t' g).a ≤ 5 * zz38 n)
    (c182 : Holds m 182 ((t : ℕ) + 1)) (c183 : Holds m 183 (r + 1)) :
    MemSpec (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1))) m
      fun k m' ↦ ∃ (rn : Type36Run n) (F' : CacheFamily38),
        Type38Rec (Kof n) ctx L Ps padS padD u j p t rn ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p rn.cum) ∧
        PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
        Holds m' 182 ((t : ℕ) + 1 + 1) ∧ Holds m' 183 r ∧
        CacheFamilyOK38 ctx L F' m' ∧ PieceTouch38 L F₀ F' p ((t : ℕ) + 1) ∧
        FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' ∧
        k + potP38 L p ctx.σ F ≤
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) rn + 12 +
            potP38 L p ctx.σ F' := by
  have hbig := word_big n
  have low := low_le_seg n
  have hSb := pc31_hSb bLo bHi
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  obtain ⟨K, plist, c176, c178, c180, c181, c208⟩ := keep
  refine MemSpec.bind (hT hbfs ctx L Ps padS padD u j t p Sb (r + 1) prow (prevCum38 tr t) F m
    npos hp hΔ cur bLo bHi plist pfacts (pc38_prem t okd slot7) c178 c182 c181 c176 c183 cache
    (fun g ↦ by rw [touch.cur g]; exact calls _ _)) ?_
  rintro k₁ m₁ ⟨rn, F₁, rec, l7, base₁, cur₁, jc₁, c183₁, cache₁, touch₁, f₁, hk₁⟩
  obtain ⟨-, lSb, c178₁, c182₁, c181₁⟩ := base₁
  have g : ∀ a v, Holds m a v → (a = 180 ∨ a = 208) → Holds m₁ a v :=
    fun a v h ha ↦ hold38 f₁ h (by omega) (fun w ↦ by
      rcases w with w | w
      · have := r36W_num n a w; omega
      · have := arenaW38_num w; omega)
  have hp1 := potP38_step (σ := ctx.σ) t.isLt touch₁ hk₁
  mstep addConstCell_spec (show Holds m₁ 182 ((t : ℕ) + 1) from c182₁)
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read c183₁)
  have f₂ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m₁ (cellUpdate (cellUpdate m₁ 182
      (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  have keep₁ : PieceKeep37 ctx L u j p Sb c ans prow m₁ :=
    ⟨cur₁.keep, lSb, jc₁, c178₁, g _ _ c180 (by omega), c181₁, g _ _ c208 (by omega)⟩
  have keep₂ := keep₁.frame hSb f₂ fun a h ↦ by omega
  have cur₂ := cur37_of_parts cur₁ f₂ (ready36_low hbfs cur₁.ready f₂ fun a h ↦ by omega)
    keep₂.1 fun a h ↦ by omega
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  refine ⟨rn, F₁, rec, l7.of_same (f₂.same fun a l u h ↦ by omega), keep₂, cur₂, by vr_val,
    by vr_val, cacheFamilyOK38_frame_low cache₁ f₂ (fun a h ↦ by omega), touch.step touch₁, ?_,
    by omega⟩
  exact (f₁.mono fun a h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr).trans
    (f₂.mono fun a h ↦ Or.inl (Or.inr h))

set_option maxHeartbeats 400000 in

public theorem pc38TypesLoop_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (hΔ : ctx.Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep37 ctx L u j p Sb c ans prow m) (cur : Cur37 Ready ctx L padS u j m)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (c182 : Holds m 182 1) (c183 : Holds m 183 ctx.σ) :
    MemSpec (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1)
      (subConstCell 183 183 1)))) m fun k m' ↦
        ∃ (tr : Fin ctx.σ → Type36Run n) (F : CacheFamily38),
        (∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
          16 * ctx.σ + 3 + potP38 L p ctx.σ F ∧
        PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
        Holds m' 182 (ctx.σ + 1) ∧
        CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧
        FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' := by
  have hbig := word_big n
  refine MemSpec.mono (MemSpec.whileCell_acc (N := ctx.σ) (a := 0)
    (fun r m' a ↦ r ≤ ctx.σ ∧ Holds m' 183 r ∧ Holds m' 182 (ctx.σ - r + 1) ∧
      PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' ∧
      ∃ (tr : Fin ctx.σ → Type36Run n) (F : CacheFamily38),
        (∀ t : Fin ctx.σ, (t : ℕ) < ctx.σ - r →
          Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        (∀ t : Fin ctx.σ, (t : ℕ) + 1 = ctx.σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p (ctx.σ - r) ∧
        a + potP38 L p ctx.σ F₀ ≤ ∑ i ∈ range (ctx.σ - r),
          pc38TCost cg ctx L Ps padS padD u j p tr i + 16 * (ctx.σ - r) + potP38 L p ctx.σ F)
    (by omega) (fun r m' a h ↦ ⟨by have := h.1; have := keep.1.static.sigma_eq; omega, h.2.1⟩)
    ?_ ?_) ?_
  · rintro r m₁ a ⟨hr, h183, h182, keep₁, cur₁, f₁, tr, F, okd, slots, cache₁, touch₁, ha⟩
    have hlt : ctx.σ - (r + 1) < ctx.σ := by omega
    refine MemSpec.mono (pc38TypesBody_spec hT hbfs ⟨ctx.σ - (r + 1), hlt⟩ (r := r) npos hp
      hΔ bLo bHi pfacts keep₁ cur₁ (tr := tr) (fun t' h ↦ okd t' h)
      (fun t' h ↦ slots t' h) cache₁ touch₁ calls h182 h183) ?_
    rintro k m₂ ⟨rn, F₂, ok, l7, keep₂, cur₂, h182', h183', cache₂, touch₂, f₂, cost⟩
    have e1 : ctx.σ - r = ctx.σ - (r + 1) + 1 := by omega
    refine ⟨by omega, h183', ?_, keep₂, cur₂, f₁.trans f₂,
      Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn, F₂, ?_, ?_, cache₂, ?_, ?_⟩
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
    · rw [e1]; exact touch₂
    · rw [e1, Finset.sum_range_succ]
      have same : ∑ i ∈ range (ctx.σ - (r + 1)),
          pc38TCost cg ctx L Ps padS padD u j p
            (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) i =
          ∑ i ∈ range (ctx.σ - (r + 1)), pc38TCost cg ctx L Ps padS padD u j p tr i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hiσ : i < ctx.σ := by omega
        unfold pc38TCost
        simp only [hiσ, ↓reduceDIte]
        rw [prevCum38_update tr ⟨i, hiσ⟩ ⟨ctx.σ - (r + 1), hlt⟩ rn
          (by show i < ctx.σ - (r + 1); omega), Function.update_of_ne (fun e ↦ absurd
            (congrArg Fin.val e) (by show ¬ (i = ctx.σ - (r + 1)); omega))]
      have last : pc38TCost cg ctx L Ps padS padD u j p
          (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) (ctx.σ - (r + 1)) =
          round38TypeCost cg ctx L Ps padS padD u j ⟨ctx.σ - (r + 1), hlt⟩ p
            (prevCum38 tr ⟨ctx.σ - (r + 1), hlt⟩) rn := by
        unfold pc38TCost
        simp only [hlt, ↓reduceDIte, Function.update_self]
        exact round38TypeCost_update_self cg ctx L Ps padS padD u j p tr _ rn
      rw [same, last]
      omega
  · refine ⟨le_rfl, c183, by rw [Nat.sub_self]; exact c182, keep, cur, FrameOn.refl _ _,
      fun _ ↦ pc36Empty, F₀, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega),
      cache, PieceTouch38.refl _ _ _ _, ?_⟩
    simp
  · rintro k m' ⟨a', ⟨-, -, h182, keep', cur', f', tr, F, okd, slots, cache', touch', ha⟩, hk⟩
    rw [Nat.sub_zero] at okd slots ha h182 touch'
    rw [pc38TCost_sum] at ha
    exact ⟨tr, F, fun t ↦ okd t t.isLt, slots (lastType ctx) (lastType_succ ctx), by omega, keep',
      cur', h182, cache', touch', f'⟩

set_option maxHeartbeats 400000 in

public theorem pc38Types_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (hΔ : ctx.Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep37 ctx L u j p Sb c ans prow m) (cur : Cur37 Ready ctx L padS u j m)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec (pcTypes typeProg) m fun k m' ↦
        ∃ (tr : Fin ctx.σ → Type36Run n) (F : CacheFamily38),
        (∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
          16 * ctx.σ + 9 + potP38 L p ctx.σ F ∧
        PieceKeep37 ctx L u j p Sb c ans prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
        Holds m' 182 (ctx.σ + 1) ∧
        CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧
        FrameOn (fun a ↦ typesW36 n a ∨ arenaW38 n a) m m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  unfold pcTypes
  mstep storeConstCell_spec (k := 1) (dst := 182)
  mstep storeConstCell_spec (k := 36) (dst := 183)
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  have cur₁ := cur37_of_parts cur f₀ (ready36_low hbfs cur.ready f₀ fun a h ↦ by omega)
    keep₁.1 fun a h ↦ by omega
  have cache₁ := cacheFamilyOK38_frame_low cache f₀ fun a h ↦ by omega
  refine MemSpec.mono (pc38TypesLoop_spec (Ps := Ps) (padD := padD) hT hbfs npos hp hΔ bLo bHi
    pfacts keep₁ cur₁ cache₁ calls (by vr_read) (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨tr, F, ok, l7, cost, keep', cur', h182, cache', touch', f'⟩
  exact ⟨tr, F, ok, l7, by omega, keep', cur', h182, cache', touch',
    (f₀.mono fun a h ↦ Or.inl (by unfold typesW36; omega)).trans f'⟩

end Types

section Main

variable {n : ℕ}

@[expose] public noncomputable def piece38Cost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n)
    (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) : ℕ :=
  ∑ t : Fin ctx.σ, round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
    conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
      (ordC33 ctx u j (lastType ctx)) +
    ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
    cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)

@[expose] public def pc38Post (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (c ans : ℕ) (F₀ : CacheFamily38)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ (tr : Fin ctx.σ → Type36Run n) (o13 : Fin n → List (ℕ × ℕ))
      (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) (F : CacheFamily38),
      (∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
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
      Cur37 Ready ctx L padS u j m' ∧
      CacheFamilyOK38 ctx L F m' ∧ PieceTouch38 L F₀ F p ctx.σ ∧
      FrameOn (fun a ↦ piece36Writes n j p c a ∨ arenaW38 n a) m m' ∧
      k + potP38 L p ctx.σ F₀ ≤
        piece38Cost cg ctx L Ps padS padD u j p tr bdCost next + potP38 L p ctx.σ F

@[expose] public def Round38PieceSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 ctx L → ctx.Δ ^ 2 ≤ n →
    Cur37 Ready ctx L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    CacheFamilyOK38 ctx L F₀ m → (∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    MemSpec prog m (pc38Post Ready Kof cg ctx L Ps padS padD u j p c ans F₀ m)

set_option maxHeartbeats 400000 in

public theorem pc38Back {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (ha : ReadyAnsFrame74 Ready)
    {Kof : ℕ → RoundConsts74} {cg : ℕ} (hcg : 2000 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {c ans K : ℕ} {F₀ F : CacheFamily38}
    {m m₃ : Mem (wordWidth 96 n)}
    {tr : Fin ctx.σ → Type36Run n} {o13 : Fin n → List (ℕ × ℕ)}
    (st : Static74 m ctx L) (cur₃ : Cur37 Ready ctx L padS u j m₃)
    (hans : ans < 2 ^ wordWidth 96 n) (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (rF : ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n) (hjw : (j : ℕ) < 2 ^ wordWidth 96 n)
    (h176 : Holds m₃ 176 j) (h178 : Holds m₃ 178 p) (h180 : Holds m₃ 180 c)
    (h208 : Holds m₃ 208 ans) (r175 : Holds m₃ 175 (pieceGround74 ctx L p).card)
    (okT : ∀ t, Type38Rec (Kof n) ctx L Ps padS padD u j p t (tr t))
    (cn13 : ∀ v ∈ L.piece p, CanonicalRuns (o13 v) ∧
      ∀ x ∈ o13 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr13 : ∀ v ∈ L.piece p ∩ L.bd, LocalRuns (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o13 v))
    (l7 : RowList74 m₃ (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum))
    (l9 : RowList74 m₃ (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p
      (ordC33 ctx u j (lastType ctx)) o13)))
    (cache₃ : CacheFamilyOK38 ctx L F m₃) (touch : PieceTouch38 L F₀ F p ctx.σ)
    (F3 : FrameOn (fun a ↦ piece36Writes n j p c a ∨ arenaW38 n a) m m₃)
    (hK : K + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
          round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
        16 * ctx.σ + 9 + potP38 L p ctx.σ F +
        (conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd)
          (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) + cv33SetCost) +
      (∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s + 704 * (L.piece p).card + 221)) :
    MemSpec (.seq pc31Merge pcFinish) m₃ fun k m' ↦
      pc38Post Ready Kof cg ctx L Ps padS padD u j p c ans F₀ m (K + k) m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  have kp₃ := cur₃.keep
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  obtain ⟨outA, hA⟩ : ∃ x, x = (tr (lastType ctx)).cum := ⟨_, rfl⟩
  obtain ⟨outB, hB⟩ : ∃ x, x = step13Row74 ctx L j p (ordC33 ctx u j (lastType ctx)) o13 :=
    ⟨_, rfl⟩
  rw [← hA] at l7
  rw [← hB] at l9
  have cumOk : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((lastType ctx : ℕ) + 1)) v)
      (outA v) := by
    rw [hA]; exact (okT (lastType ctx)).ok.cum
  have ls := lastType_succ ctx
  have shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb, hB]; exact step13Row74_shape (cn13 v hv).1 (cn13 v hv).2
    · rw [ite_eq_right hb]
      obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have lrAll : ∀ v ∈ L.piece p, LocalRuns (ordC33 ctx u j (lastType ctx)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ctx.σ) v) (if v ∈ L.bd then outB v else outA v) := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb, hB]
      unfold step13Row74
      rw [ite_eq_left hb]
      exact (clipRow74_step13 ctx L j p v (ordC33 ctx u j (lastType ctx)) (cn13 v hv).1.1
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
  have b1 := bank74_window n (j + 1)
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  obtain ⟨cN, -, -⟩ := st.sizes
  have pL := p.isLt
  have off6 : ∀ a, a = 176 ∨ a = 180 ∨ a = 202 ∨ a = 208 →
      ¬ ((128 ≤ a ∧ a < 176) ∨ a = regionBase n (bank74 (j + 1)) + p ∨
        (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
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
    h156 h153 (hold38 f₆ h180 (by omega) (off6 _ (by omega))) hdr h159
    (hold38 f₆ r0₃ (by omega) (off6 _ (by omega)))
    (hold38 f₆ h176 (by omega) (off6 _ (by omega)))
    (hold38 f₆ h208 (by omega) (off6 _ (by omega)))) ?_
  rintro k₇ m₇ ⟨h180', h208', f₇, cost₇⟩
  have W67 : ∀ a, ((128 ≤ a ∧ a < 176) ∨ a = regionBase n (bank74 (j + 1)) + p ∨
      (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n) ∨
      (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) →
      a < 192 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n) := fun a h ↦ by
    unfold bankTable74 at cLo
    omega
  have kp₆ : Keep37 ctx L u j m₆ := keep37_piece kp₃ f₆ fun a h ↦ by
    have := W67 a h; omega
  have kp₇ : Keep37 ctx L u j m₇ := keep37_piece kp₆ f₇ fun a h ↦ by omega
  have cur₆ := cur37_of_parts cur₃ f₆
    (ready36_low hbfs cur₃.ready f₆ fun a h ↦ by have := W67 a h; omega) kp₆
    fun a h ↦ by have := W67 a h; omega
  have cur₇ := cur37_of_parts cur₆ f₇ (ready36_ans ha cur₆.ready f₇ fun a h ↦ by omega) kp₇
    fun a h ↦ by omega
  have cache₆ := cacheFamilyOK38_frame_low cache₃ f₆ fun a h ↦ by have := W67 a h; omega
  have cache₇ := cacheFamilyOK38_frame_low cache₆ f₇ fun a h ↦ by omega
  refine ⟨tr, o13, bdBound74 ctx L j p o13, fun v ↦ if v ∈ L.bd then outB v else outA v, F, okT,
    fun s hs ↦ ⟨(cn13 s (Finset.mem_inter.mp hs).1).1, (cn13 s (Finset.mem_inter.mp hs).1).2,
      lr13 s hs⟩, fun s _ ↦ le_rfl, fun v hv ↦ by
      beta_reduce; rw [ite_eq_right (Finset.mem_sdiff.mp hv).2, hA],
    fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2, lrAll v hv⟩,
    (f₇.read (by omega) (by omega)).trans ptr,
    bankList.of_same (f₇.same fun a l u h ↦ by omega), ?_, ?_, cur₇, cache₇, touch, ?_, ?_⟩
  · show Holds m₇ 180 (c + rowListCells (L.pieceRows74 p fun v ↦
      if v ∈ L.bd then outB v else outA v))
    unfold rowListCells
    rw [lenG]
    simpa only [Nat.add_assoc] using h180'
  · show Holds m₇ 208 (max ans (pieceReadout74 ctx L j p))
    rw [← readout74_eq st j p _ _ lrAll shape ans]
    exact h208'
  · refine F3.trans ((f₆.mono fun a h ↦ Or.inl (Or.inl (Or.inl ?_))).trans
      (f₇.mono fun a h ↦ Or.inl (Or.inl (Or.inl ?_))))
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
    have small : 16 * ctx.σ ≤ (cg * (n + 1) + 16) * ctx.σ :=
      Nat.mul_le_mul_right _ (by omega)
    have eS : cv33SetCost = 200 := rfl
    show K + (k₆ + k₇) + potP38 L p ctx.σ F₀ ≤ ∑ t : Fin ctx.σ,
        round38TypeCost cg ctx L Ps padS padD u j t p (prevCum38 tr t) (tr t) +
        conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd)
          (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          (if v ∈ L.bd then outB v else outA v).length) + potP38 L p ctx.σ F
    omega

set_option maxHeartbeats 400000 in

public theorem round38PieceOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hcg : 2000 ≤ cg) :
    Round38PieceSpec Ready bfs T (piece38Of typeProg) Kof cg := by
  intro hbfs ha n ctx L Ps padS padD u j p Sb c ans prow F₀ m c176 hans npos hp hΔ
    cur bLo bHi plist pfacts cLo cHi c178 c181 c180 c208 cache calls
  have hbig := word_big n
  have K := cur.keep
  have σ36 := K.static.sigma_eq
  have st := K.static
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  obtain ⟨rF, hjw⟩ := pc_rFits35 st npos hp j
  have hSb := pc31_hSb bLo bHi
  have keep0 : PieceKeep37 ctx L u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece38Of piece37Of pieceWith

  refine MemSpec.bind (pc38Types_spec (Ps := Ps) (padD := padD) hT hbfs npos hp hΔ bLo bHi pfacts
    keep0 cur cache calls) ?_
  rintro k₁ m₁ ⟨tr, F, okT, l7, cost₁, keep₁, cur₁, c182₁, cache₁, touch₁, f₁⟩
  obtain ⟨K₁, plist₁, h176₁, h178₁, h180₁, h181₁, h208₁⟩ := keep₁
  have cumOk := (okT (lastType ctx)).ok.cum
  have cumBd := (okT (lastType ctx)).ok.cum_bd
  have cumShape : ∀ v ∈ L.piece p, CanonicalRuns ((tr (lastType ctx)).cum v) ∧
      ∀ x ∈ (tr (lastType ctx)).cum v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cumBd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have cells7 := type74_cells st cumShape

  refine MemSpec.bind (cv37P2_spec K₁ hp (le_trans (Nat.le_add_right _ _) bLo)
    bHi plist₁ pfacts h178₁ c182₁ h181₁) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, lr13, -, scr13, r13, st₂, -⟩, K₂, f₂, cost₂⟩
  have g2 : ∀ a v, Holds m₁ a v → ((176 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₂ a v :=
    fun a v h ha ↦ hold38 f₂ h (by omega) (fun hw ↦ by have := cw2_num n a hw; omega)
  have l7₂ := l7.of_same (f₂.same fun a l u h ↦ by have := cw2_num n a h; omega)
  have cur₂ := cur37_type33_frame hbfs cur₁ (f₂.mono fun a h ↦ Or.inl (ty31CW_type n 2 a h))
    K₂.static K₂.posClean
  have cache₂ := cacheFamilyOK38_frame_low cache₁ f₂ fun a h ↦
    type33_low38 (Or.inl (ty31CW_type n 2 a h))

  refine MemSpec.bind (pc31Step13_spec st₂ j p (ordC33 ctx u j (lastType ctx)) o13 cn13 l13
    (by omega) (g2 _ _ h176₁ (by omega)) (g2 _ _ h178₁ (by omega)) scr13) ?_
  rintro k₃ m₃ ⟨l9, st₃, f₃, cost₃⟩
  have W3 : ∀ a, ((128 ≤ a ∧ a < 175) ∨ s13W31 n a) →
      (128 ≤ a ∧ a < 175) ∨ (12 * seg n ≤ a ∧ a < 13 * seg n) ∨
        (22 * seg n ≤ a ∧ a < 23 * seg n) := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl h
    · exact s13W31_num n a h
  have kp₃ : Keep37 ctx L u j m₃ := keep37_piece K₂ f₃ fun a h ↦ by have := W3 a h; omega
  have cur₃ := cur37_of_parts cur₂ f₃
    (ready36_low hbfs cur₂.ready f₃ fun a h ↦ by have := W3 a h; omega) kp₃
    fun a h ↦ by have := W3 a h; omega
  have cache₃ := cacheFamilyOK38_frame_low cache₂ f₃ fun a h ↦ by have := W3 a h; omega
  have g3 : ∀ a v, Holds m₂ a v → ((175 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₃ a v :=
    fun a v h ha ↦ hold38 f₃ h (by omega) (fun hw ↦ by have := W3 a hw; omega)
  have l7₃ := l7₂.of_same (f₃.same fun a l u h ↦ by have := W3 a h; omega)
  have F3 : FrameOn (fun a ↦ piece36Writes n j p c a ∨ arenaW38 n a) m m₃ :=
    (f₁.mono fun a h ↦ h.imp_left (typesW36_piece n j p c a)).trans
      ((f₂.mono fun a h ↦ Or.inl (Or.inl (cw2_piece n j p c a h))).trans
        (f₃.mono fun a h ↦ Or.inl (Or.inl (s13W_piece33 n j p c a h))))

  refine MemSpec.mono (pc38Back (K := k₁ + (k₂ + k₃)) hbfs ha hcg st cur₃ hans cLo cHi rF hjw
    (g3 _ _ (g2 _ _ h176₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h178₁ (by omega)) (by omega))
    (g3 _ _ (g2 _ _ h180₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h208₁ (by omega)) (by omega))
    (g3 _ _ r13 (by omega)) okT cn13 lr13 l7₃ l9 cache₃ touch₁ F3 (by omega)) ?_
  intro k m' h
  rwa [show k₁ + (k₂ + (k₃ + k)) = k₁ + (k₂ + k₃) + k by omega]

public theorem piece38_spec {cg : ℕ} (hcg : 2000 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round38PieceSpec Ready bfs T piece38 (fun n ↦ queryConsts74 Tq C C1 ε n 1000) cg :=
  round38PieceOf_spec (round38Type_meets rep Cpos C1pos lin Tq Ready bfs T) hcg

end Main

section Safe

variable {n : ℕ}

@[expose] public def Round38TypeSafe
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (point : UDG.Spec.Input n) (L : StaticData74 n)
    (padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n))
    (u : Draws33 (main37Ctx point L)) (j : Fin (main37Ctx point L).rounds)
    (t : Fin (main37Ctx point L).σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (F₀ : CacheFamily38) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 (main37Ctx point L) L → (main37Ctx point L).Δ ^ 2 ≤ n →
    Cur37 Ready (main37Ctx point L) L padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main37Ctx point L) u j)
      (pieceGround74 (main37Ctx point L) L p)
      (clipRow74 (main37Ctx point L) L j p .previousFull v) (prow v)) →
    (0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (main37Ctx point L) u j (prevType31 t))
          (pieceGround74 (main37Ctx point L) L p)
          (clipRow74 (main37Ctx point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item ((t : ℕ) + 1) → Holds m ctl74PieceBase Sb →
    Holds m 176 (j : ℕ) → Holds m 183 x₃ →
    CacheFamilyOK38 (main37Ctx point L) L F₀ m → (∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) →
    SafeAtG (BaselineEntry37 point) prog m

public theorem round38Type_safeI {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round38TypeSafe Ready bfs T round38Type := by
  intro hbfs n point L padS u j t p Sb x₃ prow crow F₀ m npos hp hΔ cur bLo bHi plist pfacts
    hcrow c178 c182 c181 jc c183 cache calls
  exact round38Type_safe rep Cpos C1pos lin Tq hbfs npos hp hΔ cur bLo bHi plist pfacts hcrow
    c178 c182 c181 jc c183 cache calls

set_option maxHeartbeats 400000 in

public theorem pc38Types_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hS : Round38TypeSafe Ready bfs T typeProg)
    (hbfs : BfsSeeds74 Ready bfs T) {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (main37Ctx point L) L)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main37Ctx point L) u j)
      (pieceGround74 (main37Ctx point L) L p)
      (clipRow74 (main37Ctx point L) L j p .previousFull v) (prow v))
    (keep : PieceKeep37 (main37Ctx point L) L u j p Sb c ans prow m)
    (cur : Cur37 Ready (main37Ctx point L) L padS u j m)
    (cache : CacheFamilyOK38 (main37Ctx point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (BaselineEntry37 point) (pcTypes typeProg) m := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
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
  have cur₁ := cur37_of_parts cur f₀ (ready36_low hbfs cur.ready f₀ fun a h ↦ by omega)
    keep₁.1 fun a h ↦ by omega
  have cache₁ := cacheFamilyOK38_frame_low cache f₀ fun a h ↦ by omega
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ r, r ≤ (main37Ctx point L).σ ∧ Holds m' 183 r ∧
      Holds m' 182 ((main37Ctx point L).σ - r + 1) ∧
      PieceKeep37 (main37Ctx point L) L u j p Sb c ans prow m' ∧
      Cur37 Ready (main37Ctx point L) L padS u j m' ∧
      ∃ (tr : Fin (main37Ctx point L).σ → Type36Run n) (F : CacheFamily38),
        (∀ t : Fin (main37Ctx point L).σ, (t : ℕ) < (main37Ctx point L).σ - r →
          Type38Rec (Kof n) (main37Ctx point L) L Ps padS padD u j p t (tr t)) ∧
        (∀ t : Fin (main37Ctx point L).σ, (t : ℕ) + 1 = (main37Ctx point L).σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        CacheFamilyOK38 (main37Ctx point L) L F m' ∧
        PieceTouch38 L F₀ F p ((main37Ctx point L).σ - r))
    (by omega) (fun m' ⟨r, _, h183, _⟩ ↦ ⟨_, h183⟩) ?_ ?_
    ⟨(main37Ctx point L).σ, le_rfl, by rw [σ36]; vr_read, by rw [Nat.sub_self]; vr_read, keep₁,
      cur₁, fun _ ↦ pc36Empty, F₀, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega),
      cache₁, PieceTouch38.refl _ _ _ _⟩
  ·
    rintro m' v ⟨r, hr, h183, h182, keep', cur', tr, F, okd, slots, cache', touch'⟩ cell nz
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [h183] at cell
        exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
      · omega⟩
    have hlt : (main37Ctx point L).σ - (r + 1) < (main37Ctx point L).σ := by omega
    refine (PostOn.of_memSpec (pc38TypesBody_spec hT hbfs
      ⟨(main37Ctx point L).σ - (r + 1), hlt⟩ (r := r) npos hp hΔ bLo bHi pfacts
      keep' cur' (tr := tr) (fun t' h ↦ okd t' h) (fun t' h ↦ slots t' h) cache' touch' calls
      h182 h183)).mono ?_
    rintro m₂ ⟨-, rn, F₂, ok, l7, keep₂, cur₂, h182', h183', cache₂, touch₂, -, -⟩
    have e1 : (main37Ctx point L).σ - r = (main37Ctx point L).σ - (r + 1) + 1 := by omega
    refine ⟨r, by omega, h183', by rw [e1]; exact h182', keep₂, cur₂,
      Function.update tr ⟨(main37Ctx point L).σ - (r + 1), hlt⟩ rn, F₂, fun t'' h'' ↦ ?_,
      fun t'' h'' ↦ ?_, cache₂, by rw [e1]; exact touch₂⟩
    · by_cases hq : t'' = ⟨(main37Ctx point L).σ - (r + 1), hlt⟩
      · subst hq; rw [Function.update_self]; exact ok
      · rw [Function.update_of_ne hq]
        refine okd t'' ?_
        have : (t'' : ℕ) ≠ (main37Ctx point L).σ - (r + 1) := fun e ↦ hq (Fin.ext e)
        omega
    · have hq : t'' = ⟨(main37Ctx point L).σ - (r + 1), hlt⟩ :=
        Fin.ext (by show (t'' : ℕ) = (main37Ctx point L).σ - (r + 1); omega)
      subst hq
      rw [Function.update_self]
      exact l7
  ·
    rintro m' v ⟨r, hr, h183, h182, keep', cur', tr, F, okd, slots, cache', touch'⟩ cell nz
    obtain ⟨-, plist', c176', c178', -, c181', -⟩ := keep'
    have tlt : (main37Ctx point L).σ - r < (main37Ctx point L).σ := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0
        rw [h183] at cell
        exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
      · omega
    obtain ⟨t, ht⟩ : ∃ t : Fin (main37Ctx point L).σ, (t : ℕ) = (main37Ctx point L).σ - r :=
      ⟨⟨_, tlt⟩, rfl⟩
    have touchT : PieceTouch38 L F₀ F p t := by rw [ht]; exact touch'
    exact SafeAtG.seq (hS hbfs point L padS u j t p Sb r prow (prevCum38 tr t) F m' npos hp hΔ
      cur' bLo bHi plist' pfacts
      (pc38_prem t (fun t' h ↦ okd t' (by omega)) (fun t' h ↦ slots t' (by omega)))
      c178' (by rw [ht]; exact h182) c181' c176' h183 cache'
      (fun g ↦ by rw [touchT.cur g]; exact calls _ _)) (P := fun _ ↦ True)
      (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem piece38Of_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round38TypeSpec Ready bfs T typeProg Kof cg) (hS : Round38TypeSafe Ready bfs T typeProg)
    (hbfs : BfsSeeds74 Ready bfs T)
    {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (c176 : Holds m ctl74Round j) (_hans : ans < 2 ^ wordWidth 96 n) (npos : 0 < n)
    (hp : p ∈ selected35 (main37Ctx point L) L)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (cur : Cur37 Ready (main37Ctx point L) L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main37Ctx point L) u j)
      (pieceGround74 (main37Ctx point L) L p)
      (clipRow74 (main37Ctx point L) L j p .previousFull v) (prow v))
    (_cLo : bankTable74 n ≤ c)
    (_cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (c178 : Holds m ctl74Piece p) (c181 : Holds m ctl74PieceBase Sb)
    (c180 : Holds m ctl74NextCur c) (c208 : Holds m dir74Ans ans)
    (cache : CacheFamilyOK38 (main37Ctx point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (BaselineEntry37 point) (piece38Of typeProg) m := by
  have hbig := word_big n
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have K := cur.keep
  obtain ⟨rF, hjw⟩ := pc_rFits35 K.static npos hp j
  have keep0 : PieceKeep37 (main37Ctx point L) L u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece38Of piece37Of pieceWith

  refine SafeAtG.bind (pc38Types_spec (Ps := Ps) (padD := padD) hT hbfs npos hp hΔ bLo bHi
      pfacts keep0 cur cache calls)
    (pc38Types_safe (Ps := Ps) (padD := padD) hT hS hbfs npos hp hΔ bLo bHi pfacts keep0 cur
      cache calls) ?_
  rintro k₁ m₁ ⟨-, -, -, -, -, ⟨K₁, plist₁, h176₁, h178₁, -, h181₁, -⟩, -, c182₁, -⟩

  have h2 := cv37P2_spec K₁ hp (le_trans (Nat.le_add_right _ _) bLo) bHi plist₁
    pfacts h178₁ c182₁ h181₁
  refine SafeAtG.bind h2 (SafeAtG.of_realFree_memSpec rfl h2) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, -, -, scr13, -, st₂, -⟩, -, f₂, -⟩
  have g2 : ∀ a x, Holds m₁ a x → 176 ≤ a ∧ a < 182 → Holds m₂ a x := fun a x h ha ↦
    (f₂.read (by omega) fun hw ↦ by have := cw2_num n a hw; omega).trans h

  have h3 := pc31Step13_spec st₂ j p (ordC33 (main37Ctx point L) u j
    (lastType (main37Ctx point L))) o13 cn13 l13 (by omega) (g2 _ _ h176₁ (by omega))
    (g2 _ _ h178₁ (by omega)) scr13
  exact SafeAtG.seq (SafeAtG.of_realFree_memSpec rfl h3) (P := fun _ ↦ True)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (by decide)

public theorem piece38_safe {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (c176 : Holds m ctl74Round j) (hans : ans < 2 ^ wordWidth 96 n) (npos : 0 < n)
    (hp : p ∈ selected35 (main37Ctx point L) L)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (cur : Cur37 Ready (main37Ctx point L) L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (main37Ctx point L) u j)
      (pieceGround74 (main37Ctx point L) L p)
      (clipRow74 (main37Ctx point L) L j p .previousFull v) (prow v))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (c178 : Holds m ctl74Piece p) (c181 : Holds m ctl74PieceBase Sb)
    (c180 : Holds m ctl74NextCur c) (c208 : Holds m dir74Ans ans)
    (cache : CacheFamilyOK38 (main37Ctx point L) L F₀ m)
    (calls : ∀ t g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (BaselineEntry37 point) piece38 m :=
  piece38Of_safe (cg := 0) (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ [])
    (round38Type_meets rep Cpos C1pos lin Tq Ready bfs T)
    (round38Type_safeI rep Cpos C1pos lin Tq Ready bfs T) hbfs c176 hans npos hp hΔ cur bLo bHi
    plist pfacts cLo cHi c178 c181 c180 c208 cache calls

end Safe

end BeyondImp038Piece

#print axioms BeyondImp038Piece.piece38_eq
#print axioms BeyondImp038Piece.PieceTouch38.refl
#print axioms BeyondImp038Piece.PieceTouch38.cur
#print axioms BeyondImp038Piece.PieceTouch38.step
#print axioms BeyondImp038Piece.PieceTouch38.mono
#print axioms BeyondImp038Piece.PieceTouch38.calls_le
#print axioms BeyondImp038Piece.potP38_step
#print axioms BeyondImp038Piece.potP38_other_piece
#print axioms BeyondImp038Piece.round38Type_meets
#print axioms BeyondImp038Piece.prevCum38_update
#print axioms BeyondImp038Piece.round38TypeCost_crow
#print axioms BeyondImp038Piece.round38TypeCost_update_self
#print axioms BeyondImp038Piece.pc38TCost_sum
#print axioms BeyondImp038Piece.pc38_prem
#print axioms BeyondImp038Piece.pc38TypesBody_spec
#print axioms BeyondImp038Piece.pc38TypesLoop_spec
#print axioms BeyondImp038Piece.pc38Types_spec
#print axioms BeyondImp038Piece.pc38Back
#print axioms BeyondImp038Piece.round38PieceOf_spec
#print axioms BeyondImp038Piece.piece38_spec
#print axioms BeyondImp038Piece.round38Type_safeI
#print axioms BeyondImp038Piece.pc38Types_safe
#print axioms BeyondImp038Piece.piece38Of_safe
#print axioms BeyondImp038Piece.piece38_safe
