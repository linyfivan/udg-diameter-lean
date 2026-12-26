module

public import BeyondImp036RoundTypeAudit
public import BeyondImp035PieceAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp036Piece

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035DriverRd

section Frames

variable {n : ℕ}

@[expose] public def piece36 (bfs : Stmt) : Stmt := piece33Of (round36Type bfs)

public theorem piece36_eq (bfs : Stmt) : piece36 bfs = .seq (pcTypes (round36Type bfs))
    (.seq pc33Conv13 (.seq pc31Step13 (.seq pc31Merge pcFinish))) := rfl

private theorem hold36 {w a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

public theorem r36W_num (n a : ℕ) (h : round36TypeWrites n a) :
    a < 176 ∨ a = 181 ∨ a = 183 ∨ (185 ≤ a ∧ a < 192) ∨ (256 ≤ a ∧ a < 8 * seg n) ∨
      11 * seg n ≤ a := by
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have low := low_le_seg n
  have S := ty33_slots n
  obtain ⟨e8, e9, -, -, -, -, -⟩ := acc36_lay n
  have eS := (sv36_eq n).1
  rcases h with h | h
  · have := type33W_num n a h; omega
  · rcases h with h | h | h | h | h
    · have := type33W_num n a (ty33ClsW_facts n a h).2.1; omega
    · have := type33W_num n a (Or.inl (ty31CW_type n 3 a h)); omega
    · have := type33W_num n a (Or.inl (ty31CW_type n 4 a h)); omega
    · rcases h with h | h | h | h | h | h | h | h | h | h
      · have := type33W_num n a (Or.inl (ty31CW_type n 1 a h)); omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rcases h with h | h | h | h
        · have := local36_num n a h; omega
        · obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
          unfold build33Writes at h
          omega
        · obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
          omega
        · have := type33W_num n a (Or.inl (bt36CW_type n a h)); omega
      · unfold acc36W acc36W9 acc36W8 acc36Low at h
        omega
    · have := type33W_num n a ((ty33W_facts n a).2.2.1 h).1; omega

public theorem ready36_low {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (r : Ready n ctx m) (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ (256 ≤ a ∧ a < seg n) ∨ 5 * seg n ≤ a) : Ready n ctx m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have Fa := lay33_facts n
  have off : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a := fun a ha w ↦ by
    have := hW a w; omega
  refine hbfs.ready_frame ctx m m' r (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_)
    (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_)
  all_goals (try simp only [low74Dir, cstackBase] at l u)
  all_goals omega

public theorem ready36_ans {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    (ha : ReadyAnsFrame74 Ready) {ctx : Section74Context n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (r : Ready n ctx m) (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨ 5 * seg n ≤ a) :
    Ready n ctx m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have Fa := lay33_facts n
  have off : ∀ a, ((192 ≤ a ∧ a < 256) ∧ a ≠ 208) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a :=
    fun a ha w ↦ by have := hW a w; omega
  refine ha ctx m m' r (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_)
    (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_) (F.same fun i l u ↦ off i ?_)
  all_goals (try simp only [low74Dir, cstackBase, dir74Ans] at l u)
  all_goals omega

public theorem cur36_of_parts {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur36 Ready ctx L raw padS u j m) (F : FrameOn W m m') (r' : Ready n ctx m')
    (K' : Keep33 ctx L raw u j m') (hW : ∀ a, W a → a < 27 * seg n ∨ 30 * seg n ≤ a) :
    Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  refine ⟨r', K', fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by have := hW a w; omega⟩
  have := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n (show sparseSlot36 ((t : ℕ) + 1) ≤ 180 by omega)
    have := hW a w
    omega

@[expose] public def typesW36 (n a : ℕ) : Prop := round36TypeWrites n a ∨ a = 182 ∨ a = 183

@[expose] public def piece36Writes (n j p c a : ℕ) : Prop :=
  piece33Writes n j p c a ∨ round36TypeWrites n a

public theorem piece36Writes_round31 (n j p c a : ℕ) (hp : p < seg n)
    (h : piece36Writes n j p c a) : round31Writes n a := by
  rcases h with h | h
  · exact (writes33_sub_round31 n a).2.2.2.2.2.2.2 j p c hp h
  · exact round36TypeWrites_round31 n a h

public theorem typesW36_piece (n j p c a : ℕ) (h : typesW36 n a) : piece36Writes n j p c a := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl (typesW33_piece n j p c a (Or.inr h))

end Frames

section TypeSpec

variable {n : ℕ}

@[expose] public def Type36Rec (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type36Run n) : Prop :=
  r.Ok K ctx L u j p t ∧
    ((t : ℕ) = 0 → r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])) ∧
    (0 < (t : ℕ) →
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      ∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u))

@[expose] public def Round36TypeSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ selected35 ctx L → p ∈ Ps j → ctx.Δ ^ 2 ≤ n →
    depth33 ctx j < 2 ^ wordWidth 96 n → (∀ g, padD j g u = []) →
    Cur36 Ready ctx L raw padS u j m →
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
    MemSpec prog m fun k m' ↦ ∃ r : Type36Run n,
      Type36Rec (Kof n) ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      FrameOn (round36TypeWrites n) m m' ∧
      k ≤ round36TypeCost cg T ctx L raw Ps padS padD u j t p r

public theorem round36Type_meets {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round36TypeSpec Ready bfs T (round36Type bfs) (fun n ↦ queryConsts74 Tq C C1 ε n 1000) cg := by
  intro hbfs n ctx L raw Ps padS padD u j t p Sb x₃ prow crow m npos hp hpP hΔ hdep hpad cur bLo
    bHi plist pfacts hcrow c178 c182 c181 jc c183
  refine MemSpec.mono (round36Type_spec (Ps := Ps) (padD := padD) hcg rep Cpos C1pos lin Tq hbfs
    npos hp hpP hΔ hdep hpad cur bLo bHi plist pfacts hcrow c178 c182 c181 jc c183) ?_
  rintro k m' ⟨r, ok, l7, base, cur', jc', c183', h0, hpos, F, hk⟩
  exact ⟨r, ⟨ok, h0, hpos⟩, l7, base, cur', jc', c183', F, hk⟩

end TypeSpec

section Types

variable {n : ℕ}

@[expose] public noncomputable def pc36TCost (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n) (i : ℕ) : ℕ :=
  if h : i < ctx.σ then round36TypeCost cg T ctx L raw Ps padS padD u j ⟨i, h⟩ p (tr ⟨i, h⟩)
  else 0

public theorem pc36TCost_sum (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n) :
    ∑ i ∈ range ctx.σ, pc36TCost cg T ctx L raw Ps padS padD u j p tr i =
      ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [pc36TCost, t.isLt, ↓reduceDIte]

@[expose] public def pc36Empty : Type36Run n :=
  ⟨fun _ ↦ [], ⟨0, 0, fun _ ↦ []⟩, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ []⟩

set_option maxHeartbeats 4000000 in

public theorem pc36TypesBody_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round36TypeSpec Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) {r : ℕ} (npos : 0 < n)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hdep : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep33 ctx L raw u j p Sb c ans prow m) (cur : Cur36 Ready ctx L raw padS u j m)
    {tr : Fin ctx.σ → Type36Run n}
    (okd : ∀ t' : Fin ctx.σ, (t' : ℕ) < t → Type36Rec (Kof n) ctx L Ps padS padD u j p t' (tr t'))
    (slot7 : ∀ t' : Fin ctx.σ, (t' : ℕ) + 1 = t →
      RowList74 m (slotBase74 n 7) (L.pieceRows74 p (tr t').cum))
    (c182 : Holds m 182 ((t : ℕ) + 1)) (c183 : Holds m 183 (r + 1)) :
    MemSpec (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1))) m
      fun k m' ↦ ∃ rn : Type36Run n, Type36Rec (Kof n) ctx L Ps padS padD u j p t rn ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p rn.cum) ∧
        k ≤ round36TypeCost cg T ctx L raw Ps padS padD u j t p rn + 12 ∧
        PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
        Holds m' 182 ((t : ℕ) + 1 + 1) ∧ Holds m' 183 r ∧ FrameOn (typesW36 n) m m' := by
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
    have ok := (okd ⟨(t : ℕ) - 1, hlt⟩ (by show (t : ℕ) - 1 < t; omega)).1
    have pe : prevType31 t = ⟨(t : ℕ) - 1, hlt⟩ := Fin.ext rfl
    refine ⟨slot7 _ e, fun v hv ↦ ?_, ok.cum_bd⟩
    have hc := ok.cum v hv
    rw [e] at hc
    rw [pe]
    exact hc
  refine MemSpec.bind (hT hbfs ctx L raw Ps padS padD u j t p Sb (r + 1) prow
    (tr ⟨(t : ℕ) - 1, hlt⟩).cum m npos hp hpP hΔ hdep hpad cur bLo bHi plist pfacts prem c178 c182
    c181 c176 c183) ?_
  rintro k₁ m₁ ⟨rn, rec, l7, base₁, cur₁, jc₁, c183₁, f₁, hk₁⟩
  obtain ⟨-, lSb, c178₁, c182₁, c181₁⟩ := base₁
  have g : ∀ a v, Holds m a v → (a = 180 ∨ a = 208) → Holds m₁ a v :=
    fun a v h ha ↦ hold36 f₁ h (by omega) (fun w ↦ by have := r36W_num n a w; omega)
  mstep addConstCell_spec (show Holds m₁ 182 ((t : ℕ) + 1) from c182₁)
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read c183₁)
  have f₂ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m₁ (cellUpdate (cellUpdate m₁ 182
      (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  have keep₁ : PieceKeep33 ctx L raw u j p Sb c ans prow m₁ :=
    ⟨cur₁.keep, lSb, jc₁, c178₁, g _ _ c180 (by omega), c181₁, g _ _ c208 (by omega)⟩
  have keep₂ := keep₁.frame hSb f₂ fun a h ↦ by omega
  have cur₂ := cur36_of_parts cur₁ f₂ (ready36_low hbfs cur₁.ready f₂ fun a h ↦ by omega)
    keep₂.1 fun a h ↦ by omega
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  refine ⟨rn, rec, l7.of_same (f₂.same fun a l u h ↦ by omega), by omega, keep₂, cur₂, by vr_val,
    by vr_val, ?_⟩
  exact (f₁.mono fun a h ↦ Or.inl h).trans (f₂.mono fun a h ↦ Or.inr h)

set_option maxHeartbeats 4000000 in

public theorem pc36TypesLoop_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round36TypeSpec Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hdep : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : ∀ g, padD j g u = [])
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep33 ctx L raw u j p Sb c ans prow m) (cur : Cur36 Ready ctx L raw padS u j m)
    (c182 : Holds m 182 1) (c183 : Holds m 183 ctx.σ) :
    MemSpec (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1)
      (subConstCell 183 183 1)))) m fun k m' ↦ ∃ tr : Fin ctx.σ → Type36Run n,
        (∀ t, Type36Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k ≤ ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) +
          16 * ctx.σ + 3 ∧
        PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
        Holds m' 182 (ctx.σ + 1) ∧ FrameOn (typesW36 n) m m' := by
  have hbig := word_big n
  refine MemSpec.mono (MemSpec.whileCell_acc (N := ctx.σ) (a := 0)
    (fun r m' a ↦ r ≤ ctx.σ ∧ Holds m' 183 r ∧ Holds m' 182 (ctx.σ - r + 1) ∧
      PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
      FrameOn (typesW36 n) m m' ∧
      ∃ tr : Fin ctx.σ → Type36Run n,
        (∀ t : Fin ctx.σ, (t : ℕ) < ctx.σ - r →
          Type36Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        (∀ t : Fin ctx.σ, (t : ℕ) + 1 = ctx.σ - r →
          RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr t).cum)) ∧
        a ≤ ∑ i ∈ range (ctx.σ - r), pc36TCost cg T ctx L raw Ps padS padD u j p tr i +
          16 * (ctx.σ - r))
    (by omega) (fun r m' a h ↦ ⟨by have := h.1; have := keep.1.static.sigma_eq; omega, h.2.1⟩)
    ?_ ?_) ?_
  · rintro r m₁ a ⟨hr, h183, h182, keep₁, cur₁, f₁, tr, okd, slots, ha⟩
    have hlt : ctx.σ - (r + 1) < ctx.σ := by omega
    refine MemSpec.mono (pc36TypesBody_spec hT hbfs ⟨ctx.σ - (r + 1), hlt⟩ (r := r) npos hp hpP
      hΔ hdep hpad bLo bHi pfacts keep₁ cur₁ (tr := tr) (fun t' h ↦ okd t' h)
      (fun t' h ↦ slots t' h) h182 h183) ?_
    rintro k m₂ ⟨rn, ok, l7, cost, keep₂, cur₂, h182', h183', f₂⟩
    have e1 : ctx.σ - r = ctx.σ - (r + 1) + 1 := by omega
    refine ⟨by omega, h183', ?_, keep₂, cur₂, f₁.trans f₂,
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
          pc36TCost cg T ctx L raw Ps padS padD u j p
            (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) i =
          ∑ i ∈ range (ctx.σ - (r + 1)), pc36TCost cg T ctx L raw Ps padS padD u j p tr i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.mp hi
        have hiσ : i < ctx.σ := by omega
        unfold pc36TCost
        simp only [hiσ, ↓reduceDIte]
        rw [Function.update_of_ne (fun e ↦ by
          have := congrArg Fin.val e
          simp only at this
          omega)]
      have last : pc36TCost cg T ctx L raw Ps padS padD u j p
          (Function.update tr ⟨ctx.σ - (r + 1), hlt⟩ rn) (ctx.σ - (r + 1)) =
          round36TypeCost cg T ctx L raw Ps padS padD u j ⟨ctx.σ - (r + 1), hlt⟩ p rn := by
        unfold pc36TCost
        simp only [hlt, ↓reduceDIte, Function.update_self]
      rw [same, last]
      omega
  · refine ⟨le_rfl, c183, by rw [Nat.sub_self]; exact c182, keep, cur, FrameOn.refl _ _,
      fun _ ↦ pc36Empty, fun t h ↦ absurd h (by omega), fun t h ↦ absurd h (by omega), ?_⟩
    simp
  · rintro k m' ⟨a', ⟨-, -, h182, keep', cur', f', tr, okd, slots, ha⟩, hk⟩
    rw [Nat.sub_zero] at okd slots ha h182
    rw [pc36TCost_sum] at ha
    exact ⟨tr, fun t ↦ okd t t.isLt, slots (lastType ctx) (lastType_succ ctx), by omega, keep',
      cur', h182, f'⟩

set_option maxHeartbeats 4000000 in

public theorem pc36Types_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round36TypeSpec Ready bfs T typeProg Kof cg) (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hdep : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : ∀ g, padD j g u = [])
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep33 ctx L raw u j p Sb c ans prow m) (cur : Cur36 Ready ctx L raw padS u j m) :
    MemSpec (pcTypes typeProg) m fun k m' ↦ ∃ tr : Fin ctx.σ → Type36Run n,
        (∀ t, Type36Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
        RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum) ∧
        k ≤ ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) +
          16 * ctx.σ + 9 ∧
        PieceKeep33 ctx L raw u j p Sb c ans prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
        Holds m' 182 (ctx.σ + 1) ∧ FrameOn (typesW36 n) m m' := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := keep.1.static.sigma_eq
  have hSb := pc31_hSb bLo bHi
  unfold pcTypes
  mstep storeConstCell_spec (k := 1) (dst := 182)
  mstep storeConstCell_spec (k := 36) (dst := 183)
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have keep₁ := keep.frame hSb f₀ fun a h ↦ by omega
  have cur₁ := cur36_of_parts cur f₀ (ready36_low hbfs cur.ready f₀ fun a h ↦ by omega)
    keep₁.1 fun a h ↦ by omega
  refine MemSpec.mono (pc36TypesLoop_spec hT hbfs npos hp hpP hΔ hdep hpad bLo bHi pfacts keep₁
    cur₁ (by vr_read) (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨tr, ok, l7, cost, keep', cur', h182, f'⟩
  exact ⟨tr, ok, l7, by omega, keep', cur', h182,
    (f₀.mono fun a h ↦ by unfold typesW36; omega).trans f'⟩

end Types

section Main

variable {n : ℕ}

@[expose] public noncomputable def piece36Cost (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n)
    (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) : ℕ :=
  ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) +
    conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
      (ordC33 ctx u j (lastType ctx)) +
    ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
    cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)

@[expose] public def pc36Post (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (Kof : ℕ → RoundConsts74) (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (c ans : ℕ)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ (tr : Fin ctx.σ → Type36Run n) (o13 : Fin n → List (ℕ × ℕ))
      (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)),
      (∀ t, Type36Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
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
      Cur36 Ready ctx L raw padS u j m' ∧ FrameOn (piece36Writes n j p c) m m' ∧
      k ≤ piece36Cost cg T ctx L raw Ps padS padD u j p tr bdCost next

@[expose] public def Round36PieceSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → ReadyAnsFrame74 Ready →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    0 < n → p ∈ selected35 ctx L → p ∈ Ps j → ctx.Δ ^ 2 ≤ n →
    depth33 ctx j < 2 ^ wordWidth 96 n → (∀ g, padD j g u = []) →
    Cur36 Ready ctx L raw padS u j m →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    MemSpec prog m (pc36Post Ready Kof cg T ctx L raw Ps padS padD u j p c ans m)

set_option maxHeartbeats 16000000 in

public theorem pc36Back {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (ha : ReadyAnsFrame74 Ready)
    {Kof : ℕ → RoundConsts74} {cg : ℕ} (hcg : 2000 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {c ans K : ℕ} {m m₃ : Mem (wordWidth 96 n)}
    {tr : Fin ctx.σ → Type36Run n} {o13 : Fin n → List (ℕ × ℕ)}
    (st : Static74 m ctx L) (cur₃ : Cur36 Ready ctx L raw padS u j m₃)
    (hans : ans < 2 ^ wordWidth 96 n) (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (rF : ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n) (hjw : (j : ℕ) < 2 ^ wordWidth 96 n)
    (h176 : Holds m₃ 176 j) (h178 : Holds m₃ 178 p) (h180 : Holds m₃ 180 c)
    (h208 : Holds m₃ 208 ans) (r175 : Holds m₃ 175 (pieceGround74 ctx L p).card)
    (okT : ∀ t, Type36Rec (Kof n) ctx L Ps padS padD u j p t (tr t))
    (cn13 : ∀ v ∈ L.piece p, CanonicalRuns (o13 v) ∧
      ∀ x ∈ o13 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr13 : ∀ v ∈ L.piece p ∩ L.bd, LocalRuns (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o13 v))
    (l7 : RowList74 m₃ (slotBase74 n 7) (L.pieceRows74 p (tr (lastType ctx)).cum))
    (l9 : RowList74 m₃ (slotBase74 n 9) (L.pieceRows74 p (step13Row74 ctx L j p
      (ordC33 ctx u j (lastType ctx)) o13)))
    (F3 : FrameOn (piece36Writes n j p c) m m₃)
    (hK : K ≤ ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) +
        16 * ctx.σ + 9 +
        (conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) + cv33SetCost) +
      (∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s + 704 * (L.piece p).card + 221)) :
    MemSpec (.seq pc31Merge pcFinish) m₃ fun k m' ↦
      pc36Post Ready Kof cg T ctx L raw Ps padS padD u j p c ans m (K + k) m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  have kp₃ := cur₃.keep
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  set ord := ordC33 ctx u j (lastType ctx) with hord
  set outA := (tr (lastType ctx)).cum with hA
  set outB := step13Row74 ctx L j p ord o13 with hB
  have cumOk := (okT (lastType ctx)).1.cum
  have cumBd := (okT (lastType ctx)).1.cum_bd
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
    h156 h153 (hold36 f₆ h180 (by omega) (off6 _ (by omega))) hdr h159
    (hold36 f₆ r0₃ (by omega) (off6 _ (by omega)))
    (hold36 f₆ h176 (by omega) (off6 _ (by omega)))
    (hold36 f₆ h208 (by omega) (off6 _ (by omega)))) ?_
  rintro k₇ m₇ ⟨h180', h208', f₇, cost₇⟩
  have W67 : ∀ a, ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨ (B + c ≤ a ∧ a < B + seg n) ∨
      (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) →
      a < 192 ∨ (5 * seg n ≤ a ∧ a < 27 * seg n) := fun a h ↦ by
    unfold bankTable74 at cLo
    omega
  have kp₆ : Keep33 ctx L raw u j m₆ := keep33_piece kp₃ f₆ fun a h ↦ by
    have := W67 a h; omega
  have kp₇ : Keep33 ctx L raw u j m₇ := keep33_piece kp₆ f₇ fun a h ↦ by omega
  have cur₆ := cur36_of_parts cur₃ f₆
    (ready36_low hbfs cur₃.ready f₆ fun a h ↦ by have := W67 a h; omega) kp₆
    fun a h ↦ by have := W67 a h; omega
  have cur₇ := cur36_of_parts cur₆ f₇ (ready36_ans ha cur₆.ready f₇ fun a h ↦ by omega) kp₇
    fun a h ↦ by omega
  refine ⟨tr, o13, bdBound74 ctx L j p o13, fun v ↦ if v ∈ L.bd then outB v else outA v, okT,
    fun s hs ↦ ⟨(cn13 s (Finset.mem_inter.mp hs).1).1, (cn13 s (Finset.mem_inter.mp hs).1).2,
      lr13 s hs⟩, fun s _ ↦ le_rfl, fun v hv ↦ by
      beta_reduce; rw [ite_eq_right (Finset.mem_sdiff.mp hv).2],
    fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2, lrAll v hv⟩,
    (f₇.read (by omega) (by omega)).trans ptr,
    bankList.of_same (f₇.same fun a l u h ↦ by omega), ?_, ?_, cur₇, ?_, ?_⟩
  · show Holds m₇ 180 (c + rowListCells (L.pieceRows74 p fun v ↦
      if v ∈ L.bd then outB v else outA v))
    unfold rowListCells
    rw [lenG]
    simpa only [Nat.add_assoc] using h180'
  · show Holds m₇ 208 (max ans (pieceReadout74 ctx L j p))
    rw [← readout74_eq st j p _ _ lrAll shape ans]
    exact h208'
  · refine F3.trans ((f₆.mono fun a h ↦ Or.inl (Or.inl ?_)).trans
      (f₇.mono fun a h ↦ Or.inl (Or.inl ?_)))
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
    show K + (k₆ + k₇) ≤ ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) +
        conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          ord +
        ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p o13 s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          (if v ∈ L.bd then outB v else outA v).length)
    omega

set_option maxHeartbeats 16000000 in

public theorem round36PieceOf_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round36TypeSpec Ready bfs T typeProg Kof cg) (hcg : c31Const 450 300 ≤ cg) :
    Round36PieceSpec Ready bfs T (piece33Of typeProg) Kof cg := by
  intro hbfs ha n ctx L raw Ps padS padD u j p Sb c ans prow m c176 hans npos hp hpP hΔ hdep hpad
    cur bLo bHi plist pfacts cLo cHi c178 c181 c180 c208
  have hbig := word_big n
  have hcg2 : 2000 ≤ cg := by unfold c31Const at hcg; omega
  have K := cur.keep
  have σ36 := K.static.sigma_eq
  have st := K.static
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨rF, hjw⟩ := pc_rFits35 st npos hp j
  have hSb := pc31_hSb bLo bHi
  have keep0 : PieceKeep33 ctx L raw u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece33Of pc33Conv13

  refine MemSpec.bind (pc36Types_spec hT hbfs npos hp hpP hΔ hdep hpad bLo bHi pfacts keep0
    cur) ?_
  rintro k₁ m₁ ⟨tr, okT, l7, cost₁, keep₁, cur₁, c182₁, f₁⟩
  obtain ⟨K₁, plist₁, h176₁, h178₁, h180₁, h181₁, h208₁⟩ := keep₁
  have cumOk := (okT (lastType ctx)).1.cum
  have cumBd := (okT (lastType ctx)).1.cum_bd
  have cumShape : ∀ v ∈ L.piece p, CanonicalRuns ((tr (lastType ctx)).cum v) ∧
      ∀ x ∈ (tr (lastType ctx)).cum v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cumBd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨a1, a2, -⟩ := cumOk v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a1, a2⟩
  have cells7 := type74_cells st cumShape

  refine MemSpec.bind (cv35P2_spec (cg := cg) hcg K₁ hp (le_trans (Nat.le_add_right _ _) bLo)
    bHi plist₁ pfacts h178₁ c182₁ h181₁) ?_
  rintro k₂ m₂ ⟨o13, ⟨l13, cn13, lr13, -, scr13, r13, st₂, -⟩, K₂, f₂, cost₂⟩
  have g2 : ∀ a v, Holds m₁ a v → ((176 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₂ a v :=
    fun a v h ha ↦ hold36 f₂ h (by omega) (fun hw ↦ by have := cw2_num n a hw; omega)
  have l7₂ := l7.of_same (f₂.same fun a l u h ↦ by have := cw2_num n a h; omega)
  have cur₂ := cur36_type33_frame hbfs cur₁ (f₂.mono fun a h ↦ Or.inl (ty31CW_type n 2 a h))
    K₂.static K₂.posClean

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
  have cur₃ := cur36_of_parts cur₂ f₃
    (ready36_low hbfs cur₂.ready f₃ fun a h ↦ by have := W3 a h; omega) kp₃
    fun a h ↦ by have := W3 a h; omega
  have g3 : ∀ a v, Holds m₂ a v → ((175 ≤ a ∧ a < 182) ∨ a = 208) → Holds m₃ a v :=
    fun a v h ha ↦ hold36 f₃ h (by omega) (fun hw ↦ by have := W3 a hw; omega)
  have l7₃ := l7₂.of_same (f₃.same fun a l u h ↦ by have := W3 a h; omega)
  have F3 : FrameOn (piece36Writes n j p c) m m₃ :=
    (f₁.mono fun a h ↦ typesW36_piece n j p c a h).trans
      ((f₂.mono fun a h ↦ Or.inl (cw2_piece n j p c a h)).trans
        (f₃.mono fun a h ↦ Or.inl (s13W_piece33 n j p c a h)))

  refine MemSpec.mono (pc36Back (K := k₁ + (k₂ + k₃)) hbfs ha hcg2 st cur₃ hans cLo cHi rF hjw
    (g3 _ _ (g2 _ _ h176₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h178₁ (by omega)) (by omega))
    (g3 _ _ (g2 _ _ h180₁ (by omega)) (by omega)) (g3 _ _ (g2 _ _ h208₁ (by omega)) (by omega))
    (g3 _ _ r13 (by omega)) okT cn13 lr13 l7₃ l9 F3 (by omega)) ?_
  intro k m' h
  rwa [show k₁ + (k₂ + (k₃ + k)) = k₁ + (k₂ + k₃) + k by omega]

public theorem piece36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) :
    Round36PieceSpec Ready bfs T (piece36 bfs) (fun n ↦ queryConsts74 Tq C C1 ε n 1000) cg :=
  round36PieceOf_spec (round36Type_meets hcg rep Cpos C1pos lin Tq Ready bfs T) hcg

end Main

section Ledger

variable {n : ℕ}

@[expose] public noncomputable def piece36Extra (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (tr : Fin ctx.σ → Type36Run n) (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) : ℕ :=
  ∑ t : Fin ctx.σ, round36TypeExtra cg T ctx L u j t p (tr t) +
    ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
    cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)

public theorem piece36_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type36Run n)
    (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) :
    piece36Cost cg T ctx L raw Ps padS padD u j p tr bdCost next ≤
      piece36Calls ctx L ctx.Δ u j p (fun t b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) +
      piece36Extra cg T ctx L u j p tr bdCost next := by
  have h1 : ∑ t : Fin ctx.σ, round36TypeCost cg T ctx L raw Ps padS padD u j t p (tr t) ≤
      ∑ t : Fin ctx.σ, (type36Calls ctx L ctx.Δ u j p t
          (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
          (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) +
        round36TypeExtra cg T ctx L u j t p (tr t)) :=
    Finset.sum_le_sum fun t _ ↦ round36Type_reconcile cg T ctx L hv raw Ps padS padD u j t p (tr t)
  rw [Finset.sum_add_distrib] at h1
  have m2 := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p .previousFull
    (L.piece p ∩ L.bd) (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx))
  dsimp only [piece36Cost, piece36Calls, piece36Extra]
  omega

public theorem pc36Post_reconcile {point : Fin n → ℝ × ℝ}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {Kof : ℕ → RoundConsts74} {cg : ℕ} {T : ℕ → ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} (hv : L.Valid point ctx.Δ)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {c ans k : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : pc36Post Ready Kof cg T ctx L raw Ps padS padD u j p c ans m k m') :
    ∃ (tr : Fin ctx.σ → Type36Run n) (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)),
      (∀ t, Type36Rec (Kof n) ctx L Ps padS padD u j p t (tr t)) ∧
      k ≤ piece36Calls ctx L ctx.Δ u j p (fun t b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
          (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) +
        piece36Extra cg T ctx L u j p tr bdCost next := by
  obtain ⟨tr, -, bdCost, next, ok, -, -, -, -, -, -, -, -, -, -, hk⟩ := h
  exact ⟨tr, bdCost, next, ok,
    hk.trans (piece36_reconcile cg T ctx L hv raw Ps padS padD u j p tr bdCost next)⟩

end Ledger

end BeyondImp036Piece

#print axioms BeyondImp036Piece.piece36_eq
#print axioms BeyondImp036Piece.r36W_num
#print axioms BeyondImp036Piece.ready36_low
#print axioms BeyondImp036Piece.ready36_ans
#print axioms BeyondImp036Piece.cur36_of_parts
#print axioms BeyondImp036Piece.piece36Writes_round31
#print axioms BeyondImp036Piece.typesW36_piece
#print axioms BeyondImp036Piece.round36Type_meets
#print axioms BeyondImp036Piece.pc36TCost_sum
#print axioms BeyondImp036Piece.pc36TypesBody_spec
#print axioms BeyondImp036Piece.pc36TypesLoop_spec
#print axioms BeyondImp036Piece.pc36Types_spec
#print axioms BeyondImp036Piece.pc36Back
#print axioms BeyondImp036Piece.round36PieceOf_spec
#print axioms BeyondImp036Piece.piece36_spec
#print axioms BeyondImp036Piece.piece36_reconcile
#print axioms BeyondImp036Piece.pc36Post_reconcile
