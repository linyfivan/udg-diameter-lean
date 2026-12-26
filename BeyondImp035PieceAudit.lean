module

public import BeyondImp033PieceAudit
public import BeyondImp035TypeAudit
public import BeyondImp035DriverRdAudit
import all BeyondImp033PieceAudit

namespace BeyondImp035Piece

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sel BeyondImp033Q5 BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev
  BeyondImp033Expect BeyondImp033Call BeyondImp033Type BeyondImp033Piece BeyondImp035Partition
  BeyondImp035Call BeyondImp035Spec BeyondImp035Type BeyondImp035DriverRd

section Ports

variable {n : ℕ}

public theorem pc35TypesBody_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round35TypeSpec typeProg Kof cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (t : Fin ctx.σ) {r : ℕ} (npos : 0 < n)
    (hp : p ∈ selected35 ctx L)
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

public theorem pc35TypesLoop_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round35TypeSpec typeProg Kof cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L)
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
    refine MemSpec.mono (pc35TypesBody_spec hT ⟨ctx.σ - (r + 1), hlt⟩ (r := r) npos hp bLo bHi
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

public theorem pc35Types_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round35TypeSpec typeProg Kof cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hp : p ∈ selected35 ctx L)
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
  refine MemSpec.mono (pc35TypesLoop_spec hT npos hp bLo bHi pfacts keep₁ (by vr_read)
    (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨tr, ok, l7, cost, keep', h182, f'⟩
  exact ⟨tr, ok, l7, by omega, keep', h182,
    (f₀.mono fun a h ↦ by unfold typesW33; omega).trans f'⟩

public theorem round35PieceOf_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (hT : Round35TypeSpec typeProg Kof cg) (hcg : c31Const 450 300 ≤ cg) :
    Round35PieceSpec (piece33Of typeProg) Kof cg := by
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
  obtain ⟨rF, hjw⟩ := pc_rFits35 st npos hp j
  have hSb := pc31_hSb bLo bHi
  have keep0 : PieceKeep33 ctx L raw u j p Sb c ans prow m :=
    ⟨K, plist, c176, c178, c180, c181, c208⟩
  unfold piece33Of pc33Conv13

  refine MemSpec.bind (pc35Types_spec hT npos hp bLo bHi pfacts keep0) ?_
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

  refine MemSpec.bind (cv35P2_spec (cg := cg) hcg K₁ hp (le_trans (Nat.le_add_right _ _) bLo)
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

public theorem round35Piece_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) :
    Round35PieceSpec piece33 (fun n ↦ queryConsts74 T C C1 ε n 1000) cg :=
  round35PieceOf_spec (round35Type_spec hcg rep Cpos C1pos lin T) hcg

public theorem round35Piece_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ (T : ℕ → ℕ) (cg : ℕ), c31Const 450 300 ≤ cg →
      Round35PieceSpec piece33 (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  obtain ⟨C, C1, Cpos, C1pos, h⟩ := round35Type_constants ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T cg hcg ↦ round35PieceOf_spec (h T cg hcg) hcg⟩

public theorem round35PieceSpec_iff (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Round35PieceSpec prog Kof cg ↔
      ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
        (j : Fin ctx.rounds) (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ))
        (m : Mem (wordWidth 96 n)),
        Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
        0 < n → p ∈ selected35 ctx L → Keep33 ctx L raw u j m →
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

end Ports

end BeyondImp035Piece

#print axioms BeyondImp035Piece.pc35TypesBody_spec
#print axioms BeyondImp035Piece.pc35TypesLoop_spec
#print axioms BeyondImp035Piece.pc35Types_spec
#print axioms BeyondImp035Piece.round35PieceOf_spec
#print axioms BeyondImp035Piece.round35Piece_spec
#print axioms BeyondImp035Piece.round35Piece_constants
#print axioms BeyondImp035Piece.round35PieceSpec_iff
