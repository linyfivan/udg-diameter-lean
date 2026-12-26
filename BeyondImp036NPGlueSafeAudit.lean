module

public import BeyondImp036RoundTypeAudit
public import BeyondImp033NPSafeAudit

set_option autoImplicit false

namespace BeyondImp036NPGlueSafe

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType

section Helpers

variable {w : ℕ}

public theorem cellUpdate_cellUpdate (m : Mem w) (a : ℕ) (x y : Value w) :
    cellUpdate (cellUpdate m a x) a y = cellUpdate m a y := by
  funext b
  unfold cellUpdate
  by_cases h : b = BitVec.ofNat w a <;> simp [h]

public theorem SafeAtG.of_realFree_memSpec_seqLeft {U : Catalogue w} {a d : Stmt} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (hf : a.RealFree = true) (hs : MemSpec (.seq a d) m Q) :
    SafeAtG U a m :=
  SafeAtG.of_realFree_erased hf fun tape c _ _ _ _ _ ↦ by
    obtain ⟨k, out, run, -⟩ := hs tape c (Store.erasedRegs m) rfl
    cases run with
    | seqNormal r₁ _ => exact ⟨_, _, r₁⟩

public theorem subConstCell_realFree (dst aSlot k : ℕ) :
    (subConstCell dst aSlot k).RealFree = true := rfl

public theorem whileCell_realFree (slot : ℕ) (body : Stmt) :
    (whileCell slot body).RealFree = body.RealFree := by
  show ((loadRankArcControl 6 7 slot).RealFree &&
    (body.RealFree && (loadRankArcControl 6 7 slot).RealFree)) = body.RealFree
  rw [loadRankArcControl_realFree]
  cases body.RealFree <;> rfl

end Helpers

section Disp

public theorem disp36_safe_exact {w scr cell i : ℕ} {U : Catalogue w} {f : ℕ → Stmt} :
    ∀ (c lo : ℕ) {m : Mem w}, Holds m cell i → lo ≤ i → i < lo + c →
      scr ≠ cell → scr < 2 ^ w → cell < 2 ^ w → lo + c ≤ 2 ^ w →
      SafeAtG U (f i) (cellUpdate m scr (.word (BitVec.ofNat w 0))) →
      SafeAtG U (disp36 scr cell f lo c) m := by
  intro c
  induction c with
  | zero => intro lo m _ h1 h2; omega
  | succ c ih =>
    intro lo m hc h1 h2 hne hs hcl hfit hf
    rw [disp36]
    have sub := subConstCell_spec (dst := scr) (aSlot := cell) (k := lo) (a := i) hc hcl
      (by omega) hs h1
    refine SafeAtG.bind sub (SafeAtG.of_realFree_memSpec (subConstCell_realFree _ _ _) sub) ?_
    rintro k₀ m₁ ⟨-, rfl⟩
    refine SafeAtG.iteCell hs (cellUpdate_same _ _ _) (fun hz ↦ ?_) (fun hnz ↦ ?_)
    · have e : i = lo := by
        by_contra hne'
        exact ofNat_word_ne_zero (w := w) (a := i - lo) (by omega) (by omega) hz
      subst e
      rw [Nat.sub_self]
      exact hf
    · have lt : lo < i := by
        rcases Nat.eq_or_lt_of_le h1 with e | lt
        · subst e
          exact absurd (by simp) hnz
        · exact lt
      have hc₁ : Holds (cellUpdate m scr (.word (BitVec.ofNat w (i - lo)))) cell i := by
        show cellUpdate m scr _ (BitVec.ofNat w cell) = _
        rw [cellUpdate_other _ _ hcl hs (Ne.symm hne)]
        exact hc
      refine ih (lo + 1) hc₁ (by omega) (by omega) hne hs hcl (by omega) ?_
      rw [cellUpdate_cellUpdate]
      exact hf

public theorem disp36_safe {w scr cell i : ℕ} {U : Catalogue w} {f : ℕ → Stmt} (c lo : ℕ)
    {m : Mem w} (hc : Holds m cell i) (h1 : lo ≤ i) (h2 : i < lo + c) (hne : scr ≠ cell)
    (hs : scr < 2 ^ w) (hcl : cell < 2 ^ w) (hfit : lo + c ≤ 2 ^ w)
    (hf : ∀ m' : Mem w, FrameOn (fun a ↦ a = scr) m m' → SafeAtG U (f i) m') :
    SafeAtG U (disp36 scr cell f lo c) m :=
  disp36_safe_exact c lo hc h1 h2 hne hs hcl hfit (hf _ (frame_single rfl hs))

public theorem disp36Rest_safe_exact {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {t : ℕ}
    (hc : Holds m 151 t) (h1 : 1 ≤ t) (h2 : t < 36) (hw : 151 < 2 ^ w)
    (hf : SafeAtG U (ty36RestN bfs t) (cellUpdate m 150 (.word (BitVec.ofNat w 0)))) :
    SafeAtG U (disp36Rest bfs) m :=
  disp36_safe_exact 35 1 hc h1 (by omega) (by decide) (by omega) hw (by omega) hf

public theorem disp36Rest_safe {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {t : ℕ}
    (hc : Holds m 151 t) (h1 : 1 ≤ t) (h2 : t < 36) (hw : 151 < 2 ^ w)
    (hf : ∀ m' : Mem w, FrameOn (fun a ↦ a = 150) m m' → SafeAtG U (ty36RestN bfs t) m') :
    SafeAtG U (disp36Rest bfs) m :=
  disp36_safe 35 1 hc h1 (by omega) (by decide) (by omega) hw (by omega) hf

public theorem disp36Rest_safe_fin {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {σ : ℕ}
    {t : Fin σ} (hc : Holds m 151 t) (h1 : 1 ≤ (t : ℕ)) (h2 : (t : ℕ) < 36) (hw : 151 < 2 ^ w)
    (hf : ∀ m' : Mem w, FrameOn (fun a ↦ a = 150) m m' → SafeAtG U (ty36Rest bfs t) m') :
    SafeAtG U (disp36Rest bfs) m :=
  disp36Rest_safe hc h1 h2 hw fun m' F ↦ (ty36RestN_eq bfs t).symm ▸ hf m' F

public theorem ty36Tail_safe_exact {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {τ : ℕ}
    (hc : Holds m 182 τ) (h1 : 1 ≤ τ) (h2 : τ ≤ 36) (hw : 182 < 2 ^ w)
    (hT1 : τ = 1 → SafeAtG U cv33T3d (cellUpdate m 151 (.word (BitVec.ofNat w 0))))
    (hT2 : 2 ≤ τ → SafeAtG U (ty36RestN bfs (τ - 1))
      (cellUpdate (cellUpdate m 151 (.word (BitVec.ofNat w (τ - 1)))) 150
        (.word (BitVec.ofNat w 0)))) :
    SafeAtG U (ty36Tail bfs) m := by
  unfold ty36Tail
  have sub := subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := τ) hc hw (by omega)
    (by omega) h1
  refine SafeAtG.bind sub (SafeAtG.of_realFree_memSpec (subConstCell_realFree _ _ _) sub) ?_
  rintro k₀ m₁ ⟨-, rfl⟩
  refine SafeAtG.iteCell (by omega) (cellUpdate_same _ _ _) (fun hz ↦ ?_) (fun hnz ↦ ?_)
  · have e : τ = 1 := by
      by_contra hne'
      exact ofNat_word_ne_zero (w := w) (a := τ - 1) (by omega) (by omega) hz
    subst e
    exact hT1 rfl
  · have e : 2 ≤ τ := by
      by_contra hne'
      have : τ = 1 := by omega
      subst this
      exact hnz (by simp)
    refine disp36Rest_safe_exact (t := τ - 1) (cellUpdate_same _ _ _) (by omega) (by omega)
      (by omega) (hT2 e)

public theorem ty36Tail_safe {w : ℕ} {U : Catalogue w} {bfs : Stmt} {m : Mem w} {τ : ℕ}
    (hc : Holds m 182 τ) (h1 : 1 ≤ τ) (h2 : τ ≤ 36) (hw : 182 < 2 ^ w)
    (hT1 : τ = 1 → ∀ m' : Mem w, FrameOn (fun a ↦ a = 151) m m' → SafeAtG U cv33T3d m')
    (hT2 : 2 ≤ τ → ∀ m' : Mem w, FrameOn (fun a ↦ a = 150 ∨ a = 151) m m' →
      Holds m' 151 (τ - 1) → SafeAtG U (ty36RestN bfs (τ - 1)) m') :
    SafeAtG U (ty36Tail bfs) m := by
  refine ty36Tail_safe_exact hc h1 h2 hw (fun e ↦ hT1 e _ (frame_single rfl (by omega)))
    (fun e ↦ hT2 e _ ?_ ?_)
  · exact ((frame_single rfl (by omega)).mono fun a h ↦ Or.inr h).trans
      ((frame_single rfl (by omega)).mono fun a h ↦ Or.inl h)
  · show cellUpdate _ 150 _ (BitVec.ofNat w 151) = _
    rw [cellUpdate_other _ _ (by omega) (by omega) (by decide), cellUpdate_same]

end Disp

section Glue

variable {n : ℕ}

public theorem svCtl36_realFree : svCtl36.RealFree = true := rfl
public theorem rsCtl36_realFree : rsCtl36.RealFree = true := rfl
public theorem ldG36_realFree : ldG36.RealFree = true := rfl
public theorem flag36_realFree : flag36.RealFree = true := rfl
public theorem ordCells36_realFree : ordCells36.RealFree = true := rfl
public theorem acc36Init_realFree : acc36Init.RealFree = true := rfl
public theorem acc36Append_realFree : acc36Append.RealFree = true := rfl
public theorem acc36Export_realFree : acc36Export.RealFree = true := rfl
public theorem save36_realFree : save36.RealFree = true := rfl
public theorem scanD36_realFree (gC : ℕ) : (scan36 (setTD gC) tstD).RealFree = true := rfl
public theorem scanS36_realFree : (scan36 setTS tstS).RealFree = true := rfl

public theorem scan36_realFree {setT tst : Stmt} (h1 : setT.RealFree = true)
    (h2 : tst.RealFree = true) : (scan36 setT tst).RealFree = true := by
  show (sc36Setup.RealFree && (setT.RealFree && (whileCell 47 (sc36Body tst)).RealFree)) = true
  rw [whileCell_realFree, h1]
  show (sc36Setup.RealFree && (true && (sc36A.RealFree && (tst.RealFree && sc36B.RealFree)))) =
    true
  rw [h2]
  rfl

public theorem svCtl36_safe {U : Catalogue (wordWidth 96 n)} {m : Mem (wordWidth 96 n)}
    (dx : Dir31Extra m n) (c193 : Holds m 193 n) {x₁ x₂ x₃ : ℕ} (h175 : Holds m 175 x₁)
    (h181 : Holds m 181 x₂) (h183 : Holds m 183 x₃) : SafeAtG U svCtl36 m :=
  SafeAtG.of_realFree_memSpec svCtl36_realFree (svCtl36_spec dx c193 h175 h181 h183)

public theorem rsCtl36_safe {U : Catalogue (wordWidth 96 n)} {m : Mem (wordWidth 96 n)}
    (dx : Dir31Extra m n) (c193 : Holds m 193 n) {x₁ x₂ x₃ : ℕ} (h₁ : Holds m (sv36 n) x₁)
    (h₂ : Holds m (sv36 n + 1) x₂) (h₃ : Holds m (sv36 n + 2) x₃) : SafeAtG U rsCtl36 m :=
  SafeAtG.of_realFree_memSpec rsCtl36_realFree (rsCtl36_spec dx c193 h₁ h₂ h₃)

public theorem ldG36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count}
    (c178 : Holds m 178 p) : SafeAtG U ldG36 m :=
  SafeAtG.of_realFree_memSpec ldG36_realFree (ldG36_spec st c178)

public theorem flag36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    {g : Fin L.G} (c181 : Holds m 181 g) : SafeAtG U flag36 m :=
  SafeAtG.of_realFree_memSpec flag36_realFree (flag36_spec st hΔ c181)

public theorem scan36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    {p : Fin L.count} (c178 : Holds m 178 p) {j τ : ℕ}
    (words : RouteWords33 ctx L j τ p (lay33Route n) m)
    {I S : Finset (Fin n)} (hIP : I ⊆ L.piece p)
    (hsel : ∀ v ∈ L.piece p, v ∈ I ↔ routeCode33 (route33 ctx L j τ p v) = 3 ∧ v ∈ S)
    {setT tst : Stmt} {c43 c44 c45 cT : ℕ}
    (hset : ∀ m₁ : Mem (wordWidth 96 n), FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m₁ →
      Holds m₁ 40 (regionBase n .staticData + 16) → Holds m₁ 41 (n + 1) →
      MemSpec setT m₁ fun k m₂ ↦ Holds m₂ 43 c43 ∧ Holds m₂ 44 c44 ∧ Holds m₂ 45 c45 ∧
        FrameOn (fun a ↦ 43 ≤ a ∧ a < 46) m₁ m₂ ∧ k ≤ cT)
    (htst : ∀ (m₁ : Mem (wordWidth 96 n)) (v : Fin n), Static74 m₁ ctx L → Holds m₁ 193 n →
      Holds m₁ 43 c43 → Holds m₁ 44 c44 → Holds m₁ 45 c45 → Holds m₁ 54 v →
      MemSpec tst m₁ fun k m₂ ↦ Holds m₂ 57 (if v ∈ S then 1 else 0) ∧
        FrameOn (fun a ↦ 57 ≤ a ∧ a < 60) m₁ m₂ ∧ k ≤ 60)
    (hfT : setT.RealFree = true) (hft : tst.RealFree = true) :
    SafeAtG U (scan36 setT tst) m :=
  SafeAtG.of_realFree_memSpec (scan36_realFree hfT hft)
    (scan36_spec st dx c178 words hIP hsel hset htst)

public theorem scanD36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    {p : Fin L.count} (c178 : Holds m 178 p) {j τ : ℕ}
    (words : RouteWords33 ctx L j τ p (lay33Route n) m) {gC : ℕ} {g : Fin L.G}
    (hgC : 60 ≤ gC ∧ gC < 256) (cgC : Holds m gC g) (hg : DenseGrp L ctx.Δ g) :
    SafeAtG U (scan36 (setTD gC) tstD) m :=
  SafeAtG.of_realFree_memSpec (scanD36_realFree gC)
    (scanD36_spec st dx c178 words hgC cgC hg)

public theorem scanS36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    {p : Fin L.count} (c178 : Holds m 178 p) {j τ : ℕ}
    (words : RouteWords33 ctx L j τ p (lay33Route n) m) (hΔ : ctx.Δ ^ 2 ≤ n) :
    SafeAtG U (scan36 setTS tstS) m :=
  SafeAtG.of_realFree_memSpec scanS36_realFree (scanS36_spec st dx c178 words hΔ)

public theorem ordCells36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    (dx : Dir31Extra m n) : SafeAtG U ordCells36 m :=
  SafeAtG.of_realFree_memSpec ordCells36_realFree (ordCells36_spec st dx)

public theorem acc36Init_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) : SafeAtG U acc36Init m :=
  SafeAtG.of_realFree_memSpec acc36Init_realFree (acc36Init_spec st p c178)

public theorem acc36Append_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) {rows : List (List (ℕ × ℕ))} (hlen : rows.length = (L.piece p).card)
    (src : RowList74 m (slotBase74 n 8) rows) {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur)
    (cap : cur + 3 * runsBefore rows rows.length ≤ acc36Base n + seg n) :
    SafeAtG U acc36Append m :=
  SafeAtG.of_realFree_memSpec acc36Append_realFree
    (acc36Append_spec st p c178 hlen src acc cap)

public theorem acc36Export_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur) (cap : cur ≤ acc36Base n + seg n) :
    SafeAtG U acc36Export m :=
  SafeAtG.of_realFree_memSpec acc36Export_realFree (acc36Export_spec st p c178 acc cap)

public theorem save36_safe {U : Catalogue (wordWidth 96 n)} {cg : ℕ}
    (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : SavePre36 Ready ctx L raw padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) : SafeAtG U save36 m :=
  SafeAtG.of_realFree_memSpec save36_realFree (save36_spec hcg hbfs pre hp ht)

end Glue

section Sample

variable {n : ℕ}

public theorem smp36Setup_realFree : smp36Setup.RealFree = true := rfl
public theorem smp36Body_realFree : smp36Body.RealFree = true := rfl
public theorem smp36_realFree : smp36.RealFree = true := rfl

public theorem smp36Body_safe {U : Catalogue (wordWidth 96 n)} {L : StaticData74 n}
    {I : Finset (Fin n)} {hc : 0 < I.card} {D K : ℕ} {u : Fin K → Fin n} {DR B M : ℕ}
    {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (hDK : D ≤ K) (hDn : D ≤ n) (l1 : 256 ≤ DR) (l2 : DR + K ≤ B) (l3 : B + n ≤ M)
    (l4 : M + n < 2 ^ wordWidth 96 n)
    (draws : ∀ i : Fin K, Holds m₀ (DR + i) (u i))
    (list : ∀ c (h : c < (cs33 L I).length), Holds m₀ (M + c) ((cs33 L I)[c]).val)
    (inv : SmInv36 L I hc D K u DR B M m₀ (r + 1) m) : SafeAtG U smp36Body m :=
  SafeAtG.of_realFree_memSpec smp36Body_realFree
    (smp36Body_spec hDK hDn l1 l2 l3 l4 draws list inv)

public theorem smp36_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {I : Finset (Fin n)} (hc : 0 < I.card)
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (dw : DrawsAt33 ctx u m) (hΔ : ctx.Δ ^ 2 ≤ n) (ml : MemList36 L I m)
    (c52 : Holds m 52 I.card) : SafeAtG U smp36 m :=
  SafeAtG.of_realFree_memSpec smp36_realFree (smp36_spec (u := u) hc st dx dw hΔ ml c52)

public theorem smp36Setup_safe {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {I : Finset (Fin n)} (hc : 0 < I.card)
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (dw : DrawsAt33 ctx u m) (hΔ : ctx.Δ ^ 2 ≤ n) (ml : MemList36 L I m)
    (c52 : Holds m 52 I.card) : SafeAtG U smp36Setup m :=
  SafeAtG.of_realFree_memSpec_seqLeft smp36Setup_realFree
    (smp36_spec (u := u) hc st dx dw hΔ ml c52)

public theorem smp36_safe_of_scan {U : Catalogue (wordWidth 96 n)} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {p : Fin L.count} {I : Finset (Fin n)}
    (hc : 0 < I.card) {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (dw : DrawsAt33 ctx u m) (hΔ : ctx.Δ ^ 2 ≤ n) (so : ScanOut36 L p I m) :
    SafeAtG U smp36 m :=
  smp36_safe (u := u) hc st dx dw hΔ so.2.1 so.2.2

end Sample

end BeyondImp036NPGlueSafe

#print axioms BeyondImp036NPGlueSafe.cellUpdate_cellUpdate
#print axioms BeyondImp036NPGlueSafe.SafeAtG.of_realFree_memSpec_seqLeft
#print axioms BeyondImp036NPGlueSafe.subConstCell_realFree
#print axioms BeyondImp036NPGlueSafe.whileCell_realFree
#print axioms BeyondImp036NPGlueSafe.disp36_safe_exact
#print axioms BeyondImp036NPGlueSafe.disp36_safe
#print axioms BeyondImp036NPGlueSafe.disp36Rest_safe_exact
#print axioms BeyondImp036NPGlueSafe.disp36Rest_safe
#print axioms BeyondImp036NPGlueSafe.disp36Rest_safe_fin
#print axioms BeyondImp036NPGlueSafe.ty36Tail_safe_exact
#print axioms BeyondImp036NPGlueSafe.ty36Tail_safe
#print axioms BeyondImp036NPGlueSafe.svCtl36_realFree
#print axioms BeyondImp036NPGlueSafe.rsCtl36_realFree
#print axioms BeyondImp036NPGlueSafe.ldG36_realFree
#print axioms BeyondImp036NPGlueSafe.flag36_realFree
#print axioms BeyondImp036NPGlueSafe.ordCells36_realFree
#print axioms BeyondImp036NPGlueSafe.acc36Init_realFree
#print axioms BeyondImp036NPGlueSafe.acc36Append_realFree
#print axioms BeyondImp036NPGlueSafe.acc36Export_realFree
#print axioms BeyondImp036NPGlueSafe.save36_realFree
#print axioms BeyondImp036NPGlueSafe.scanD36_realFree
#print axioms BeyondImp036NPGlueSafe.scanS36_realFree
#print axioms BeyondImp036NPGlueSafe.scan36_realFree
#print axioms BeyondImp036NPGlueSafe.svCtl36_safe
#print axioms BeyondImp036NPGlueSafe.rsCtl36_safe
#print axioms BeyondImp036NPGlueSafe.ldG36_safe
#print axioms BeyondImp036NPGlueSafe.flag36_safe
#print axioms BeyondImp036NPGlueSafe.scan36_safe
#print axioms BeyondImp036NPGlueSafe.scanD36_safe
#print axioms BeyondImp036NPGlueSafe.scanS36_safe
#print axioms BeyondImp036NPGlueSafe.ordCells36_safe
#print axioms BeyondImp036NPGlueSafe.acc36Init_safe
#print axioms BeyondImp036NPGlueSafe.acc36Append_safe
#print axioms BeyondImp036NPGlueSafe.acc36Export_safe
#print axioms BeyondImp036NPGlueSafe.save36_safe
#print axioms BeyondImp036NPGlueSafe.smp36Setup_realFree
#print axioms BeyondImp036NPGlueSafe.smp36Body_realFree
#print axioms BeyondImp036NPGlueSafe.smp36_realFree
#print axioms BeyondImp036NPGlueSafe.smp36Body_safe
#print axioms BeyondImp036NPGlueSafe.smp36_safe
#print axioms BeyondImp036NPGlueSafe.smp36Setup_safe
#print axioms BeyondImp036NPGlueSafe.smp36_safe_of_scan
