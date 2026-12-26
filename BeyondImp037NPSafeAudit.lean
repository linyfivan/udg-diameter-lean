module

public import BeyondImp037ConvEndAudit
public import BeyondImp037SelectAudit
public import BeyondImp037ViewsAudit
public import BeyondImp036NPDriverSafeAudit
public import BeyondImp033NPSafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037NPSafe

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp035Partition BeyondImp035Conv31 BeyondImp037ConvMath
  BeyondImp037PairRank BeyondImp037Level BeyondImp037Arena BeyondImp037Select BeyondImp037ConvEnd
  BeyondImp037Views BeyondImp033Layout BeyondImp033Expect BeyondImp033Spec BeyondImp033Selw
  BeyondImp033Views BeyondImp036NPDriverSafe BeyondImp036Param BeyondImp033Ord
open BeyondImp037TreeBuild (tbS rootScan37 RootLayout37)
open BeyondImp037Decode (ArenaIn37 diff37 regroup37 decode37 tRows)

section RealFree

public theorem c31Prep_realFree : c31Prep.RealFree = true := rfl
public theorem ss37SelAddr_realFree : ss37SelAddr.RealFree = true := rfl
public theorem select37_realFree : select37.RealFree = true := rfl
public theorem gm37Setup_realFree : gm37Setup.RealFree = true := rfl
public theorem gm37ClearSetup_realFree : gm37ClearSetup.RealFree = true := rfl
public theorem gm37Inv_realFree : gm37Inv.RealFree = true := rfl
public theorem groundMap37_realFree : groundMap37.RealFree = true := rfl
public theorem groundMap37Clear_realFree : groundMap37Clear.RealFree = true := rfl
public theorem treeBuild37c_realFree (C : ℕ) : (treeBuild37c C).RealFree = true := rfl
public theorem rsGlue37_realFree (C : ℕ) : (rsGlue37 C).RealFree = true := rfl
public theorem rootScan37_realFree (E : ℕ) : (rootScan37 E).RealFree = true := rfl
public theorem diff37_realFree (C : ℕ) : (diff37 C).RealFree = true := rfl
public theorem rgGlue37_realFree (C : ℕ) : (rgGlue37 C).RealFree = true := rfl
public theorem regroup37_realFree (C : ℕ) : (regroup37 C).RealFree = true := rfl
public theorem decode37_realFree (C : ℕ) : (decode37 C).RealFree = true := rfl
public theorem conv37Core_realFree (C : ℕ) : (conv37Core C).RealFree = true := rfl

public theorem round37Views_not_realFree : (round37Views bfs74).RealFree = false := rfl

end RealFree

section Safe

variable {w : ℕ} {Cat : Catalogue w} {m : Mem w} {Q : ℕ → Mem w → Prop}

public theorem select37_safe (hs : MemSpec select37 m Q) : SafeAtG Cat select37 m :=
  SafeAtG.of_realFree_memSpec select37_realFree hs

public theorem gm37Inv_safe (hs : MemSpec gm37Inv m Q) : SafeAtG Cat gm37Inv m :=
  SafeAtG.of_realFree_memSpec gm37Inv_realFree hs

public theorem groundMap37_safe (hs : MemSpec groundMap37 m Q) : SafeAtG Cat groundMap37 m :=
  SafeAtG.of_realFree_memSpec groundMap37_realFree hs

public theorem groundMap37Clear_safe (hs : MemSpec groundMap37Clear m Q) :
    SafeAtG Cat groundMap37Clear m :=
  SafeAtG.of_realFree_memSpec groundMap37Clear_realFree hs

public theorem treeBuild37c_safe {C : ℕ} (hs : MemSpec (treeBuild37c C) m Q) :
    SafeAtG Cat (treeBuild37c C) m :=
  SafeAtG.of_realFree_memSpec (treeBuild37c_realFree C) hs

public theorem rootScan37_safe {E : ℕ} (hs : MemSpec (rootScan37 E) m Q) :
    SafeAtG Cat (rootScan37 E) m :=
  SafeAtG.of_realFree_memSpec (rootScan37_realFree E) hs

public theorem diff37_safe {C : ℕ} (hs : MemSpec (diff37 C) m Q) : SafeAtG Cat (diff37 C) m :=
  SafeAtG.of_realFree_memSpec (diff37_realFree C) hs

public theorem regroup37_safe {C : ℕ} (hs : MemSpec (regroup37 C) m Q) :
    SafeAtG Cat (regroup37 C) m :=
  SafeAtG.of_realFree_memSpec (regroup37_realFree C) hs

public theorem decode37_safe {C : ℕ} (hs : MemSpec (decode37 C) m Q) :
    SafeAtG Cat (decode37 C) m :=
  SafeAtG.of_realFree_memSpec (decode37_realFree C) hs

public theorem conv37Core_safe {C : ℕ} (hs : MemSpec (conv37Core C) m Q) :
    SafeAtG Cat (conv37Core C) m :=
  SafeAtG.of_realFree_memSpec (conv37Core_realFree C) hs

end Safe

section Composed

public theorem select37_safe_spec {n : ℕ} {Cat : Catalogue (wordWidth 96 n)}
    {ctx : Section74Context n} {L : StaticData74 n}
    {I : Finset (Fin n)} {p : Fin L.count} {src : Region74} {Ssrc : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hIP : I ⊆ L.piece p) (st : Static74 m ctx L)
    (hsv : regionBase n .views + seg n ≤ regionBase n src)
    (srcTop : regionBase n src + seg n ≤ segBase n 27)
    (srcLeg : regionBase n src + seg n ≤ regionBase n .leg ∨
      regionBase n .leg + seg n ≤ regionBase n src)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn)) (sel : selWords33 n ctx L p I m)
    (c178 : Holds m ctl74Piece p) (c187 : Holds m ctl31ConvSrcRow Ssrc)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card) :
    SafeAtG Cat select37 m :=
  select37_safe (select37_spec hIP st hsv srcTop srcLeg srcLo srcHi list sel c178 c187 c175)

public theorem gm37Inv_safe_spec {n : ℕ} {Cat : Catalogue (wordWidth 96 n)}
    {so : Fin n ≃ Fin n} {G : Finset (Fin n)} {m : Mem (wordWidth 96 n)}
    (srcW : PositionWords (regionBase n .piece + 2 * n) ((restrictOrder so G).map Fin.val) m)
    (clean : CleanWords (lay31Pos n) n n m)
    (c175 : Holds m 175 G.card) (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n))
    (c235 : Holds m 235 (regionBase n .piece)) :
    SafeAtG Cat gm37Inv m :=
  gm37Inv_safe (gm37Inv_spec srcW clean c175 c193 c195 c235)

public theorem groundMap37_safe_spec {n : ℕ} {Cat : Catalogue (wordWidth 96 n)}
    {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {m : Mem (wordWidth 96 n)} {k₁ k₂ : ℕ} {so ta : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (hk₁ : k₁ ≤ 72) (hk₂ : k₂ ≤ 72) (c185 : Holds m 185 k₁)
    (c186 : Holds m 186 k₂) (w₁ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₁ + r) (so.symm r))
    (w₂ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₂ + r) (ta.symm r))
    (clean : CleanWords (lay31Pos n) n n m) :
    SafeAtG Cat groundMap37 m :=
  groundMap37_safe (groundMap37_spec st hp cp dir hk₁ hk₂ c185 c186 w₁ w₂ clean)

public theorem groundMap37Clear_safe_spec {n : ℕ} {Cat : Catalogue (wordWidth 96 n)}
    {so : Fin n ≃ Fin n} {G : Finset (Fin n)} {m : Mem (wordWidth 96 n)}
    (srcW : PositionWords (regionBase n .piece + 2 * n) ((restrictOrder so G).map Fin.val) m)
    (inv : InvPosWords (lay31Pos n) n n G.card (gm37Ids ((restrictOrder so G).map Fin.val)) m)
    (c175 : Holds m 175 G.card) (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n))
    (c235 : Holds m 235 (regionBase n .piece)) :
    SafeAtG Cat groundMap37Clear m :=
  groundMap37Clear_safe (groundMap37Clear_spec srcW inv c175 c193 c195 c235)

public theorem conv37Core_safe_spec {w : ℕ} {Cat : Catalogue w}
    {C SD HS HL ET EI ilo ihi DIR W0 AR cap mr M H U Rd Z N TB P np
    RS RT S OR OB Ecap a b out Sout : ℕ} {R : ℕ → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {μ : List ℕ}
    {tv : ℕ → ℕ} {mm : Mem w}
    (lay : ConvLay37 (w := w) C SD HS HL ET EI ilo ihi DIR W0 AR cap mr M H Z N TB P np RS RT S
      OR OB Ecap a b out Sout R ptr)
    (hH : 0 < H) (hM : M = 2 ^ H) (hcap : 2 * Ls R mr + 1 ≤ cap)
    (hR : ∀ i, CanonicalRuns (R i)) (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N)
    (hpad : ∀ t, mr ≤ t → R t = []) (hU : 2 * Ls R mr + 2 ≤ U)
    (room : U * U * (2 * Ls R mr + 1) ≤ 2 ^ Rd) (digits : Rd ≤ w)
    (hEcap : 2 * Lt R mr μ ≤ Ecap) (keys : (mr + 1) * (2 * Lt R mr μ + 1) ≤ 2 ^ Rd)
    (dir : ∀ t, t < mr → Holds mm (SD + 2 * t) (ptr t) ∧
      Holds mm (SD + 2 * t + 1) (R t).length ∧ RunPairWords mm (ptr t) (R t))
    (hμ : μ.length = N) (hμN : ∀ j (hj : j < μ.length), μ[j] < N)
    (inp : ∀ j (hj : j < μ.length), Holds mm (TB + j) (tv j) ∧ tv j < np ∧
      Holds mm (P + tv j) μ[j])
    (ctl : ConvCtl37 mm C SD HS HL ET EI DIR W0 AR cap mr M H U Rd N RS RT TB P S OR OB a b out
      Sout) :
    SafeAtG Cat (conv37Core C) mm :=
  conv37Core_safe (conv37Core_spec lay hH hM hcap hR hN hpad hU room digits hEcap keys dir hμ hμN
    inp ctl)

end Composed

section Views

public theorem round37Views_safe36 : Round36ViewsSafe (round37Views bfs74) := by
  intro n point L raw u j ans m hn jc rs
  have hσ := rs.static.sigma_eq
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  unfold round37Views
  refine SafeAtG.bind (vw33Init_spec bfs74_seeds hn (BeyondImp035Spec.RoundState35.toOld rs) jc)
    (BeyondImp036NPOrdSafe.vw33Init_safe36 hn rs jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, -⟩
  refine SafeAtG.bind (vw33Orders_spec bfs74_seeds hn hσ 36 le_rfl m₁ rs₁ jc₁)
    (BeyondImp036NPOrdSafe.vw33Orders_safe hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, -, -⟩
  exact SafeAtG.of_realFree_memSpec rfl (selw33Fill_spec rs₂.static rs₂.dir)

public theorem round37Views_safe33 {n : ℕ} {point : Input n} {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {u : Draws33 (main36Ctx point L)} {j : Fin (main36Ctx point L).rounds} {ans : ℕ}
    {m : Mem (wordWidth 96 n)} (hn : 0 < n) (jc : Holds m ctl74Round j)
    (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main36Ctx point L) L raw u j
      ans m) :
    SafeAtG (BaselineEntry36 point) (round37Views bfs74) m := by
  have hσ := rs.static.sigma_eq
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  unfold round37Views
  refine SafeAtG.bind (vw33Init_spec bfs74_seeds hn rs jc)
    (BeyondImp036NPOrdSafe.vw33Init_safe hn rs jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, -⟩
  refine SafeAtG.bind (vw33Orders_spec bfs74_seeds hn hσ 36 le_rfl m₁ rs₁ jc₁)
    (BeyondImp036NPOrdSafe.vw33Orders_safe hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, -, -⟩
  exact SafeAtG.of_realFree_memSpec rfl (selw33Fill_spec rs₂.static rs₂.dir)

end Views

section Units

public inductive SubStmt (u : Stmt) : Stmt → Prop
  | refl : SubStmt u u
  | seqL {a b : Stmt} : SubStmt u a → SubStmt u (.seq a b)
  | seqR {a b : Stmt} : SubStmt u b → SubStmt u (.seq a b)
  | iteL {t : Register} {a b : Stmt} : SubStmt u a → SubStmt u (.ite t a b)
  | iteR {t : Register} {a b : Stmt} : SubStmt u b → SubStmt u (.ite t a b)
  | loop {t : Register} {b : Stmt} : SubStmt u b → SubStmt u (.loop t b)

public theorem SubStmt.realFree {u st : Stmt} (h : SubStmt u st) (hf : st.RealFree = true) :
    u.RealFree = true := by
  induction h with
  | refl => exact hf
  | seqL _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    exact ih hf.1
  | seqR _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    exact ih hf.2
  | iteL _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    exact ih hf.1
  | iteR _ ih =>
    simp only [Stmt.RealFree, Bool.and_eq_true] at hf
    exact ih hf.2
  | loop _ ih => exact ih hf

public theorem baseUnits35_not_realFree : ∀ u ∈ baseUnits35, u.RealFree = false := by
  intro u hu
  simp only [baseUnits35, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem no_unit_of_realFree {st : Stmt} (hf : st.RealFree = true) :
    ∀ u ∈ baseUnits35, ¬ SubStmt u st := fun u hu hs ↦ by
  have := (hs.realFree hf).symm.trans (baseUnits35_not_realFree u hu)
  exact Bool.noConfusion this

public theorem e4Fragments_no_unit (C E : ℕ) : ∀ u ∈ baseUnits35,
    ¬ SubStmt u select37 ∧ ¬ SubStmt u groundMap37 ∧ ¬ SubStmt u groundMap37Clear ∧
    ¬ SubStmt u (treeBuild37c C) ∧ ¬ SubStmt u (rootScan37 E) ∧ ¬ SubStmt u (diff37 C) ∧
    ¬ SubStmt u (regroup37 C) ∧ ¬ SubStmt u (conv37Core C) := fun u hu ↦
  ⟨no_unit_of_realFree select37_realFree u hu, no_unit_of_realFree groundMap37_realFree u hu,
    no_unit_of_realFree groundMap37Clear_realFree u hu,
    no_unit_of_realFree (treeBuild37c_realFree C) u hu,
    no_unit_of_realFree (rootScan37_realFree E) u hu, no_unit_of_realFree (diff37_realFree C) u hu,
    no_unit_of_realFree (regroup37_realFree C) u hu,
    no_unit_of_realFree (conv37Core_realFree C) u hu⟩

public theorem e4Fragments_over_empty (C E : ℕ) :
    Stmt.Over (fun _ ↦ False) select37 ∧ Stmt.Over (fun _ ↦ False) groundMap37 ∧
    Stmt.Over (fun _ ↦ False) groundMap37Clear ∧ Stmt.Over (fun _ ↦ False) (treeBuild37c C) ∧
    Stmt.Over (fun _ ↦ False) (rootScan37 E) ∧ Stmt.Over (fun _ ↦ False) (diff37 C) ∧
    Stmt.Over (fun _ ↦ False) (regroup37 C) ∧ Stmt.Over (fun _ ↦ False) (conv37Core C) :=
  ⟨Stmt.over_of_realFree select37_realFree, Stmt.over_of_realFree groundMap37_realFree,
    Stmt.over_of_realFree groundMap37Clear_realFree,
    Stmt.over_of_realFree (treeBuild37c_realFree C), Stmt.over_of_realFree (rootScan37_realFree E),
    Stmt.over_of_realFree (diff37_realFree C), Stmt.over_of_realFree (regroup37_realFree C),
    Stmt.over_of_realFree (conv37Core_realFree C)⟩

@[expose] public def RowOnly (bfs : Stmt) : Stmt → Prop := (· ∈ [rowReport bfs 128])

private theorem row_unit (bfs : Stmt) : Stmt.Over (RowOnly bfs) (rowReport bfs 128) :=
  .unit (List.mem_singleton_self _)

public theorem whileCell_over {U : Stmt → Prop} {slot : ℕ} {body : Stmt} (h : Stmt.Over U body) :
    Stmt.Over U (whileCell slot body) :=
  .seq (Stmt.over_of_realFree rfl) (.loop (.seq h (Stmt.over_of_realFree rfl)))

public theorem iteCell_over {U : Stmt → Prop} {slot : ℕ} {x y : Stmt} (hx : Stmt.Over U x)
    (hy : Stmt.Over U y) : Stmt.Over U (iteCell slot x y) :=
  .seq (Stmt.over_of_realFree rfl) (.ite hx hy)

public theorem sym33Program_over (bfs : Stmt) : Stmt.Over (RowOnly bfs) (sym33Program bfs) :=
  .seq (Stmt.over_of_realFree rfl) (.seq (row_unit bfs) (.seq (Stmt.over_of_realFree rfl)
    (.seq (row_unit bfs) (Stmt.over_of_realFree rfl))))

public theorem ord33Program_over (bfs : Stmt) : Stmt.Over (RowOnly bfs) (ord33Program bfs) :=
  .seq (Stmt.over_of_realFree rfl) (.seq (Stmt.over_of_realFree rfl) (.seq
    (Stmt.over_of_realFree rfl) (.seq (whileCell_over (.seq (Stmt.over_of_realFree rfl)
      (.seq (sym33Program_over bfs) (.seq (Stmt.over_of_realFree rfl)
        (.seq (Stmt.over_of_realFree rfl) (Stmt.over_of_realFree rfl))))))
    (.seq (Stmt.over_of_realFree rfl) (Stmt.over_of_realFree rfl)))))

public theorem ord33Call_over (bfs : Stmt) (p : SymPar33) (k : ℕ) :
    Stmt.Over (RowOnly bfs) (ord33Call bfs p k) :=
  .seq (Stmt.over_of_realFree rfl) (ord33Program_over bfs)

public theorem vw33Orders_over (bfs : Stmt) : ∀ t : ℕ, Stmt.Over (RowOnly bfs) (vw33Orders bfs t)
  | 0 => Stmt.over_of_realFree rfl
  | t + 1 => by
    refine .seq (vw33Orders_over bfs t) (.seq (ord33Call_over bfs _ _) ?_)
    split
    · exact ord33Call_over bfs _ _
    · exact .seq (ord33Call_over bfs _ _) (ord33Call_over bfs _ _)

public theorem round37Views_over_row (bfs : Stmt) :
    Stmt.Over (RowOnly bfs) (round37Views bfs) :=
  .seq (iteCell_over (ord33Call_over bfs _ _) (Stmt.over_of_realFree rfl))
    (.seq (vw33Orders_over bfs 36) (Stmt.over_of_realFree rfl))

public theorem round37Views_over_row74 :
    Stmt.Over (· ∈ [rowReport bfs74 128]) (round37Views bfs74) ∧
      rowReport bfs74 128 ∈ baseUnits35 :=
  ⟨round37Views_over_row bfs74, by simp [baseUnits35]⟩

end Units

end BeyondImp037NPSafe

#print axioms BeyondImp037NPSafe.c31Prep_realFree
#print axioms BeyondImp037NPSafe.ss37SelAddr_realFree
#print axioms BeyondImp037NPSafe.select37_realFree
#print axioms BeyondImp037NPSafe.gm37Setup_realFree
#print axioms BeyondImp037NPSafe.gm37ClearSetup_realFree
#print axioms BeyondImp037NPSafe.gm37Inv_realFree
#print axioms BeyondImp037NPSafe.groundMap37_realFree
#print axioms BeyondImp037NPSafe.groundMap37Clear_realFree
#print axioms BeyondImp037NPSafe.treeBuild37c_realFree
#print axioms BeyondImp037NPSafe.rsGlue37_realFree
#print axioms BeyondImp037NPSafe.rootScan37_realFree
#print axioms BeyondImp037NPSafe.diff37_realFree
#print axioms BeyondImp037NPSafe.rgGlue37_realFree
#print axioms BeyondImp037NPSafe.regroup37_realFree
#print axioms BeyondImp037NPSafe.decode37_realFree
#print axioms BeyondImp037NPSafe.conv37Core_realFree
#print axioms BeyondImp037NPSafe.round37Views_not_realFree
#print axioms BeyondImp037NPSafe.select37_safe
#print axioms BeyondImp037NPSafe.gm37Inv_safe
#print axioms BeyondImp037NPSafe.groundMap37_safe
#print axioms BeyondImp037NPSafe.groundMap37Clear_safe
#print axioms BeyondImp037NPSafe.treeBuild37c_safe
#print axioms BeyondImp037NPSafe.rootScan37_safe
#print axioms BeyondImp037NPSafe.diff37_safe
#print axioms BeyondImp037NPSafe.regroup37_safe
#print axioms BeyondImp037NPSafe.decode37_safe
#print axioms BeyondImp037NPSafe.conv37Core_safe
#print axioms BeyondImp037NPSafe.select37_safe_spec
#print axioms BeyondImp037NPSafe.gm37Inv_safe_spec
#print axioms BeyondImp037NPSafe.groundMap37_safe_spec
#print axioms BeyondImp037NPSafe.groundMap37Clear_safe_spec
#print axioms BeyondImp037NPSafe.conv37Core_safe_spec
#print axioms BeyondImp037NPSafe.round37Views_safe36
#print axioms BeyondImp037NPSafe.round37Views_safe33
#print axioms BeyondImp037NPSafe.SubStmt.realFree
#print axioms BeyondImp037NPSafe.baseUnits35_not_realFree
#print axioms BeyondImp037NPSafe.no_unit_of_realFree
#print axioms BeyondImp037NPSafe.e4Fragments_no_unit
#print axioms BeyondImp037NPSafe.e4Fragments_over_empty
#print axioms BeyondImp037NPSafe.whileCell_over
#print axioms BeyondImp037NPSafe.iteCell_over
#print axioms BeyondImp037NPSafe.sym33Program_over
#print axioms BeyondImp037NPSafe.ord33Program_over
#print axioms BeyondImp037NPSafe.ord33Call_over
#print axioms BeyondImp037NPSafe.vw33Orders_over
#print axioms BeyondImp037NPSafe.round37Views_over_row
#print axioms BeyondImp037NPSafe.round37Views_over_row74
