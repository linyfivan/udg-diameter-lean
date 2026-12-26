module

public import BeyondImp036NPGlueSafeAudit
public import BeyondImp037NPOrdSafeAudit
public import BeyondImp037LoopAudit

set_option autoImplicit false

namespace BeyondImp037NPBatchSafe

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp037Param BeyondImp036NPGlueSafe BeyondImp037NPOrdSafe
  BeyondImp037Call BeyondImp037Views BeyondImp037Batch BeyondImp037Loop

variable {n : ℕ}

section RealFree

public theorem bt37HA_realFree : bt37HA.RealFree = true := rfl
public theorem bt37HB_realFree : bt37HB.RealFree = true := rfl
public theorem bt37HU_realFree : bt37HU.RealFree = true := rfl
public theorem step11Union74_realFree : step11Union74.RealFree = true := rfl
public theorem bt37Calls_realFree : bt37Calls.RealFree = true := rfl
public theorem stage36Copy_realFree : (stage33Copy 72 slot33StageSrc).RealFree = true := rfl
public theorem skipStmt_realFree : skipStmt.RealFree = true := rfl
public theorem bt37Sparse_realFree : bt37Sparse.RealFree = true := rfl
public theorem sCand37_realFree : sCand37.RealFree = true := rfl

public theorem ord36Call_not_realFree (sp : SymPar33) (k cB cK : ℕ) :
    (ord36Call bfs74 sp k cB cK).RealFree = false := rfl

public theorem dCand37_not_realFree (sp : SymPar33) : (dCand37 bfs74 sp).RealFree = false := rfl

end RealFree

section Calls

public theorem bt37Calls_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {I : Finset (Fin n)} {π : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hp : p ∈ selected35 (main37Ctx point L) L) (ht : 0 < (t : ℕ))
    (hIH : I ⊆ routeSet33 (main37Ctx point L) L j ((t : ℕ) + 1) p .h)
    (stπ : SlotWords33 m slot33StageSrc π) (bw : BatchWords36 L p I m) :
    SafeAtG (BaselineEntry37 point) bt37Calls m :=
  SafeAtG.of_realFree_memSpec bt37Calls_realFree
    (calls37_post bfs74_seeds pre hp ht hIH stπ bw)

end Calls

section Dense

set_option maxHeartbeats 400000 in

public theorem bt37DenseRest_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L (main37Ctx point L).Δ g) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : padD j g u = [])
    (hne : (hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
      (some g)).Nonempty)
    (so : ScanOut36 L p (hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
      (some g)) m) :
    SafeAtG (BaselineEntry37 point) (.seq smp36 (.seq ordCells36 (.seq
        (ord36Call bfs74 (symPar33 (.auxiliary t)) slot33StageSrc 189 190)
        (.seq (scan36 (setTD gC) tstD) bt37Calls)))) m := by
  have hbfs := bfs74_seeds
  set I := hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g)
    with hIdef
  have st := pre.cur.keep.static
  have hbig := word_big n
  have LF := lay36_facts n
  have Fa := lay33_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hc : 0 < I.card := Finset.card_pos.2 hne
  have hDD : (main37Ctx point L).Δ ≤ (main37Ctx point L).Δ ^ 2 := Nat.le_self_pow two_ne_zero _
  have hDn : (main37Ctx point L).Δ ≤ n := hDD.trans hΔ
  have cells1 := type74_cells st pre.canon1
  have cells2 := type74_cells st pre.canon2
  obtain ⟨bw₀, ml₀, c52₀⟩ := so

  refine SafeAtG.bind (smp36_spec hc st pre.cur.keep.dir pre.cur.draws hΔ ml₀ c52₀)
    (smp36_safe hc st pre.cur.keep.dir pre.cur.draws hΔ ml₀ c52₀) ?_
  rintro k₁ m₁ ⟨samp, F₁, hk₁⟩
  have W₁ : ∀ a, ((60 ≤ a ∧ a < 70) ∨ sample36Writes n a) → local36Writes n a := fun a h ↦ by
    unfold sample36Writes at h; unfold local36Writes; omega
  have pre₁ := pre.local hbfs F₁ W₁

  refine SafeAtG.bind (ordCells36_spec pre₁.cur.keep.static pre₁.cur.keep.dir)
    (ordCells36_safe pre₁.cur.keep.static pre₁.cur.keep.dir) ?_
  rintro k₂ m₂ ⟨c189, c190, F₂, hk₂⟩
  have pre₂ := pre₁.local hbfs F₂ fun a h ↦ by unfold local36Writes; omega
  have g₂ : Holds m₂ gC g := holds_frame F₂ (holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (W₁ _ w); omega) (by omega) (by omega)
  have samp₂ : ∀ i : Fin ((main37Ctx point L).Δ ^ 2), (i : ℕ) < (main37Ctx point L).Δ →
      Holds m₂ (lay36Sample n + i) (dEntry36 L I hc u i).val := fun i hi ↦
    holds_frame F₂ (samp i hi) (by omega) (by omega)

  have hE : denseSet (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) (Ps j) g = I :=
    denseSet_eq_of_mem_denseEnum36 (main37Ctx point L) L (main37Ctx point L).Δ st.valid j
      ((t : ℕ) + 1) hpP
      ((mem_denseEnum36 (main37Ctx point L) L (main37Ctx point L).Δ j _ p g).2 hne)
  have hI' : (denseSet (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) (Ps j)
      g).Nonempty := hE ▸ hne
  have hlen : (denseSample36 L (denseSet (main37Ctx point L) L (main37Ctx point L).Δ j
      ((t : ℕ) + 1) (Ps j) g) hI' u (main37Ctx point L).Δ ++ padD j g u).length =
      (main37Ctx point L).Δ := by
    rw [hpad, List.append_nil, denseSample36_length, Nat.min_eq_left hDD]
  have sample : SampleAt36 n (lay36Sample n) _
      (denseW36 (main37Ctx point L) L Ps padD u j t g hI') m₂ := by
    unfold denseW36
    rw [hpad]
    exact sample_dense36 hE hI' hc hDD (by omega) (by omega) samp₂
  have hK : (denseSample36 L (denseSet (main37Ctx point L) L (main37Ctx point L).Δ j
      ((t : ℕ) + 1) (Ps j) g) hI' u (main37Ctx point L).Δ ++ padD j g u).length ≤ n := by
    rw [hlen]; omega
  have ck : Holds m₂ 190 (denseSample36 L (denseSet (main37Ctx point L) L (main37Ctx point L).Δ j
      ((t : ℕ) + 1) (Ps j) g) hI' u (main37Ctx point L).Δ ++ padD j g u).length := by
    rw [hlen]; exact c190
  refine SafeAtG.bind (dense37Call_safe hbfs pre₂.cur pre₂.jc hd t g hI' hK sample (cB := 189)
    (cK := 190) (by omega) (by omega) c189 ck)
    (ord36Call_safe_dense pre₂.cur pre₂.jc hd t g hI' hK sample c189 ck) ?_
  rintro k₃ m₃ ⟨bor, cur₃, -, rl₃, rw₃, sw₃, cl₃, F₃, hk₃⟩
  have pre₃ : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m₃ :=
    ⟨cur₃, cl₃ _ _ (by omega) (by omega) pre₂.jc,
      cl₃ _ _ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre₂.c178,
      cl₃ _ _ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega) pre₂.c182,
      sw₃ _ _ (by decide) (by decide) pre₂.stS, rw₃ _ _ pre₂.words, rl₃ 1 _ cells1 pre₂.l1,
      pre.canon1, pre.lr1, rl₃ 2 _ cells2 pre₂.l2, pre.canon2, pre.lr2⟩
  have g₃ : Holds m₃ gC g := cl₃ _ _ (by omega) (by omega) g₂

  refine SafeAtG.bind (scanD36_spec pre₃.cur.keep.static pre₃.cur.keep.dir pre₃.c178 pre₃.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ g₃ hg)
    (scanD36_safe pre₃.cur.keep.static pre₃.cur.keep.dir pre₃.c178 pre₃.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ g₃ hg) ?_
  rintro k₄ m₄ ⟨⟨bw₄, -, -⟩, F₄, hk₄⟩
  have pre₄ := pre₃.local hbfs F₄ (scan36Writes_local n)
  have off₄ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have bor₄ : BatchOrderReady36 (main37Ctx point L) L Ps padS padD u j t (some g) m₄ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₄ fun a l u w ↦ by
      have := local36_num n a (off₄ a w); omega

  exact bt37Calls_safe pre₄ hp ht (hBatch_sub_H (main37Ctx point L) L _ j _ p _) bor₄ bw₄

public theorem iteCount_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {p : Fin L.count} {I : Finset (Fin n)} {rest : Stmt} {m : Mem (wordWidth 96 n)}
    (so : ScanOut36 L p I m) (hrest : I.Nonempty → SafeAtG (BaselineEntry37 point) rest m) :
    SafeAtG (BaselineEntry37 point) (iteCell 52 skipStmt rest) m := by
  have hbig := word_big n
  have c52 := so.2.2
  unfold Holds at c52
  refine SafeAtG.iteCell (by omega) c52
    (fun _ ↦ SafeAtG.of_realFree_memSpec skipStmt_realFree (skipStmt_spec m)) fun hnz ↦ ?_
  refine hrest (Finset.card_pos.1 (Nat.pos_of_ne_zero fun h ↦ hnz ?_))
  rw [h]
  rfl

set_option maxHeartbeats 400000 in

public theorem bt37Dense_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L (main37Ctx point L).Δ g) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : padD j g u = []) :
    SafeAtG (BaselineEntry37 point) (bt37Dense bfs74 (symPar33 (.auxiliary t)) gC) m := by
  have hbig := word_big n
  have LF := lay36_facts n
  unfold bt37Dense
  refine SafeAtG.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg)
    (scanD36_safe pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local bfs74_seeds F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ gC g := holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  exact iteCount_safe so fun hne ↦
    bt37DenseRest_safe pre₁ hp hpP ht hgC g₁ hg hΔ hd hpad hne so

public theorem bt37Dense_safe_nonempty {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L (main37Ctx point L).Δ g) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : padD j g u = [])
    (_hne : (hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
      (some g)).Nonempty) :
    SafeAtG (BaselineEntry37 point) (bt37Dense bfs74 (symPar33 (.auxiliary t)) gC) m :=
  bt37Dense_safe pre hp hpP ht hgC cgC hg hΔ hd hpad

public theorem bt37Dense_safe_empty {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)} {bfs : Stmt}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L (main37Ctx point L).Δ g)
    (he : hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g) = ∅)
    (sp : SymPar33) :
    SafeAtG (BaselineEntry37 point) (bt37Dense bfs sp gC) m := by
  unfold bt37Dense
  refine SafeAtG.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg)
    (scanD36_safe pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₁ m₁ ⟨so, -, -⟩
  exact iteCount_safe so fun hne ↦ absurd he (Finset.nonempty_iff_ne_empty.1 hne)

end Dense

section Sparse

set_option maxHeartbeats 400000 in

public theorem bt37Sparse_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hp : p ∈ selected35 (main37Ctx point L) L) (ht : 0 < (t : ℕ))
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hne : (hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
      none).Nonempty) :
    SafeAtG (BaselineEntry37 point) bt37Sparse m :=
  SafeAtG.of_realFree_memSpec bt37Sparse_realFree
    (batch37Sparse_spec (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ []) bfs74_seeds pre
      hp ht hΔ hne)

set_option maxHeartbeats 400000 in

public theorem bt37Sparse_safe_empty {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (ht : 0 < (t : ℕ)) (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (he : hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p none = ∅) :
    SafeAtG (BaselineEntry37 point) bt37Sparse m :=
  SafeAtG.of_realFree_memSpec bt37Sparse_realFree
    (batch37Sparse_empty (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ []) bfs74_seeds pre ht hΔ he)

public theorem bt37Sparse_safe_any {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (hp : p ∈ selected35 (main37Ctx point L) L) (ht : 0 < (t : ℕ))
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) :
    SafeAtG (BaselineEntry37 point) bt37Sparse m := by
  by_cases hne : (hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
    none).Nonempty
  · exact bt37Sparse_safe pre hp ht hΔ hne
  · exact bt37Sparse_safe_empty pre ht hΔ (Finset.not_nonempty_iff_eq_empty.1 hne)

end Sparse

section Cand

set_option maxHeartbeats 400000 in

public theorem dCand37_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 (main37Ctx point L) L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
      (some g), (cumRows36 (main37Ctx point L) L u j t p v).length ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 (main37Ctx point L) L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (c181 : Holds m 181 g) (hg : DenseGrp L (main37Ctx point L).Δ g)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n)
    (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n) (hpad : padD j g u = []) :
    SafeAtG (BaselineEntry37 point) (dCand37 bfs74 (symPar33 (.auxiliary t))) m := by
  have hbfs := bfs74_seeds
  set I := hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g)
    with hIdef
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hcur : cur ≤ acc36Base n + seg n := by omega
  unfold dCand37
  refine SafeAtG.bind (scanD36_spec st pre.cur.keep.dir pre.c178 pre.words (j := (j : ℕ))
    (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg)
    (scanD36_safe st pre.cur.keep.dir pre.c178 pre.words (j := (j : ℕ))
    (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local hbfs F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181 (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦ by
    have := local36_num n x (scan36Writes_local n x h); omega
  refine iteCount_safe so fun hne ↦ ?_
  have hgC : 176 < 181 ∧ 181 < 185 ∧ 181 ≠ 178 ∧ 181 ≠ 182 := by omega
  refine SafeAtG.bind (bt37DenseRest_spec hbfs pre₁ hp hpP ht hgC g₁ hg hΔ hd hpad
    hne so) (bt37DenseRest_safe pre₁ hp hpP ht hgC g₁ hg hΔ hd hpad hne so) ?_
  rintro k₂ m₂ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₂, -, g₂, F₂, hk₂⟩
  have acc₂ := acc₁.of_frame F₂ (by omega) fun x l u h ↦
    (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
  have on := batch36Ok_hu_cum ok
  have hIP := hBatch_sub_piece (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
    (some g)
  have sl := sum_len_batch36 hIP ok.huOff on
  have rb := runsBefore_pieceRows74 hv p oU
  have len := L.pieceRows74_length p oU
  exact acc36Append_safe pre₂.cur.keep.static p pre₂.c178 len l8 acc₂ (by rw [rb, sl]; omega)

public theorem dCand37_safe_empty {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {m : Mem (wordWidth 96 n)} {bfs : Stmt}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (c181 : Holds m 181 g) (hg : DenseGrp L (main37Ctx point L).Δ g)
    (he : hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p (some g) = ∅)
    (sp : SymPar33) :
    SafeAtG (BaselineEntry37 point) (dCand37 bfs sp) m := by
  unfold dCand37
  refine SafeAtG.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg)
    (scanD36_safe pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg) ?_
  rintro k₁ m₁ ⟨so, -, -⟩
  exact iteCount_safe so fun hne ↦ absurd he (Finset.nonempty_iff_ne_empty.1 hne)

set_option maxHeartbeats 400000 in

public theorem sCand37_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {padS : ℕ → (Fin ((main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {t : Fin (main37Ctx point L).σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre37 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main37Ctx point L) L padS u j t
      p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 (main37Ctx point L) L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hBatch (main37Ctx point L) L (main37Ctx point L).Δ j ((t : ℕ) + 1) p
      none, (cumRows36 (main37Ctx point L) L u j t p v).length ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 (main37Ctx point L) L) (ht : 0 < (t : ℕ))
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) :
    SafeAtG (BaselineEntry37 point) sCand37 m :=
  SafeAtG.of_realFree_memSpec sCand37_realFree
    (sCand37_spec (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ []) bfs74_seeds pre acc cap
      hp ht hΔ)

end Cand

end BeyondImp037NPBatchSafe

#print axioms BeyondImp037NPBatchSafe.bt37HA_realFree
#print axioms BeyondImp037NPBatchSafe.bt37HB_realFree
#print axioms BeyondImp037NPBatchSafe.bt37HU_realFree
#print axioms BeyondImp037NPBatchSafe.step11Union74_realFree
#print axioms BeyondImp037NPBatchSafe.bt37Calls_realFree
#print axioms BeyondImp037NPBatchSafe.stage36Copy_realFree
#print axioms BeyondImp037NPBatchSafe.skipStmt_realFree
#print axioms BeyondImp037NPBatchSafe.bt37Sparse_realFree
#print axioms BeyondImp037NPBatchSafe.sCand37_realFree
#print axioms BeyondImp037NPBatchSafe.ord36Call_not_realFree
#print axioms BeyondImp037NPBatchSafe.dCand37_not_realFree
#print axioms BeyondImp037NPBatchSafe.bt37Calls_safe
#print axioms BeyondImp037NPBatchSafe.bt37DenseRest_safe
#print axioms BeyondImp037NPBatchSafe.iteCount_safe
#print axioms BeyondImp037NPBatchSafe.bt37Dense_safe
#print axioms BeyondImp037NPBatchSafe.bt37Dense_safe_nonempty
#print axioms BeyondImp037NPBatchSafe.bt37Dense_safe_empty
#print axioms BeyondImp037NPBatchSafe.bt37Sparse_safe
#print axioms BeyondImp037NPBatchSafe.bt37Sparse_safe_empty
#print axioms BeyondImp037NPBatchSafe.bt37Sparse_safe_any
#print axioms BeyondImp037NPBatchSafe.dCand37_safe
#print axioms BeyondImp037NPBatchSafe.dCand37_safe_empty
#print axioms BeyondImp037NPBatchSafe.sCand37_safe
