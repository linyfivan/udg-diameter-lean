module

public import Round74SpecAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

macro "rvw_frame" : tactic => `(tactic| (repeat (first
  | refine FrameOn.update ?_ (by omega) (by beta_reduce; omega)
  | exact FrameOn.refl _ _
  | assumption)))

macro "rvw_val" : tactic => `(tactic| ((simp (disch := omega) only [Holds, cellUpdate_other,
    cellUpdate_same, Nat.add_zero]) <;> exact holds_word_congr (by omega)))

@[expose] public def rvConsts : Stmt := .seq (storeConstCell 0 156) (storeConstCell 36 157)

@[expose] public def rvEntry (f bc flag lc hc : ℕ) : Stmt :=
  .seq (storeWordDeref bc 161 (4 * f))
    (.seq (storeConstCell flag 150)
      (.seq (storeWordDeref 150 161 (4 * f + 1))
        (.seq (storeWordDeref lc 161 (4 * f + 2)) (storeWordDeref hc 161 (4 * f + 3)))))

@[expose] public def rvSetV (dst k : ℕ) : Stmt :=
  .seq (bumpCell dst 174 172 16) (bumpCell dst dst 193 (4 * k))

@[expose] public def rvSetup : Stmt :=
  .seq (copyWordCell 176 162) (.seq (copyWordCell 230 161) (.seq (addConstCell 163 230 12)
  (.seq (addConstCell 164 230 18) (.seq (order74OpCells .mul 170 193 176)
  (.seq (bumpCell 170 226 170 73) (.seq (bumpCell 173 170 193 36)
  (.seq (order74OpCells .add 174 193 193) (.seq (order74OpCells .add 174 174 174)
  (.seq (subCells 174 232 174)
    (iteCell 176 (copyWordCell 226 171) (subCells 171 170 193)))))))))))

@[expose] public def rvGPrev : Stmt :=
  .seq rvConsts (.seq (storeConstCell 1 160) (.seq (copyWordCell 232 165)
    (rvEntry 0 171 0 156 157)))

@[expose] public def rvGCum0 : Stmt := .seq (storeConstCell 0 160) (bumpCell 165 232 193 4)

@[expose] public def rvGBridge : Stmt :=
  .seq rvConsts (.seq (bumpCell 153 170 193 72) (.seq (storeConstCell 2 160)
    (.seq (bumpCell 165 232 193 8) (.seq (rvEntry 0 171 0 156 157) (rvEntry 1 153 1 156 157)))))

@[expose] public def rvGTyped : Stmt :=
  .seq rvConsts (.seq (subConstCell 151 182 1) (.seq (order74OpCells .add 153 170 172)
    (.seq (storeConstCell 1 160) (.seq (rvSetV 165 0) (rvEntry 0 153 1 151 182)))))

@[expose] public def rvGCum : Stmt :=
  .seq rvConsts (.seq (order74OpCells .add 153 173 172) (.seq (storeConstCell 1 160)
    (.seq (rvSetV 165 1) (rvEntry 0 153 1 156 182))))

@[expose] public def rvGSearch : Stmt :=
  .seq rvConsts (.seq (subConstCell 151 182 1) (.seq (order74OpCells .add 153 170 172)
    (.seq (storeConstCell 2 160) (.seq (rvSetV 165 2)
      (.seq (rvEntry 0 171 0 156 157) (rvEntry 1 153 1 151 182))))))

@[expose] public def rvGAux1 : Stmt :=
  .seq rvConsts (.seq (order74OpCells .add 153 170 172) (.seq (order74OpCells .add 154 173 172)
    (.seq (storeConstCell 2 160) (.seq (rvSetV 165 3)
      (.seq (rvEntry 0 153 1 156 182) (rvEntry 1 154 1 156 182))))))

@[expose] public def rvGAuxG : Stmt :=
  .seq rvConsts (.seq (subConstCell 151 182 1) (.seq (order74OpCells .add 153 170 172)
    (.seq (order74OpCells .add 154 173 172) (.seq (subCells 155 154 193)
      (.seq (storeConstCell 3 160) (.seq (rvSetV 165 3)
        (.seq (rvEntry 0 153 1 151 182) (.seq (rvEntry 1 155 1 156 151)
          (rvEntry 2 154 1 156 182)))))))))

@[expose] public def rvGOTS : Stmt :=
  .seq (copyWordCell 232 130) (.seq (rvSetV 131 2) (bumpCell 135 175 193 0))
@[expose] public def rvGSTT : Stmt :=
  .seq (rvSetV 130 0) (.seq (rvSetV 131 2) (bumpCell 135 175 193 3))
@[expose] public def rvGPTA1 : Stmt :=
  .seq (bumpCell 130 232 193 4) (.seq (rvSetV 131 3) (bumpCell 135 175 193 6))
@[expose] public def rvGPTAG : Stmt :=
  .seq (subCells 152 172 193) (.seq (bumpCell 130 232 152 16) (.seq (rvSetV 131 3)
    (bumpCell 135 175 193 6)))
@[expose] public def rvGTTA : Stmt :=
  .seq (rvSetV 130 0) (.seq (rvSetV 131 3) (bumpCell 135 175 193 9))
@[expose] public def rvGATC : Stmt :=
  .seq (rvSetV 130 1) (.seq (rvSetV 131 3) (bumpCell 135 175 193 12))
@[expose] public def rvGOTB : Stmt :=
  .seq (copyWordCell 232 130) (.seq (bumpCell 131 232 193 8) (bumpCell 135 232 193 588))
@[expose] public def rvGBTC : Stmt :=
  .seq (bumpCell 130 232 193 576) (.seq (bumpCell 131 232 193 8) (bumpCell 135 232 193 591))

@[expose] public def rvView (bfs g : Stmt) : Stmt := .seq g (view74BuildProgram bfs)

@[expose] public def rvOrder (g : Stmt) : Stmt := .seq g (shared74OrderProgram 128)

@[expose] public def rvHead : Stmt :=
  .seq (order74OpCells .mul 172 193 182) (.seq (bumpCell 175 232 193 579)
    (bumpCell 175 175 172 15))

@[expose] public def rvAuxCall (bfs : Stmt) : Stmt :=
  .seq (subConstCell 151 182 1) (iteCell 151 (rvView bfs rvGAux1) (rvView bfs rvGAuxG))

@[expose] public def rvPtaCall : Stmt :=
  .seq (subConstCell 151 182 1) (iteCell 151 (rvOrder rvGPTA1) (rvOrder rvGPTAG))

@[expose] public def rvAdvance : Stmt := .seq (addConstCell 182 182 1) (subConstCell 183 183 1)

@[expose] public def rvIter (bfs : Stmt) : Stmt :=
  .seq rvHead (.seq (rvView bfs rvGTyped) (.seq (rvView bfs rvGCum) (.seq (rvView bfs rvGSearch)
  (.seq (rvAuxCall bfs) (.seq (rvOrder rvGOTS) (.seq (rvOrder rvGSTT) (.seq rvPtaCall
  (.seq (rvOrder rvGTTA) (.seq (rvOrder rvGATC) rvAdvance)))))))))

@[expose] public def rvInit : Stmt := .seq (storeConstCell 1 182) (storeConstCell 36 183)

@[expose] public def round74Views (bfs : Stmt) : Stmt :=
  .seq rvSetup (.seq (rvView bfs rvGPrev) (.seq (rvView bfs rvGCum0) (.seq (rvView bfs rvGBridge)
  (.seq rvInit (.seq (whileCell 183 (rvIter bfs)) (.seq (rvOrder rvGOTB) (rvOrder rvGBTC)))))))

@[expose] public def round74ViewsPost
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (T : ℕ → ℕ) (cg : ℕ)
    {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦
      RoundState74 Ready ctx L raw j ans m' ∧ ViewsReady74 ctx j raw m' ∧
      ViewFacts74 ctx j raw ∧
      FrameOn (fun a ↦ a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨
        (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n)) m m' ∧
      ∃ (viewCost : RoundPathView → ℕ) (orderCost : RoundConversion → ℕ)
        (data : RoundConversion → ConversionLegData n),
        (∀ v ∈ roundViewList ctx.σ, viewCost v ≤ viewBound74 (tConsts74 T) n
          (sampledRows74 ctx (view74Draw ctx j raw) v) (viewSlots74 ctx.σ v).length) ∧
        (∀ step ∈ roundConversionList ctx.σ, orderCost step ≤ orderBound74 n ∧
          (data step).source = viewOrder74 ctx j raw step.views.1 ∧
          (data step).shared = sharedOrder74 ctx j raw step ∧
          (data step).target = viewOrder74 ctx j raw step.views.2 ∧
          (data step).Valid ctx.tag (view74Draw ctx j raw) (ctx.rowMatrix j) step) ∧
        k ≤ ((roundViewList ctx.σ).map viewCost).sum +
          ((roundConversionList ctx.σ).map orderCost).sum + cg * (ctx.σ + 1)

public theorem round74ViewsSpec_iff
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) :
    Round74ViewsSpec Ready bfs T prog cg ↔
      (BfsSeeds74 Ready bfs T → ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
        (m : Mem (wordWidth 96 n)), RoundState74 Ready ctx L raw j ans m →
        MemSpec prog m (round74ViewsPost Ready T cg ctx L raw j ans m)) :=
  Iff.rfl

@[expose] public def Round74ViewsSpecAt
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → Holds m ctl74Round j → RoundState74 Ready ctx L raw j ans m →
    MemSpec prog m (round74ViewsPost Ready T cg ctx L raw j ans m)

public theorem Round74ViewsSpecAt.spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} {prog : Stmt} {cg : ℕ} (h : Round74ViewsSpecAt Ready bfs T prog cg)
    (pre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
      (m : Mem (wordWidth 96 n)), RoundState74 Ready ctx L raw j ans m →
      0 < n ∧ Holds m ctl74Round j) :
    Round74ViewsSpec Ready bfs T prog cg := by
  rw [round74ViewsSpec_iff]
  intro hbfs n ctx L raw j ans m rs
  obtain ⟨npos, jc⟩ := pre ctx L raw j ans m rs
  exact h hbfs ctx L raw j ans m npos jc rs

section logic
variable {n : ℕ}

private theorem rv_viewRows (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView) :
    SampleRowList (viewSample ctx.tag (view74Draw ctx j raw) view) (ctx.rowMatrix j)
      (view74Idx ctx j raw (viewSlots74 ctx.σ view))
      (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten :=
  view74Blocks_sampleRowList ctx j raw view (viewSlots74_nodup _ _) (viewSlots74_cover _ _)

private theorem rv_view_respects (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView) :
    Respects (viewSample ctx.tag (view74Draw ctx j raw) view)
      (fun i x ↦ ctx.rowMatrix j i ((viewOrder74 ctx j raw view).symm x)) := by
  have keyEq : ∀ x : Fin n, viewKey74 ctx j raw view x.val =
      refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten x := by
    intro x
    simp only [viewKey74, view74Label_fin, Nat.mul_zero, Nat.zero_add]
  exact (view74Order_respects ctx.tag (view74Draw ctx j raw) view (ctx.rowMatrix j)
    (rv_viewRows ctx j raw view) keyEq
    (Classical.choose_spec (exists_isStableOrder74 (viewKey74 ctx j raw view) n))).1

private theorem rv_shared_respects (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (step : RoundConversion) :
    Respects (viewSample ctx.tag (view74Draw ctx j raw) step.views.1)
        (fun i x ↦ ctx.rowMatrix j i ((sharedOrder74 ctx j raw step).symm x)) ∧
      Respects (viewSample ctx.tag (view74Draw ctx j raw) step.views.2)
        (fun i x ↦ ctx.rowMatrix j i ((sharedOrder74 ctx j raw step).symm x)) :=
  shared74Order_conversion_respects ctx.tag (view74Draw ctx j raw) (ctx.rowMatrix j) step
    (roundConversion_endpoints step) (roundConversion_coarse_families step).2
    (rv_viewRows ctx j raw step.coarseView) (rv_viewRows ctx j raw step.fineView)
    (hi := view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.coarseView)).flatten)
    (lo := view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.fineView)).flatten)
    (fun x ↦ view74Label_fin _ x) (fun x ↦ view74Label_fin _ x)
    (Classical.choose_spec (exists_isStableOrder74 (sharedKey74 ctx j raw step) n))

public theorem round74_viewFacts (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) : ViewFacts74 ctx j raw :=
  ⟨fun view _ ↦ ⟨rv_view_respects ctx j raw view, fun x y ↦ by
      rw [view74Label_fin, view74Label_fin]
      exact view74Labels_eq_iff_sameSignature _ _ _ _ (rv_viewRows ctx j raw view) x y⟩,
    fun step _ ↦ rv_shared_respects ctx j raw step⟩

public theorem round74_legData (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (step : RoundConversion) :
    ∃ d : ConversionLegData n, d.source = viewOrder74 ctx j raw step.views.1 ∧
      d.shared = sharedOrder74 ctx j raw step ∧ d.target = viewOrder74 ctx j raw step.views.2 ∧
      d.Valid ctx.tag (view74Draw ctx j raw) (ctx.rowMatrix j) step := by
  obtain ⟨sh1, sh2⟩ := rv_shared_respects ctx j raw step
  obtain ⟨b1, mem1, part1, -, cls1⟩ := exists_sampleRowBlockPartition _ (ctx.rowMatrix j)
    (viewOrder74 ctx j raw step.views.1) (sharedOrder74 ctx j raw step)
    (rv_view_respects ctx j raw _) sh1
  obtain ⟨b2, mem2, part2, -, cls2⟩ := exists_sampleRowBlockPartition _ (ctx.rowMatrix j)
    (sharedOrder74 ctx j raw step) (viewOrder74 ctx j raw step.views.2) sh2
    (rv_view_respects ctx j raw _)
  exact ⟨⟨_, _, _, b1, b2, mem1, mem2⟩, rfl, rfl, rfl, ⟨sh1, sh2, part1, part2, cls1, cls2⟩⟩

end logic

section slots

private theorem rv_filter_eq {k : ℕ} {p : Fin k → Bool} {l : List (Fin k)}
    (hl : l.Pairwise (· < ·)) (hm : ∀ s, s ∈ l ↔ p s = true) :
    (List.finRange k).filter p = l := by
  have : Std.Antisymm (fun a b : Fin k ↦ a < b) :=
    ⟨fun a b h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl a)⟩
  have : Std.Irrefl (fun a b : Fin k ↦ a < b) := ⟨fun a h ↦ lt_irrefl a h⟩
  refine List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_finRange k).filter p) hl fun s ↦ ?_
  simp [hm]

private theorem rv_pw2 {k : ℕ} {a b : Fin k} (h : a.val < b.val) : [a, b].Pairwise (· < ·) :=
  List.Pairwise.cons (fun x hx ↦ by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    exact h) (List.pairwise_singleton _ _)

private theorem rv_pw3 {k : ℕ} {a b c : Fin k} (h1 : a.val < b.val) (h2 : b.val < c.val) :
    [a, b, c].Pairwise (· < ·) :=
  List.Pairwise.cons (fun x hx ↦ by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact Nat.lt_trans h1 h2) (rv_pw2 h2)

macro "rv_pw" : tactic => `(tactic| first
  | exact rv_pw2 (by simp only [Fin.val_mk]; omega)
  | exact rv_pw3 (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega))

private theorem rv_slots_prev (σ : ℕ) :
    viewSlots74 σ .previousFull = [⟨0, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by simp) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_cum0 (σ : ℕ) : viewSlots74 σ (.cumulative 0) = [] := by
  unfold viewSlots74
  refine rv_filter_eq (by simp) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_nil_iff, false_iff, decide_eq_true_eq, RoundPathView.families,
    Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_bridge {σ : ℕ} (hσ : 1 ≤ σ) :
    viewSlots74 σ (.boundaryBridge σ) = [⟨0, by omega⟩, ⟨2 * σ, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by rv_pw) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_insert, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_typed {σ t : ℕ} (t1 : 1 ≤ t) (tσ : t ≤ σ) :
    viewSlots74 σ (.typed t) = [⟨t, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by simp) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_cum {σ t : ℕ} (t1 : 1 ≤ t) (tσ : t ≤ σ) :
    viewSlots74 σ (.cumulative t) = [⟨σ + t, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by simp) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_search {σ t : ℕ} (t1 : 1 ≤ t) (tσ : t ≤ σ) :
    viewSlots74 σ (.search t) = [⟨0, by omega⟩, ⟨t, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by rv_pw) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_insert, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_aux1 {σ : ℕ} (hσ : 1 ≤ σ) :
    viewSlots74 σ (.auxiliary 1) = [⟨1, by omega⟩, ⟨σ + 1, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by rv_pw) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_insert, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_slots_auxG {σ t : ℕ} (hσ : 2 ≤ σ) (t2 : 2 ≤ t) (tσ : t ≤ σ) :
    viewSlots74 σ (.auxiliary t) =
      [⟨t, by omega⟩, ⟨σ + (t - 1), by omega⟩, ⟨σ + t, by omega⟩] := by
  unfold viewSlots74
  refine rv_filter_eq (by rv_pw) fun ⟨x, hx⟩ ↦ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Fin.mk.injEq, decide_eq_true_eq,
    RoundPathView.families, Finset.mem_insert, Finset.mem_singleton]
  unfold slotFamily
  dsimp only
  split_ifs <;> simp <;> omega

private theorem rv_fam0 {σ : ℕ} {h : 0 < 2 * σ + 1} :
    slotFamily σ ⟨0, h⟩ = .previousFull := by
  simp [slotFamily]

private theorem rv_famT {σ t : ℕ} (t1 : 1 ≤ t) (tσ : t ≤ σ) {h : t < 2 * σ + 1} :
    slotFamily σ ⟨t, h⟩ = .typed t := by
  unfold slotFamily
  simp only
  rw [if_neg (by omega), if_pos tσ]

private theorem rv_famC {σ t : ℕ} (t1 : 1 ≤ t) {h : σ + t < 2 * σ + 1} :
    slotFamily σ ⟨σ + t, h⟩ = .cumulative t := by
  unfold slotFamily
  simp only
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  omega

end slots

section machine
variable {n : ℕ}

private theorem rv_lay (n : ℕ) :
    regionBase n .table = 2 * seg n ∧ regionBase n .staticData = 3 * seg n ∧
    regionBase n .bfsWork = 4 * seg n ∧ regionBase n .labels = 5 * seg n ∧
    regionBase n .rows = 6 * seg n ∧ regionBase n .sort = 7 * seg n ∧
    regionBase n .views = 8 * seg n ∧ 256 * seg n ≤ 2 ^ wordWidth 96 n ∧
    64 * (n * n) + 64 * n + 1000 ≤ seg n := by
  have q := quadratic_le_seg n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, segments_fit n, by nlinarith⟩ <;>
    simp [regionBase, segBase, Region74.index]

private theorem rv_vb {n t c V : ℕ} (t1 : 1 ≤ t) (hV : 4 * n ≤ V) :
    V - 4 * n + 16 * (n * t) + 4 * c * n = V + 4 * n * (4 * t - 1 + c) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  obtain ⟨V', rfl⟩ : ∃ V', V = V' + 4 * n := ⟨V - 4 * n, by omega⟩
  rw [show 4 * (s + 1) - 1 + c = 4 * s + 3 + c by omega, Nat.add_sub_cancel]
  ring

private theorem rv_vbEq {n t c : ℕ} (t1 : 1 ≤ t) (v : RoundPathView)
    (hv : viewIdx74 v = 4 * t - 1 + c) :
    regionBase n .views - 4 * n + 16 * (n * t) + 4 * c * n = viewBase74 n v := by
  obtain ⟨-, -, -, -, -, -, hV, -, hq⟩ := rv_lay n
  unfold viewBase74
  rw [hv]
  exact rv_vb t1 (by omega)

private theorem rv_obEq {n σ t c : ℕ} (hσ : σ = 36) (t1 : 1 ≤ t) (step : RoundConversion)
    (hs : stepIdx74 step = 5 * t - 3 + c) :
    regionBase n .views + 579 * n + 15 * (n * t) + 3 * c * n = orderBase74 n σ step := by
  unfold orderBase74 viewsEnd74
  rw [hs, hσ]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [show 5 * (s + 1) - 3 + c = 5 * s + 2 + c by omega]
  ring

private theorem rv_idxCumPred {t : ℕ} (t2 : 2 ≤ t) :
    viewIdx74 (.cumulative (t - 1)) = 4 * (t - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  rw [show s + 2 - 1 = s + 1 by omega]
  rfl

private theorem rv_vbPred {n t : ℕ} (t2 : 2 ≤ t) :
    regionBase n .views + 16 * (n * t - n) = viewBase74 n (.cumulative (t - 1)) := by
  unfold viewBase74
  rw [rv_idxCumPred t2]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  rw [show n * (s + 2) = n * (s + 1) + n by ring, Nat.add_sub_cancel,
    show s + 2 - 1 = s + 1 by omega]
  ring

private theorem rv_offPos {σ n j s : ℕ} (hσ : σ = 36) (hs : s ≠ 0) :
    familyBitOffset σ n j s = n * s + 73 * (n * j) := by
  unfold familyBitOffset
  rw [if_neg (by omega), hσ]
  ring

private theorem rv_off0 {σ n j : ℕ} (hσ : σ = 36) (hj : 0 < j) :
    familyBitOffset σ n j 0 + n = 73 * (n * j) := by
  unfold familyBitOffset
  rw [if_pos ⟨rfl, hj⟩, hσ]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

private theorem rv_off00 {σ n : ℕ} : familyBitOffset σ n 0 0 = 0 := by
  simp [familyBitOffset]

private theorem rv_arith1 {n t : ℕ} (t1 : 1 ≤ t) : n * (36 + (t - 1)) + n = 36 * n + n * t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

def rvGW (n i : ℕ) : Prop :=
  i < 161 ∨ i = 165 ∨ (regionBase n .rows ≤ i ∧ i < regionBase n .rows + 12)

def rvCW (n i : ℕ) : Prop :=
  i < 161 ∨ (165 ≤ i ∧ i < 170) ∨ (256 ≤ i ∧ i < seg n) ∨
    (regionBase n .bfsWork ≤ i ∧ i < regionBase n .views + seg n)

def rvWV (n i : ℕ) : Prop :=
  i < 176 ∨ i = ctl74Item ∨ i = ctl74ItemLeft ∨ (cstackBase ≤ i ∧ i < seg n) ∨
    (regionBase n .bfsWork ≤ i ∧ i < regionBase n .views + seg n)

private theorem rv_cw_wv {n i : ℕ} (h : rvCW n i) : rvWV n i := by
  unfold rvCW at h
  unfold rvWV ctl74Item ctl74ItemLeft cstackBase
  omega

def RvBase (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ Ready n ctx m ∧ View74TableBits ctx raw m ∧
  Holds m 161 (regionBase n .rows) ∧ Holds m 162 j ∧ Holds m 163 (regionBase n .rows + 12) ∧
  Holds m 164 (regionBase n .rows + 18) ∧ Holds m 170 (regionBase n .table + 73 * (n * j)) ∧
  Holds m 171 (regionBase n .table + familyBitOffset ctx.σ n j 0) ∧
  Holds m 173 (regionBase n .table + 73 * (n * j) + 36 * n) ∧
  Holds m 174 (regionBase n .views - 4 * n)

def RvDone (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (DV DS : ℕ → Prop)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ v ∈ roundViewList ctx.σ, DV (viewIdx74 v) → ViewArrays74 ctx j raw v (viewBase74 n v) m) ∧
  ∀ s ∈ roundConversionList ctx.σ, DS (stepIdx74 s) →
    OrderArrays74 ctx j raw s (orderBase74 n ctx.σ s) m

def RvEntry (ctx : Section74Context n) (j : Fin ctx.rounds) (FT f : ℕ) (s : Fin (2 * ctx.σ + 1))
    (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m (FT + 4 * f) (regionBase n .table + familyBitOffset ctx.σ n j s) ∧
  m (BitVec.ofNat _ (FT + 4 * f + 1)) =
    some (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ s)).1)) ∧
  Holds m (FT + 4 * f + 2) (familyParams ctx.σ (slotFamily ctx.σ s)).2.1 ∧
  Holds m (FT + 4 * f + 3) (familyParams ctx.σ (slotFamily ctx.σ s)).2.2

def rvVB (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView) : ℕ :=
  viewBound74 (tConsts74 T) n (sampledRows74 ctx (view74Draw ctx j raw) v)
    (viewSlots74 ctx.σ v).length

private theorem rv_hold {w : ℕ} {W : ℕ → Prop} {m m' : Mem w} {a v : ℕ} (f : FrameOn W m m')
    (h : Holds m a v) (ha : ¬ W a) (fa : a < 2 ^ w) : Holds m' a v := by
  rw [Holds, f.read fa ha]
  exact h

private theorem rv_holds_eq {w : ℕ} {m : Mem w} {a x y : ℕ} (h : Holds m a x) (e : x = y) :
    Holds m a y := e ▸ h

private theorem rv_word_eq {w : ℕ} {m : Mem w} {a x : ℕ} {v : BitVec w} (h : Holds m a x)
    (hv : m (BitVec.ofNat w a) = some (.word v)) : v = BitVec.ofNat w x := by
  rw [h] at hv
  injection hv with hv
  injection hv with hv
  exact hv.symm

private theorem rv_ofNat_zero {w a : ℕ} (h : (0 : BitVec w) = BitVec.ofNat w a) (ha : a < 2 ^ w) :
    a = 0 := by
  have := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt ha] at this
  omega

private theorem rv_viewArrays_same {ctx : Section74Context n} {j : Fin ctx.rounds}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {v : RoundPathView} {V : ℕ}
    {m m' : Mem (wordWidth 96 n)} (h : ViewArrays74 ctx j raw v V m) (s : Same V (V + 4 * n) m m')
    (top : V + 4 * n ≤ 2 ^ wordWidth 96 n) : ViewArrays74 ctx j raw v V m' := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun x ↦ ?_, fun r ↦ ?_, fun x ↦ ?_, fun r ↦ ?_⟩
  · have := x.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact a x
  · have := r.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact b r
  · have := x.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact c x
  · have := r.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact d r

private theorem rv_orderArrays_same {ctx : Section74Context n} {j : Fin ctx.rounds}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {step : RoundConversion} {O : ℕ}
    {m m' : Mem (wordWidth 96 n)} (h : OrderArrays74 ctx j raw step O m)
    (s : Same O (O + 3 * n) m m') (top : O + 3 * n ≤ 2 ^ wordWidth 96 n) :
    OrderArrays74 ctx j raw step O m' := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨fun r ↦ ?_, fun x ↦ ?_, fun r ↦ ?_⟩
  · have := r.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact a r
  · have := x.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact b x
  · have := r.isLt
    rw [Holds, s.read (by omega) (by omega) (by omega)]
    exact c r

private theorem rv_done_low {ctx : Section74Context n} {j : Fin ctx.rounds}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {DV DS : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (hσ : ctx.σ = 36)
    (h : RvDone ctx j raw DV DS m) (f : FrameOn W m m') (hW : ∀ i, W i → i < regionBase n .views) :
    RvDone ctx j raw DV DS m' := by
  obtain ⟨-, -, -, -, -, -, hV, hfit, hq⟩ := rv_lay n
  have vf := views_fit n (by omega : ctx.σ ≤ 36)
  have ve : regionBase n .views ≤ viewsEnd74 n ctx.σ := by unfold viewsEnd74; omega
  refine ⟨fun v hv hd ↦ ?_, fun s hs hd ↦ ?_⟩
  · obtain ⟨w1, w2⟩ := viewBase74_window n hv
    exact rv_viewArrays_same (h.1 v hv hd)
      (f.same fun i li ui hw ↦ by have := hW i hw; omega) (by omega)
  · obtain ⟨o1, o2⟩ := orderBase74_window n (by omega) hs
    exact rv_orderArrays_same (h.2 s hs hd)
      (f.same fun i li ui hw ↦ by have := hW i hw; omega) (by omega)

private theorem rv_done_mono {ctx : Section74Context n} {j : Fin ctx.rounds}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {DV DS DV' DS' : ℕ → Prop}
    {m : Mem (wordWidth 96 n)} (h : RvDone ctx j raw DV DS m) (hv : ∀ i, DV' i → DV i)
    (hs : ∀ i, DS' i → DS i) : RvDone ctx j raw DV' DS' m :=
  ⟨fun v hv' hd ↦ h.1 v hv' (hv _ hd), fun s hs' hd ↦ h.2 s hs' (hs _ hd)⟩

private theorem rv_base_frame {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : RvBase Ready ctx L raw j m)
    (st : Static74 m' ctx L) (ready : Ready n ctx m') (f : FrameOn W m m')
    (hW : ∀ i, W i → i < 161 ∨ (165 ≤ i ∧ i < 170) ∨ i = 172 ∨ i = 175 ∨ i = 182 ∨ i = 183 ∨
      (256 ≤ i ∧ i < seg n) ∨ regionBase n .bfsWork ≤ i) : RvBase Ready ctx L raw j m' := by
  obtain ⟨hT, hS, hB, -, -, -, -, hfit, hq⟩ := rv_lay n
  obtain ⟨-, -, ⟨tfit, tb⟩, c161, c162, c163, c164, c170, c171, c173, c174⟩ := h
  have k : ∀ a, ((161 ≤ a ∧ a < 165) ∨ a = 170 ∨ a = 171 ∨ a = 173 ∨ a = 174) → ¬ W a :=
    fun a ha hw ↦ by have := hW a hw; omega
  refine ⟨st, ready, ⟨tfit, fun q ↦ ?_⟩, rv_hold f c161 (k _ (by omega)) (by omega),
    rv_hold f c162 (k _ (by omega)) (by omega), rv_hold f c163 (k _ (by omega)) (by omega),
    rv_hold f c164 (k _ (by omega)) (by omega), rv_hold f c170 (k _ (by omega)) (by omega),
    rv_hold f c171 (k _ (by omega)) (by omega), rv_hold f c173 (k _ (by omega)) (by omega),
    rv_hold f c174 (k _ (by omega)) (by omega)⟩
  have := q.isLt
  rw [f.read (by omega) (fun hw ↦ by have := hW _ hw; omega)]
  exact tb q

private theorem rv_storeConst {w k dst : ℕ} {m : Mem w} (kFits : k < 2 ^ w) (dstFits : dst < 2 ^ w) :
    MemSpec (storeConstCell k dst) m (Writes 3 (cellUpdate m dst (.word (BitVec.ofNat w k)))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeConstCell_exec kFits dstFits

private theorem rv_consts_spec {w : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w) :
    MemSpec rvConsts m (Writes 6 (cellUpdate (cellUpdate m 156 (.word (BitVec.ofNat w 0))) 157
      (.word (BitVec.ofNat w 36)))) := by
  unfold rvConsts
  mstep rv_storeConst (w := w) (k := 0) (dst := 156) (by omega) (by omega)
  mlast rv_storeConst (w := w) (k := 36) (dst := 157) (by omega) (by omega)
  exact ⟨rfl, rfl⟩

private theorem rv_setV_spec {w : ℕ} {m : Mem w} {dst k a b c : ℕ} (big : 256 ≤ 2 ^ w)
    (hd : dst < 256) (hd193 : dst ≠ 193)
    (c174 : Holds m 174 a) (c172 : Holds m 172 b) (c193 : Holds m 193 c) :
    MemSpec (rvSetV dst k) m (Writes (30 + 4 * k) (cellUpdate (cellUpdate m dst
      (.word (BitVec.ofNat w (a + 16 * b)))) dst
        (.word (BitVec.ofNat w (a + 16 * b + 4 * k * c))))) := by
  unfold rvSetV
  mstep bumpCell_spec (mult := 16) c174 c172
  mlast bumpCell_spec (mult := 4 * k) (by cell_read) (by cell_read)
  exact ⟨by omega, rfl⟩

private theorem rv_entry_spec {ctx : Section74Context n} {j : Fin ctx.rounds}
    {m : Mem (wordWidth 96 n)} {f bc flag lc hc FT a b c : ℕ} {s : Fin (2 * ctx.σ + 1)}
    (lowFT : 256 ≤ FT) (top : FT + 4 * f + 4 ≤ 2 ^ wordWidth 96 n) (flag2 : flag < 2)
    (hbc : bc < 256 ∧ bc ≠ 150) (hlc : lc < 256 ∧ lc ≠ 150) (hhc : hc < 256 ∧ hc ≠ 150)
    (ftCell : Holds m 161 FT) (bCell : Holds m bc a) (lCell : Holds m lc b) (hCell : Holds m hc c)
    (ha : a = regionBase n .table + familyBitOffset ctx.σ n j s)
    (hflag : BitVec.ofNat (wordWidth 96 n) flag =
      bitWord (wordWidth 96 n) (familyParams ctx.σ (slotFamily ctx.σ s)).1)
    (hb : b = (familyParams ctx.σ (slotFamily ctx.σ s)).2.1)
    (hc' : c = (familyParams ctx.σ (slotFamily ctx.σ s)).2.2) :
    MemSpec (rvEntry f bc flag lc hc) m fun k m' ↦ k = 31 ∧ RvEntry ctx j FT f s m' ∧
      FrameOn (fun i ↦ i = 150 ∨ (FT + 4 * f ≤ i ∧ i < FT + 4 * f + 4)) m m' := by
  have big := segments_fit n
  have low := low_le_seg n
  subst ha hb hc'
  unfold rvEntry
  mstep storeWordDeref_spec (off := 4 * f) bCell ftCell
  mstep rv_storeConst (k := flag) (dst := 150) (by omega) (by omega)
  mstep storeWordDeref_spec (off := 4 * f + 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 4 * f + 2) (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (off := 4 * f + 3) (by cell_read) (by cell_read)
  refine ⟨rfl, ⟨by cell_read [Holds, Nat.add_assoc], ?_, by cell_read [Holds, Nat.add_assoc],
    by cell_read [Holds, Nat.add_assoc]⟩, by rvw_frame⟩
  rw [← hflag]
  cell_read [Nat.add_assoc]

private theorem rv_entry_frame {ctx : Section74Context n} {j : Fin ctx.rounds} {FT f : ℕ}
    {s : Fin (2 * ctx.σ + 1)} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : RvEntry ctx j FT f s m) (fr : FrameOn W m m')
    (off : ∀ i, FT + 4 * f ≤ i → i < FT + 4 * f + 4 → ¬ W i)
    (top : FT + 4 * f + 4 ≤ 2 ^ wordWidth 96 n) : RvEntry ctx j FT f s m' := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a
  · rw [fr.read (by omega) (off _ (by omega) (by omega))]; exact b
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact c
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact d

private theorem rv_table0 {ctx : Section74Context n} {j : Fin ctx.rounds} {FT : ℕ}
    {m : Mem (wordWidth 96 n)} : View74FamilyTable ctx j [] FT m :=
  fun f hf ↦ absurd hf (by simp)

private theorem rv_table1 {ctx : Section74Context n} {j : Fin ctx.rounds} {FT : ℕ}
    {m : Mem (wordWidth 96 n)} {a : Fin (2 * ctx.σ + 1)} (h0 : RvEntry ctx j FT 0 a m) :
    View74FamilyTable ctx j [a] FT m := by
  intro f hf
  match f, hf with
  | 0, _ => exact h0
  | f + 1, hf => exact absurd hf (by simp)

private theorem rv_table2 {ctx : Section74Context n} {j : Fin ctx.rounds} {FT : ℕ}
    {m : Mem (wordWidth 96 n)} {a b : Fin (2 * ctx.σ + 1)} (h0 : RvEntry ctx j FT 0 a m)
    (h1 : RvEntry ctx j FT 1 b m) : View74FamilyTable ctx j [a, b] FT m := by
  intro f hf
  match f, hf with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | f + 2, hf => exact absurd hf (by simp)

private theorem rv_table3 {ctx : Section74Context n} {j : Fin ctx.rounds} {FT : ℕ}
    {m : Mem (wordWidth 96 n)} {a b c : Fin (2 * ctx.σ + 1)} (h0 : RvEntry ctx j FT 0 a m)
    (h1 : RvEntry ctx j FT 1 b m) (h2 : RvEntry ctx j FT 2 c m) :
    View74FamilyTable ctx j [a, b, c] FT m := by
  intro f hf
  match f, hf with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | f + 3, hf => exact absurd hf (by simp)

private theorem rv_E_lt {w : ℕ} {m : Mem w} {ctx : Section74Context n} {L : StaticData74 n}
    (h : Static74 m ctx L) (npos : 0 < n) : ctx.E < n := by
  rw [h.E_eq]
  have conn : ctx.graph.Connected := h.valid.connected
  have bot : (⊥ : ℕ) < n := by rw [Nat.bot_eq_zero]; exact npos
  unfold StaticData74.E
  refine (Finset.sup_lt_iff bot).mpr fun v _ ↦ ?_
  unfold StaticData74.ecc
  exact (Finset.sup_lt_iff bot).mpr fun t _ ↦ piece74_dist_lt conn v t

private theorem rv_hk {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds} {ans : ℕ}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (rs : RoundState74 Ready ctx L raw j ans m) :
    ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n ∧ (j : ℕ) < 2 ^ wordWidth 96 n := by
  have hE := rv_E_lt rs.static npos
  obtain ⟨tfit, -⟩ := rs.bits
  have hj := j.isLt
  have : ctx.rounds ≤ ctx.rounds * ((2 * ctx.σ + 1) * n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨hT, hS, -, -, -, -, -, hfit, hq⟩ := rv_lay n
  omega

private theorem rv_setup {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds} {ans : ℕ}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (jc : Holds m 176 j)
    (rs : RoundState74 Ready ctx L raw j ans m) :
    MemSpec rvSetup m fun k m1 ↦ RvBase Ready ctx L raw j m1 ∧
      FrameOn (fun i ↦ 161 ≤ i ∧ i < 175) m m1 ∧ k ≤ 200 := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  have hσ : ctx.σ = 36 := rs.static.sigma_eq
  obtain ⟨hk, hjw⟩ := rv_hk npos rs
  obtain ⟨tfit, tb⟩ := rs.bits
  have dir := rs.static.dirs.dir
  have d193 : Holds m 193 n := dir.1
  have d226 : Holds m 226 (regionBase n .table) := dir.2.2.2.2 .table
  have d230 : Holds m 230 (regionBase n .rows) := dir.2.2.2.2 .rows
  have d232 : Holds m 232 (regionBase n .views) := dir.2.2.2.2 .views
  have post : ∀ (M : Mem (wordWidth 96 n)) (k : ℕ), FrameOn (fun i ↦ 161 ≤ i ∧ i < 175) m M →
      Holds M 161 (regionBase n .rows) → Holds M 162 j → Holds M 163 (regionBase n .rows + 12) →
      Holds M 164 (regionBase n .rows + 18) → Holds M 170 (regionBase n .table + 73 * (n * j)) →
      Holds M 171 (regionBase n .table + familyBitOffset ctx.σ n j 0) →
      Holds M 173 (regionBase n .table + 73 * (n * j) + 36 * n) →
      Holds M 174 (regionBase n .views - 4 * n) → k ≤ 200 →
      RvBase Ready ctx L raw j M ∧ FrameOn (fun i ↦ 161 ≤ i ∧ i < 175) m M ∧ k ≤ 200 := by
    intro M k fr a1 a2 a3 a4 a5 a6 a7 a8 c
    have kk := view74_keep hbfs rs.static rs.ready fr fun i h ↦ by omega
    refine ⟨⟨kk.1, kk.2, ⟨tfit, fun q ↦ ?_⟩, a1, a2, a3, a4, a5, a6, a7, a8⟩, fr, c⟩
    have := q.isLt
    rw [fr.read (by omega) (by omega)]
    exact tb q
  unfold rvSetup
  mstep copyWordCell_spec (dst := 162) jc
  mstep copyWordCell_spec (dst := 161) (by cell_read)
  mstep addConstCell_spec (dst := 163) (k := 12) (by cell_read)
  mstep addConstCell_spec (dst := 164) (k := 18) (by cell_read)
  mstep order74MulCells_spec (dst := 170) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 170) (mult := 73) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 173) (mult := 36) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 174) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 174) (by cell_read) (by cell_read)
  mstep subCells_spec (dst := 174) (by cell_read) (by cell_read)
  by_cases hj0 : (j : ℕ) = 0
  · have jc0 : m (BitVec.ofNat _ 176) = some (.word 0) := by rw [jc, hj0]; rfl
    refine MemSpec.iteCell_zero (by cell_read) ?_
    mlast copyWordCell_spec (dst := 171) (by cell_read)
    refine post _ _ (by rvw_frame) (by cell_read [Holds]) (by cell_read [Holds])
      (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) ?_
      (by cell_read [Holds]) (by rvw_val) (by omega)
    simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    exact holds_word_congr (by rw [hj0, rv_off00]; rfl)
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ j) (by cell_read)
      (ofNat_word_ne_zero (by omega) hjw) ?_
    mlast subCells_spec (dst := 171) (by cell_read) (by cell_read)
    refine post _ _ (by rvw_frame) (by cell_read [Holds]) (by cell_read [Holds])
      (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) ?_
      (by cell_read [Holds]) (by rvw_val) (by omega)
    simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    have := rv_off0 (n := n) hσ (Nat.pos_of_ne_zero hj0)
    exact holds_word_congr (by omega)

private theorem rv_view_call {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {DV DS : ℕ → Prop} {glue : Stmt} {cgl : ℕ}
    (hσ : ctx.σ = 36) (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (v : RoundPathView) (hv : v ∈ roundViewList ctx.σ)
    (base : RvBase Ready ctx L raw j m) (done : RvDone ctx j raw DV DS m)
    (hglue : MemSpec glue m fun k m1 ↦ k ≤ cgl ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ v) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ v).length ∧ Holds m1 165 (viewBase74 n v)) :
    MemSpec (rvView bfs glue) m fun k m' ↦
      Static74 m' ctx L ∧ Ready n ctx m' ∧ FrameOn (rvCW n) m m' ∧
      RvDone ctx j raw (fun i ↦ DV i ∨ i = viewIdx74 v) DS m' ∧
      k ≤ cgl + rvVB T ctx j raw v := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, ready, ⟨tfit, tb⟩, c161, c162, c163, c164, -⟩ := base
  have hlen := viewSlots74_length_le ctx.σ v
  obtain ⟨w1, w2⟩ := viewBase74_window n hv
  have vf := views_fit n (by omega : ctx.σ ≤ 36)
  unfold rvView
  refine MemSpec.bind hglue ?_
  rintro k1 m1 ⟨cost1, f1, fam, c160, c165⟩
  have kk := view74_keep hbfs st ready f1 fun i h ↦ by unfold rvGW at h; omega
  have bits1 : View74TableBits ctx raw m1 := ⟨tfit, fun q ↦ by
    have := q.isLt
    rw [f1.read (by omega) (by unfold rvGW; omega)]
    exact tb q⟩
  have g1 : ∀ a, 161 ≤ a → a < 165 → ¬ rvGW n a := fun a h1 h2 ↦ by unfold rvGW; omega
  have tot := view74Blocks_total_le ctx j raw (viewSlots74 ctx.σ v)
  have tot' : n * (view74Blocks ctx j raw (viewSlots74 ctx.σ v)).flatten.length ≤ n * (n * 3) :=
    Nat.mul_le_mul_left n (tot.trans (Nat.mul_le_mul_left n hlen))
  have r1 : n * n * ((viewSlots74 ctx.σ v).length + 1) ≤ n * n * 4 :=
    Nat.mul_le_mul_left _ (by omega)
  have nn : n * (n * 3) = 3 * (n * n) := by ring
  refine MemSpec.mono (view74Build_spec hbfs j raw v (viewSlots74 ctx.σ v)
    (viewSlots74_nodup _ _) (viewSlots74_cover _ _) kk.1 kk.2 bits1 fam le_rfl (by omega)
    (by omega) (by omega) (by omega) (by omega) hk c160
    (rv_hold f1 c161 (g1 _ (by omega) (by omega)) (by omega))
    (rv_hold f1 c162 (g1 _ (by omega) (by omega)) (by omega))
    (rv_hold f1 c163 (g1 _ (by omega) (by omega)) (by omega))
    (rv_hold f1 c164 (g1 _ (by omega) (by omega)) (by omega)) c165) ?_
  rintro k2 m' ⟨rowsOk, labs, -, ⟨ord, sorted, o1, o2, o3, -, -⟩, ready', st', -, -, f2, cost2⟩
  have F : FrameOn (fun i ↦ i < 161 ∨ (165 ≤ i ∧ i < 170) ∨ (256 ≤ i ∧ i < seg n) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .sort + seg n) ∨
      (viewBase74 n v ≤ i ∧ i < viewBase74 n v + 4 * n)) m m' :=
    (f1.mono fun i h ↦ by unfold rvGW at h; omega).trans (f2.mono fun i h ↦ by omega)
  have e := viewOrder74_eq ctx j raw v sorted
  have newV : ViewArrays74 ctx j raw v (viewBase74 n v) m' := by
    refine ⟨fun x ↦ ?_, fun r ↦ ?_, fun x ↦ ?_, fun r ↦ ?_⟩
    · have hx := labs x (by simp)
      rw [Holds, hx, view74Label_fin]
      simp
    · rw [e, Equiv.symm_symm]; exact o1 r
    · rw [e]; exact o2 x
    · rw [e, Equiv.symm_symm, view74Label_fin]; exact o3 r
  refine ⟨st', ready', F.mono fun i h ↦ by unfold rvCW; omega,
    ⟨fun v' hv' hd ↦ ?_, fun s hs hd ↦ ?_⟩, ?_⟩
  · by_cases ev : v' = v
    · subst ev; exact newV
    · have hd' : DV (viewIdx74 v') := hd.resolve_right fun h ↦ ev (viewIdx74_inj hv' hv h)
      obtain ⟨u1, u2⟩ := viewBase74_window n hv'
      have dj := viewBase74_disjoint n hv' hv ev
      exact rv_viewArrays_same (done.1 v' hv' hd') (F.same fun i li ui ↦ by omega) (by omega)
  · obtain ⟨p1, p2⟩ := orderBase74_window n (by omega) hs
    exact rv_orderArrays_same (done.2 s hs hd) (F.same fun i li ui ↦ by omega) (by omega)
  · have hl : (view74Blocks ctx j raw (viewSlots74 ctx.σ v)).flatten.length =
        sampledRows74 ctx (view74Draw ctx j raw) v := view74Rows_length_eq _ _ _ _ rowsOk
    rw [hl] at cost2
    show k1 + k2 ≤ cgl + (sampledRows74 ctx (view74Draw ctx j raw) v * rowSteps T 153 n +
      (35 * n + 50) * sampledRows74 ctx (view74Draw ctx j raw) v +
      200 * (n + 1) * ((viewSlots74 ctx.σ v).length + 1) +
      229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))
    omega

private theorem rv_order_call
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} {DV DS : ℕ → Prop} {glue : Stmt} {cgl : ℕ}
    (hσ : ctx.σ = 36) (step : RoundConversion) (hs : step ∈ roundConversionList ctx.σ)
    (st : Static74 m ctx L) (ready : Ready n ctx m) (done : RvDone ctx j raw DV DS m)
    (hc : DV (viewIdx74 step.coarseView)) (hf : DV (viewIdx74 step.fineView))
    (hglue : MemSpec glue m fun k m1 ↦ k ≤ cgl ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n step.coarseView) ∧ Holds m1 131 (viewBase74 n step.fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ step)) :
    MemSpec (rvOrder glue) m fun k m' ↦ Static74 m' ctx L ∧ Ready n ctx m' ∧
      FrameOn (rvCW n) m m' ∧ RvDone ctx j raw DV (fun i ↦ DS i ∨ i = stepIdx74 step) m' ∧
      k ≤ cgl + orderBound74 n := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨cm, fm⟩ := step_coarseFine_mem hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := shared74_args n (by omega : ctx.σ ≤ 36) hs
  obtain ⟨ob1, ob2⟩ := orderBase74_window n (by omega : ctx.σ ≤ 36) hs
  have vf := views_fit n (by omega : ctx.σ ≤ 36)
  have ve : regionBase n .views ≤ viewsEnd74 n ctx.σ := by unfold viewsEnd74; omega
  unfold rvOrder
  refine MemSpec.bind hglue ?_
  rintro k1 m1 ⟨cost1, f1, c130, c131, c135⟩
  have kk := view74_keep hbfs st ready f1 fun i h ↦ by omega
  have done1 := rv_done_low hσ done f1 fun i h ↦ by omega
  have cv := done1.1 _ cm hc
  have fv := done1.1 _ fm hf
  refine MemSpec.mono (shared74Order_spec (C := 128) (Δ := ctx.Δ)
    (hi := view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.coarseView)).flatten)
    (lo := view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.fineView)).flatten)
    rfl kk.1.dirs.dir (by unfold low74Dir; omega) a1 a2 a3 a4 a5 (view74Label_lt _)
    (view74Label_lt _) c130 c131 c135 (fun i hi ↦ cv.1 ⟨i, hi⟩) (fun i hi ↦ fv.1 ⟨i, hi⟩)) ?_
  rintro k2 m' ⟨ord, sorted, outs, same0, -, -, -, keep, sameV, -, cost2⟩
  have f2 : FrameOn (fun i ↦ (128 ≤ i ∧ i < 142) ∨
      (regionBase n .sort ≤ i ∧ i < regionBase n .views) ∨
      (orderBase74 n ctx.σ step ≤ i ∧ i < orderBase74 n ctx.σ step + 3 * n)) m1 m' := by
    intro i fi wi
    beta_reduce at wi
    by_cases h1 : i < 128
    · exact same0 i fi (Nat.zero_le _) h1
    · by_cases h3 : i < regionBase n .sort ∨ orderBase74 n ctx.σ step + 3 * n ≤ i
      · exact keep i fi (by omega) h3
      · exact sameV i fi (by omega) (by omega)
  have kk2 := view74_keep hbfs kk.1 kk.2 f2 fun i h ↦ by omega
  have F : FrameOn (fun i ↦ i < 161 ∨ (regionBase n .sort ≤ i ∧ i < regionBase n .views) ∨
      (orderBase74 n ctx.σ step ≤ i ∧ i < orderBase74 n ctx.σ step + 3 * n)) m m' :=
    (f1.mono fun i h ↦ by omega).trans (f2.mono fun i h ↦ by omega)
  have e := sharedOrder74_eq ctx j raw step sorted
  obtain ⟨s1, s2, s3⟩ := outs
  have newO : OrderArrays74 ctx j raw step (orderBase74 n ctx.σ step) m' := by
    refine ⟨fun r ↦ ?_, fun x ↦ ?_, fun r ↦ ?_⟩
    · rw [e, Equiv.symm_symm]; exact s1 r
    · rw [e]; exact s2 x
    · rw [e, Equiv.symm_symm]; exact s3 r
  refine ⟨kk2.1, kk2.2, F.mono fun i h ↦ by unfold rvCW; omega,
    ⟨fun v' hv' hd ↦ ?_, fun s hs' hd ↦ ?_⟩, by unfold orderBound74; omega⟩
  · obtain ⟨u1, u2⟩ := viewBase74_window n hv'
    exact rv_viewArrays_same (done.1 v' hv' hd) (F.same fun i li ui ↦ by omega) (by omega)
  · by_cases es : s = step
    · subst es; exact newO
    · have hd' : DS (stepIdx74 s) := hd.resolve_right fun h ↦ es (stepIdx74_inj hs' hs h)
      obtain ⟨p1, p2⟩ := orderBase74_window n (by omega) hs'
      have dj := orderBase74_disjoint n hs' hs es
      exact rv_orderArrays_same (done.2 s hs' hd') (F.same fun i li ui ↦ by omega) (by omega)

def RvFx (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (m0 : Mem (wordWidth 96 n)) (DV DS : ℕ → Prop) (m : Mem (wordWidth 96 n)) : Prop :=
  RvBase Ready ctx L raw j m ∧ RvDone ctx j raw DV DS m ∧ FrameOn (rvWV n) m0 m

def RvIt (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (m0 : Mem (wordWidth 96 n)) (t : ℕ) (DV DS : ℕ → Prop) (m : Mem (wordWidth 96 n)) : Prop :=
  RvBase Ready ctx L raw j m ∧ Holds m 172 (n * t) ∧
  Holds m 175 (regionBase n .views + 579 * n + 15 * (n * t)) ∧ Holds m 182 t ∧
  Holds m 183 (36 - (t - 1)) ∧ RvDone ctx j raw DV DS m ∧ FrameOn (rvWV n) m0 m

def RvInv (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (m0 : Mem (wordWidth 96 n)) (g : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  g ≤ 36 ∧ RvBase Ready ctx L raw j m ∧ Holds m 182 (g + 1) ∧ Holds m 183 (36 - g) ∧
  RvDone ctx j raw (fun i ↦ i < 4 * g + 3) (fun i ↦ 2 ≤ i ∧ i < 5 * g + 2) m ∧
  FrameOn (rvWV n) m0 m

section phases
variable {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
  {bfs : Stmt} {T : ℕ → ℕ} {ctx : Section74Context n} {L : StaticData74 n}
  {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
  {m0 : Mem (wordWidth 96 n)}

private theorem rv_low (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36) {DV DS : ℕ → Prop}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (base : RvBase Ready ctx L raw j m)
    (done : RvDone ctx j raw DV DS m) (f0 : FrameOn (rvWV n) m0 m) (fr : FrameOn W m m')
    (hW : ∀ i, W i → i < 161 ∨ (165 ≤ i ∧ i < 170) ∨ i = 172 ∨ i = 175 ∨ i = 182 ∨ i = 183) :
    RvBase Ready ctx L raw j m' ∧ RvDone ctx j raw DV DS m' ∧ FrameOn (rvWV n) m0 m' := by
  obtain ⟨-, -, -, -, -, -, hV, hfit, hq⟩ := rv_lay n
  have kk := view74_keep hbfs base.1 base.2.1 fr fun i h ↦ by have := hW i h; omega
  exact ⟨rv_base_frame base kk.1 kk.2 fr fun i h ↦ by have := hW i h; omega,
    rv_done_low hσ done fr fun i h ↦ by have := hW i h; omega,
    f0.trans (fr.mono fun i h ↦ by have := hW i h; unfold rvWV ctl74Item ctl74ItemLeft; omega)⟩

private theorem rv_fx_mono {DV DS DV' DS' : ℕ → Prop} {m : Mem (wordWidth 96 n)}
    (fx : RvFx Ready ctx L raw j m0 DV DS m) (hv : ∀ i, DV' i → DV i) (hs : ∀ i, DS' i → DS i) :
    RvFx Ready ctx L raw j m0 DV' DS' m :=
  ⟨fx.1, rv_done_mono fx.2.1 hv hs, fx.2.2⟩

private theorem rv_it_mono {t : ℕ} {DV DS DV' DS' : ℕ → Prop} {m : Mem (wordWidth 96 n)}
    (it : RvIt Ready ctx L raw j m0 t DV DS m) (hv : ∀ i, DV' i → DV i)
    (hs : ∀ i, DS' i → DS i) : RvIt Ready ctx L raw j m0 t DV' DS' m :=
  ⟨it.1, it.2.1, it.2.2.1, it.2.2.2.1, it.2.2.2.2.1, rv_done_mono it.2.2.2.2.2.1 hv hs,
    it.2.2.2.2.2.2⟩

private theorem rv_fx_call {DV DS DV' DS' : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (fx : RvFx Ready ctx L raw j m0 DV DS m) (st : Static74 m' ctx L) (ready : Ready n ctx m')
    (fr : FrameOn (rvCW n) m m') (done : RvDone ctx j raw DV' DS' m') :
    RvFx Ready ctx L raw j m0 DV' DS' m' :=
  ⟨rv_base_frame fx.1 st ready fr (fun i h ↦ by unfold rvCW at h; omega), done,
    fx.2.2.trans (fr.mono fun _ h ↦ rv_cw_wv h)⟩

private theorem rv_it_call {t : ℕ} {DV DS DV' DS' : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (it : RvIt Ready ctx L raw j m0 t DV DS m) (st : Static74 m' ctx L) (ready : Ready n ctx m')
    (fr : FrameOn (rvCW n) m m') (done : RvDone ctx j raw DV' DS' m') :
    RvIt Ready ctx L raw j m0 t DV' DS' m' := by
  obtain ⟨hT, hS, hB, -, -, -, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨base, c172, c175, c182, c183, -, f0⟩ := it
  have off : ∀ a, 170 ≤ a → a < 256 → ¬ rvCW n a := fun a h1 h2 hw ↦ by unfold rvCW at hw; omega
  exact ⟨rv_base_frame base st ready fr (fun i h ↦ by unfold rvCW at h; omega),
    rv_hold fr c172 (off _ (by omega) (by omega)) (by omega),
    rv_hold fr c175 (off _ (by omega) (by omega)) (by omega),
    rv_hold fr c182 (off _ (by omega) (by omega)) (by omega),
    rv_hold fr c183 (off _ (by omega) (by omega)) (by omega), done,
    f0.trans (fr.mono fun _ h ↦ rv_cw_wv h)⟩

private theorem rv_fx_view (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n) (v : RoundPathView)
    (hv : v ∈ roundViewList ctx.σ) {DV DS : ℕ → Prop} {m : Mem (wordWidth 96 n)} {glue : Stmt}
    {cgl : ℕ} (fx : RvFx Ready ctx L raw j m0 DV DS m)
    (hglue : MemSpec glue m fun k m1 ↦ k ≤ cgl ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ v) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ v).length ∧ Holds m1 165 (viewBase74 n v)) :
    MemSpec (rvView bfs glue) m fun k m' ↦
      RvFx Ready ctx L raw j m0 (fun i ↦ DV i ∨ i = viewIdx74 v) DS m' ∧
        k ≤ cgl + rvVB T ctx j raw v :=
  MemSpec.mono (rv_view_call hbfs hσ hk v hv fx.1 fx.2.1 hglue)
    fun _ _ ⟨st, ready, fr, done, c⟩ ↦ ⟨rv_fx_call fx st ready fr done, c⟩

private theorem rv_it_view (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n) (v : RoundPathView)
    (hv : v ∈ roundViewList ctx.σ) {t : ℕ} {DV DS : ℕ → Prop} {m : Mem (wordWidth 96 n)}
    {glue : Stmt} {cgl : ℕ} (it : RvIt Ready ctx L raw j m0 t DV DS m)
    (hglue : MemSpec glue m fun k m1 ↦ k ≤ cgl ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ v) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ v).length ∧ Holds m1 165 (viewBase74 n v)) :
    MemSpec (rvView bfs glue) m fun k m' ↦
      RvIt Ready ctx L raw j m0 t (fun i ↦ DV i ∨ i = viewIdx74 v) DS m' ∧
        k ≤ cgl + rvVB T ctx j raw v :=
  MemSpec.mono (rv_view_call hbfs hσ hk v hv it.1 it.2.2.2.2.2.1 hglue)
    fun _ _ ⟨st, ready, fr, done, c⟩ ↦ ⟨rv_it_call it st ready fr done, c⟩

private theorem rv_fx_order (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    (step : RoundConversion) (hs : step ∈ roundConversionList ctx.σ) {DV DS : ℕ → Prop}
    {m : Mem (wordWidth 96 n)} {glue : Stmt} {cgl : ℕ} (fx : RvFx Ready ctx L raw j m0 DV DS m)
    (hc : DV (viewIdx74 step.coarseView)) (hf : DV (viewIdx74 step.fineView))
    (hglue : MemSpec glue m fun k m1 ↦ k ≤ cgl ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n step.coarseView) ∧ Holds m1 131 (viewBase74 n step.fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ step)) :
    MemSpec (rvOrder glue) m fun k m' ↦
      RvFx Ready ctx L raw j m0 DV (fun i ↦ DS i ∨ i = stepIdx74 step) m' ∧
        k ≤ cgl + orderBound74 n :=
  MemSpec.mono (rv_order_call hbfs hσ step hs fx.1.1 fx.1.2.1 fx.2.1 hc hf hglue)
    fun _ _ ⟨st, ready, fr, done, c⟩ ↦ ⟨rv_fx_call fx st ready fr done, c⟩

private theorem rv_it_order (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    (step : RoundConversion) (hs : step ∈ roundConversionList ctx.σ) {t : ℕ} {DV DS : ℕ → Prop}
    {m : Mem (wordWidth 96 n)} {glue : Stmt} {cgl : ℕ} (it : RvIt Ready ctx L raw j m0 t DV DS m)
    (hc : DV (viewIdx74 step.coarseView)) (hf : DV (viewIdx74 step.fineView))
    (hglue : MemSpec glue m fun k m1 ↦ k ≤ cgl ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n step.coarseView) ∧ Holds m1 131 (viewBase74 n step.fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ step)) :
    MemSpec (rvOrder glue) m fun k m' ↦
      RvIt Ready ctx L raw j m0 t DV (fun i ↦ DS i ∨ i = stepIdx74 step) m' ∧
        k ≤ cgl + orderBound74 n :=
  MemSpec.mono (rv_order_call hbfs hσ step hs it.1.1 it.1.2.1 it.2.2.2.2.2.1 hc hf hglue)
    fun _ _ ⟨st, ready, fr, done, c⟩ ↦ ⟨rv_it_call it st ready fr done, c⟩

end phases

private theorem rv_idx {t : ℕ} (t1 : 1 ≤ t) :
    viewIdx74 (.typed t) = 4 * t - 1 + 0 ∧ viewIdx74 (.cumulative t) = 4 * t - 1 + 1 ∧
    viewIdx74 (.search t) = 4 * t - 1 + 2 ∧ viewIdx74 (.auxiliary t) = 4 * t - 1 + 3 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  simp only [viewIdx74]
  omega

private theorem rv_sidx {t : ℕ} (t1 : 1 ≤ t) :
    stepIdx74 (.oldToSearch t) = 5 * t - 3 + 0 ∧ stepIdx74 (.searchToTyped t) = 5 * t - 3 + 1 ∧
    stepIdx74 (.previousToAuxiliary t) = 5 * t - 3 + 2 ∧
    stepIdx74 (.typedToAuxiliary t) = 5 * t - 3 + 3 ∧
    stepIdx74 (.auxiliaryToCumulative t) = 5 * t - 3 + 4 := by
  simp only [stepIdx74]
  omega

private theorem rv_famB {σ : ℕ} (hσ : 1 ≤ σ) {h : 2 * σ < 2 * σ + 1} :
    slotFamily σ ⟨2 * σ, h⟩ = .cumulative σ := by
  unfold slotFamily
  simp only
  rw [if_neg (by omega), if_neg (by omega)]
  congr 1
  omega

section glue
variable {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
  {ctx : Section74Context n} {L : StaticData74 n}
  {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
  {m : Mem (wordWidth 96 n)}

private theorem rv_gPrev (hσ : ctx.σ = 36) (base : RvBase Ready ctx L raw j m) :
    MemSpec rvGPrev m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ .previousFull) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ .previousFull).length ∧
      Holds m1 165 (viewBase74 n .previousFull) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, -, c171, -, -⟩ := base
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  rw [rv_slots_prev]
  unfold rvGPrev
  mstep rv_consts_spec (by omega)
  mstep rv_storeConst (k := 1) (dst := 160) (by omega) (by omega)
  mstep copyWordCell_spec (dst := 165) (by cell_read)
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 171) (flag := 0) (lc := 156) (hc := 157)
    (FT := regionBase n .rows) (a := regionBase n .table + familyBitOffset ctx.σ n j 0)
    (b := 0) (c := 36) (s := ⟨0, by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) rfl ?_ ?_ ?_) ?_
  · rw [rv_fam0]; rfl
  · rw [rv_fam0]; rfl
  · rw [rv_fam0]; simp [familyParams, hσ]
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine ⟨by omega, ?_, rv_table1 e0, rv_hold f2 (by cell_read [Holds]) (by omega) (by omega), ?_⟩
  · refine FrameOn.trans ?_ (f2.mono fun i h ↦ by unfold rvGW; omega)
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f2 (v := regionBase n .views) (by cell_read [Holds]) (by omega)
      (by omega)) (by unfold viewBase74; simp [viewIdx74])

private theorem rv_gCum0 (base : RvBase Ready ctx L raw j m) :
    MemSpec rvGCum0 m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.cumulative 0)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.cumulative 0)).length ∧
      Holds m1 165 (viewBase74 n (.cumulative 0)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  rw [rv_slots_cum0]
  unfold rvGCum0
  mstep rv_storeConst (k := 0) (dst := 160) (by omega) (by omega)
  mlast bumpCell_spec (dst := 165) (mult := 4) (by cell_read) (by cell_read)
  refine ⟨by omega, by unfold rvGW; rvw_frame, rv_table0, by cell_read [Holds], ?_⟩
  exact rv_holds_eq (x := regionBase n .views + 4 * n) (by cell_read [Holds])
    (by unfold viewBase74; simp [viewIdx74])

private theorem rv_gBridge (hσ : ctx.σ = 36) (base : RvBase Ready ctx L raw j m) :
    MemSpec rvGBridge m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.boundaryBridge ctx.σ)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.boundaryBridge ctx.σ)).length ∧
      Holds m1 165 (viewBase74 n (.boundaryBridge ctx.σ)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, c170, c171, -, -⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  rw [rv_slots_bridge (by omega : 1 ≤ ctx.σ)]
  unfold rvGBridge
  mstep rv_consts_spec (by omega)
  mstep bumpCell_spec (dst := 153) (mult := 72) (by cell_read) (by cell_read)
  mstep rv_storeConst (k := 2) (dst := 160) (by omega) (by omega)
  mstep bumpCell_spec (dst := 165) (mult := 8) (by cell_read) (by cell_read)
  refine MemSpec.bind (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 171) (flag := 0) (lc := 156) (hc := 157)
    (FT := regionBase n .rows) (a := regionBase n .table + familyBitOffset ctx.σ n j 0)
    (b := 0) (c := 36) (s := ⟨0, by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) rfl ?_ ?_ ?_) ?_
  · rw [rv_fam0]; rfl
  · rw [rv_fam0]; rfl
  · rw [rv_fam0]; simp [familyParams, hσ]
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 1) (bc := 153) (flag := 1) (lc := 156) (hc := 157)
    (FT := regionBase n .rows) (a := regionBase n .table + 73 * (n * j) + 72 * n)
    (b := 0) (c := 36) (s := ⟨2 * ctx.σ, by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := 2 * ctx.σ) hσ (by omega), hσ]
    ring
  · rw [rv_famB (by omega)]; rfl
  · rw [rv_famB (by omega)]; rfl
  · rw [rv_famB (by omega)]; simp [familyParams, hσ]
  rintro k3 m3 ⟨rfl, e1, f3⟩
  refine ⟨by omega, ?_, rv_table2 (rv_entry_frame e0 f3 (fun i h1 h2 ↦ by omega) (by omega)) e1,
    rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega),
    ?_⟩
  · refine FrameOn.trans ?_ ((f2.mono fun i h ↦ by unfold rvGW; omega).trans
      (f3.mono fun i h ↦ by unfold rvGW; omega))
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f3 (rv_hold f2 (v := regionBase n .views + 8 * n)
      (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega))
      (by unfold viewBase74; simp [viewIdx74]; ring)

private theorem rv_gTyped {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (t36 : t ≤ 36)
    (base : RvBase Ready ctx L raw j m) (c172 : Holds m 172 (n * t)) (c182 : Holds m 182 t) :
    MemSpec rvGTyped m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.typed t)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.typed t)).length ∧
      Holds m1 165 (viewBase74 n (.typed t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, c170, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  rw [rv_slots_typed t1 (by omega : t ≤ ctx.σ)]
  unfold rvGTyped
  mstep rv_consts_spec (by omega)
  mstep subConstCell_spec (dst := 151) (k := 1) (by cell_read)
  mstep order74AddCells_spec (dst := 153) (by cell_read) (by cell_read)
  mstep rv_storeConst (k := 1) (dst := 160) (by omega) (by omega)
  mstep rv_setV_spec (dst := 165) (k := 0) (by omega) (by omega) (by omega) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 153) (flag := 1)
    (lc := 151) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + n * t) (b := t - 1) (c := t)
    (s := ⟨t, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := t) hσ (by omega)]
    ring
  · rw [rv_famT t1 (by omega)]; rfl
  · rw [rv_famT t1 (by omega)]; rfl
  · rw [rv_famT t1 (by omega)]; rfl
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine ⟨by omega, ?_, rv_table1 e0, rv_hold f2 (by cell_read [Holds]) (by omega) (by omega), ?_⟩
  · refine FrameOn.trans ?_ (f2.mono fun i h ↦ by unfold rvGW; omega)
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f2 (v := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 0 * n)
      (by cell_read [Holds]) (by omega) (by omega)) (rv_vbEq t1 _ iT)

private theorem rv_gCum {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (t36 : t ≤ 36)
    (base : RvBase Ready ctx L raw j m) (c172 : Holds m 172 (n * t)) (c182 : Holds m 182 t) :
    MemSpec rvGCum m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.cumulative t)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.cumulative t)).length ∧
      Holds m1 165 (viewBase74 n (.cumulative t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, -, -, c173, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  rw [rv_slots_cum t1 (by omega : t ≤ ctx.σ)]
  unfold rvGCum
  mstep rv_consts_spec (by omega)
  mstep order74AddCells_spec (dst := 153) (by cell_read) (by cell_read)
  mstep rv_storeConst (k := 1) (dst := 160) (by omega) (by omega)
  mstep rv_setV_spec (dst := 165) (k := 1) (by omega) (by omega) (by omega) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 153) (flag := 1)
    (lc := 156) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + 36 * n + n * t) (b := 0) (c := t)
    (s := ⟨ctx.σ + t, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := ctx.σ + t) hσ (by omega), hσ]
    ring
  · rw [rv_famC t1]; rfl
  · rw [rv_famC t1]; rfl
  · rw [rv_famC t1]; rfl
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine ⟨by omega, ?_, rv_table1 e0, rv_hold f2 (by cell_read [Holds]) (by omega) (by omega), ?_⟩
  · refine FrameOn.trans ?_ (f2.mono fun i h ↦ by unfold rvGW; omega)
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f2 (v := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 1 * n)
      (by cell_read [Holds]) (by omega) (by omega)) (rv_vbEq t1 _ iC)

private theorem rv_gSearch {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (t36 : t ≤ 36)
    (base : RvBase Ready ctx L raw j m) (c172 : Holds m 172 (n * t)) (c182 : Holds m 182 t) :
    MemSpec rvGSearch m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.search t)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.search t)).length ∧
      Holds m1 165 (viewBase74 n (.search t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, c170, c171, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  rw [rv_slots_search t1 (by omega : t ≤ ctx.σ)]
  unfold rvGSearch
  mstep rv_consts_spec (by omega)
  mstep subConstCell_spec (dst := 151) (k := 1) (by cell_read)
  mstep order74AddCells_spec (dst := 153) (by cell_read) (by cell_read)
  mstep rv_storeConst (k := 2) (dst := 160) (by omega) (by omega)
  mstep rv_setV_spec (dst := 165) (k := 2) (by omega) (by omega) (by omega) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])
  refine MemSpec.bind (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 171) (flag := 0)
    (lc := 156) (hc := 157) (FT := regionBase n .rows)
    (a := regionBase n .table + familyBitOffset ctx.σ n j 0)
    (b := 0) (c := 36) (s := ⟨0, by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) rfl ?_ ?_ ?_) ?_
  · rw [rv_fam0]; rfl
  · rw [rv_fam0]; rfl
  · rw [rv_fam0]; simp [familyParams, hσ]
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 1) (bc := 153) (flag := 1)
    (lc := 151) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + n * t) (b := t - 1) (c := t)
    (s := ⟨t, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := t) hσ (by omega)]
    ring
  · rw [rv_famT t1 (by omega)]; rfl
  · rw [rv_famT t1 (by omega)]; rfl
  · rw [rv_famT t1 (by omega)]; rfl
  rintro k3 m3 ⟨rfl, e1, f3⟩
  refine ⟨by omega, ?_, rv_table2 (rv_entry_frame e0 f3 (fun i h1 h2 ↦ by omega) (by omega)) e1,
    rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega),
    ?_⟩
  · refine FrameOn.trans ?_ ((f2.mono fun i h ↦ by unfold rvGW; omega).trans
      (f3.mono fun i h ↦ by unfold rvGW; omega))
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f3 (rv_hold f2
      (v := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 2 * n)
      (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega)) (rv_vbEq t1 _ iS)

private theorem rv_gAux1 (hσ : ctx.σ = 36) (base : RvBase Ready ctx L raw j m)
    (c172 : Holds m 172 (n * 1)) (c182 : Holds m 182 1) :
    MemSpec rvGAux1 m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.auxiliary 1)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.auxiliary 1)).length ∧
      Holds m1 165 (viewBase74 n (.auxiliary 1)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, c170, -, c173, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx (le_refl 1)
  rw [rv_slots_aux1 (by omega : 1 ≤ ctx.σ)]
  unfold rvGAux1
  mstep rv_consts_spec (by omega)
  mstep order74AddCells_spec (dst := 153) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 154) (by cell_read) (by cell_read)
  mstep rv_storeConst (k := 2) (dst := 160) (by omega) (by omega)
  mstep rv_setV_spec (dst := 165) (k := 3) (by omega) (by omega) (by omega) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])
  refine MemSpec.bind (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 153) (flag := 1)
    (lc := 156) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + n * 1) (b := 0) (c := 1)
    (s := ⟨1, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := 1) hσ (by omega)]
    ring
  · rw [rv_famT (le_refl 1) (by omega)]; rfl
  · rw [rv_famT (le_refl 1) (by omega)]; rfl
  · rw [rv_famT (le_refl 1) (by omega)]; rfl
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 1) (bc := 154) (flag := 1)
    (lc := 156) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + 36 * n + n * 1) (b := 0) (c := 1)
    (s := ⟨ctx.σ + 1, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := ctx.σ + 1) hσ (by omega), hσ]
    ring
  · rw [rv_famC (le_refl 1)]; rfl
  · rw [rv_famC (le_refl 1)]; rfl
  · rw [rv_famC (le_refl 1)]; rfl
  rintro k3 m3 ⟨rfl, e1, f3⟩
  refine ⟨by omega, ?_, rv_table2 (rv_entry_frame e0 f3 (fun i h1 h2 ↦ by omega) (by omega)) e1,
    rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega),
    ?_⟩
  · refine FrameOn.trans ?_ ((f2.mono fun i h ↦ by unfold rvGW; omega).trans
      (f3.mono fun i h ↦ by unfold rvGW; omega))
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f3 (rv_hold f2
      (v := regionBase n .views - 4 * n + 16 * (n * 1) + 4 * 3 * n)
      (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega))
      (rv_vbEq (le_refl 1) _ iA)

private theorem rv_gAuxG {t : ℕ} (hσ : ctx.σ = 36) (t2 : 2 ≤ t) (t36 : t ≤ 36)
    (base : RvBase Ready ctx L raw j m) (c172 : Holds m 172 (n * t)) (c182 : Holds m 182 t) :
    MemSpec rvGAuxG m fun k m1 ↦ k ≤ 200 ∧ FrameOn (rvGW n) m m1 ∧
      View74FamilyTable ctx j (viewSlots74 ctx.σ (.auxiliary t)) (regionBase n .rows) m1 ∧
      Holds m1 160 (viewSlots74 ctx.σ (.auxiliary t)).length ∧
      Holds m1 165 (viewBase74 n (.auxiliary t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, c161, -, -, -, c170, -, c173, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have t1 : 1 ≤ t := by omega
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  have ar := rv_arith1 (n := n) t1
  rw [rv_slots_auxG (by omega : 2 ≤ ctx.σ) t2 (by omega : t ≤ ctx.σ)]
  unfold rvGAuxG
  mstep rv_consts_spec (by omega)
  mstep subConstCell_spec (dst := 151) (k := 1) (by cell_read)
  mstep order74AddCells_spec (dst := 153) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 154) (by cell_read) (by cell_read)
  mstep subCells_spec (dst := 155) (by cell_read) (by cell_read)
  mstep rv_storeConst (k := 3) (dst := 160) (by omega) (by omega)
  mstep rv_setV_spec (dst := 165) (k := 3) (by omega) (by omega) (by omega) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])
  refine MemSpec.bind (rv_entry_spec (ctx := ctx) (j := j) (f := 0) (bc := 153) (flag := 1)
    (lc := 151) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + n * t) (b := t - 1) (c := t)
    (s := ⟨t, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := t) hσ (by omega)]
    ring
  · rw [rv_famT t1 (by omega)]; rfl
  · rw [rv_famT t1 (by omega)]; rfl
  · rw [rv_famT t1 (by omega)]; rfl
  rintro k2 m2 ⟨rfl, e0, f2⟩
  refine MemSpec.bind (rv_entry_spec (ctx := ctx) (j := j) (f := 1) (bc := 155) (flag := 1)
    (lc := 156) (hc := 151) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + 36 * n + n * t - n) (b := 0) (c := t - 1)
    (s := ⟨ctx.σ + (t - 1), by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega))
    (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := ctx.σ + (t - 1)) hσ (by omega), hσ]
    omega
  · rw [rv_famC (by omega : 1 ≤ t - 1)]; rfl
  · rw [rv_famC (by omega : 1 ≤ t - 1)]; rfl
  · rw [rv_famC (by omega : 1 ≤ t - 1)]; rfl
  rintro k3 m3 ⟨rfl, e1, f3⟩
  refine MemSpec.mono (rv_entry_spec (ctx := ctx) (j := j) (f := 2) (bc := 154) (flag := 1)
    (lc := 156) (hc := 182) (FT := regionBase n .rows)
    (a := regionBase n .table + 73 * (n * j) + 36 * n + n * t) (b := 0) (c := t)
    (s := ⟨ctx.σ + t, by omega⟩) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
    (rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega))
    (rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega))
    (rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega))
    (rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega))
    ?_ ?_ ?_ ?_) ?_
  · dsimp only
    rw [rv_offPos (s := ctx.σ + t) hσ (by omega), hσ]
    ring
  · rw [rv_famC t1]; rfl
  · rw [rv_famC t1]; rfl
  · rw [rv_famC t1]; rfl
  rintro k4 m4 ⟨rfl, e2, f4⟩
  refine ⟨by omega, ?_, rv_table3
    (rv_entry_frame (rv_entry_frame e0 f3 (fun i h1 h2 ↦ by omega) (by omega)) f4
      (fun i h1 h2 ↦ by omega) (by omega))
    (rv_entry_frame e1 f4 (fun i h1 h2 ↦ by omega) (by omega)) e2,
    rv_hold f4 (rv_hold f3 (rv_hold f2 (by cell_read [Holds]) (by omega) (by omega)) (by omega)
      (by omega)) (by omega) (by omega), ?_⟩
  · refine FrameOn.trans ?_ ((f2.mono fun i h ↦ by unfold rvGW; omega).trans
      ((f3.mono fun i h ↦ by unfold rvGW; omega).trans (f4.mono fun i h ↦ by unfold rvGW; omega)))
    unfold rvGW; rvw_frame
  · exact rv_holds_eq (rv_hold f4 (rv_hold f3 (rv_hold f2
      (v := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 3 * n)
      (by cell_read [Holds]) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
      (rv_vbEq t1 _ iA)

private theorem rv_gOTS {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (base : RvBase Ready ctx L raw j m)
    (c172 : Holds m 172 (n * t))
    (c175 : Holds m 175 (regionBase n .views + 579 * n + 15 * (n * t))) :
    MemSpec rvGOTS m fun k m1 ↦ k ≤ 100 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.oldToSearch t).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.oldToSearch t).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.oldToSearch t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, -, -, -, -, -, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_sidx t1
  unfold rvGOTS
  mstep copyWordCell_spec (dst := 130) d232
  mstep rv_setV_spec (dst := 131) (k := 2) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mlast bumpCell_spec (dst := 135) (mult := 0) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views) (by cell_read [Holds])
      (by unfold viewBase74; simp [RoundConversion.coarseView, viewIdx74])
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 2 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iS)
  · exact rv_holds_eq (x := regionBase n .views + 579 * n + 15 * (n * t) + 3 * 0 * n)
      (by cell_read [Holds]) (rv_obEq hσ t1 _ sO)

private theorem rv_gSTT {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (base : RvBase Ready ctx L raw j m)
    (c172 : Holds m 172 (n * t))
    (c175 : Holds m 175 (regionBase n .views + 579 * n + 15 * (n * t))) :
    MemSpec rvGSTT m fun k m1 ↦ k ≤ 100 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.searchToTyped t).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.searchToTyped t).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.searchToTyped t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, -, -, -, -, -, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_sidx t1
  unfold rvGSTT
  mstep rv_setV_spec (dst := 130) (k := 0) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mstep rv_setV_spec (dst := 131) (k := 2) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mlast bumpCell_spec (dst := 135) (mult := 3) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 0 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iT)
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 2 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iS)
  · exact rv_holds_eq (x := regionBase n .views + 579 * n + 15 * (n * t) + 3 * 1 * n)
      (by cell_read [Holds]) (rv_obEq hσ t1 _ sS)

private theorem rv_gPTA1 (hσ : ctx.σ = 36) (base : RvBase Ready ctx L raw j m)
    (c172 : Holds m 172 (n * 1))
    (c175 : Holds m 175 (regionBase n .views + 579 * n + 15 * (n * 1))) :
    MemSpec rvGPTA1 m fun k m1 ↦ k ≤ 100 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.previousToAuxiliary 1).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.previousToAuxiliary 1).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.previousToAuxiliary 1)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, -, -, -, -, -, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx (le_refl 1)
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_sidx (le_refl 1)
  unfold rvGPTA1
  mstep bumpCell_spec (dst := 130) (mult := 4) d232 c193
  mstep rv_setV_spec (dst := 131) (k := 3) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mlast bumpCell_spec (dst := 135) (mult := 6) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views + 4 * n) (by cell_read [Holds])
      (by unfold viewBase74; simp [RoundConversion.coarseView, viewIdx74])
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * 1) + 4 * 3 * n)
      (by cell_read [Holds]) (rv_vbEq (le_refl 1) _ iA)
  · exact rv_holds_eq (x := regionBase n .views + 579 * n + 15 * (n * 1) + 3 * 2 * n)
      (by cell_read [Holds]) (rv_obEq hσ (le_refl 1) _ sP)

private theorem rv_gPTAG {t : ℕ} (hσ : ctx.σ = 36) (t2 : 2 ≤ t)
    (base : RvBase Ready ctx L raw j m) (c172 : Holds m 172 (n * t))
    (c175 : Holds m 175 (regionBase n .views + 579 * n + 15 * (n * t))) :
    MemSpec rvGPTAG m fun k m1 ↦ k ≤ 100 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.previousToAuxiliary t).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.previousToAuxiliary t).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.previousToAuxiliary t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, -, -, -, -, -, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  have t1 : 1 ≤ t := by omega
  have nt : n ≤ n * t := Nat.le_mul_of_pos_right n (by omega)
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_sidx t1
  unfold rvGPTAG
  mstep subCells_spec (dst := 152) c172 c193
  mstep bumpCell_spec (dst := 130) (mult := 16) (by cell_read) (by cell_read)
  mstep rv_setV_spec (dst := 131) (k := 3) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mlast bumpCell_spec (dst := 135) (mult := 6) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views + 16 * (n * t - n)) (by cell_read [Holds])
      (rv_vbPred t2)
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 3 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iA)
  · exact rv_holds_eq (x := regionBase n .views + 579 * n + 15 * (n * t) + 3 * 2 * n)
      (by cell_read [Holds]) (rv_obEq hσ t1 _ sP)

private theorem rv_gTTA {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (base : RvBase Ready ctx L raw j m)
    (c172 : Holds m 172 (n * t))
    (c175 : Holds m 175 (regionBase n .views + 579 * n + 15 * (n * t))) :
    MemSpec rvGTTA m fun k m1 ↦ k ≤ 100 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.typedToAuxiliary t).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.typedToAuxiliary t).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.typedToAuxiliary t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, -, -, -, -, -, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_sidx t1
  unfold rvGTTA
  mstep rv_setV_spec (dst := 130) (k := 0) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mstep rv_setV_spec (dst := 131) (k := 3) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mlast bumpCell_spec (dst := 135) (mult := 9) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 0 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iT)
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 3 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iA)
  · exact rv_holds_eq (x := regionBase n .views + 579 * n + 15 * (n * t) + 3 * 3 * n)
      (by cell_read [Holds]) (rv_obEq hσ t1 _ sT)

private theorem rv_gATC {t : ℕ} (hσ : ctx.σ = 36) (t1 : 1 ≤ t) (base : RvBase Ready ctx L raw j m)
    (c172 : Holds m 172 (n * t))
    (c175 : Holds m 175 (regionBase n .views + 579 * n + 15 * (n * t))) :
    MemSpec rvGATC m fun k m1 ↦ k ≤ 100 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.auxiliaryToCumulative t).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.auxiliaryToCumulative t).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.auxiliaryToCumulative t)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -, -, -, -, -, -, -, -, -, c174⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_sidx t1
  unfold rvGATC
  mstep rv_setV_spec (dst := 130) (k := 1) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mstep rv_setV_spec (dst := 131) (k := 3) (by omega) (by omega) (by omega)
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  mlast bumpCell_spec (dst := 135) (mult := 12) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 1 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iC)
  · exact rv_holds_eq (x := regionBase n .views - 4 * n + 16 * (n * t) + 4 * 3 * n)
      (by cell_read [Holds]) (rv_vbEq t1 _ iA)
  · exact rv_holds_eq (x := regionBase n .views + 579 * n + 15 * (n * t) + 3 * 4 * n)
      (by cell_read [Holds]) (rv_obEq hσ t1 _ sA)

private theorem rv_gOTB (hσ : ctx.σ = 36) (base : RvBase Ready ctx L raw j m) :
    MemSpec rvGOTB m fun k m1 ↦ k ≤ 1300 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.oldToBoundary ctx.σ).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.oldToBoundary ctx.σ).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.oldToBoundary ctx.σ)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  unfold rvGOTB
  mstep copyWordCell_spec (dst := 130) d232
  mstep bumpCell_spec (dst := 131) (mult := 8) (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 135) (mult := 588) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · exact rv_holds_eq (x := regionBase n .views) (by cell_read [Holds])
      (by unfold viewBase74; simp [RoundConversion.coarseView, viewIdx74])
  · exact rv_holds_eq (x := regionBase n .views + 8 * n) (by cell_read [Holds])
      (by unfold viewBase74; simp [RoundConversion.fineView, viewIdx74]; ring)
  · exact rv_holds_eq (x := regionBase n .views + 588 * n) (by cell_read [Holds])
      (by unfold orderBase74 viewsEnd74; rw [hσ]; simp [stepIdx74]; ring)

private theorem rv_gBTC (hσ : ctx.σ = 36) (base : RvBase Ready ctx L raw j m) :
    MemSpec rvGBTC m fun k m1 ↦ k ≤ 1300 ∧ FrameOn (fun i ↦ i < 161) m m1 ∧
      Holds m1 130 (viewBase74 n (RoundConversion.boundaryToCumulative ctx.σ).coarseView) ∧
      Holds m1 131 (viewBase74 n (RoundConversion.boundaryToCumulative ctx.σ).fineView) ∧
      Holds m1 135 (orderBase74 n ctx.σ (.boundaryToCumulative ctx.σ)) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨st, -⟩ := base
  have c193 : Holds m 193 n := st.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := st.dirs.dir.2.2.2.2 .views
  unfold rvGBTC
  mstep bumpCell_spec (dst := 130) (mult := 576) d232 c193
  mstep bumpCell_spec (dst := 131) (mult := 8) (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 135) (mult := 591) (by cell_read) (by cell_read)
  refine ⟨by omega, by rvw_frame, ?_, ?_, ?_⟩
  · refine rv_holds_eq (x := regionBase n .views + 576 * n) (by cell_read [Holds]) ?_
    simp only [RoundConversion.coarseView]
    rw [hσ]
    unfold viewBase74
    rw [show viewIdx74 (.cumulative 36) = 144 from rfl]
    ring
  · exact rv_holds_eq (x := regionBase n .views + 8 * n) (by cell_read [Holds])
      (by unfold viewBase74; simp [RoundConversion.fineView, viewIdx74]; ring)
  · exact rv_holds_eq (x := regionBase n .views + 591 * n) (by cell_read [Holds])
      (by unfold orderBase74 viewsEnd74; rw [hσ]; simp [stepIdx74]; ring)

end glue

private theorem rv_memV {σ t : ℕ} (t1 : 1 ≤ t) (tσ : t ≤ σ) :
    RoundPathView.typed t ∈ roundViewList σ ∧ RoundPathView.cumulative t ∈ roundViewList σ ∧
    RoundPathView.search t ∈ roundViewList σ ∧ RoundPathView.auxiliary t ∈ roundViewList σ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [roundViewList, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨s, by omega, by simp⟩

private theorem rv_memS {σ t : ℕ} (t1 : 1 ≤ t) (tσ : t ≤ σ) :
    RoundConversion.oldToSearch t ∈ roundConversionList σ ∧
    RoundConversion.searchToTyped t ∈ roundConversionList σ ∧
    RoundConversion.previousToAuxiliary t ∈ roundConversionList σ ∧
    RoundConversion.typedToAuxiliary t ∈ roundConversionList σ ∧
    RoundConversion.auxiliaryToCumulative t ∈ roundConversionList σ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [roundConversionList, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨s, by omega, by simp⟩

private theorem rv_sum_flatMap {α : Type} (k : ℕ) (g : ℕ → List α) (f : α → ℕ) :
    (((List.range k).flatMap g).map f).sum =
      ((List.range k).map fun i ↦ ((g i).map f).sum).sum := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, List.flatMap_append, ih]

private theorem rv_sum_views (σ : ℕ) (f : RoundPathView → ℕ) :
    ((roundViewList σ).map f).sum = f .previousFull + f (.cumulative 0) + f (.boundaryBridge σ) +
      ((List.range σ).map fun i ↦ ([RoundPathView.typed (i + 1), .cumulative (i + 1),
        .search (i + 1), .auxiliary (i + 1)].map f).sum).sum := by
  unfold roundViewList
  rw [List.map_append, List.sum_append, rv_sum_flatMap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_assoc]

private theorem rv_sum_steps (σ c : ℕ) :
    ((roundConversionList σ).map fun _ ↦ c).sum = (5 * σ + 2) * c := by
  rw [List.map_const', List.sum_replicate_nat, roundConversionList_length]

private theorem rv_sum_range (k : ℕ) (f : ℕ → ℕ) (C : ℕ) :
    ((List.range k).map fun i ↦ f i + C).sum = ((List.range k).map f).sum + k * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring

def rvA (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (i : ℕ) : ℕ :=
  ([RoundPathView.typed (i + 1), .cumulative (i + 1), .search (i + 1), .auxiliary (i + 1)].map
    (rvVB T ctx j raw)).sum

def rvIterCost (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (i : ℕ) : ℕ :=
  rvA T ctx j raw i + (5 * orderBound74 n + 3000)

def rvPhi (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (g : ℕ) : ℕ :=
  (((List.range 36).drop g).map (rvIterCost T ctx j raw)).sum

private theorem rvPhi_succ (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) {g : ℕ} (hg : g < 36) :
    rvPhi T ctx j raw g = rvIterCost T ctx j raw g + rvPhi T ctx j raw (g + 1) := by
  unfold rvPhi
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

private theorem rvPhi_zero (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    rvPhi T ctx j raw 0 =
      ((List.range 36).map (rvA T ctx j raw)).sum + 36 * (5 * orderBound74 n + 3000) := by
  unfold rvPhi
  rw [List.drop_zero]
  exact rv_sum_range 36 (rvA T ctx j raw) _

private theorem rv_sumV (T : ℕ → ℕ) (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (hσ : ctx.σ = 36) :
    ((roundViewList ctx.σ).map (rvVB T ctx j raw)).sum = rvVB T ctx j raw .previousFull +
      rvVB T ctx j raw (.cumulative 0) + rvVB T ctx j raw (.boundaryBridge ctx.σ) +
      ((List.range 36).map (rvA T ctx j raw)).sum := by
  rw [rv_sum_views]
  have e : (fun i ↦ ([RoundPathView.typed (i + 1), .cumulative (i + 1), .search (i + 1),
      .auxiliary (i + 1)].map (rvVB T ctx j raw)).sum) = rvA T ctx j raw := rfl
  rw [e, hσ]

private theorem rv_bank {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {bank : Region74} {ord : Fin n ≃ Fin n}
    {rows : Fin L.count → Fin n → Set (Fin n)} (h : BankRows74 ctx L m bank ord rows)
    (st : Static74 m ctx L) (s : Same (regionBase n bank) (regionBase n bank + seg n) m m') :
    BankRows74 ctx L m' bank ord rows := by
  have low := low_le_seg n
  have top := regionBase_add_lt (n := n) (a := seg n - 1) bank (by omega)
  intro p hp
  obtain ⟨o, row, ho, olo, ohi, rl, rest⟩ := h p hp
  have hpn : (p : ℕ) < n := lt_of_lt_of_le p.isLt st.sizes.1
  refine ⟨o, row, ?_, olo, ohi, rl.of_same (s.mono (by omega) (by omega)), rest⟩
  rw [Holds, s.read (by omega) (by omega) (by omega)]
  exact ho

section loop
variable {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
  {bfs : Stmt} {T : ℕ → ℕ} {ctx : Section74Context n} {L : StaticData74 n}
  {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
  {m0 : Mem (wordWidth 96 n)}

private theorem rv_it_mk (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36) {t : ℕ}
    {DV DS : ℕ → Prop} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (base : RvBase Ready ctx L raw j m) (done : RvDone ctx j raw DV DS m)
    (f0 : FrameOn (rvWV n) m0 m) (fr : FrameOn W m m')
    (hW : ∀ i, W i → i < 161 ∨ (165 ≤ i ∧ i < 170) ∨ i = 172 ∨ i = 175 ∨ i = 182 ∨ i = 183)
    (c172 : Holds m' 172 (n * t))
    (c175 : Holds m' 175 (regionBase n .views + 579 * n + 15 * (n * t)))
    (c182 : Holds m' 182 t) (c183 : Holds m' 183 (36 - (t - 1))) :
    RvIt Ready ctx L raw j m0 t DV DS m' := by
  obtain ⟨b', d', f'⟩ := rv_low hbfs hσ base done f0 fr hW
  exact ⟨b', c172, c175, c182, c183, d', f'⟩

private theorem rv_inv_mk (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36) {g : ℕ}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (hg : g ≤ 36)
    (base : RvBase Ready ctx L raw j m)
    (done : RvDone ctx j raw (fun i ↦ i < 4 * g + 3) (fun i ↦ 2 ≤ i ∧ i < 5 * g + 2) m)
    (f0 : FrameOn (rvWV n) m0 m) (fr : FrameOn W m m')
    (hW : ∀ i, W i → i < 161 ∨ (165 ≤ i ∧ i < 170) ∨ i = 172 ∨ i = 175 ∨ i = 182 ∨ i = 183)
    (c182 : Holds m' 182 (g + 1)) (c183 : Holds m' 183 (36 - g)) :
    RvInv Ready ctx L raw j m0 g m' := by
  obtain ⟨b', d', f'⟩ := rv_low hbfs hσ base done f0 fr hW
  exact ⟨hg, b', c182, c183, d', f'⟩

private theorem rv_head (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36) {g : ℕ} (hg : g < 36)
    {m : Mem (wordWidth 96 n)} (inv : RvInv Ready ctx L raw j m0 g m) :
    MemSpec rvHead m fun k m' ↦ RvIt Ready ctx L raw j m0 (g + 1) (fun i ↦ i < 4 * g + 3)
      (fun i ↦ 2 ≤ i ∧ i < 5 * g + 2) m' ∧ k ≤ 700 := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨-, base, c182, c183, done, f0⟩ := inv
  have c193 : Holds m 193 n := base.1.dirs.dir.1
  have d232 : Holds m 232 (regionBase n .views) := base.1.dirs.dir.2.2.2.2 .views
  unfold rvHead
  mstep order74MulCells_spec (dst := 172) c193 c182
  mstep bumpCell_spec (dst := 175) (mult := 579) (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 175) (mult := 15) (by cell_read) (by cell_read)
  exact ⟨rv_it_mk hbfs hσ base done f0 (W := fun i ↦ i = 172 ∨ i = 175) (by rvw_frame)
    (fun i h ↦ by omega) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
    (rv_holds_eq (x := 36 - g) (by cell_read [Holds]) (by omega)), by omega⟩

private theorem rv_cAux (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n) {t : ℕ} (t1 : 1 ≤ t) (t36 : t ≤ 36)
    {DV DS : ℕ → Prop} {m : Mem (wordWidth 96 n)} (it : RvIt Ready ctx L raw j m0 t DV DS m) :
    MemSpec (rvAuxCall bfs) m fun k m' ↦
      RvIt Ready ctx L raw j m0 t (fun i ↦ DV i ∨ i = viewIdx74 (.auxiliary t)) DS m' ∧
        k ≤ 220 + rvVB T ctx j raw (.auxiliary t) := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨base, c172, c175, c182, c183, done, f0⟩ := it
  have hv := (rv_memV t1 (by omega : t ≤ ctx.σ)).2.2.2
  unfold rvAuxCall
  mstep subConstCell_spec (dst := 151) (k := 1) c182
  have it1 : RvIt Ready ctx L raw j m0 t DV DS
      (cellUpdate m 151 (.word (BitVec.ofNat (wordWidth 96 n) (t - 1)))) :=
    rv_it_mk hbfs hσ base done f0 (W := fun i ↦ i = 151) (by rvw_frame) (fun i h ↦ by omega)
      (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  by_cases h1 : t = 1
  · subst h1
    refine MemSpec.iteCell_zero (by rw [cellUpdate_same]; rfl) ?_
    refine MemSpec.mono (rv_it_view hbfs hσ hk _ hv it1
      (rv_gAux1 hσ it1.1 it1.2.1 it1.2.2.2.1)) ?_
    rintro k m' ⟨it', c⟩
    exact ⟨it', by omega⟩
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ (t - 1)) (by rw [cellUpdate_same])
      (ofNat_word_ne_zero (by omega) (by omega)) ?_
    refine MemSpec.mono (rv_it_view hbfs hσ hk _ hv it1
      (rv_gAuxG hσ (by omega) t36 it1.1 it1.2.1 it1.2.2.2.1)) ?_
    rintro k m' ⟨it', c⟩
    exact ⟨it', by omega⟩

private theorem rv_cPta (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36) {t : ℕ} (t1 : 1 ≤ t)
    (t36 : t ≤ 36) {DS : ℕ → Prop} {m : Mem (wordWidth 96 n)}
    (it : RvIt Ready ctx L raw j m0 t (fun i ↦ i < 4 * t + 3) DS m) :
    MemSpec rvPtaCall m fun k m' ↦
      RvIt Ready ctx L raw j m0 t (fun i ↦ i < 4 * t + 3)
        (fun i ↦ DS i ∨ i = stepIdx74 (.previousToAuxiliary t)) m' ∧
        k ≤ 120 + orderBound74 n := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨base, c172, c175, c182, c183, done, f0⟩ := it
  have hs := (rv_memS t1 (by omega : t ≤ ctx.σ)).2.2.1
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  unfold rvPtaCall
  mstep subConstCell_spec (dst := 151) (k := 1) c182
  have it1 : RvIt Ready ctx L raw j m0 t (fun i ↦ i < 4 * t + 3) DS
      (cellUpdate m 151 (.word (BitVec.ofNat (wordWidth 96 n) (t - 1)))) :=
    rv_it_mk hbfs hσ base done f0 (W := fun i ↦ i = 151) (by rvw_frame) (fun i h ↦ by omega)
      (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
  by_cases h1 : t = 1
  · subst h1
    refine MemSpec.iteCell_zero (by rw [cellUpdate_same]; rfl) ?_
    refine MemSpec.mono (rv_it_order hbfs hσ _ hs it1
      (by simp [RoundConversion.coarseView, viewIdx74])
      (by simp only [RoundConversion.fineView]; omega)
      (rv_gPTA1 hσ it1.1 it1.2.1 it1.2.2.1)) ?_
    rintro k m' ⟨it', c⟩
    exact ⟨it', by omega⟩
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ (t - 1)) (by rw [cellUpdate_same])
      (ofNat_word_ne_zero (by omega) (by omega)) ?_
    refine MemSpec.mono (rv_it_order hbfs hσ _ hs it1
      (by simp only [RoundConversion.coarseView]; rw [rv_idxCumPred (by omega)]; omega)
      (by simp only [RoundConversion.fineView]; omega)
      (rv_gPTAG hσ (by omega) it1.1 it1.2.1 it1.2.2.1)) ?_
    rintro k m' ⟨it', c⟩
    exact ⟨it', by omega⟩

private theorem rv_advance (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36) {g : ℕ}
    (hg : g < 36) {m : Mem (wordWidth 96 n)}
    (it : RvIt Ready ctx L raw j m0 (g + 1) (fun i ↦ i < 4 * (g + 1) + 3)
      (fun i ↦ 2 ≤ i ∧ i < 5 * (g + 1) + 2) m) :
    MemSpec rvAdvance m fun k m' ↦ RvInv Ready ctx L raw j m0 (g + 1) m' ∧ k = 12 := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨base, -, -, c182, c183, done, f0⟩ := it
  unfold rvAdvance
  mstep addConstCell_spec (dst := 182) (k := 1) c182
  mlast subConstCell_spec (dst := 183) (k := 1) (by cell_read)
  exact ⟨rv_inv_mk hbfs hσ (by omega) base done f0 (W := fun i ↦ i = 182 ∨ i = 183)
    (by rvw_frame) (fun i h ↦ by omega) (by cell_read [Holds])
    (rv_holds_eq (x := 36 - (g + 1 - 1) - 1) (by cell_read [Holds]) (by omega)), rfl⟩

private theorem rv_init (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    {m : Mem (wordWidth 96 n)} (fx : RvFx Ready ctx L raw j m0 (fun i ↦ i < 3) (fun _ ↦ False) m) :
    MemSpec rvInit m fun k m' ↦ RvInv Ready ctx L raw j m0 0 m' ∧ k = 6 := by
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  obtain ⟨base, done, f0⟩ := fx
  unfold rvInit
  mstep rv_storeConst (k := 1) (dst := 182) (by omega) (by omega)
  mlast rv_storeConst (k := 36) (dst := 183) (by omega) (by omega)
  exact ⟨rv_inv_mk hbfs hσ (by omega) base
    (rv_done_mono done (fun i h ↦ by omega) (fun i h ↦ by omega)) f0
    (W := fun i ↦ i = 182 ∨ i = 183) (by rvw_frame) (fun i h ↦ by omega)
    (by cell_read [Holds]) (by cell_read [Holds]), rfl⟩

private theorem rv_iter (hbfs : BfsSeeds74 Ready bfs T) (hσ : ctx.σ = 36)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n) {g : ℕ} (hg : g < 36)
    {m : Mem (wordWidth 96 n)} (inv : RvInv Ready ctx L raw j m0 g m) :
    MemSpec (rvIter bfs) m fun k m' ↦ RvInv Ready ctx L raw j m0 (g + 1) m' ∧
      k + 4 ≤ rvIterCost T ctx j raw g := by
  have t1 : 1 ≤ g + 1 := by omega
  have t36 : g + 1 ≤ 36 := by omega
  have tσ : g + 1 ≤ ctx.σ := by omega
  obtain ⟨mT, mC, mS, mA⟩ := rv_memV t1 tσ
  obtain ⟨sO, sS, sP, sT, sA⟩ := rv_memS t1 tσ
  obtain ⟨iT, iC, iS, iA⟩ := rv_idx t1
  obtain ⟨qO, qS, qP, qT, qA⟩ := rv_sidx t1
  unfold rvIter
  refine MemSpec.bind (rv_head hbfs hσ hg inv) ?_
  rintro k0 m1 ⟨it0, c0⟩
  refine MemSpec.bind (rv_it_view hbfs hσ hk _ mT it0
    (rv_gTyped hσ t1 t36 it0.1 it0.2.1 it0.2.2.2.1)) ?_
  rintro k1 m2 ⟨it1, c1⟩
  refine MemSpec.bind (rv_it_view hbfs hσ hk _ mC it1
    (rv_gCum hσ t1 t36 it1.1 it1.2.1 it1.2.2.2.1)) ?_
  rintro k2 m3 ⟨it2, c2⟩
  refine MemSpec.bind (rv_it_view hbfs hσ hk _ mS it2
    (rv_gSearch hσ t1 t36 it2.1 it2.2.1 it2.2.2.2.1)) ?_
  rintro k3 m4 ⟨it3, c3⟩
  refine MemSpec.bind (rv_cAux hbfs hσ hk t1 t36 it3) ?_
  rintro k4 m5 ⟨it4, c4⟩
  have it4' := rv_it_mono it4 (DV' := fun i ↦ i < 4 * (g + 1) + 3)
    (DS' := fun i ↦ 2 ≤ i ∧ i < 5 * g + 2) (fun i h ↦ by beta_reduce; omega) (fun i h ↦ h)
  refine MemSpec.bind (rv_it_order hbfs hσ _ sO it4'
    (by simp only [RoundConversion.coarseView, viewIdx74] <;> omega)
    (by simp only [RoundConversion.fineView]; omega)
    (rv_gOTS hσ t1 it4'.1 it4'.2.1 it4'.2.2.1)) ?_
  rintro k5 m6 ⟨it5, c5⟩
  refine MemSpec.bind (rv_it_order hbfs hσ _ sS it5
    (by simp only [RoundConversion.coarseView]; omega)
    (by simp only [RoundConversion.fineView]; omega)
    (rv_gSTT hσ t1 it5.1 it5.2.1 it5.2.2.1)) ?_
  rintro k6 m7 ⟨it6, c6⟩
  refine MemSpec.bind (rv_cPta hbfs hσ t1 t36 it6) ?_
  rintro k7 m8 ⟨it7, c7⟩
  refine MemSpec.bind (rv_it_order hbfs hσ _ sT it7
    (by simp only [RoundConversion.coarseView]; omega)
    (by simp only [RoundConversion.fineView]; omega)
    (rv_gTTA hσ t1 it7.1 it7.2.1 it7.2.2.1)) ?_
  rintro k8 m9 ⟨it8, c8⟩
  refine MemSpec.bind (rv_it_order hbfs hσ _ sA it8
    (by simp only [RoundConversion.coarseView]; omega)
    (by simp only [RoundConversion.fineView]; omega)
    (rv_gATC hσ t1 it8.1 it8.2.1 it8.2.2.1)) ?_
  rintro k9 m10 ⟨it9, c9⟩
  have it9' := rv_it_mono it9 (DV' := fun i ↦ i < 4 * (g + 1) + 3)
    (DS' := fun i ↦ 2 ≤ i ∧ i < 5 * (g + 1) + 2) (fun i h ↦ h)
    (fun i h ↦ by beta_reduce; omega)
  refine MemSpec.mono (rv_advance hbfs hσ hg it9') ?_
  rintro k10 m11 ⟨inv', rfl⟩
  refine ⟨inv', ?_⟩
  simp only [rvIterCost, rvA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

end loop

end machine

public theorem round74Views_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} : Round74ViewsSpecAt Ready bfs T (round74Views bfs) 3100 := by
  intro hbfs n ctx L raw j ans m npos jc rs
  obtain ⟨hT, hS, hB, hL, hR, hSo, hV, hfit, hq⟩ := rv_lay n
  have hσ : ctx.σ = 36 := rs.static.sigma_eq
  obtain ⟨hk, hjw⟩ := rv_hk npos rs
  have jc' : Holds m 176 j := jc
  unfold round74Views
  refine MemSpec.bind (rv_setup hbfs npos jc' rs) ?_
  rintro k1 m1 ⟨base1, fr1, cost1⟩
  have fx1 : RvFx Ready ctx L raw j m (fun _ ↦ False) (fun _ ↦ False) m1 :=
    ⟨base1, ⟨fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩, fr1.mono fun i h ↦ by unfold rvWV; omega⟩
  refine MemSpec.bind (rv_fx_view hbfs hσ hk .previousFull (by simp [roundViewList]) fx1
    (rv_gPrev hσ fx1.1)) ?_
  rintro k2 m2 ⟨fx2, cost2⟩
  refine MemSpec.bind (rv_fx_view hbfs hσ hk (.cumulative 0) (by simp [roundViewList]) fx2
    (rv_gCum0 fx2.1)) ?_
  rintro k3 m3 ⟨fx3, cost3⟩
  refine MemSpec.bind (rv_fx_view hbfs hσ hk (.boundaryBridge ctx.σ) (by simp [roundViewList])
    fx3 (rv_gBridge hσ fx3.1)) ?_
  rintro k4 m4 ⟨fx4, cost4⟩
  have fx4' := rv_fx_mono fx4 (DV' := fun i ↦ i < 3) (DS' := fun _ ↦ False)
    (fun i h ↦ by simp only [viewIdx74]; omega) (fun i h ↦ h)
  refine MemSpec.bind (rv_init hbfs hσ fx4') ?_
  rintro k5 m5 ⟨inv0, rfl⟩
  refine MemSpec.bind (MemSpec.whileCell (fun g m' ↦ RvInv Ready ctx L raw j m g m')
    (fun g ↦ 36 - g) (rvPhi T ctx j raw) (by omega) (fun g m' h ↦ ⟨_, h.2.2.2.1⟩) ?_ inv0) ?_
  · intro g m' v h hv hne
    have hg : g < 36 := by
      by_contra hc
      have e := rv_word_eq h.2.2.2.1 hv
      rw [show 36 - g = 0 by omega] at e
      exact hne e
    refine MemSpec.mono (rv_iter hbfs hσ hk hg h) fun k m'' ⟨inv', c⟩ ↦
      ⟨g + 1, inv', by omega, ?_⟩
    rw [rvPhi_succ T ctx j raw hg]
    omega
  rintro k6 m6 ⟨g', inv', hz, cost6⟩
  have hg' : g' = 36 := by
    have e := rv_word_eq inv'.2.2.2.1 hz
    have := rv_ofNat_zero e (by omega)
    have := inv'.1
    omega
  subst hg'
  obtain ⟨-, base6, -, -, done6, f6⟩ := inv'
  have fx6 : RvFx Ready ctx L raw j m (fun i ↦ i < 4 * 36 + 3)
      (fun i ↦ 2 ≤ i ∧ i < 5 * 36 + 2) m6 := ⟨base6, done6, f6⟩
  have oTBm : RoundConversion.oldToBoundary ctx.σ ∈ roundConversionList ctx.σ := by
    simp [roundConversionList]
  have bTCm : RoundConversion.boundaryToCumulative ctx.σ ∈ roundConversionList ctx.σ := by
    simp [roundConversionList]
  refine MemSpec.bind (rv_fx_order hbfs hσ _ oTBm fx6
    (by simp only [RoundConversion.coarseView, viewIdx74] <;> omega)
    (by simp only [RoundConversion.fineView, viewIdx74] <;> omega) (rv_gOTB hσ fx6.1)) ?_
  rintro k7 m7 ⟨fx7, cost7⟩
  refine MemSpec.mono (rv_fx_order hbfs hσ _ bTCm fx7 ?_
    (by simp only [RoundConversion.fineView, viewIdx74] <;> omega) (rv_gBTC hσ fx7.1)) ?_
  · simp only [RoundConversion.coarseView]
    rw [hσ]
    decide
  rintro k8 m8 ⟨⟨base8, done8, f8⟩, cost8⟩
  have hsumV := rv_sumV T ctx j raw hσ
  have hsumS : ((roundConversionList ctx.σ).map fun _ ↦ orderBound74 n).sum =
      (5 * 36 + 2) * orderBound74 n := by rw [rv_sum_steps, hσ]
  have hphi := rvPhi_zero T ctx j raw
  have bw := bank74_window n j
  refine ⟨⟨base8.1, base8.2.1, base8.2.2.1, ?_, ?_⟩,
    ⟨fun v hv ↦ done8.1 v hv ?_, fun s hs ↦ done8.2 s hs ?_⟩, round74_viewFacts ctx j raw, f8,
    rvVB T ctx j raw, fun _ ↦ orderBound74 n,
    fun s ↦ Classical.choose (round74_legData ctx j raw s), fun v _ ↦ le_rfl,
    fun s _ ↦ ⟨le_rfl, Classical.choose_spec (round74_legData ctx j raw s)⟩, ?_⟩
  · exact rv_hold f8 rs.answer (by unfold rvWV ctl74Item ctl74ItemLeft cstackBase dir74Ans; omega)
      (by unfold dir74Ans; omega)
  · intro hj
    exact rv_bank (rs.persist hj) rs.static
      (f8.same fun i li ui ↦ by unfold rvWV ctl74Item ctl74ItemLeft cstackBase; omega)
  · have := viewIdx74_lt hv
    show viewIdx74 v < 4 * 36 + 3
    omega
  · have := stepIdx74_lt hs
    show ((2 ≤ stepIdx74 s ∧ stepIdx74 s < 5 * 36 + 2) ∨ stepIdx74 s = 0) ∨ stepIdx74 s = 1
    omega
  · omega

#print axioms round74ViewsSpec_iff
#print axioms Round74ViewsSpecAt.spec
#print axioms round74_viewFacts
#print axioms round74_legData
#print axioms round74Views_spec

end BaselineAudit
