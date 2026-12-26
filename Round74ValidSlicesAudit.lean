module

public import Round74SpecAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

section defs
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
  {draw : Fin ((2 * ctx.σ + 1) * n) → Bool}

open Classical in

@[expose] public noncomputable def legLRCS74 (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) (p : Fin L.count) : ℕ :=
  if step = .previousToAuxiliary 1 then 0 else legLRC74 r step b p

@[expose] public noncomputable def legTotS74 (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) : ℕ :=
  ∑ p ∈ largePieces74 ctx L, legLRCS74 r step b p

@[expose] public noncomputable def legWorkSumS74 (r : RoundRun74 ctx L j draw) : ℕ :=
  ((roundConversionList ctx.σ).map fun step ↦ legTotS74 r step false + legTotS74 r step true).sum

public theorem legLRCS74_pTA1 (r : RoundRun74 ctx L j draw) (b : Bool) (p : Fin L.count) :
    legLRCS74 r (.previousToAuxiliary 1) b p = 0 := by
  simp [legLRCS74]

public theorem legLRCS74_of_ne (r : RoundRun74 ctx L j draw) {step : RoundConversion}
    (hne : step ≠ .previousToAuxiliary 1) (b : Bool) (p : Fin L.count) :
    legLRCS74 r step b p = legLRC74 r step b p := by
  simp [legLRCS74, hne]

public theorem legWorkSumS74_le (r : RoundRun74 ctx L j draw) :
    legWorkSumS74 r ≤ legWorkSum74 r := by
  have hS : ∀ step b, legTotS74 r step b ≤ legTot74 r step b := fun step b ↦
    Finset.sum_le_sum fun p _ ↦ by
      by_cases h : step = .previousToAuxiliary 1
      · subst h; rw [legLRCS74_pTA1]; exact Nat.zero_le _
      · rw [legLRCS74_of_ne r h]
  unfold legWorkSumS74 legWorkSum74
  exact List.sum_le_sum fun step _ ↦ Nat.add_le_add (hS step false) (hS step true)

end defs

section proof
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
  {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} {K : RoundConsts74} {r : RoundRun74 ctx L j draw}

private theorem vs_list_bound {α : Type*} (l : List α) (F f₁ f₂ f₃ f₄ : α → ℕ)
    (a₁ a₂ a₃ a₄ d : ℕ)
    (hF : ∀ x ∈ l, F x ≤ a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x + d) :
    (l.map F).sum ≤ a₁ * (l.map f₁).sum + a₂ * (l.map f₂).sum + a₃ * (l.map f₃).sum +
      a₄ * (l.map f₄).sum + l.length * d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hF x (by simp)
    have h2 := ih (fun y hy ↦ hF y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith [h1, h2]

private theorem vs_finset_bound {α : Type*} (s : Finset α) (F f₁ f₂ f₃ f₄ : α → ℕ)
    (a₁ a₂ a₃ a₄ d : ℕ)
    (hF : ∀ x ∈ s, F x ≤ a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x + d) :
    ∑ x ∈ s, F x ≤ a₁ * ∑ x ∈ s, f₁ x + a₂ * ∑ x ∈ s, f₂ x + a₃ * ∑ x ∈ s, f₃ x +
      a₄ * ∑ x ∈ s, f₄ x + s.card * d := by
  calc ∑ x ∈ s, F x ≤ ∑ x ∈ s, (a₁ * f₁ x + a₂ * f₂ x + a₃ * f₃ x + a₄ * f₄ x + d) :=
        Finset.sum_le_sum hF
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]

private theorem vs_mem_list {last i : ℕ} (hi : i ∈ List.range last) :
    RoundConversion.oldToSearch (i + 1) ∈ roundConversionList last ∧
    RoundConversion.previousToAuxiliary (i + 1) ∈ roundConversionList last ∧
    RoundConversion.typedToAuxiliary (i + 1) ∈ roundConversionList last := by
  unfold roundConversionList
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, hi, by simp⟩))

private theorem vs_mem_boundary (last : ℕ) :
    RoundConversion.oldToBoundary last ∈ roundConversionList last := by
  unfold roundConversionList
  simp

private theorem vs_sum_map_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

public theorem RoundRun74.ValidSlices.pTA1_cost (hs : r.ValidSlices K) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) :
    r.restrictCost (.previousToAuxiliary 1) b p = 0 ∧
      r.legCost (.previousToAuxiliary 1) b p = 0 := by
  have e := hs.convEmpty p hp
  exact ⟨congrArg (fun c : ConvRun74 ctx L p ↦ c.restrictCost b) e,
    congrArg (fun c : ConvRun74 ctx L p ↦ c.legCost b) e⟩

public theorem RoundRun74.ValidSlices.pTA1_out (hs : r.ValidSlices K) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) (v : Fin n) :
    legOut74 r (.previousToAuxiliary 1) b p v = [] := by
  rw [RoundRun74.legOut_convAt, hs.convEmpty p hp, convOut74_empty]

public theorem vs74_rowIn_le (hs : r.ValidSlices K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) {v : Fin n} (hv : v ∈ sel74 L step p) :
    (r.rowIn step b p v).length ≤ lrc74 r step b p v :=
  ((hs.conv step listed hne p hp).partition b).rc74_source_length_le
    ((hs.conv step listed hne p hp).canonIn b v hv).1
    ((hs.conv step listed hne p hp).canonIn b v hv).2

public theorem vs74_legLoopBound_le (hs : r.ValidSlices K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) :
    legLoopBound74 r step b p ≤
      177 * legLRC74 r step b p + 404 * (L.piece p).card + (51 * n + 240) := by
  unfold legLoopBound74 legLRC74
  rw [Finset.mul_sum]
  have hsum : ∑ v ∈ sel74 L step p, legVertexCost74 r step b p v ≤
      ∑ v ∈ sel74 L step p, 177 * lrc74 r step b p v := Finset.sum_le_sum fun v hv ↦ by
    have := vs74_rowIn_le hs listed hne b hp hv
    unfold legVertexCost74
    omega
  have hR : (pieceGround74 ctx L p).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

public theorem vs74_legOutSum_le_of_ne (hs : r.ValidSlices K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) :
    legOutSum74 r step b p ≤ legLRC74 r step b p := by
  classical
  have ok := hs.conv step listed hne p hp
  unfold legOutSum74 legLRC74
  have pointwise : ∀ v ∈ L.piece p, (legOut74 r step b p v).length ≤
      if v ∈ sel74 L step p then lrc74 r step b p v else 0 := by
    intro v _
    by_cases hsel : v ∈ sel74 L step p
    · rw [ite_eq_left hsel]
      have hout : legOut74 r step b p v = leg74ConvRow (wordWidth 96 n) (r.lblocks step b p)
          (translateRunPosition (Equiv.refl _) (r.transfer step b p)) (r.rowIn step b p v) := by
        unfold legOut74 leg74OutRow
        exact ite_eq_left hsel
      rw [hout]
      obtain ⟨canon, bitsEq⟩ := ok.outOk b v hsel
      exact (ok.partition b).rc74_target_length_le canon
        (leg74ConvRow_stop_le (ok.partition b) (ok.canonIn b v hsel).1) _ bitsEq
    · rw [ite_eq_right hsel]
      have hout : legOut74 r step b p v = [] := by
        unfold legOut74 leg74OutRow
        exact ite_eq_right hsel
      rw [hout]
      rfl
  calc ∑ v ∈ L.piece p, (legOut74 r step b p v).length
      ≤ ∑ v ∈ L.piece p, (if v ∈ sel74 L step p then lrc74 r step b p v else 0) :=
        Finset.sum_le_sum pointwise
    _ = ∑ v ∈ (L.piece p).filter (· ∈ sel74 L step p), lrc74 r step b p v :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ v ∈ sel74 L step p, lrc74 r step b p v :=
        Finset.sum_le_sum_of_subset fun v hv ↦ (Finset.mem_filter.mp hv).2

public theorem vs74_legOutSum_le (hs : r.ValidSlices K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) :
    legOutSum74 r step b p ≤ legLRCS74 r step b p := by
  by_cases h : step = .previousToAuxiliary 1
  · subst h
    unfold legOutSum74
    simp [hs.pTA1_out b hp]
  · rw [legLRCS74_of_ne r h]
    exact vs74_legOutSum_le_of_ne hs listed h b hp

public theorem vs74_legLRC_le_legWork (hs : r.ValidSlices K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1) (b : Bool)
    {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) :
    legLRC74 r step b p ≤
      ∑ i ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd,
        localRowCost (wordWidth 96 n) (r.lblocks step b p) (r.lmembers step b p)
          (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag ctx.center i
            (r.idx step b p y)) := by
  classical
  have ok := hs.conv step listed hne p hp
  unfold legLRC74
  calc ∑ v ∈ sel74 L step p, lrc74 r step b p v
      = ∑ v ∈ sel74 L step p, localRowCost (wordWidth 96 n) (r.lblocks step b p)
          (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag
            ctx.center (rowOf74 ctx step v) (r.idx step b p y)) :=
        Finset.sum_congr rfl fun v hv ↦ by
          unfold lrc74
          have e : rowBits74 (pieceGround74 ctx L p).card (r.rowIn step b p v) =
              fun y ↦ ctx.rowMatrix j (rowOf74 ctx step v) (r.idx step b p y) := ok.bitsIn b v hv
          rw [e]
          rfl
    _ = ∑ i ∈ (sel74 L step p).image (rowOf74 ctx step), localRowCost (wordWidth 96 n)
          (r.lblocks step b p) (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind
            (ctx.radius j) ctx.tag ctx.center i (r.idx step b p y)) :=
        (Finset.sum_image (f := fun i ↦ localRowCost (wordWidth 96 n) (r.lblocks step b p)
          (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag
            ctx.center i (r.idx step b p y))) ok.rowOf_inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun i hi ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        exact ok.rowOf_mem v hv

public theorem vs74_legWorkSum_le (hs : r.ValidSlices K) :
    legWorkSumS74 r ≤ convLegFactor (wordWidth 96 n) *
      roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ := by
  have conv := roundConversionCost_le_roundLegBudgetSum ctx.point ctx.kind
    (ctx.radius j) ctx.tag ctx.center draw ctx.σ (wordWidth 96 n) r.data hs.valid
    (largePieces74 ctx L) L.piece (fun _ ↦ L.bd) (pieceGround74 ctx L)
    (rc74_pieces_disjoint L _)
    (fun step b p i ↦ localRowCost (wordWidth 96 n) (r.lblocks step b p) (r.lmembers step b p)
      (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag ctx.center i
        (r.idx step b p y)))
    (by
      intro step listed b p hp i hi
      by_cases h : step = .previousToAuxiliary 1
      · subst h
        rw [pieceConversionRows_pTA_one] at hi
        exact absurd hi (Finset.notMem_empty _)
      · obtain ⟨_, _, ⟨source, target, partition⟩, classes⟩ := (hs.valid step listed).leg b
        exact localRowCost_le partition classes ((hs.conv step listed h p hp).restricted b) _ _)
  refine le_trans ?_ conv
  unfold legWorkSumS74
  apply List.sum_le_sum
  intro step listed
  have one : ∀ b, legTotS74 r step b ≤ legWork ctx.tag ctx.center step (largePieces74 ctx L)
      L.piece (fun _ ↦ L.bd) (fun p i ↦ localRowCost (wordWidth 96 n) (r.lblocks step b p)
        (r.lmembers step b p) (fun y ↦ unitRoundRow ctx.point ctx.kind (ctx.radius j) ctx.tag
          ctx.center i (r.idx step b p y))) := fun b ↦ by
    unfold legTotS74 legWork
    refine Finset.sum_le_sum fun p hp ↦ ?_
    by_cases h : step = .previousToAuxiliary 1
    · subst h
      rw [legLRCS74_pTA1]
      exact Nat.zero_le _
    · rw [legLRCS74_of_ne r h]
      exact vs74_legLRC_le_legWork hs listed h b hp
  exact Nat.add_le_add (one false) (one true)

public theorem vs74_views_le (hs : r.ValidSlices K) :
    ((roundViewList ctx.σ).map r.viewCost).sum ≤
      (4 * ctx.σ + 3) * ((rowSteps K.T 153 n + 50 * (n + 1)) *
          (Finset.univ.filter fun i ↦ draw i = true).card +
        (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))) := by
  set D := (Finset.univ.filter fun i ↦ draw i = true).card
  have per : ∀ v ∈ roundViewList ctx.σ, r.viewCost v ≤
      0 * 0 + 0 * 0 + 0 * 0 + 0 * 0 + ((rowSteps K.T 153 n + 50 * (n + 1)) * D +
        (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))) := by
    intro v hv
    have hc := hs.viewCost_le v hv
    have hsl := hs.viewSlots_le v hv
    have hrows : sampledRows74 ctx draw v ≤ D := by
      unfold sampledRows74
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, viewSample, Bool.and_eq_true]
        at hi ⊢
      exact hi.2
    unfold viewBound74 at hc
    have h1 := Nat.mul_le_mul_right (rowSteps K.T 153 n) hrows
    have h2 := Nat.mul_le_mul (show 35 * n + 50 ≤ 50 * (n + 1) by omega) hrows
    have h3 := Nat.mul_le_mul_left (200 * (n + 1)) (show r.viewSlots v + 1 ≤ 4 by omega)
    linarith [h1, h2, h3, hc]
  have hl := vs_list_bound (roundViewList ctx.σ) r.viewCost (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ 0) (fun _ ↦ 0) 0 0 0 0 _ per
  have len := rc74_roundViewList_length_le ctx.σ
  have hm := Nat.mul_le_mul_right ((rowSteps K.T 153 n + 50 * (n + 1)) * D +
        (800 * (n + 1) + 229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1))) len
  simp only [zero_mul, zero_add] at hl
  omega

public theorem vs74_legCost_le (hs : r.ValidSlices K) {step : RoundConversion}
    (listed : step ∈ roundConversionList ctx.σ) (b : Bool) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) :
    r.restrictCost step b p + r.legCost step b p ≤
      177 * legLRCS74 r step b p + 404 * (L.piece p).card + (381 * n + 440 + (51 * n + 240)) := by
  by_cases h : step = .previousToAuxiliary 1
  · subst h
    obtain ⟨h1, h2⟩ := hs.pTA1_cost b hp
    rw [h1, h2]
    exact Nat.zero_le _
  · have ok := hs.conv step listed h p hp
    have a1 : r.restrictCost step b p ≤ 381 * n + 440 := ok.restrictCost_le b
    have a2 : r.legCost step b p ≤ legLoopBound74 r step b p := ok.legCost_le b
    have a3 := vs74_legLoopBound_le hs listed h b hp
    rw [legLRCS74_of_ne r h]
    omega

public theorem vs74_conv_le (hs : r.ValidSlices K) :
    ((roundConversionList ctx.σ).map fun step ↦ r.orderCost step +
      ∑ p ∈ largePieces74 ctx L, (r.restrictCost step false p + r.legCost step false p +
        (r.restrictCost step true p + r.legCost step true p))).sum ≤
    177 * legWorkSumS74 r + (5 * ctx.σ + 2) * (orderBound74 n + (808 * n +
      (largePieces74 ctx L).card * (2 * (381 * n + 440) + 2 * (51 * n + 240)))) := by
  set S := largePieces74 ctx L
  have per : ∀ step ∈ roundConversionList ctx.σ, r.orderCost step +
      ∑ p ∈ S, (r.restrictCost step false p + r.legCost step false p +
        (r.restrictCost step true p + r.legCost step true p)) ≤
      177 * (legTotS74 r step false + legTotS74 r step true) + 0 * 0 + 0 * 0 + 0 * 0 +
        (orderBound74 n + (808 * n + S.card * (2 * (381 * n + 440) + 2 * (51 * n + 240)))) := by
    intro step listed
    have ho := hs.orderCost_le step listed
    have hp := vs_finset_bound S
      (fun p ↦ r.restrictCost step false p + r.legCost step false p +
        (r.restrictCost step true p + r.legCost step true p))
      (legLRCS74 r step false) (legLRCS74 r step true) (fun p ↦ (L.piece p).card) (fun _ ↦ 0)
      177 177 808 0 (2 * (381 * n + 440) + 2 * (51 * n + 240)) (fun p hp ↦ by
        have a1 := vs74_legCost_le hs listed false hp
        have a2 := vs74_legCost_le hs listed true hp
        omega)
    beta_reduce at hp
    have hP := rc74_sum_piece_le L S
    have e1 : ∑ p ∈ S, legLRCS74 r step false p = legTotS74 r step false := rfl
    have e2 : ∑ p ∈ S, legLRCS74 r step true p = legTotS74 r step true := rfl
    rw [e1, e2] at hp
    simp only [Finset.sum_const_zero, mul_zero, add_zero] at hp
    linarith [hp, hP, ho]
  have hl := vs_list_bound (roundConversionList ctx.σ) _ (fun step ↦ legTotS74 r step false +
    legTotS74 r step true) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 177 0 0 0 _ per
  rw [roundConversionList_length] at hl
  simp only [zero_mul, add_zero] at hl
  exact hl

public theorem vs74_prod_le (hs : r.ValidSlices K) :
    ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L,
      (r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v)).sum ≤
    (K.Qg + K.cU) * roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ +
      K.Ag * ((List.range ctx.σ).map fun i ↦ legTotS74 r (.oldToSearch (i + 1)) true).sum +
      K.cU * ((List.range ctx.σ).map fun i ↦ legTotS74 r (.previousToAuxiliary (i + 1)) true +
        legTotS74 r (.typedToAuxiliary (i + 1)) true).sum +
      ctx.σ * ((25 * K.Qg + 7000 + K.Kg + 26 * K.cU) * n +
        (largePieces74 ctx L).card * (K.c5 + K.cU)) := by
  set S := largePieces74 ctx L
  have per : ∀ i ∈ List.range ctx.σ, ∑ p ∈ S,
      (r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v) ≤
      (K.Qg + K.cU) * (∑ p ∈ S, r.q5OutRuns i p) +
        K.Ag * legTotS74 r (.oldToSearch (i + 1)) true +
        K.cU * (legTotS74 r (.previousToAuxiliary (i + 1)) true +
          legTotS74 r (.typedToAuxiliary (i + 1)) true) + 0 * 0 +
        ((25 * K.Qg + 7000 + K.Kg + 26 * K.cU) * n + S.card * (K.c5 + K.cU)) := by
    intro i hi
    obtain ⟨mS, mA, mT⟩ := vs_mem_list hi
    have hp := vs_finset_bound S
      (fun p ↦ r.q5Cost i p + r.q5MergeCost i p + ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v)
      (fun p ↦ r.q5OutRuns i p) (legLRCS74 r (.oldToSearch (i + 1)) true)
      (fun p ↦ legLRCS74 r (.previousToAuxiliary (i + 1)) true p +
        legLRCS74 r (.typedToAuxiliary (i + 1)) true p) (fun p ↦ (L.piece p).card)
      (K.Qg + K.cU) K.Ag K.cU (25 * K.Qg + 7000 + K.Kg + 26 * K.cU) (K.c5 + K.cU)
      (fun p hp ↦ by
        have q := hs.q5Cost_le i hi p hp
        have tg := hs.q5Targets_le i hi p hp
        have mg := hs.q5MergeCost_le i hi p hp
        have hrec5 := vs74_legOutSum_le hs mS true hp
        have grp := rc74_pieceGrpCount_le L p
        have uA := vs74_legOutSum_le hs mA true hp
        have uT := vs74_legOutSum_le hs mT true hp
        have un : ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v ≤
            K.cU * (legOutSum74 r (.previousToAuxiliary (i + 1)) true p +
              legOutSum74 r (.typedToAuxiliary (i + 1)) true p + (L.piece p).card) := by
          calc ∑ v ∈ L.piece p \ L.bd, r.unionCost i p v
              ≤ ∑ v ∈ L.piece p \ L.bd, unionBound74 K r i p v :=
                Finset.sum_le_sum fun v hv ↦ hs.unionCost_le i hi p hp v hv
            _ ≤ ∑ v ∈ L.piece p, unionBound74 K r i p v :=
                Finset.sum_le_sum_of_subset Finset.sdiff_subset
            _ = _ := by
                unfold unionBound74 legOutSum74
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                  Finset.sum_const, smul_eq_mul, mul_one]
        have hrec5' : legOutSum74 r (.oldToSearch (i + 1)) true p ≤
            legLRCS74 r (.oldToSearch (i + 1)) true p := hrec5
        unfold q5Bound74 at q
        have e1 := Nat.mul_le_mul_left K.Qg tg
        have e2 := Nat.mul_le_mul_left K.Ag hrec5'
        have e3 := Nat.mul_le_mul_right K.Kg grp
        have e4 := Nat.mul_le_mul_left K.cU tg
        have e5 := Nat.mul_le_mul_left K.cU (Nat.add_le_add (Nat.add_le_add uA uT) (le_refl
          (L.piece p).card))
        linarith [q, mg, un, e1, e2, e3, e4, e5])
    beta_reduce at hp
    have hP := rc74_sum_piece_le L S
    have e6 := Nat.mul_le_mul_left (25 * K.Qg + 7000 + K.Kg + 26 * K.cU) hP
    have eq : ∑ p ∈ S, (legLRCS74 r (.previousToAuxiliary (i + 1)) true p +
        legLRCS74 r (.typedToAuxiliary (i + 1)) true p) =
        legTotS74 r (.previousToAuxiliary (i + 1)) true +
          legTotS74 r (.typedToAuxiliary (i + 1)) true := by
      unfold legTotS74
      exact Finset.sum_add_distrib
    have eqS : ∑ p ∈ S, legLRCS74 r (.oldToSearch (i + 1)) true p =
        legTotS74 r (.oldToSearch (i + 1)) true := rfl
    rw [eq, eqS] at hp
    linarith [hp, e6]
  have hsum := vs_list_bound (List.range ctx.σ) _ (fun i ↦ ∑ p ∈ S, r.q5OutRuns i p)
    (fun i ↦ legTotS74 r (.oldToSearch (i + 1)) true)
    (fun i ↦ legTotS74 r (.previousToAuxiliary (i + 1)) true +
      legTotS74 r (.typedToAuxiliary (i + 1)) true) (fun _ ↦ 0)
    (K.Qg + K.cU) K.Ag K.cU 0 _ per
  have out := Nat.mul_le_mul_left (K.Qg + K.cU) hs.q5OutRuns_le
  rw [List.length_range] at hsum
  simp only [zero_mul, add_zero] at hsum
  linarith [hsum, out]

public theorem vs74_boundary_le (hs : r.ValidSlices K) :
    ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd, r.boundaryCost p s ≤
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) * layerCountUniv ctx L j +
        220 * legTotS74 r (.oldToBoundary ctx.σ) true + 510 * n := by
  set S := largePieces74 ctx L
  have mB := vs_mem_boundary ctx.σ
  have per : ∀ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd, r.boundaryCost p s ≤
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) *
          (∑ s ∈ L.piece p ∩ L.bd,
            (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card) +
        220 * legLRCS74 r (.oldToBoundary ctx.σ) true p + 510 * (L.piece p ∩ L.bd).card +
        0 * 0 + 0 := by
    intro p hp
    have hsb := vs_finset_bound (L.piece p ∩ L.bd) (r.boundaryCost p)
      (fun s ↦ (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card)
      (fun s ↦ (legOut74 r (.oldToBoundary ctx.σ) true p s).length) (fun _ ↦ 0) (fun _ ↦ 0)
      (76 + 570 * (Nat.clog 2 (n + 2) + 1)) 220 0 0 510 (fun s hsm ↦ by
        have c := hs.boundaryCost_le p hp s hsm
        unfold boundaryBound74 at c
        have k := boundaryInsertions_card_le_univ ctx.graph (ctx.radius j) s
          (pieceGround74 ctx L p)
        have k' := Nat.mul_le_mul_left 570
          (Nat.mul_le_mul_right (Nat.clog 2 (n + 2) + 1) k)
        linarith [c, k'])
    beta_reduce at hsb
    have sub : ∑ s ∈ L.piece p ∩ L.bd, (legOut74 r (.oldToBoundary ctx.σ) true p s).length ≤
        legLRCS74 r (.oldToBoundary ctx.σ) true p :=
      (Finset.sum_le_sum_of_subset Finset.inter_subset_left).trans
        (vs74_legOutSum_le hs mB true hp)
    have e := Nat.mul_le_mul_left 220 sub
    simp only [zero_mul, add_zero] at hsb
    linarith [hsb, e]
  have h := vs_finset_bound S _ (fun p ↦ ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card)
    (legLRCS74 r (.oldToBoundary ctx.σ) true) (fun p ↦ (L.piece p ∩ L.bd).card) (fun _ ↦ 0)
    (76 + 570 * (Nat.clog 2 (n + 2) + 1)) 220 510 0 0 per
  beta_reduce at h
  have hb := rc74_sum_piece_bd_le L S
  have eqT : ∑ p ∈ S, legLRCS74 r (.oldToBoundary ctx.σ) true p =
      legTotS74 r (.oldToBoundary ctx.σ) true := rfl
  have eqL : ∑ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card =
      layerCountUniv ctx L j := rfl
  rw [eqT, eqL] at h
  simp only [zero_mul, add_zero, mul_zero] at h
  linarith [h, hb]

public theorem roundWork74_le_roundCost74_slices (hs : r.ValidSlices K) :
    roundWork74 r ≤ roundCost74 K ctx.σ n (largePieces74 ctx L).card
      (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ)
      (Finset.univ.filter fun i ↦ draw i = true).card (layerCountUniv ctx L j) := by
  have hV := vs74_views_le hs
  have hC := vs74_conv_le hs
  have hP := vs74_prod_le hs
  have hB := vs74_boundary_le hs
  have hW := vs74_legWorkSum_le hs
  have hrec := rc74_production_legs_le ctx.σ (legTotS74 r)
  have hsplit := vs_sum_map_add (List.range ctx.σ)
    (fun i ↦ legTotS74 r (.oldToSearch (i + 1)) true)
    (fun i ↦ legTotS74 r (.previousToAuxiliary (i + 1)) true +
      legTotS74 r (.typedToAuxiliary (i + 1)) true)
  have hrecW : ((List.range ctx.σ).map fun i ↦ legTotS74 r (.oldToSearch (i + 1)) true +
      (legTotS74 r (.previousToAuxiliary (i + 1)) true +
        legTotS74 r (.typedToAuxiliary (i + 1)) true)).sum +
      legTotS74 r (.oldToBoundary ctx.σ) true ≤ legWorkSumS74 r := hrec
  have hstart : (if j = 0 then ∑ p ∈ largePieces74 ctx L, r.startCost p else 0) ≤
      185 * n + 148 * (largePieces74 ctx L).card := by
    split_ifs with h0
    · have h := vs_finset_bound (largePieces74 ctx L) r.startCost (fun p ↦ (L.piece p).card)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) 185 0 0 0 148 (fun p hp ↦ by
          have := hs.startCost_le h0 p hp
          omega)
      have hp := rc74_sum_piece_le L (largePieces74 ctx L)
      beta_reduce at h
      simp only [zero_mul, add_zero] at h
      omega
    · omega
  set A5 := ((List.range ctx.σ).map fun i ↦ legTotS74 r (.oldToSearch (i + 1)) true).sum
  set A11 := ((List.range ctx.σ).map fun i ↦ legTotS74 r (.previousToAuxiliary (i + 1)) true +
      legTotS74 r (.typedToAuxiliary (i + 1)) true).sum
  set A13 := legTotS74 r (.oldToBoundary ctx.σ) true
  set W := legWorkSumS74 r
  set X := roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ
  have m1 : K.Ag * A5 ≤ K.Ag * W := Nat.mul_le_mul_left _ (by omega)
  have m2 : K.cU * A11 ≤ K.cU * W := Nat.mul_le_mul_left _ (by omega)
  have m4 : (397 + K.Ag + K.cU) * W ≤
      (397 + K.Ag + K.cU) * (convLegFactor (wordWidth 96 n) * X) := Nat.mul_le_mul_left _ hW
  unfold orderBound74 at hC
  unfold roundWork74 roundCost74 fixedA74 fixedB74
  linarith [hV, hC, hP, hB, hstart, m1, m2, m4, hrecW, hsplit]

public theorem roundWork74_le_factors_slices (hs : r.ValidSlices K) :
    roundWork74 r ≤
      ((roundFactors74 K ctx.σ n).conv + (roundFactors74 K ctx.σ n).geom) *
          (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ + (ctx.σ + 1) * (n + 1)) +
        ((roundFactors74 K ctx.σ n).row + (roundFactors74 K ctx.σ n).conv * (n + 1)) *
          (Finset.univ.filter fun i ↦ draw i = true).card +
        (roundFactors74 K ctx.σ n).conv * (n + 1) * ((largePieces74 ctx L).card + 1) +
        (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j :=
  (roundWork74_le_roundCost74_slices hs).trans (roundCost74_le_factors K _ _ _ _ _ _)

public theorem vs74_glue_legs_le (r : RoundRun74 ctx L j draw) :
    legTotS74 r (.boundaryToCumulative ctx.σ) true + legTotS74 r (.auxiliaryToCumulative ctx.σ) true ≤
      legWorkSumS74 r := by
  have hpos := ctx.sigmaPos
  unfold legWorkSumS74 roundConversionList
  rw [List.map_append, List.sum_append]
  have mem : legTotS74 r (.auxiliaryToCumulative ctx.σ) false +
      legTotS74 r (.auxiliaryToCumulative ctx.σ) true ∈
      ((List.range ctx.σ).flatMap fun t ↦ [RoundConversion.oldToSearch (t + 1),
        .searchToTyped (t + 1), .previousToAuxiliary (t + 1), .typedToAuxiliary (t + 1),
        .auxiliaryToCumulative (t + 1)]).map
        (fun step ↦ legTotS74 r step false + legTotS74 r step true) := by
    refine List.mem_map.mpr ⟨.auxiliaryToCumulative ctx.σ,
      List.mem_flatMap.mpr ⟨ctx.σ - 1, List.mem_range.mpr (by omega), ?_⟩, rfl⟩
    have e : ctx.σ - 1 + 1 = ctx.σ := by omega
    simp [e]
  have h2 := List.le_sum_of_mem mem
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2 ⊢
  omega

public theorem roundGlue74_le_slices (hs : r.ValidSlices K) (cg : ℕ) :
    roundGlue74 cg r ≤ cg * (ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
      cg * convLegFactor (wordWidth 96 n) *
        roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ := by
  have hpos := ctx.sigmaPos
  have mA : RoundConversion.auxiliaryToCumulative ctx.σ ∈ roundConversionList ctx.σ :=
    (mem_roundConversionList _ _).mpr ⟨hpos, le_rfl⟩
  have mB : RoundConversion.boundaryToCumulative ctx.σ ∈ roundConversionList ctx.σ := by
    unfold roundConversionList
    simp
  have hsum : ∑ p ∈ largePieces74 ctx L,
      (legOutSum74 r (.auxiliaryToCumulative ctx.σ) true p +
        legOutSum74 r (.boundaryToCumulative ctx.σ) true p) ≤
      legTotS74 r (.boundaryToCumulative ctx.σ) true +
        legTotS74 r (.auxiliaryToCumulative ctx.σ) true := by
    unfold legTotS74
    rw [add_comm (∑ p ∈ largePieces74 ctx L, legLRCS74 r (.boundaryToCumulative ctx.σ) true p),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp ↦
      Nat.add_le_add (vs74_legOutSum_le hs mA true hp) (vs74_legOutSum_le hs mB true hp)
  have hW := (hsum.trans (vs74_glue_legs_le r)).trans (vs74_legWorkSum_le hs)
  unfold roundGlue74
  have := Nat.mul_le_mul_left cg (Nat.add_le_add_left hW
    ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)))
  calc _ ≤ _ := this
    _ = _ := by ring

public theorem roundTotal74_le_factors_slices (hs : r.ValidSlices K) (cg : ℕ) :
    roundWork74 r + roundGlue74 cg r ≤
      ((roundFactors74 K ctx.σ n).conv + (roundFactors74 K ctx.σ n).geom +
          cg * convLegFactor (wordWidth 96 n)) *
          (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ + (ctx.σ + 1) * (n + 1)) +
        ((roundFactors74 K ctx.σ n).row + (roundFactors74 K ctx.σ n).conv * (n + 1)) *
          (Finset.univ.filter fun i ↦ draw i = true).card +
        ((roundFactors74 K ctx.σ n).conv + cg * (ctx.σ + 1)) * (n + 1) *
          ((largePieces74 ctx L).card + 1) +
        (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j := by
  have h1 := roundWork74_le_factors_slices hs
  have h2 := roundGlue74_le_slices hs cg
  set X := roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ
  set c := cg * convLegFactor (wordWidth 96 n)
  have h3 : c * X ≤ c * (X + (ctx.σ + 1) * (n + 1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have e1 : cg * convLegFactor (wordWidth 96 n) * X = c * X := rfl
  rw [e1] at h2
  nlinarith [h1, h2, h3]

end proof

section sanity
variable {n : ℕ}

public theorem rowOf74_mem_of_ne (ctx : Section74Context n) (L : StaticData74 n)
    {step : RoundConversion} (hs : step ∈ roundConversionList ctx.σ)
    (hne : step ≠ .previousToAuxiliary 1) (p : Fin L.count) {v : Fin n}
    (hv : v ∈ sel74 L step p) :
    rowOf74 ctx step v ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd := by
  obtain ⟨htag, hcenter⟩ := tag_rowOf74 ctx hs hne v
  rw [mem_pieceConversionRows]
  refine ⟨htag, ?_⟩
  rw [hcenter]
  exact hv

public theorem rowOf74_injOn (ctx : Section74Context n) (step : RoundConversion)
    (s : Set (Fin n)) : Set.InjOn (rowOf74 ctx step) s := by
  intro v _ w _ h
  have := congrArg (fun i ↦ (finProdFinEquiv.symm i).2) h
  simpa [rowOf74] using this

variable {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
  {draw : Fin ((2 * ctx.σ + 1) * n) → Bool}

open Classical in

@[expose] public noncomputable def RoundRun74.emptyPTA1 (r : RoundRun74 ctx L j draw) :
    RoundRun74 ctx L j draw :=
  { r with
    restrictCost := fun step b p ↦
      if step = .previousToAuxiliary 1 then 0 else r.restrictCost step b p
    legCost := fun step b p ↦ if step = .previousToAuxiliary 1 then 0 else r.legCost step b p
    idx := fun step b p ↦ if step = .previousToAuxiliary 1 then
      restrictAt (Equiv.refl _) (pieceGround74 ctx L p) else r.idx step b p
    lblocks := fun step b p ↦ if step = .previousToAuxiliary 1 then [] else r.lblocks step b p
    lmembers := fun step b p ↦
      if step = .previousToAuxiliary 1 then fun _ ↦ ∅ else r.lmembers step b p
    transfer := fun step b p ↦
      if step = .previousToAuxiliary 1 then Equiv.refl _ else r.transfer step b p
    rowIn := fun step b p ↦ if step = .previousToAuxiliary 1 then fun _ ↦ [] else r.rowIn step b p }

public theorem RoundRun74.emptyPTA1_convEmpty (r : RoundRun74 ctx L j draw) (p : Fin L.count) :
    r.emptyPTA1.convAt (.previousToAuxiliary 1) p = ConvRun74.empty := by
  simp [RoundRun74.emptyPTA1, RoundRun74.convAt, ConvRun74.empty]

public theorem RoundRun74.emptyPTA1_convAt_of_ne (r : RoundRun74 ctx L j draw)
    {step : RoundConversion} (hne : step ≠ .previousToAuxiliary 1) (p : Fin L.count) :
    r.emptyPTA1.convAt step p = r.convAt step p := by
  simp [RoundRun74.emptyPTA1, RoundRun74.convAt, hne]

end sanity

end BaselineAudit

#print axioms BaselineAudit.legLRCS74_pTA1
#print axioms BaselineAudit.legLRCS74_of_ne
#print axioms BaselineAudit.legWorkSumS74_le
#print axioms BaselineAudit.RoundRun74.ValidSlices.pTA1_cost
#print axioms BaselineAudit.RoundRun74.ValidSlices.pTA1_out
#print axioms BaselineAudit.vs74_rowIn_le
#print axioms BaselineAudit.vs74_legLoopBound_le
#print axioms BaselineAudit.vs74_legOutSum_le_of_ne
#print axioms BaselineAudit.vs74_legOutSum_le
#print axioms BaselineAudit.vs74_legLRC_le_legWork
#print axioms BaselineAudit.vs74_legWorkSum_le
#print axioms BaselineAudit.vs74_views_le
#print axioms BaselineAudit.vs74_legCost_le
#print axioms BaselineAudit.vs74_conv_le
#print axioms BaselineAudit.vs74_prod_le
#print axioms BaselineAudit.vs74_boundary_le
#print axioms BaselineAudit.roundWork74_le_roundCost74_slices
#print axioms BaselineAudit.roundWork74_le_factors_slices
#print axioms BaselineAudit.vs74_glue_legs_le
#print axioms BaselineAudit.roundGlue74_le_slices
#print axioms BaselineAudit.roundTotal74_le_factors_slices
#print axioms BaselineAudit.rowOf74_mem_of_ne
#print axioms BaselineAudit.rowOf74_injOn
#print axioms BaselineAudit.RoundRun74.emptyPTA1_convEmpty
#print axioms BaselineAudit.RoundRun74.emptyPTA1_convAt_of_ne
