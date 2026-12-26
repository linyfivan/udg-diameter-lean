module

public import Q5RecordsBudgetAudit
public import View74BuildAudit
public import Shared74OrderRamAudit
public import Start74TableAudit
public import Boundary74InsertAudit
public import Bdbfs74RowAudit
public import Static74FrameAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

@[expose] public def viewIdx74 : RoundPathView → ℕ
  | .previousFull => 0
  | .cumulative 0 => 1
  | .boundaryBridge _ => 2
  | .typed t => 4 * t - 1
  | .cumulative (t + 1) => 4 * (t + 1)
  | .search t => 4 * t + 1
  | .auxiliary t => 4 * t + 2

@[expose] public def stepIdx74 : RoundConversion → ℕ
  | .oldToBoundary _ => 0
  | .boundaryToCumulative _ => 1
  | .oldToSearch t => 5 * t - 3
  | .searchToTyped t => 5 * t - 2
  | .previousToAuxiliary t => 5 * t - 1
  | .typedToAuxiliary t => 5 * t
  | .auxiliaryToCumulative t => 5 * t + 1

private theorem mem_roundViewList_cases {σ : ℕ} {v : RoundPathView}
    (hv : v ∈ roundViewList σ) :
    v = .previousFull ∨ v = .cumulative 0 ∨ v = .boundaryBridge σ ∨
      ∃ a, a < σ ∧ (v = .typed (a + 1) ∨ v = .cumulative (a + 1) ∨ v = .search (a + 1) ∨
        v = .auxiliary (a + 1)) := by
  simp only [roundViewList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_flatMap, List.mem_range] at hv
  rcases hv with (h | h | h) | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, h⟩))

private theorem mem_roundConversionList_cases {σ : ℕ} {s : RoundConversion}
    (hs : s ∈ roundConversionList σ) :
    s = .oldToBoundary σ ∨ s = .boundaryToCumulative σ ∨
      ∃ a, a < σ ∧ (s = .oldToSearch (a + 1) ∨ s = .searchToTyped (a + 1) ∨
        s = .previousToAuxiliary (a + 1) ∨ s = .typedToAuxiliary (a + 1) ∨
        s = .auxiliaryToCumulative (a + 1)) := by
  simp only [roundConversionList, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_flatMap, List.mem_range] at hs
  rcases hs with (h | h) | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, ha, h⟩)

public theorem viewIdx74_lt {σ : ℕ} {v : RoundPathView} (hv : v ∈ roundViewList σ) :
    viewIdx74 v < 4 * σ + 3 := by
  rcases mem_roundViewList_cases hv with rfl | rfl | rfl | ⟨a, ha, rfl | rfl | rfl | rfl⟩ <;>
    simp only [viewIdx74] <;> omega

public theorem viewIdx74_inj {σ : ℕ} {v v' : RoundPathView} (hv : v ∈ roundViewList σ)
    (hv' : v' ∈ roundViewList σ) (h : viewIdx74 v = viewIdx74 v') : v = v' := by
  rcases mem_roundViewList_cases hv with rfl | rfl | rfl | ⟨a, ha, rfl | rfl | rfl | rfl⟩ <;>
  rcases mem_roundViewList_cases hv' with rfl | rfl | rfl | ⟨b, hb, rfl | rfl | rfl | rfl⟩ <;>
  simp only [viewIdx74] at h <;> first | rfl | omega | (congr 1; omega)

public theorem stepIdx74_lt {σ : ℕ} {s : RoundConversion} (hs : s ∈ roundConversionList σ) :
    stepIdx74 s < 5 * σ + 2 := by
  rcases mem_roundConversionList_cases hs with rfl | rfl | ⟨a, ha, rfl | rfl | rfl | rfl | rfl⟩ <;>
    simp only [stepIdx74] <;> omega

public theorem stepIdx74_inj {σ : ℕ} {s s' : RoundConversion} (hs : s ∈ roundConversionList σ)
    (hs' : s' ∈ roundConversionList σ) (h : stepIdx74 s = stepIdx74 s') : s = s' := by
  rcases mem_roundConversionList_cases hs with rfl | rfl | ⟨a, ha, rfl | rfl | rfl | rfl | rfl⟩ <;>
  rcases mem_roundConversionList_cases hs' with rfl | rfl | ⟨b, hb, rfl | rfl | rfl | rfl | rfl⟩ <;>
  simp only [stepIdx74] at h <;> first | rfl | omega | (congr 1; omega)

public theorem step_views_mem {σ : ℕ} {s : RoundConversion} (hs : s ∈ roundConversionList σ) :
    s.views.1 ∈ roundViewList σ ∧ s.views.2 ∈ roundViewList σ := by
  have h := roundConversion_views_mem s ((mem_roundConversionList σ s).mp hs)
  simp only [roundViews, List.mem_toFinset] at h
  exact h

public theorem step_coarseFine_mem {σ : ℕ} {s : RoundConversion}
    (hs : s ∈ roundConversionList σ) :
    s.coarseView ∈ roundViewList σ ∧ s.fineView ∈ roundViewList σ := by
  have h := step_views_mem hs
  rcases roundConversion_endpoints s with e | e <;> rw [e] at h
  · exact h
  · exact ⟨h.2, h.1⟩

section views
variable (n : ℕ)

@[expose] public def viewBase74 (v : RoundPathView) : ℕ :=
  regionBase n .views + 4 * n * viewIdx74 v

@[expose] public def viewsEnd74 (σ : ℕ) : ℕ := regionBase n .views + 4 * n * (4 * σ + 3)

@[expose] public def orderBase74 (σ : ℕ) (step : RoundConversion) : ℕ :=
  viewsEnd74 n σ + 3 * n * stepIdx74 step

end views

public theorem views_fit (n : ℕ) {σ : ℕ} (hσ : σ ≤ 36) :
    viewsEnd74 n σ + 3 * n * (5 * σ + 2) ≤ regionBase n .views + seg n := by
  have q := quadratic_le_seg n
  have h1 : 4 * n * (4 * σ + 3) ≤ 4 * n * 147 := Nat.mul_le_mul_left _ (by omega)
  have h2 : 3 * n * (5 * σ + 2) ≤ 3 * n * 182 := Nat.mul_le_mul_left _ (by omega)
  have h3 : 1134 * n ≤ 512 * (n + 2) ^ 2 := by nlinarith
  unfold viewsEnd74
  omega

public theorem viewBase74_window (n : ℕ) {σ : ℕ} {v : RoundPathView}
    (hv : v ∈ roundViewList σ) :
    regionBase n .views ≤ viewBase74 n v ∧ viewBase74 n v + 4 * n ≤ viewsEnd74 n σ := by
  have hi := viewIdx74_lt hv
  have h : 4 * n * (viewIdx74 v + 1) ≤ 4 * n * (4 * σ + 3) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h
  unfold viewBase74 viewsEnd74
  omega

public theorem viewBase74_disjoint (n : ℕ) {σ : ℕ} {v v' : RoundPathView}
    (hv : v ∈ roundViewList σ) (hv' : v' ∈ roundViewList σ) (ne : v ≠ v') :
    viewBase74 n v + 4 * n ≤ viewBase74 n v' ∨ viewBase74 n v' + 4 * n ≤ viewBase74 n v := by
  have hne : viewIdx74 v ≠ viewIdx74 v' := fun e ↦ ne (viewIdx74_inj hv hv' e)
  unfold viewBase74
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have m := Nat.mul_le_mul_left (4 * n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at m
    omega
  · have m := Nat.mul_le_mul_left (4 * n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at m
    omega

public theorem orderBase74_window (n : ℕ) {σ : ℕ} (hσ : σ ≤ 36) {s : RoundConversion}
    (hs : s ∈ roundConversionList σ) :
    viewsEnd74 n σ ≤ orderBase74 n σ s ∧ orderBase74 n σ s + 3 * n ≤ regionBase n .views + seg n := by
  have hi := stepIdx74_lt hs
  have fit := views_fit n hσ
  have h : 3 * n * (stepIdx74 s + 1) ≤ 3 * n * (5 * σ + 2) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h
  unfold orderBase74
  omega

public theorem orderBase74_disjoint (n : ℕ) {σ : ℕ} {s s' : RoundConversion}
    (hs : s ∈ roundConversionList σ) (hs' : s' ∈ roundConversionList σ) (ne : s ≠ s') :
    orderBase74 n σ s + 3 * n ≤ orderBase74 n σ s' ∨
      orderBase74 n σ s' + 3 * n ≤ orderBase74 n σ s := by
  have hne : stepIdx74 s ≠ stepIdx74 s' := fun e ↦ ne (stepIdx74_inj hs hs' e)
  unfold orderBase74
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have m := Nat.mul_le_mul_left (3 * n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at m
    omega
  · have m := Nat.mul_le_mul_left (3 * n) (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at m
    omega

public theorem shared74_args (n : ℕ) {σ : ℕ} (hσ : σ ≤ 36) {s : RoundConversion}
    (hs : s ∈ roundConversionList σ) :
    regionBase n .views ≤ viewBase74 n s.coarseView ∧ regionBase n .views ≤ viewBase74 n s.fineView ∧
      viewBase74 n s.coarseView + n ≤ orderBase74 n σ s ∧
      viewBase74 n s.fineView + n ≤ orderBase74 n σ s ∧
      orderBase74 n σ s + 3 * n ≤ regionBase n .views + seg n := by
  obtain ⟨hc, hf⟩ := step_coarseFine_mem hs
  obtain ⟨c1, c2⟩ := viewBase74_window n hc
  obtain ⟨f1, f2⟩ := viewBase74_window n hf
  obtain ⟨o1, o2⟩ := orderBase74_window n hσ hs
  refine ⟨c1, f1, by omega, by omega, o2⟩

section scratch
variable (n : ℕ)

@[expose] public def pieceMem74 : ℕ := regionBase n .piece

@[expose] public def pieceOrdA74 : ℕ := pieceMem74 n + n

@[expose] public def pieceRankA74 : ℕ := pieceMem74 n + 2 * n + 1

@[expose] public def pieceOrdB74 : ℕ := pieceMem74 n + 3 * n + 1

@[expose] public def pieceRankB74 : ℕ := pieceMem74 n + 4 * n + 2

@[expose] public def pieceKeys74 : ℕ := pieceMem74 n + 5 * n + 2

@[expose] public def legDesc74 : ℕ := regionBase n .leg + 7 * n + 20

@[expose] public def legEnd74 : ℕ := legDesc74 n + 24 * n + 9

@[expose] public def bdScratch74 : ℕ := regionBase n .leg

@[expose] public def slotBase74 (k : Fin 10) : ℕ := regionBase n (.slot k)

@[expose] public def bankTable74 : ℕ := n + 1

end scratch

public theorem pieceLeg74_chain (n : ℕ) :
    regionBase n .views + seg n ≤ pieceMem74 n ∧
    regionBase n .bfsWork ≤ pieceMem74 n ∧
    pieceMem74 n + n ≤ pieceOrdA74 n ∧ pieceOrdA74 n + (n + 1) ≤ pieceRankA74 n ∧
    pieceRankA74 n + n ≤ pieceOrdB74 n ∧ pieceOrdB74 n + (n + 1) ≤ pieceRankB74 n ∧
    pieceRankB74 n + n ≤ pieceKeys74 n ∧ pieceKeys74 n + 8 * n + 2 * n ≤ legDesc74 n ∧
    cstackBase ≤ pieceOrdA74 n ∧ pieceOrdA74 n + n ≤ regionBase n .leg ∧
    cstackBase ≤ pieceRankB74 n ∧ pieceRankB74 n + n ≤ regionBase n .leg ∧
    regionBase n .leg + 7 * n + 20 ≤ legDesc74 n ∧ legDesc74 n + 24 * n + 9 = legEnd74 n ∧
    legEnd74 n ≤ slotBase74 n 0 ∧
    pieceMem74 n + n ≤ bdScratch74 n ∧ pieceRankB74 n + n ≤ bdScratch74 n ∧
    bdScratch74 n + 18 * n + 12 ≤ slotBase74 n 0 := by
  have q := quadratic_le_seg n
  have lin : 31 * n + 29 ≤ seg n := by nlinarith
  have low := low_le_seg n
  have vp : regionBase n .views + seg n ≤ regionBase n .piece := regionBase_le (by decide)
  have pl : regionBase n .piece + seg n ≤ regionBase n .leg := regionBase_le (by decide)
  have ls : regionBase n .leg + seg n ≤ regionBase n (.slot 0) := regionBase_le (by decide)
  have bp : regionBase n .bfsWork ≤ regionBase n .views := by
    have := regionBase_le (n := n) (r := .bfsWork) (s := .views) (by decide); omega
  have c0 : cstackBase ≤ regionBase n .bfsWork := by
    have h1 : regionBase n .bfsWork = 4 * seg n := (static74_bases n).2.2.2.1
    unfold cstackBase; omega
  unfold pieceOrdA74 pieceRankA74 pieceOrdB74 pieceRankB74 pieceKeys74 legEnd74 legDesc74
    slotBase74 bdScratch74 pieceMem74
  omega

public theorem legOut74_fits {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    a + 1 + 3 * (a * (2 * b)) ≤ seg n := by
  have q := quadratic_le_seg n
  have ab : a * b ≤ n * n := Nat.mul_le_mul ha hb
  nlinarith

public theorem slotBase74_lt (n : ℕ) {k k' : Fin 10} (h : k < k') :
    slotBase74 n k + seg n ≤ slotBase74 n k' := by
  have h' : k.val < k'.val := h
  exact regionBase_le (by simp only [Region74.index]; omega)

public theorem slotBase74_query (n : ℕ) (k : Fin 10) :
    slotBase74 n k + seg n ≤ regionBase n .query := by
  have := k.isLt
  exact regionBase_le (by simp only [Region74.index]; omega)

@[expose] public def bank74 (j : ℕ) : Region74 := if j % 2 = 0 then .persist else .next

public theorem bank74_index (j : ℕ) : (bank74 j).index = 9 + j % 2 := by
  unfold bank74
  split_ifs with h <;> simp only [Region74.index] <;> omega

public theorem bank74_succ_ne (j : ℕ) : bank74 (j + 1) ≠ bank74 j := by
  intro e
  have := congrArg Region74.index e
  rw [bank74_index, bank74_index] at this
  omega

public theorem bank74_window (n j : ℕ) :
    regionBase n .views + seg n ≤ regionBase n (bank74 j) ∧
      regionBase n (bank74 j) + seg n ≤ regionBase n .piece ∧
      (regionBase n (bank74 j) + seg n ≤ regionBase n (bank74 (j + 1)) ∨
        regionBase n (bank74 (j + 1)) + seg n ≤ regionBase n (bank74 j)) := by
  have i1 := bank74_index j
  have i2 := bank74_index (j + 1)
  refine ⟨regionBase_le (by rw [i1]; simp only [Region74.index]; omega),
    regionBase_le (by rw [i1]; simp only [Region74.index]; omega), ?_⟩
  rcases Nat.lt_or_gt_of_ne (show (bank74 j).index ≠ (bank74 (j + 1)).index by omega) with h | h
  · exact Or.inl (regionBase_le h)
  · exact Or.inr (regionBase_le h)

public theorem bank74_fits (n : ℕ) : bankTable74 n + (2 * (n + 1) ^ 2 + 2 * n) ≤ seg n := by
  have q := quadratic_le_seg n
  unfold bankTable74
  nlinarith

@[expose] public def cumSlot74 (i : ℕ) : Fin 10 := if i % 2 = 0 then 4 else 8

public theorem cumSlot74_succ_ne (i : ℕ) : cumSlot74 (i + 1) ≠ cumSlot74 i := by
  unfold cumSlot74
  split_ifs with h1 h2 <;> omega

public theorem cumSlot74_role (i : ℕ) :
    (cumSlot74 i).val = 4 ∨ (cumSlot74 i).val = 8 := by
  unfold cumSlot74
  split_ifs <;> simp

@[expose] public def ctl74Round : ℕ := 176

@[expose] public def ctl74RoundLeft : ℕ := 177

@[expose] public def ctl74Piece : ℕ := 178

@[expose] public def ctl74PieceLeft : ℕ := 179

@[expose] public def ctl74NextCur : ℕ := 180

@[expose] public def ctl74PieceBase : ℕ := 181

@[expose] public def ctl74Item : ℕ := 182

@[expose] public def ctl74ItemLeft : ℕ := 183

@[expose] public def ctl74StartCur : ℕ := 184

@[expose] public def ctl74ConvStep : ℕ := 185

@[expose] public def ctl74ConvSrcView : ℕ := 186

@[expose] public def ctl74ConvDstView : ℕ := 187

@[expose] public def ctl74ConvSrc : ℕ := 188

@[expose] public def ctl74ConvDst : ℕ := 189

@[expose] public def ctl74ConvClass : ℕ := 190

@[expose] public def ctl74Spare : ℕ := 191

@[expose] public def convRCell74 : ℕ := 175

@[expose] public def classCode74 : CenterClass → ℕ
  | .all => 0
  | .interior => 1
  | .boundary => 2

public theorem ctl74_table :
    [ctl74Round, ctl74RoundLeft, ctl74Piece, ctl74PieceLeft, ctl74NextCur, ctl74PieceBase,
      ctl74Item, ctl74ItemLeft, ctl74StartCur, ctl74ConvStep, ctl74ConvSrcView, ctl74ConvDstView,
      ctl74ConvSrc, ctl74ConvDst, ctl74ConvClass, ctl74Spare] = List.range' 176 16 ∧
    ctl74Spare + 1 = low74Dir ∧ convRCell74 < ctl74Round := by
  decide

section orders
variable {n : ℕ}

@[expose] public def viewSlots74 (σ : ℕ) (view : RoundPathView) : List (Fin (2 * σ + 1)) :=
  (List.finRange (2 * σ + 1)).filter fun s ↦ decide (slotFamily σ s ∈ view.families)

public theorem viewSlots74_nodup (σ : ℕ) (view : RoundPathView) : (viewSlots74 σ view).Nodup :=
  (List.nodup_finRange _).filter _

public theorem viewSlots74_cover (σ : ℕ) (view : RoundPathView) (s : Fin (2 * σ + 1)) :
    s ∈ viewSlots74 σ view ↔ slotFamily σ s ∈ view.families := by
  simp [viewSlots74]

public theorem viewSlots74_length_le (σ : ℕ) (view : RoundPathView) :
    (viewSlots74 σ view).length ≤ 3 :=
  rc74_view_slots_le view (viewSlots74_nodup σ view) (viewSlots74_cover σ view)

@[expose] public noncomputable def viewKey74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView) : ℕ → ℕ :=
  fun i ↦ view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten i * 0 +
    view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten i

@[expose] public noncomputable def viewOrder74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView) :
    Fin n ≃ Fin n :=
  (Classical.choose_spec (exists_isStableOrder74 (viewKey74 ctx j raw view) n)).equiv.symm

public theorem viewOrder74_eq (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView)
    {ord : List ℕ} (sorted : IsStableOrder (viewKey74 ctx j raw view) n ord) :
    viewOrder74 ctx j raw view = sorted.equiv.symm := by
  unfold viewOrder74
  rw [IsStableOrder.equiv_congr _ sorted]

@[expose] public noncomputable def sharedKey74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (step : RoundConversion) : ℕ → ℕ :=
  fun i ↦ view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.coarseView)).flatten i * n +
    view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.fineView)).flatten i

@[expose] public noncomputable def sharedOrder74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (step : RoundConversion) :
    Fin n ≃ Fin n :=
  (Classical.choose_spec (exists_isStableOrder74 (sharedKey74 ctx j raw step) n)).equiv.symm

public theorem sharedOrder74_eq (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (step : RoundConversion)
    {ord : List ℕ} (sorted : IsStableOrder (sharedKey74 ctx j raw step) n ord) :
    sharedOrder74 ctx j raw step = sorted.equiv.symm := by
  unfold sharedOrder74
  rw [IsStableOrder.equiv_congr _ sorted]

@[expose] public def ViewFacts74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) : Prop :=
  (∀ view ∈ roundViews ctx.σ,
    Respects (viewSample ctx.tag (view74Draw ctx j raw) view)
      (fun i x ↦ ctx.rowMatrix j i ((viewOrder74 ctx j raw view).symm x)) ∧
    ∀ x y : Fin n,
      view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten x =
          view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten y ↔
        SameSignature (viewSample ctx.tag (view74Draw ctx j raw) view) (ctx.rowMatrix j) x y) ∧
  ∀ step ∈ roundConversionList ctx.σ,
    Respects (viewSample ctx.tag (view74Draw ctx j raw) step.views.1)
      (fun i x ↦ ctx.rowMatrix j i ((sharedOrder74 ctx j raw step).symm x)) ∧
    Respects (viewSample ctx.tag (view74Draw ctx j raw) step.views.2)
      (fun i x ↦ ctx.rowMatrix j i ((sharedOrder74 ctx j raw step).symm x))

end orders

section state
variable {n : ℕ}

@[expose] public def ViewArrays74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (view : RoundPathView) (V : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ x : Fin n, Holds m (V + (x : ℕ))
    (view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten x)) ∧
  (∀ r : Fin n, Holds m (V + n + (r : ℕ)) ((viewOrder74 ctx j raw view).symm r : ℕ)) ∧
  (∀ x : Fin n, Holds m (V + 2 * n + (x : ℕ)) (viewOrder74 ctx j raw view x : ℕ)) ∧
  (∀ r : Fin n, Holds m (V + 3 * n + (r : ℕ))
    (view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ view)).flatten
      ((viewOrder74 ctx j raw view).symm r)))

@[expose] public def OrderArrays74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (step : RoundConversion) (O : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ r : Fin n, Holds m (O + (r : ℕ)) ((sharedOrder74 ctx j raw step).symm r : ℕ)) ∧
  (∀ x : Fin n, Holds m (O + n + (x : ℕ)) (sharedOrder74 ctx j raw step x : ℕ)) ∧
  (∀ r : Fin n, Holds m (O + 2 * n + (r : ℕ))
    (sharedKey74 ctx j raw step ((sharedOrder74 ctx j raw step).symm r)))

@[expose] public def ViewsReady74 (ctx : Section74Context n) (j : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ v ∈ roundViewList ctx.σ, ViewArrays74 ctx j raw v (viewBase74 n v) m) ∧
  ∀ step ∈ roundConversionList ctx.σ, OrderArrays74 ctx j raw step (orderBase74 n ctx.σ step) m

@[expose] public def clipRow74 (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (v : Fin n) : Set (Fin n) :=
  roundBallRow ctx.graph ctx.kind (ctx.radius j) f v ∩ ↑(pieceGround74 ctx L p)

@[expose] public def BankRows74 (ctx : Section74Context n) (L : StaticData74 n)
    (m : Mem (wordWidth 96 n)) (bank : Region74) (ord : Fin n ≃ Fin n)
    (rows : Fin L.count → Fin n → Set (Fin n)) : Prop :=
  ∀ p ∈ largePieces74 ctx L, ∃ (o : ℕ) (row : Fin n → List (ℕ × ℕ)),
    Holds m (regionBase n bank + (p : ℕ)) o ∧ bankTable74 n ≤ o ∧
    o + rowListCells (L.pieceRows74 p row) ≤ seg n ∧
    RowList74 m (regionBase n bank + o) (L.pieceRows74 p row) ∧
    ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧
      (∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (rows p v) (row v)

public structure RoundState74 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop where
  static : Static74 m ctx L
  ready : Ready n ctx m
  bits : View74TableBits ctx raw m
  answer : Holds m dir74Ans ans
  persist : 0 < (j : ℕ) → BankRows74 ctx L m (bank74 j) (viewOrder74 ctx j raw .previousFull)
    (fun p v ↦ clipRow74 ctx L j p .previousFull v)

@[expose] public def PieceScratch74 (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (ord : Fin n ≃ Fin n) (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ t : Fin n, Holds m (pieceMem74 n + (t : ℕ)) (if t ∈ pieceGround74 ctx L p then 1 else 0)) ∧
  ∀ x : Fin n, Holds m (pieceRankB74 n + (x : ℕ)) (localRank ord (pieceGround74 ctx L p) x)

@[expose] public noncomputable def pieceReadout74 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) (p : Fin L.count) : ℕ := by
  classical
  exact if ∃ v ∈ L.piece p, clipRow74 ctx L j p (.cumulative ctx.σ) v ≠ ↑(pieceGround74 ctx L p)
    then (ctx.radius j).toNat + 1 else 0

@[expose] public noncomputable def roundReadout74 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) : ℕ :=
  (largePieces74 ctx L).sup (pieceReadout74 ctx L j)

@[expose] public noncomputable def answerAfter74 (ctx : Section74Context n) (L : StaticData74 n)
    (ans0 : ℕ) : ℕ → ℕ
  | 0 => ans0
  | J + 1 => max (answerAfter74 ctx L ans0 J) (roundReadout74 ctx L J)

end state

section slices
variable {n : ℕ}

@[expose] public def famSlot74 (σ : ℕ) : RoundRowFamily → ℕ
  | .previousFull => 0
  | .typed t => t
  | .cumulative t => σ + t

@[expose] public def rowOf74 (ctx : Section74Context n) (step : RoundConversion) (v : Fin n) :
    Fin ((2 * ctx.σ + 1) * n) :=
  finProdFinEquiv (⟨famSlot74 ctx.σ step.movedFamily % (2 * ctx.σ + 1), Nat.mod_lt _ (by omega)⟩, v)

public theorem tag_rowOf74 (ctx : Section74Context n) {step : RoundConversion}
    (hs : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1) (v : Fin n) :
    ctx.tag (rowOf74 ctx step v) = step.movedFamily ∧ ctx.center (rowOf74 ctx step v) = v := by
  have hpos := ctx.sigmaPos
  refine ⟨?_, by simp [rowOf74, Section74Context.center]⟩
  have key0 : ∀ h' : 0 % (2 * ctx.σ + 1) < 2 * ctx.σ + 1,
      slotFamily ctx.σ ⟨0 % (2 * ctx.σ + 1), h'⟩ = .previousFull := fun h' ↦ by
    simp [slotFamily]
  have keyT : ∀ t, 0 < t → t ≤ ctx.σ → ∀ h' : t % (2 * ctx.σ + 1) < 2 * ctx.σ + 1,
      slotFamily ctx.σ ⟨t % (2 * ctx.σ + 1), h'⟩ = .typed t := fun t h0 h1 h' ↦ by
    simp [slotFamily, Nat.mod_eq_of_lt (show t < 2 * ctx.σ + 1 by omega),
      show t ≠ 0 by omega, h1]
  have keyC : ∀ t, 0 < t → t ≤ ctx.σ →
      ∀ h' : (ctx.σ + t) % (2 * ctx.σ + 1) < 2 * ctx.σ + 1,
      slotFamily ctx.σ ⟨(ctx.σ + t) % (2 * ctx.σ + 1), h'⟩ = .cumulative t :=
    fun t h0 h1 h' ↦ by
      simp [slotFamily, Nat.mod_eq_of_lt (show ctx.σ + t < 2 * ctx.σ + 1 by omega),
        show ¬ ctx.σ + t ≤ ctx.σ by omega]
      omega
  simp only [rowOf74, Section74Context.tag, roundTag_local]
  rcases mem_roundConversionList_cases hs with rfl | rfl | ⟨a, ha, rfl | rfl | rfl | rfl | rfl⟩
  · exact key0 _
  · exact keyC ctx.σ hpos le_rfl _
  · exact key0 _
  · exact keyT (a + 1) (by omega) (by omega) _
  · have a0 : a ≠ 0 := fun h ↦ hne (by rw [h])
    have e : a + 1 - 1 = a := by omega
    simp only [RoundConversion.movedFamily, famSlot74, e]
    exact keyC a (by omega) (by omega) _
  · exact keyT (a + 1) (by omega) (by omega) _
  · exact keyC (a + 1) (by omega) (by omega) _

@[expose] public def movedRow74 (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (step : RoundConversion) (v : Fin n) : Set (Fin n) :=
  clipRow74 ctx L j p step.movedFamily v

public structure ConvRun74 (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count) where
  restrictCost : Bool → ℕ
  legCost : Bool → ℕ
  idx : Bool → Fin (pieceGround74 ctx L p).card → Fin n
  lblocks : Bool → List RowBlock
  lmembers : Bool → RowBlock → Finset (Fin (pieceGround74 ctx L p).card)
  transfer : Bool → Fin (pieceGround74 ctx L p).card ≃ Fin (pieceGround74 ctx L p).card
  rowIn : Bool → Fin n → List (ℕ × ℕ)

@[expose] public noncomputable def convOut74 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (c : ConvRun74 ctx L p) (step : RoundConversion) (b : Bool) : Fin n → List (ℕ × ℕ) :=
  leg74OutRow L p step.centerClass (wordWidth 96 n) (c.lblocks b)
    (translateRunPosition (Equiv.refl _) (c.transfer b)) (c.rowIn b)

@[expose] public def ConvRun74.cost {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (c : ConvRun74 ctx L p) : ℕ :=
  c.restrictCost false + c.legCost false + (c.restrictCost true + c.legCost true)

@[expose] public noncomputable def ConvRun74.empty {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} : ConvRun74 ctx L p where
  restrictCost _ := 0
  legCost _ := 0
  idx _ := restrictAt (Equiv.refl _) (pieceGround74 ctx L p)
  lblocks _ := []
  lmembers _ _ := ∅
  transfer _ := Equiv.refl _
  rowIn _ _ := []

public theorem convOut74_empty {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (step : RoundConversion) (b : Bool) (v : Fin n) :
    convOut74 (ConvRun74.empty (ctx := ctx) (L := L) (p := p)) step b v = [] := by
  unfold convOut74 leg74OutRow
  split_ifs <;> simp [ConvRun74.empty, leg74ConvRow, coalesceRuns]

public structure ConvRun74.Ok {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (j : ℕ) (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) (step : RoundConversion)
    (c : ConvRun74 ctx L p) : Prop where
  restrictCost_le : ∀ b, c.restrictCost b ≤ 381 * n + 440
  legCost_le : ∀ b, c.legCost b ≤
    ∑ v ∈ sel74 L step p, (7 * localRowCost (wordWidth 96 n) (c.lblocks b) (c.lmembers b)
      (rowBits74 (pieceGround74 ctx L p).card (c.rowIn b v)) + 170 * (c.rowIn b v).length) +
    404 * (L.piece p).card + 51 * (pieceGround74 ctx L p).card + 240
  partition : ∀ b, RowBlockPartition (Equiv.refl _) (c.transfer b) (c.lblocks b) (c.lmembers b)
  restricted : ∀ b, RestrictedDescriptors (viewSample ctx.tag draw (step.legView b))
    (ctx.rowMatrix j) (pieceGround74 ctx L p) (c.idx b) (c.lblocks b) (c.lmembers b)
  canonIn : ∀ b, ∀ v ∈ sel74 L step p, CanonicalRuns (c.rowIn b v) ∧
    ∀ x ∈ c.rowIn b v, x.2 ≤ (pieceGround74 ctx L p).card
  bitsIn : ∀ b, ∀ v ∈ sel74 L step p, rowBits74 (pieceGround74 ctx L p).card (c.rowIn b v) =
    fun y ↦ ctx.rowMatrix j (rowOf74 ctx step v) (c.idx b y)
  outOk : ∀ b, ∀ v ∈ sel74 L step p,
    CanonicalRuns (leg74ConvRow (wordWidth 96 n) (c.lblocks b)
      (translateRunPosition (Equiv.refl _) (c.transfer b)) (c.rowIn b v)) ∧
    ∀ x, rowBits74 (pieceGround74 ctx L p).card (leg74ConvRow (wordWidth 96 n) (c.lblocks b)
      (translateRunPosition (Equiv.refl _) (c.transfer b)) (c.rowIn b v)) (c.transfer b x) =
      rowBits74 (pieceGround74 ctx L p).card (c.rowIn b v) x
  rowOf_mem : ∀ v ∈ sel74 L step p,
    rowOf74 ctx step v ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd
  rowOf_inj : Set.InjOn (rowOf74 ctx step) ↑(sel74 L step p)

public structure Q5Run74 (n : ℕ) where
  cost : ℕ
  targets : ℕ
  out : Fin n → List (ℕ × ℕ)

public structure Q5Run74.Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (prev : Fin L.count → Fin n → Set (Fin n)) (ord : Fin n ≃ Fin n) (t : ℕ) (p : Fin L.count)
    (srcRuns : ℕ) (q : Q5Run74 n) : Prop where
  cost_le : q.cost ≤ K.Qg * (∑ s ∈ L.piece p \ L.bd, (q.out s).length + q.targets) +
    K.Ag * srcRuns + 7000 * (L.piece p).card + L.pieceGrpCount p * K.Kg + K.c5
  targets_le : q.targets ≤ 25 * (L.piece p).card
  rows : ∀ s ∈ L.piece p \ L.bd, CanonicalRuns (q.out s) ∧
    (∀ x ∈ q.out s, x.2 ≤ (pieceGround74 ctx L p).card) ∧
    LocalRuns ord (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev t p s) (q.out s)

variable {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
  {draw : Fin ((2 * ctx.σ + 1) * n) → Bool}

@[expose] public def RoundRun74.convAt (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (p : Fin L.count) : ConvRun74 ctx L p where
  restrictCost b := r.restrictCost step b p
  legCost b := r.legCost step b p
  idx b := r.idx step b p
  lblocks b := r.lblocks step b p
  lmembers b := r.lmembers step b p
  transfer b := r.transfer step b p
  rowIn b := r.rowIn step b p

public theorem RoundRun74.conv_fields (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (p : Fin L.count) (h : (r.convAt step p).Ok j draw step)
    (hrow : r.rowOf step = rowOf74 ctx step) :
    (∀ b, r.restrictCost step b p ≤ 381 * n + 440) ∧
    (∀ b, r.legCost step b p ≤ legLoopBound74 r step b p) ∧
    (∀ b, RowBlockPartition (Equiv.refl _) (r.transfer step b p) (r.lblocks step b p)
      (r.lmembers step b p)) ∧
    (∀ b, RestrictedDescriptors (viewSample ctx.tag draw (step.legView b)) (ctx.rowMatrix j)
      (pieceGround74 ctx L p) (r.idx step b p) (r.lblocks step b p) (r.lmembers step b p)) ∧
    (∀ b, ∀ v ∈ sel74 L step p, CanonicalRuns (r.rowIn step b p v) ∧
      ∀ x ∈ r.rowIn step b p v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
    (∀ b, ∀ v ∈ sel74 L step p, rowBits74 (pieceGround74 ctx L p).card (r.rowIn step b p v) =
      fun y ↦ ctx.rowMatrix j (r.rowOf step v) (r.idx step b p y)) ∧
    (∀ b, ∀ v ∈ sel74 L step p,
      CanonicalRuns (leg74ConvRow (wordWidth 96 n) (r.lblocks step b p)
        (translateRunPosition (Equiv.refl _) (r.transfer step b p)) (r.rowIn step b p v)) ∧
      ∀ x, rowBits74 (pieceGround74 ctx L p).card (leg74ConvRow (wordWidth 96 n)
        (r.lblocks step b p) (translateRunPosition (Equiv.refl _) (r.transfer step b p))
        (r.rowIn step b p v)) (r.transfer step b p x) =
        rowBits74 (pieceGround74 ctx L p).card (r.rowIn step b p v) x) ∧
    (∀ v ∈ sel74 L step p,
      r.rowOf step v ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd) ∧
    Set.InjOn (r.rowOf step) ↑(sel74 L step p) := by
  rw [hrow]
  exact ⟨h.restrictCost_le, h.legCost_le, h.partition, h.restricted, h.canonIn, h.bitsIn,
    h.outOk, h.rowOf_mem, h.rowOf_inj⟩

public theorem RoundRun74.legOut_convAt (r : RoundRun74 ctx L j draw) (step : RoundConversion)
    (b : Bool) (p : Fin L.count) : legOut74 r step b p = convOut74 (r.convAt step p) step b := rfl

public theorem RoundRun74.q5_fields (K : RoundConsts74) (r : RoundRun74 ctx L j draw) (i : ℕ)
    (p : Fin L.count) (prev : Fin L.count → Fin n → Set (Fin n)) (ord : Fin n ≃ Fin n)
    (q : Q5Run74 n)
    (h : q.Ok K ctx L prev ord (i + 1) p (legOutSum74 r (.oldToSearch (i + 1)) true p))
    (hc : r.q5Cost i p = q.cost) (ht : r.q5Targets i p = q.targets)
    (hr : r.q5OutRuns i p = ∑ s ∈ L.piece p \ L.bd, (q.out s).length)
    (hm : r.q5MergeCost i p = 0) :
    r.q5Cost i p ≤ q5Bound74 K r i p ∧ r.q5Targets i p ≤ 25 * (L.piece p).card ∧
      r.q5MergeCost i p ≤ K.cU * (r.q5OutRuns i p + r.q5Targets i p + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold q5Bound74
    rw [hc, hr, ht]
    exact h.cost_le
  · rw [ht]
    exact h.targets_le
  · rw [hm]
    exact Nat.zero_le _

public structure RoundRun74.ValidSlices (K : RoundConsts74) (r : RoundRun74 ctx L j draw) :
    Prop where
  viewSlots_le : ∀ v ∈ roundViewList ctx.σ, r.viewSlots v ≤ 3
  viewCost_le : ∀ v ∈ roundViewList ctx.σ,
    r.viewCost v ≤ viewBound74 K n (sampledRows74 ctx draw v) (r.viewSlots v)
  orderCost_le : ∀ step ∈ roundConversionList ctx.σ, r.orderCost step ≤ orderBound74 n
  valid : ∀ step ∈ roundConversionList ctx.σ,
    (r.data step).Valid ctx.tag draw (ctx.rowMatrix j) step
  rowOf : ∀ step, r.rowOf step = rowOf74 ctx step
  conv : ∀ step ∈ roundConversionList ctx.σ, step ≠ .previousToAuxiliary 1 →
    ∀ p ∈ largePieces74 ctx L, (r.convAt step p).Ok j draw step
  convEmpty : ∀ p ∈ largePieces74 ctx L, r.convAt (.previousToAuxiliary 1) p = ConvRun74.empty
  q5Cost_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, r.q5Cost i p ≤ q5Bound74 K r i p
  q5Targets_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L,
    r.q5Targets i p ≤ 25 * (L.piece p).card
  q5MergeCost_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L,
    r.q5MergeCost i p ≤ K.cU * (r.q5OutRuns i p + r.q5Targets i p + 1)
  q5OutRuns_le : ((List.range ctx.σ).map fun i ↦ ∑ p ∈ largePieces74 ctx L, r.q5OutRuns i p).sum ≤
    roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ
  unionCost_le : ∀ i ∈ List.range ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p \ L.bd,
    r.unionCost i p v ≤ unionBound74 K r i p v
  boundaryCost_le : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
    r.boundaryCost p s ≤ boundaryBound74 r p s
  startCost_le : j = 0 → ∀ p ∈ largePieces74 ctx L, r.startCost p ≤ 185 * (L.piece p).card + 148

@[expose] public noncomputable def roundGlue74 (cg : ℕ) (r : RoundRun74 ctx L j draw) : ℕ :=
  cg * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1) +
    ∑ p ∈ largePieces74 ctx L, (legOutSum74 r (.auxiliaryToCumulative ctx.σ) true p +
      legOutSum74 r (.boundaryToCumulative ctx.σ) true p))

end slices

section finding
variable {n : ℕ}

public theorem tag_ne_cumulative_zero (ctx : Section74Context n) (i : Fin ((2 * ctx.σ + 1) * n)) :
    ctx.tag i ≠ .cumulative 0 := by
  unfold Section74Context.tag roundTag slotFamily
  split_ifs with h1 h2
  · exact fun h ↦ RoundRowFamily.noConfusion h
  · exact fun h ↦ RoundRowFamily.noConfusion h
  · intro h
    injection h with h'
    omega

public theorem pieceConversionRows_pTA_one (ctx : Section74Context n) (P bd : Finset (Fin n)) :
    pieceConversionRows ctx.tag ctx.center (.previousToAuxiliary 1) P bd = ∅ := by
  ext i
  simp only [Finset.notMem_empty, iff_false]
  intro h
  have := ((mem_pieceConversionRows _ _ _ _ _ i).mp h).1
  exact tag_ne_cumulative_zero ctx i (by simpa [RoundConversion.movedFamily] using this)

public theorem RoundRun74.not_valid_of_interior {ctx : Section74Context n} {L : StaticData74 n}
    {j : ℕ} {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} (K : RoundConsts74)
    (r : RoundRun74 ctx L j draw) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) {v : Fin n}
    (hv : v ∈ L.piece p \ L.bd) : ¬ r.Valid K := by
  intro hr
  have hs : RoundConversion.previousToAuxiliary 1 ∈ roundConversionList ctx.σ :=
    (mem_roundConversionList _ _).mpr ⟨Nat.one_pos, ctx.sigmaPos⟩
  have hsel : v ∈ sel74 L (.previousToAuxiliary 1) p := by
    simpa [sel74, RoundConversion.centerClass, CenterClass.select] using hv
  have h := hr.rowOf_mem _ hs p hp v hsel
  rw [pieceConversionRows_pTA_one] at h
  exact Finset.notMem_empty _ h

end finding

section specs

@[expose] public def tConsts74 (T : ℕ → ℕ) : RoundConsts74 := ⟨T, 0, 0, 0, 0, 0⟩

public theorem viewBound74_T (K : RoundConsts74) (n rows F : ℕ) :
    viewBound74 K n rows F = viewBound74 (tConsts74 K.T) n rows F := rfl

@[expose] public def typeSteps74 (t : ℕ) : List RoundConversion :=
  [.oldToSearch t, .searchToTyped t, .previousToAuxiliary t, .typedToAuxiliary t,
    .auxiliaryToCumulative t]

@[expose] public def ConvSource74 (j : ℕ) (src : Region74) (dst : Fin 10) : Prop :=
  0 < dst.val ∧ (src = bank74 j ∨ ∃ k : Fin 10, src = .slot k ∧ 0 < k.val ∧ k ≠ dst)

@[expose] public def Round74ViewsSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    RoundState74 Ready ctx L raw j ans m →
    MemSpec prog m fun k m' ↦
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

@[expose] public def Round74HandoffOrderSpec : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j j' : Fin ctx.rounds), (j' : ℕ) = j + 1 →
    viewOrder74 ctx j' raw .previousFull = viewOrder74 ctx j raw (.cumulative ctx.σ)

@[expose] public def Round74ConvSpec (prog : Stmt) (cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (step : RoundConversion) (p : Fin L.count) (src : Region74) (dst : Fin 10) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    step ∈ roundConversionList ctx.σ → step ≠ .previousToAuxiliary 1 →
    p ∈ largePieces74 ctx L → Static74 m ctx L → ViewsReady74 ctx j raw m →
    ViewFacts74 ctx j raw → ConvSource74 j src dst → regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ sel74 L step p, LocalRuns (viewOrder74 ctx j raw step.views.1)
      (pieceGround74 ctx L p) (movedRow74 ctx L j p step v) (rowIn v)) →
    Holds m ctl74Piece p → Holds m ctl74ConvStep (stepIdx74 step) →
    Holds m ctl74ConvSrcView (viewIdx74 step.views.1) →
    Holds m ctl74ConvDstView (viewIdx74 step.views.2) →
    Holds m ctl74ConvSrc Ssrc → Holds m ctl74ConvDst (slotBase74 n dst) →
    Holds m ctl74ConvClass (classCode74 step.centerClass) →
    MemSpec prog m fun k m' ↦ ∃ c : ConvRun74 ctx L p,
      c.Ok j (view74Draw ctx j raw) step ∧
      c.rowIn false = rowIn ∧ c.rowIn true = convOut74 c step false ∧
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p (convOut74 c step true)) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (convOut74 c step true v) ∧
        ∀ x ∈ convOut74 c step true v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ sel74 L step p, LocalRuns (viewOrder74 ctx j raw step.views.2)
        (pieceGround74 ctx L p) (movedRow74 ctx L j p step v) (convOut74 c step true v)) ∧
      PieceScratch74 ctx L p (viewOrder74 ctx j raw step.views.2) m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
        (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 0 + seg n) ∨
        (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)) m m' ∧
      k ≤ c.cost + cg

@[expose] public def Grow74Step5TypedSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → i < ctx.σ → p ∈ largePieces74 ctx L → Static74 m ctx L →
    RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowS v) ∧
      ∀ x ∈ rowS v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p) (prev p v) (rowS v)) →
    PieceScratch74 ctx L p ord m →
    Holds m ctl74Piece p → Holds m ctl74Item (i + 1) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (Kof n) ctx L prev ord (i + 1) p (∑ v ∈ L.piece p, (rowS v).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + cg

@[expose] public def Grow74Step11UnionSpec (prog : Stmt) (cU cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (a b : Fin n → List (ℕ × ℕ)) (X Y : Fin n → Set (Fin n))
    (m : Mem (wordWidth 96 n)),
    p ∈ largePieces74 ctx L → Static74 m ctx L →
    RowList74 m (slotBase74 n 5) (L.pieceRows74 p a) →
    RowList74 m (slotBase74 n 6) (L.pieceRows74 p b) →
    (∀ v ∈ L.piece p \ L.bd, CanonicalRuns (a v) ∧
      (∀ x ∈ a v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (X v) (a v)) →
    (∀ v ∈ L.piece p \ L.bd, CanonicalRuns (b v) ∧
      (∀ x ∈ b v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (Y v) (b v)) →
    Holds m ctl74Piece p → Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ (unionCost : Fin n → ℕ) (u : Fin n → List (ℕ × ℕ)),
      (∀ v ∈ L.piece p \ L.bd, unionCost v ≤ cU * ((a v).length + (b v).length + 1) ∧
        CanonicalRuns (u v) ∧ (∀ x ∈ u v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
        LocalRuns ord (pieceGround74 ctx L p) (X v ∪ Y v) (u v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, u v = []) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p u) ∧ Static74 m' ctx L ∧
      FrameOn (fun x ↦ x < 176 ∨ (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
        (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) m m' ∧
      k ≤ ∑ v ∈ L.piece p \ L.bd, unionCost v + cg * ((L.piece p).card + 1)

@[expose] public def Round74TypeSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cU cg : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (i : ℕ)
    (p : Fin L.count) (Sb : ℕ) (prow crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → i < ctx.σ → p ∈ largePieces74 ctx L → Static74 m ctx L → ViewsReady74 ctx j raw m →
    ViewFacts74 ctx j raw →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v)) →
    RowList74 m (slotBase74 n (cumSlot74 i)) (L.pieceRows74 p crow) →
    (∀ v ∈ L.piece p \ L.bd, CanonicalRuns (crow v) ∧
      (∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw (.cumulative i)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative i) v) (crow v)) →
    (∀ v ∈ L.piece p ∩ L.bd, crow v = []) →
    Holds m ctl74Piece p → Holds m ctl74Item (i + 1) → Holds m ctl74PieceBase Sb →
    MemSpec prog m fun k m' ↦ ∃ (conv : RoundConversion → ConvRun74 ctx L p) (q : Q5Run74 n)
      (unionCost : Fin n → ℕ),
      (∀ step ∈ typeSteps74 (i + 1), step ≠ .previousToAuxiliary 1 →
        (conv step).Ok j (view74Draw ctx j raw) step) ∧
      (i = 0 → conv (.previousToAuxiliary 1) = ConvRun74.empty) ∧
      q.Ok (Kof n) ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
        (viewOrder74 ctx j raw (.search (i + 1))) (i + 1) p
        (∑ v ∈ L.piece p, (convOut74 (conv (.oldToSearch (i + 1))) (.oldToSearch (i + 1))
          true v).length) ∧
      (∀ v ∈ L.piece p \ L.bd, unionCost v ≤ cU *
        ((convOut74 (conv (.previousToAuxiliary (i + 1))) (.previousToAuxiliary (i + 1))
          true v).length +
        (convOut74 (conv (.typedToAuxiliary (i + 1))) (.typedToAuxiliary (i + 1))
          true v).length + 1)) ∧
      RowList74 m' (slotBase74 n (cumSlot74 (i + 1))) (L.pieceRows74 p
        (convOut74 (conv (.auxiliaryToCumulative (i + 1))) (.auxiliaryToCumulative (i + 1)) true)) ∧
      (∀ v ∈ L.piece p \ L.bd,
        LocalRuns (viewOrder74 ctx j raw (.cumulative (i + 1))) (pieceGround74 ctx L p)
          (clipRow74 ctx L j p (.cumulative (i + 1)) v)
          (convOut74 (conv (.auxiliaryToCumulative (i + 1))) (.auxiliaryToCumulative (i + 1))
            true v)) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (convOut74 (conv (.auxiliaryToCumulative (i + 1)))
          (.auxiliaryToCumulative (i + 1)) true v) ∧
        ∀ x ∈ convOut74 (conv (.auxiliaryToCumulative (i + 1))) (.auxiliaryToCumulative (i + 1))
          true v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ L.piece p ∩ L.bd, convOut74 (conv (.auxiliaryToCumulative (i + 1)))
        (.auxiliaryToCumulative (i + 1)) true v = []) ∧
      RowList74 m' Sb (L.pieceRows74 p prow) ∧ Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
      FrameOn (fun a ↦ a < 176 ∨ (ctl74ConvStep ≤ a ∧ a ≤ ctl74ConvClass) ∨
        (cstackBase ≤ a ∧ a < seg n) ∨ (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (regionBase n .piece ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ ((typeSteps74 (i + 1)).map fun step ↦ (conv step).cost).sum + q.cost +
        ∑ v ∈ L.piece p \ L.bd, unionCost v + cg * (n + 1)

@[expose] public def Round74PieceSpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cU cg : ℕ) :
    Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → ViewsReady74 ctx j raw m →
    ViewFacts74 ctx j raw →
    regionBase n (bank74 j) + bankTable74 n ≤ Sb →
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
    RowList74 m Sb (L.pieceRows74 p prow) →
    (∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v)) →
    bankTable74 n ≤ c →
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
    Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
    Holds m dir74Ans ans →
    MemSpec prog m fun k m' ↦ ∃ (conv : RoundConversion → ConvRun74 ctx L p)
      (q : ℕ → Q5Run74 n) (unionCost : ℕ → Fin n → ℕ) (bdCost : Fin n → ℕ),
      (∀ step ∈ roundConversionList ctx.σ, step ≠ .previousToAuxiliary 1 →
        (conv step).Ok j (view74Draw ctx j raw) step) ∧
      conv (.previousToAuxiliary 1) = ConvRun74.empty ∧
      (∀ i ∈ List.range ctx.σ, (q i).Ok (Kof n) ctx L
        (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
        (viewOrder74 ctx j raw (.search (i + 1))) (i + 1) p
        (∑ v ∈ L.piece p, (convOut74 (conv (.oldToSearch (i + 1))) (.oldToSearch (i + 1))
          true v).length)) ∧
      (∀ i ∈ List.range ctx.σ, ∀ v ∈ L.piece p \ L.bd, unionCost i v ≤ cU *
        ((convOut74 (conv (.previousToAuxiliary (i + 1))) (.previousToAuxiliary (i + 1))
          true v).length +
        (convOut74 (conv (.typedToAuxiliary (i + 1))) (.typedToAuxiliary (i + 1))
          true v).length + 1)) ∧
      (∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
        76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (convOut74 (conv (.oldToBoundary ctx.σ)) (.oldToBoundary ctx.σ) true s).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 510) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + (p : ℕ)) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p fun v ↦
        if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
          (.boundaryToCumulative ctx.σ) true v
        else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
          true v) ∧
      (∀ v ∈ L.piece p,
        LocalRuns (viewOrder74 ctx j raw (.cumulative ctx.σ)) (pieceGround74 ctx L p)
          (clipRow74 ctx L j p (.cumulative ctx.σ) v)
          (if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
            (.boundaryToCumulative ctx.σ) true v
          else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v)) ∧
      (∀ v ∈ L.piece p,
        CanonicalRuns (if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
            (.boundaryToCumulative ctx.σ) true v
          else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v) ∧
        ∀ x ∈ (if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
            (.boundaryToCumulative ctx.σ) true v
          else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v), x.2 ≤ (pieceGround74 ctx L p).card) ∧
      Holds m' ctl74NextCur (c + rowListCells (L.pieceRows74 p fun v ↦
        if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
          (.boundaryToCumulative ctx.σ) true v
        else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
          true v)) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
      FrameOn (fun a ↦ a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨ a = ctl74NextCur ∨
        (ctl74ConvStep ≤ a ∧ a ≤ ctl74ConvClass) ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
        a = regionBase n (bank74 (j + 1)) + (p : ℕ) ∨
        (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n)) m m' ∧
      k ≤ ((roundConversionList ctx.σ).map fun step ↦ (conv step).cost).sum +
        ((List.range ctx.σ).map fun i ↦ (q i).cost + ∑ v ∈ L.piece p \ L.bd, unionCost i v).sum +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          ((convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v).length +
          (convOut74 (conv (.boundaryToCumulative ctx.σ)) (.boundaryToCumulative ctx.σ)
            true v).length))

@[expose] public def Global74RoundDriverSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j j' : Fin ctx.rounds) (ans : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → (j : ℕ) < ctx.activeRounds → (j' : ℕ) = j + 1 →
    RoundState74 Ready ctx L raw j ans m →
    MemSpec prog m fun k m' ↦ ∃ r : RoundRun74 ctx L j (view74Draw ctx j raw),
      r.ValidSlices (Kof n) ∧
      RoundState74 Ready ctx L raw j' (max ans (roundReadout74 ctx L j)) m' ∧
      Same ctl74Round ctl74Piece m m' ∧
      FrameOn (fun a ↦ a < 176 ∨ (ctl74Piece ≤ a ∧ a < low74Dir) ∨ a = dir74Ans ∨
        (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ roundWork74 r + roundGlue74 cg r

@[expose] public def Rounds74LoopSpec
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (bfs : Stmt)
    (T : ℕ → ℕ) (Kof : ℕ → RoundConsts74) (prog : Stmt) (cg : ℕ) : Prop :=
  BfsSeeds74 Ready bfs T → (∀ n, (Kof n).T = T) →
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j0 : Fin ctx.rounds) (ans0 : ℕ)
    (m : Mem (wordWidth 96 n)),
    0 < n → (j0 : ℕ) = 0 → RoundState74 Ready ctx L raw j0 ans0 m →
    MemSpec prog m fun k m' ↦
      Holds m' dir74Ans (answerAfter74 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < low74Dir ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .bfsWork ≤ a ∧ a < segBase n 27)) m m' ∧
      ∃ rs : (j : Fin ctx.rounds) → RoundRun74 ctx L j (view74Draw ctx j raw),
        (∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → (rs j).ValidSlices (Kof n)) ∧
        k ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundWork74 (rs j) + roundGlue74 cg (rs j) else 0) + cg * (ctx.activeRounds + 1)

end specs

#print axioms viewIdx74_lt
#print axioms viewIdx74_inj
#print axioms stepIdx74_lt
#print axioms stepIdx74_inj
#print axioms step_views_mem
#print axioms step_coarseFine_mem
#print axioms views_fit
#print axioms viewBase74_window
#print axioms viewBase74_disjoint
#print axioms orderBase74_window
#print axioms orderBase74_disjoint
#print axioms shared74_args
#print axioms pieceLeg74_chain
#print axioms legOut74_fits
#print axioms slotBase74_lt
#print axioms slotBase74_query
#print axioms bank74_index
#print axioms bank74_succ_ne
#print axioms bank74_window
#print axioms bank74_fits
#print axioms cumSlot74_succ_ne
#print axioms cumSlot74_role
#print axioms ctl74_table
#print axioms viewSlots74_nodup
#print axioms viewSlots74_cover
#print axioms viewSlots74_length_le
#print axioms viewOrder74_eq
#print axioms sharedOrder74_eq
#print axioms tag_rowOf74
#print axioms convOut74_empty
#print axioms RoundRun74.conv_fields
#print axioms RoundRun74.legOut_convAt
#print axioms RoundRun74.q5_fields
#print axioms tag_ne_cumulative_zero
#print axioms pieceConversionRows_pTA_one
#print axioms RoundRun74.not_valid_of_interior
#print axioms viewBound74_T

end BaselineAudit
