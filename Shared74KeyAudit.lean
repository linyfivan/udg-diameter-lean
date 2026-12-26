module

public import View74SigBridgeAudit
public import Section74ConvOverheadAudit
public import Piece74RanksAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

public theorem refineMembershipRows_rows_lt {n : ℕ} (rows : List (Fin n → Bool)) {old : Fin n → ℕ}
    (oldFit : ∀ x, old x < n) (x : Fin n) : refineMembershipRows old rows x < n := by
  induction rows generalizing old with
  | nil => exact oldFit x
  | cons bit rest ih =>
    exact ih (fun z ↦ (numberRefinementKeys_spec
      (fun y ↦ signatureRefinementKey (old y) (bit y))).1 z)

public theorem refineMembershipRows_zero_lt {n : ℕ} (rows : List (Fin n → Bool)) (x : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x < n :=
  refineMembershipRows_rows_lt rows (fun z ↦ Nat.zero_lt_of_lt z.isLt) x

public theorem refineMembershipRows_reverse_lt {m n : ℕ} (matrix : Fin m → Fin n → Bool)
    (indices : List (Fin m)) (x : Fin n) :
    refineMembershipRows (fun _ ↦ 0) (indices.reverse.map matrix) x < n := by
  rw [refineMembershipRows_reverse]
  exact (signatureRefinementLabels_spec matrix indices).1 x

public theorem lexKey_lt_of_fst_lt {n c c' f f' : ℕ} (hf : f < n) (lt : c < c') :
    c * n + f < c' * n + f' := by
  have h : (c + 1) * n ≤ c' * n := Nat.mul_le_mul_right n (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

public theorem lexKey_le_iff {n c c' f f' : ℕ} (hf : f < n) (hf' : f' < n) :
    c * n + f ≤ c' * n + f' ↔ c < c' ∨ (c = c' ∧ f ≤ f') := by
  constructor
  · intro le
    rcases lt_trichotomy c c' with lt | rfl | gt
    · exact Or.inl lt
    · exact Or.inr ⟨rfl, by omega⟩
    · have := lexKey_lt_of_fst_lt (f' := f) hf' gt
      omega
  · rintro (lt | ⟨rfl, le⟩)
    · exact (lexKey_lt_of_fst_lt hf lt).le
    · omega

public theorem lexKey_lt_iff {n c c' f f' : ℕ} (hf : f < n) (hf' : f' < n) :
    c * n + f < c' * n + f' ↔ c < c' ∨ (c = c' ∧ f < f') := by
  constructor
  · intro lt
    rcases lt_trichotomy c c' with lt' | rfl | gt
    · exact Or.inl lt'
    · exact Or.inr ⟨rfl, by omega⟩
    · have := lexKey_lt_of_fst_lt (f' := f) hf' gt
      omega
  · rintro (lt | ⟨rfl, lt⟩)
    · exact lexKey_lt_of_fst_lt hf lt
    · omega

public theorem lexKey_eq_iff {n c c' f f' : ℕ} (hf : f < n) (hf' : f' < n) :
    c * n + f = c' * n + f' ↔ c = c' ∧ f = f' := by
  constructor
  · intro eq
    have a := (lexKey_le_iff hf hf').mp eq.le
    have b := (lexKey_le_iff hf' hf).mp eq.ge
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

public theorem lexKey_fst_le {n c c' f f' : ℕ} (hf : f < n) (hf' : f' < n)
    (le : c * n + f ≤ c' * n + f') : c ≤ c' := by
  rcases (lexKey_le_iff hf hf').mp le with lt | ⟨eq, _⟩
  · exact lt.le
  · exact eq.le

public theorem lexKey_lt_sq {n c f : ℕ} (hc : c < n) (hf : f < n) : c * n + f < n * n := by
  have h := lexKey_lt_of_fst_lt (f' := 0) hf hc
  simpa using h

public theorem IsStableOrder.lexKey_fst_monotone {n : ℕ} {hi lo : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) (loFit : ∀ x : Fin n, lo x.val < n) :
    Monotone (fun r : Fin n ↦ hi (h.equiv r).val) := by
  intro r r' le
  have k : hi (h.equiv r).val * n + lo (h.equiv r).val ≤
      hi (h.equiv r').val * n + lo (h.equiv r').val := h.monotone_key le
  exact lexKey_fst_le (loFit _) (loFit _) k

public theorem IsStableOrder.lexKey_respects_coarse {m n : ℕ} {hi lo : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) (loFit : ∀ x : Fin n, lo x.val < n)
    (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (classes : ∀ x y : Fin n, hi x.val = hi y.val ↔ SameSignature sample row x y) :
    Respects sample (fun i r ↦ row i (h.equiv r)) := by
  intro a b c ab bc same
  have ac : hi (h.equiv a).val = hi (h.equiv c).val := (classes _ _).mpr same
  have hab : hi (h.equiv a).val ≤ hi (h.equiv b).val := h.lexKey_fst_monotone loFit ab
  have hbc : hi (h.equiv b).val ≤ hi (h.equiv c).val := h.lexKey_fst_monotone loFit bc
  exact (classes _ _).mp (by omega)

public theorem IsStableOrder.lexKey_respects_fine {m n : ℕ} {hi lo : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) (loFit : ∀ x : Fin n, lo x.val < n)
    (coarse fine : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (coarseClasses : ∀ x y : Fin n, hi x.val = hi y.val ↔ SameSignature coarse row x y)
    (fineClasses : ∀ x y : Fin n, lo x.val = lo y.val ↔ SameSignature fine row x y)
    (nested : ∀ i, coarse i = true → fine i = true) :
    Respects fine (fun i r ↦ row i (h.equiv r)) := by
  intro a b c ab bc same
  have fineAC : lo (h.equiv a).val = lo (h.equiv c).val := (fineClasses _ _).mpr same
  have coarseAC : hi (h.equiv a).val = hi (h.equiv c).val :=
    (coarseClasses _ _).mpr (fun i picked ↦ same i (nested i picked))
  have kab : hi (h.equiv a).val * n + lo (h.equiv a).val ≤
      hi (h.equiv b).val * n + lo (h.equiv b).val := h.monotone_key ab
  have kbc : hi (h.equiv b).val * n + lo (h.equiv b).val ≤
      hi (h.equiv c).val * n + lo (h.equiv c).val := h.monotone_key bc
  have kac : hi (h.equiv a).val * n + lo (h.equiv a).val =
      hi (h.equiv c).val * n + lo (h.equiv c).val := by rw [coarseAC, fineAC]
  have kab' := le_antisymm kab (kbc.trans kac.ge)
  exact (fineClasses _ _).mp ((lexKey_eq_iff (loFit _) (loFit _)).mp kab').2

public theorem IsStableOrder.lexKey_respects {m n : ℕ} {hi lo : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) (loFit : ∀ x : Fin n, lo x.val < n)
    (coarse fine : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (coarseClasses : ∀ x y : Fin n, hi x.val = hi y.val ↔ SameSignature coarse row x y)
    (fineClasses : ∀ x y : Fin n, lo x.val = lo y.val ↔ SameSignature fine row x y)
    (nested : ∀ i, coarse i = true → fine i = true) :
    Respects coarse (fun i r ↦ row i (h.equiv r)) ∧ Respects fine (fun i r ↦ row i (h.equiv r)) :=
  ⟨h.lexKey_respects_coarse loFit coarse row coarseClasses,
    h.lexKey_respects_fine loFit coarse fine row coarseClasses fineClasses nested⟩

public theorem IsStableOrder.lexKey_respects_symm {m n : ℕ} {hi lo : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) (loFit : ∀ x : Fin n, lo x.val < n)
    (coarse fine : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (coarseClasses : ∀ x y : Fin n, hi x.val = hi y.val ↔ SameSignature coarse row x y)
    (fineClasses : ∀ x y : Fin n, lo x.val = lo y.val ↔ SameSignature fine row x y)
    (nested : ∀ i, coarse i = true → fine i = true) :
    Respects coarse (fun i r ↦ row i (h.equiv.symm.symm r)) ∧
      Respects fine (fun i r ↦ row i (h.equiv.symm.symm r)) := by
  simpa only [Equiv.symm_symm] using
    h.lexKey_respects loFit coarse fine row coarseClasses fineClasses nested

private theorem shared74_viewSample_mono {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) {u v : RoundPathView} (h : u.families ⊆ v.families)
    (i : Fin m) (picked : viewSample tag draw u i = true) :
    viewSample tag draw v i = true := by
  have conditions : tag i ∈ u.families ∧ draw i = true := by
    simpa [viewSample, viewRows] using picked
  simp [viewSample, viewRows, h conditions.1, conditions.2]

public theorem roundConversion_coarseFine (step : RoundConversion) :
    ∃ coarseView fineView : RoundPathView,
      (step.views = (coarseView, fineView) ∨ step.views = (fineView, coarseView)) ∧
        coarseView.families ⊆ fineView.families := by
  rcases roundConversion_nested step with expands | contracts
  · exact ⟨step.views.1, step.views.2, Or.inl rfl, expands⟩
  · exact ⟨step.views.2, step.views.1, Or.inr rfl, contracts⟩

public theorem shared74Order_respects {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) {coarseView fineView : RoundPathView}
    (nested : coarseView.families ⊆ fineView.families)
    {coarseBlocks fineBlocks : List (List (Fin n → Bool))} {coarseIdx fineIdx : List (Fin m)}
    (coarseRows : SampleRowList (viewSample tag draw coarseView) row coarseIdx
      coarseBlocks.flatten)
    (fineRows : SampleRowList (viewSample tag draw fineView) row fineIdx fineBlocks.flatten)
    {hi lo : ℕ → ℕ}
    (hiEq : ∀ x : Fin n, hi x.val = refineMembershipRows (fun _ ↦ 0) coarseBlocks.flatten x)
    (loEq : ∀ x : Fin n, lo x.val = refineMembershipRows (fun _ ↦ 0) fineBlocks.flatten x)
    {ord : List ℕ} (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) :
    (Respects (viewSample tag draw coarseView) (fun i r ↦ row i (sorted.equiv r)) ∧
      Respects (viewSample tag draw fineView) (fun i r ↦ row i (sorted.equiv r))) ∧
    (Respects (viewSample tag draw coarseView) (fun i r ↦ row i (sorted.equiv.symm.symm r)) ∧
      Respects (viewSample tag draw fineView) (fun i r ↦ row i (sorted.equiv.symm.symm r))) := by
  have loFit : ∀ x : Fin n, lo x.val < n := fun x ↦ by
    rw [loEq]
    exact refineMembershipRows_zero_lt _ x
  have coarseClasses : ∀ x y : Fin n, hi x.val = hi y.val ↔
      SameSignature (viewSample tag draw coarseView) row x y := by
    intro x y
    rw [hiEq, hiEq]
    exact coarseRows.labels_eq_iff_sameSignature x y
  have fineClasses : ∀ x y : Fin n, lo x.val = lo y.val ↔
      SameSignature (viewSample tag draw fineView) row x y := by
    intro x y
    rw [loEq, loEq]
    exact fineRows.labels_eq_iff_sameSignature x y
  have nestedSample := shared74_viewSample_mono tag draw nested
  exact ⟨sorted.lexKey_respects loFit _ _ row coarseClasses fineClasses nestedSample,
    sorted.lexKey_respects_symm loFit _ _ row coarseClasses fineClasses nestedSample⟩

public theorem shared74Order_conversion_respects {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    {coarseView fineView : RoundPathView}
    (views : step.views = (coarseView, fineView) ∨ step.views = (fineView, coarseView))
    (nested : coarseView.families ⊆ fineView.families)
    {coarseBlocks fineBlocks : List (List (Fin n → Bool))} {coarseIdx fineIdx : List (Fin m)}
    (coarseRows : SampleRowList (viewSample tag draw coarseView) matrix coarseIdx
      coarseBlocks.flatten)
    (fineRows : SampleRowList (viewSample tag draw fineView) matrix fineIdx fineBlocks.flatten)
    {hi lo : ℕ → ℕ}
    (hiEq : ∀ x : Fin n, hi x.val = refineMembershipRows (fun _ ↦ 0) coarseBlocks.flatten x)
    (loEq : ∀ x : Fin n, lo x.val = refineMembershipRows (fun _ ↦ 0) fineBlocks.flatten x)
    {ord : List ℕ} (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) :
    Respects (viewSample tag draw step.views.1)
        (fun i x ↦ matrix i (sorted.equiv.symm.symm x)) ∧
      Respects (viewSample tag draw step.views.2)
        (fun i x ↦ matrix i (sorted.equiv.symm.symm x)) := by
  obtain ⟨_, ⟨c, f⟩⟩ := shared74Order_respects tag draw matrix nested coarseRows fineRows
    hiEq loEq sorted
  rcases views with e | e <;> rw [e]
  · exact ⟨c, f⟩
  · exact ⟨f, c⟩

public theorem shared74Order_legData_shared {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    {coarseView fineView : RoundPathView}
    (views : step.views = (coarseView, fineView) ∨ step.views = (fineView, coarseView))
    (nested : coarseView.families ⊆ fineView.families)
    {coarseBlocks fineBlocks : List (List (Fin n → Bool))} {coarseIdx fineIdx : List (Fin m)}
    (coarseRows : SampleRowList (viewSample tag draw coarseView) matrix coarseIdx
      coarseBlocks.flatten)
    (fineRows : SampleRowList (viewSample tag draw fineView) matrix fineIdx fineBlocks.flatten)
    {hi lo : ℕ → ℕ}
    (hiEq : ∀ x : Fin n, hi x.val = refineMembershipRows (fun _ ↦ 0) coarseBlocks.flatten x)
    (loEq : ∀ x : Fin n, lo x.val = refineMembershipRows (fun _ ↦ 0) fineBlocks.flatten x)
    {ord : List ℕ} (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord)
    (d : ConversionLegData n) (shared : d.shared = sorted.equiv.symm) :
    Respects (viewSample tag draw step.views.1) (fun i x ↦ matrix i (d.shared.symm x)) ∧
      Respects (viewSample tag draw step.views.2) (fun i x ↦ matrix i (d.shared.symm x)) := by
  rw [shared]
  exact shared74Order_conversion_respects tag draw matrix step views nested coarseRows fineRows
    hiEq loEq sorted

public theorem shared74Order_restrict_respects {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) {coarseView fineView : RoundPathView}
    (nested : coarseView.families ⊆ fineView.families)
    {coarseBlocks fineBlocks : List (List (Fin n → Bool))} {coarseIdx fineIdx : List (Fin m)}
    (coarseRows : SampleRowList (viewSample tag draw coarseView) row coarseIdx
      coarseBlocks.flatten)
    (fineRows : SampleRowList (viewSample tag draw fineView) row fineIdx fineBlocks.flatten)
    {hi lo : ℕ → ℕ}
    (hiEq : ∀ x : Fin n, hi x.val = refineMembershipRows (fun _ ↦ 0) coarseBlocks.flatten x)
    (loEq : ∀ x : Fin n, lo x.val = refineMembershipRows (fun _ ↦ 0) fineBlocks.flatten x)
    {ord : List ℕ} (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord)
    (ground : Finset (Fin n)) :
    Respects (viewSample tag draw coarseView)
        (fun i j ↦ row i (restrictAt sorted.equiv.symm ground j)) ∧
      Respects (viewSample tag draw fineView)
        (fun i j ↦ row i (restrictAt sorted.equiv.symm ground j)) := by
  obtain ⟨_, ⟨c, f⟩⟩ := shared74Order_respects tag draw row nested coarseRows fineRows
    hiEq loEq sorted
  exact ⟨restrictOrder_respects _ ground _ row c, restrictOrder_respects _ ground _ row f⟩

#print axioms refineMembershipRows_rows_lt
#print axioms refineMembershipRows_zero_lt
#print axioms refineMembershipRows_reverse_lt
#print axioms lexKey_lt_of_fst_lt
#print axioms lexKey_le_iff
#print axioms lexKey_lt_iff
#print axioms lexKey_eq_iff
#print axioms lexKey_fst_le
#print axioms lexKey_lt_sq
#print axioms IsStableOrder.lexKey_fst_monotone
#print axioms IsStableOrder.lexKey_respects_coarse
#print axioms IsStableOrder.lexKey_respects_fine
#print axioms IsStableOrder.lexKey_respects
#print axioms IsStableOrder.lexKey_respects_symm
#print axioms roundConversion_coarseFine
#print axioms shared74Order_respects
#print axioms shared74Order_conversion_respects
#print axioms shared74Order_legData_shared
#print axioms shared74Order_restrict_respects

end BaselineAudit
