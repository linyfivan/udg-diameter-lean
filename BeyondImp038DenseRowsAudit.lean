module

public import BeyondImp038DenseTreeAudit
public import BeyondImp033ConvAudit
public import Round74SpecAudit
public import Section74ShatterAudit

set_option autoImplicit false

namespace BeyondImp038DenseRows

open Finset BaselineAudit BeyondImp033Conv BeyondImp036Partition BeyondImp038DenseColumns
  BeyondImp038DenseTree

variable {n : ℕ}

section Rows

public theorem cs33_pairwise_lt_of_grp {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {I : Finset (Fin n)} {g : Fin L.G}
    (hI : ∀ v ∈ I, L.grpOf v = g) : (cs33 L I).Pairwise (· < ·) := by
  unfold cs33
  rw [List.pairwise_filter, List.pairwise_ofFn]
  intro i j hij hi hj
  have hi' : L.member i ∈ I := of_decide_eq_true hi
  have hj' : L.member j ∈ I := of_decide_eq_true hj
  exact hv.member_sorted i j hij ((hI _ hi').trans (hI _ hj').symm)

public theorem cs33_groupSites_eq_groupRows38 {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    {L : StaticData74 n} (hv : L.Valid point Δ) (p : Fin L.count) (g : Fin L.G) :
    cs33 L (groupSites L p g) = groupRows L p g := by
  have hlt : (cs33 L (groupSites L p g)).Pairwise (· < ·) :=
    cs33_pairwise_lt_of_grp hv fun _ hv' ↦ (mem_groupSites.mp hv').2.2
  have hle : (cs33 L (groupSites L p g)).Pairwise (· ≤ ·) := hlt.imp le_of_lt
  have key := (List.toFinset_sort (· ≤ ·) (cs33_nodup L (groupSites L p g))).mpr hle
  rw [cs33_toFinset] at key
  exact key.symm

public theorem cs33_groupSites_getElem38 {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (g : Fin L.G) (i : ℕ)
    (hi : i < (cs33 L (groupSites L p g)).length) :
    (cs33 L (groupSites L p g))[i] =
      (groupRows L p g)[i]'(by rwa [← cs33_groupSites_eq_groupRows38 hv p g]) := by
  simp only [cs33_groupSites_eq_groupRows38 hv p g]

public theorem cs33_rowsOk38 (L : StaticData74 n) :
    RowsOk L (fun p g ↦ cs33 L (groupSites L p g)) := fun _ _ ↦
  ⟨cs33_nodup L _, fun s hs ↦ (mem_cs33 L _ s).mp hs⟩

public theorem denseTreeTotal_cs33_le38 (ctx : Section74Context n) {L : StaticData74 n}
    {Δ' : ℕ} (hv : L.Valid ctx.point Δ') {D : ℕ} (hD : 1 ≤ D) (hn : n ≤ D ^ 8) (H : ℕ)
    (R : Finset ℤ) :
    denseTreeTotal ctx L D (fun p g ↦ cs33 L (groupSites L p g)) H R ≤
      6400 * ctx.σ * (H + 1) * n * D ^ 7 :=
  denseTreeTotal_le ctx hv hD hn (cs33_rowsOk38 L) H R

public theorem denseTreeTotal_cs33_eq38 (ctx : Section74Context n) {L : StaticData74 n}
    {Δ' : ℕ} (hv : L.Valid ctx.point Δ') (D H : ℕ) (R : Finset ℤ) :
    denseTreeTotal ctx L D (fun p g ↦ cs33 L (groupSites L p g)) H R =
      denseTreeTotal ctx L D (groupRows L) H R := by
  have h : (fun p g ↦ cs33 L (groupSites L p g)) = groupRows L :=
    funext fun p ↦ funext fun g ↦ cs33_groupSites_eq_groupRows38 hv p g
  rw [h]

end Rows

section Columns

variable (ctx : Section74Context n)

public theorem pairColumn_eq_bits38 (r : ℤ) (t : Fin ctx.σ) (s x : Fin n) :
    pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) r x s =
      (roundBallBit ctx.graph ctx.kind r (.cumulative t.val) s x,
        roundBallBit ctx.graph ctx.kind r (.typed (t.val + 1)) s x) := by
  classical
  have h1 : auxM₁ ctx t = {v | ctx.kind v < t.val} := by
    ext v
    simp [auxM₁]
  refine Prod.ext ?_ ?_
  · simp only [pairColumn, roundBallBit, roundBallRow, h1]
    exact decide_eq_decide.mpr Iff.rfl
  · simp only [pairColumn, roundBallBit, roundBallRow, auxM₂]
    exact decide_eq_decide.mpr Iff.rfl

public theorem dense_pairColumn_eq38 (j : ℕ) (t : Fin ctx.σ) (s x : Fin n) :
    pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s =
      (roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative t.val) s x,
        roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) s x) :=
  pairColumn_eq_bits38 ctx (ctx.radius j) t s x

public theorem dense_pairColumn_eq38' (j : ℕ) (t : Fin ctx.σ) (s x : Fin n) :
    pairColumn (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s =
      (roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative t.val) s x,
        roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) s x) :=
  dense_pairColumn_eq38 ctx j t s x

end Columns

public theorem roundBallBit_cumulative_succ38 {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (k : ℕ) (s x : V) :
    roundBallBit G kind r (.cumulative (k + 1)) s x =
      (roundBallBit G kind r (.cumulative k) s x || roundBallBit G kind r (.typed (k + 1)) s x) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, roundBallBit, decide_eq_true_eq, roundBallRow_cumulative_succ,
    Set.mem_union]

section Columns2

variable (ctx : Section74Context n)

public theorem dense_cumulative_bit_eq38 (j : ℕ) (t : Fin ctx.σ) (s x : Fin n) :
    roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (t.val + 1)) s x =
      ((pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s).1 ||
        (pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s).2) := by
  rw [dense_pairColumn_eq38, roundBallBit_cumulative_succ38]

public theorem mem_clipRow74_iff38 (L : StaticData74 n) (j : ℕ) (p : Fin L.count)
    (f : RoundRowFamily) (s x : Fin n) :
    x ∈ clipRow74 ctx L j p f s ↔
      roundBallBit ctx.graph ctx.kind (ctx.radius j) f s x = true ∧ x ∈ pieceGround74 ctx L p := by
  classical
  simp [clipRow74, roundBallBit]

public theorem roundBallBit_eq_clip38 (L : StaticData74 n) (j : ℕ) (p : Fin L.count)
    (f : RoundRowFamily) (s : Fin n) {x : Fin n} (hx : x ∈ pieceGround74 ctx L p) :
    roundBallBit ctx.graph ctx.kind (ctx.radius j) f s x =
      (open Classical in decide (x ∈ clipRow74 ctx L j p f s)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, mem_clipRow74_iff38]
  exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩

public theorem dense_pairColumn_eq_clip38 (L : StaticData74 n) (j : ℕ) (p : Fin L.count)
    (t : Fin ctx.σ) (s : Fin n) {x : Fin n} (hx : x ∈ pieceGround74 ctx L p) :
    pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s =
      (open Classical in (decide (x ∈ clipRow74 ctx L j p (.cumulative t.val) s),
        decide (x ∈ clipRow74 ctx L j p (.typed (t.val + 1)) s))) := by
  rw [dense_pairColumn_eq38, roundBallBit_eq_clip38 ctx L j p _ s hx,
    roundBallBit_eq_clip38 ctx L j p _ s hx]

public theorem dense_cumulative_clip38 (L : StaticData74 n) (j : ℕ) (p : Fin L.count)
    (t : Fin ctx.σ) (s : Fin n) {x : Fin n} (hx : x ∈ pieceGround74 ctx L p) :
    (open Classical in decide (x ∈ clipRow74 ctx L j p (.cumulative (t.val + 1)) s)) =
      ((pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s).1 ||
        (pairColumn ctx.graph (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) x s).2) := by
  rw [← roundBallBit_eq_clip38 ctx L j p _ s hx, dense_cumulative_bit_eq38]

end Columns2

end BeyondImp038DenseRows

#print axioms BeyondImp038DenseRows.cs33_pairwise_lt_of_grp
#print axioms BeyondImp038DenseRows.cs33_groupSites_eq_groupRows38
#print axioms BeyondImp038DenseRows.cs33_groupSites_getElem38
#print axioms BeyondImp038DenseRows.cs33_rowsOk38
#print axioms BeyondImp038DenseRows.denseTreeTotal_cs33_le38
#print axioms BeyondImp038DenseRows.denseTreeTotal_cs33_eq38
#print axioms BeyondImp038DenseRows.pairColumn_eq_bits38
#print axioms BeyondImp038DenseRows.dense_pairColumn_eq38
#print axioms BeyondImp038DenseRows.dense_pairColumn_eq38'
#print axioms BeyondImp038DenseRows.roundBallBit_cumulative_succ38
#print axioms BeyondImp038DenseRows.dense_cumulative_bit_eq38
#print axioms BeyondImp038DenseRows.mem_clipRow74_iff38
#print axioms BeyondImp038DenseRows.roundBallBit_eq_clip38
#print axioms BeyondImp038DenseRows.dense_pairColumn_eq_clip38
#print axioms BeyondImp038DenseRows.dense_cumulative_clip38
