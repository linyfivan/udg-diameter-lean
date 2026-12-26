module

public import BeyondImp037NPOrdSafeAudit
public import BeyondImp037SparseAudit

set_option autoImplicit false

namespace BeyondImp037NPSparseSafe

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Expect
  BeyondImp033Lsd BeyondImp033Order BeyondImp033Ord BeyondImp033Rep BeyondImp033Spec
  BeyondImp033Selw BeyondImp033Prev BeyondImp033Views BeyondImp037Param BeyondImp036OrdBuild
  BeyondImp036Order BeyondImp036Partition BeyondImp036Sparse BeyondImp037NPOrdSafe
  BeyondImp037Views BeyondImp037Sparse

variable {n : ℕ}

public theorem sc36Builds_zero_safe {w : ℕ} {U : Catalogue w} {m : Mem w} {bfs : Stmt} :
    SafeAtG U (sc36Builds bfs 0) m :=
  SafeAtG.of_realFree_check rfl rfl

set_option maxHeartbeats 400000 in

public theorem sc36Builds_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (main37Ctx point L).point m)
    (K : Keep37 (main37Ctx point L) L u j m) (dw : DrawsAt33 (main37Ctx point L) u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hK : (sparseSample36 L (main37Ctx point L).Δ u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) (sparseSample36 L (main37Ctx point L).Δ u).length
      (sparseSample36 L (main37Ctx point L).Δ u).get m)
    (cb : Holds m 189 (lay36Sample n))
    (ck : Holds m 190 (sparseSample36 L (main37Ctx point L).Δ u).length)
    (s : ℕ) (hs : s ≤ 35) :
    SafeAtG (BaselineEntry37 point) (sc36Builds bfs74 s) m := by
  have σ36 := K.static.sigma_eq
  induction s with
  | zero => exact sc36Builds_zero_safe
  | succ s ih =>
    have hs1 : s + 1 < (main37Ctx point L).σ := by omega
    refine SafeAtG.bind
      (sc37Builds_spec (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74_seeds rd K dw jc hd
        hK sample cb ck s (by omega))
      (ih (by omega)) ?_
    rintro c₁ m₁ ⟨-, rd₁, K₁, -, sm₁, cl₁, -, -⟩
    exact ord36Call_safe_sparse rd₁ K₁ (cl₁ _ _ (by norm_num) (by norm_num) jc) hd ⟨s + 1, hs1⟩
      (by simp) hK sm₁ (cl₁ _ _ (by norm_num) (by norm_num) cb)
      (cl₁ _ _ (by norm_num) (by norm_num) ck)

set_option maxHeartbeats 400000 in

public theorem sparseCache36_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (main37Ctx point L).point m)
    (K : Keep37 (main37Ctx point L) L u j m) (dw : DrawsAt33 (main37Ctx point L) u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) :
    SafeAtG (BaselineEntry37 point) (sparseCache36 bfs74) m := by
  unfold sparseCache36
  refine SafeAtG.bind (sparseFilter36_spec K.static K.dir dw hΔ) sparseFilter36_safe ?_
  rintro k₁ m₁ ⟨sm₁, cb₁, ck₁, F₁, -⟩
  obtain ⟨rd₁, K₁, dw₁⟩ :=
    sf37_keep (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74_seeds rd K dw F₁
  have ks := (sf36_keeps (ctx := main37Ctx point L) (L := L) F₁).2.2.2
  exact sc36Builds_safe rd₁ K₁ dw₁
    (ks _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) jc) hd
    ((sparseSample36_length_le _ _ _).trans hΔ) sm₁ cb₁ ck₁ 35 le_rfl

public theorem sparseCache36_safe_of_spec {point : UDG.Spec.Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (main37Ctx point L).point m)
    (K : Keep37 (main37Ctx point L) L u j m) (dw : DrawsAt33 (main37Ctx point L) u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) (_h32 : 32 ≤ n) :
    SafeAtG (BaselineEntry37 point) (sparseCache36 bfs74) m :=
  sparseCache36_safe rd K dw jc hd hΔ

public theorem sparseCache37_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {u : Draws33 (main37Ctx point L)} {j : Fin (main37Ctx point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (main37Ctx point L).point m)
    (K : Keep37 (main37Ctx point L) L u j m) (dw : DrawsAt33 (main37Ctx point L) u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (main37Ctx point L) j < 2 ^ wordWidth 96 n)
    (hΔ : (main37Ctx point L).Δ ^ 2 ≤ n) (_h32 : 32 ≤ n) :
    SafeAtG (BaselineEntry37 point) (sparseCache37 bfs74) m :=
  sparseCache36_safe rd K dw jc hd hΔ

end BeyondImp037NPSparseSafe

#print axioms BeyondImp037NPSparseSafe.sc36Builds_zero_safe
#print axioms BeyondImp037NPSparseSafe.sc36Builds_safe
#print axioms BeyondImp037NPSparseSafe.sparseCache36_safe
#print axioms BeyondImp037NPSparseSafe.sparseCache36_safe_of_spec
#print axioms BeyondImp037NPSparseSafe.sparseCache37_safe
