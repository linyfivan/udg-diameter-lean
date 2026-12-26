module

public import RankQueryCacheAudit
public import LowerCircularArcAudit

namespace BaselineAudit

@[expose] public def realContinuousOrTop (f : ℝ → WithTop ℝ) : Prop :=
  (∀ x, f x = ⊤) ∨ ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x, f x = (g x : WithTop ℝ)

private theorem realContinuousOrTop_inf {f g : ℝ → WithTop ℝ}
    (hf : realContinuousOrTop f) (hg : realContinuousOrTop g) : realContinuousOrTop (f ⊓ g) := by
  rcases hf with top | ⟨a, ca, ea⟩
  · have eq : f ⊓ g = g := funext fun x ↦ by change min (f x) (g x) = g x; simp [top x]
    rwa [eq]
  · rcases hg with top | ⟨b, cb, eb⟩
    · have eq : f ⊓ g = f := funext fun x ↦ by change min (f x) (g x) = f x; simp [top x]
      rw [eq]
      exact Or.inr ⟨a, ca, ea⟩
    · exact Or.inr ⟨fun x ↦ min (a x) (b x), ca.min cb, fun x ↦ by
        change min (f x) (g x) = _
        rw [ea x, eb x, WithTop.coe_min]⟩

private theorem realContinuousOrTop_sup {f g : ℝ → WithTop ℝ}
    (hf : realContinuousOrTop f) (hg : realContinuousOrTop g) : realContinuousOrTop (f ⊔ g) := by
  rcases hf with top | ⟨a, ca, ea⟩
  · exact Or.inl fun x ↦ by change max (f x) (g x) = ⊤; simp [top x]
  · rcases hg with top | ⟨b, cb, eb⟩
    · exact Or.inl fun x ↦ by change max (f x) (g x) = ⊤; simp [top x]
    · exact Or.inr ⟨fun x ↦ max (a x) (b x), ca.max cb, fun x ↦ by
        change max (f x) (g x) = _
        rw [ea x, eb x, WithTop.coe_max]⟩

private theorem attachedArcThreshold_realContinuousOrTop {A : Type*}
    (records : Finset A) (height : A → ℝ → ℝ) (continuous : ∀ r, Continuous (height r)) :
    realContinuousOrTop (fun x ↦ attachedArcThreshold records (fun r ↦ height r x)) := by
  let castHeight := fun (r : A) (x : ℝ) ↦ (height r x : WithTop ℝ)
  have h : realContinuousOrTop (records.inf castHeight) :=
    Finset.inf_induction (Or.inl fun _ ↦ rfl)
      (fun _ ha _ hb ↦ realContinuousOrTop_inf ha hb)
      (fun r _ ↦ Or.inr ⟨height r, continuous r, fun _ ↦ rfl⟩)
  have eq : (fun x ↦ attachedArcThreshold records (fun r ↦ height r x)) =
      records.inf castHeight := by
    funext x
    simp only [attachedArcThreshold, Finset.inf_apply, castHeight]
  rwa [eq]

public theorem buildRankQueryCache_realContinuousOrTop {A : Type*}
    (start stop : A → ℕ) (height : A → ℝ → ℝ) (continuous : ∀ r, Continuous (height r))
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A) :
    let node := fun x ↦ (buildRankQueryCache start stop (fun r ↦ height r x) tree records).rootValue
    realContinuousOrTop (fun x ↦ (node x).own) ∧
      realContinuousOrTop (fun x ↦ (node x).cover) ∧
      realContinuousOrTop (fun x ↦ (node x).hit) := by
  induction tree generalizing records with
  | leaf interval =>
    have own := attachedArcThreshold_realContinuousOrTop
      (wholeBlockRecords records start stop interval) height continuous
    exact ⟨own, own, own⟩
  | branch interval last children ih =>
    let own := fun x ↦ attachedArcThreshold (wholeBlockRecords records start stop interval)
      (fun r ↦ height r x)
    let cover := fun (i : Fin (last + 1)) x ↦
      (buildRankQueryCache start stop (fun r ↦ height r x) (children i)
        (childBlockRecords records start stop interval (children i).block)).rootValue.cover
    let hit := fun (i : Fin (last + 1)) x ↦
      (buildRankQueryCache start stop (fun r ↦ height r x) (children i)
        (childBlockRecords records start stop interval (children i).block)).rootValue.hit
    have ownFinite : realContinuousOrTop own :=
      attachedArcThreshold_realContinuousOrTop _ height continuous
    have coverFinite : realContinuousOrTop
        (Finset.univ.sup' Finset.univ_nonempty cover) :=
      Finset.sup'_induction _ _ (fun _ ha _ hb ↦ realContinuousOrTop_sup ha hb)
        (fun i _ ↦ (ih i (childBlockRecords records start stop interval (children i).block)).2.1)
    have hitFinite : realContinuousOrTop (Finset.univ.inf' Finset.univ_nonempty hit) :=
      Finset.inf'_induction _ _ (fun _ ha _ hb ↦ realContinuousOrTop_inf ha hb)
        (fun i _ ↦ (ih i (childBlockRecords records start stop interval (children i).block)).2.2)
    refine ⟨ownFinite, ?_, ?_⟩
    · change realContinuousOrTop (fun x ↦ allRankThreshold (own x) _ _ (fun i ↦ cover i x))
      have eq : (fun x ↦ allRankThreshold (own x) Finset.univ Finset.univ_nonempty (fun i ↦ cover i x)) =
          own ⊓ Finset.univ.sup' Finset.univ_nonempty cover := by
        funext x
        change min (own x) (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ cover i x)) =
          min (own x) (Finset.univ.sup' Finset.univ_nonempty cover x)
        rw [Finset.sup'_apply]
      rw [eq]
      exact realContinuousOrTop_inf ownFinite coverFinite
    · change realContinuousOrTop (fun x ↦ anyRankThreshold (own x) _ _ (fun i ↦ hit i x))
      have eq : (fun x ↦ anyRankThreshold (own x) Finset.univ Finset.univ_nonempty (fun i ↦ hit i x)) =
          own ⊓ Finset.univ.inf' Finset.univ_nonempty hit := by
        funext x
        change min (own x) (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ hit i x)) =
          min (own x) (Finset.univ.inf' Finset.univ_nonempty hit x)
        rw [Finset.inf'_apply]
      rw [eq]
      exact realContinuousOrTop_inf ownFinite hitFinite

public theorem continuous_lowerCircularArc (R a b : ℝ) :
    Continuous (lowerCircularArc R a b) := by
  unfold lowerCircularArc
  fun_prop

#print axioms buildRankQueryCache_realContinuousOrTop
#print axioms continuous_lowerCircularArc

end BaselineAudit
